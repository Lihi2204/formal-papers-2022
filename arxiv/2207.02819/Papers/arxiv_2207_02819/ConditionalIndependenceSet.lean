module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ilmun Kim,
"Comments on \"Testing Conditional Independence of Discrete Distributions\"",
arXiv:2207.02819 (v1), https://arxiv.org/abs/2207.02819.
Original paper copyright (c) 2022 Ilmun Kim, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Conditional

import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Discrete Conditional Independence Null and Alternative Sets

For discrete distributions over $\mathrm{Fin}\,\ell_1 \times \mathrm{Fin}\,\ell_2 \times
\mathrm{Fin}\,n$ with coordinate projections $X(\omega) = \omega.1$, $Y(\omega) = \omega.2.1$, and
$Z(\omega) = \omega.2.2$, this module develops the measure-theoretic conditional independence null
set $\mathcal{P}_0$, the slice conditional distributions $p_z$ and marginal-product distributions
$q_z$, the $\varepsilon$-separated total-variation alternative set $\mathcal{P}_1(\varepsilon)$,
and the slice total-variation defects $\varepsilon_z$ and $\varepsilon_z'$.

## Main declarations (`Papers.arxiv_2207_02819.*`)

- `condIndepNullSet`: the null set $\mathcal{P}_0$ of probability measures on
  $\mathrm{Fin}\,\ell_1 \times \mathrm{Fin}\,\ell_2 \times \mathrm{Fin}\,n$ under which $X$ and $Y$
  are conditionally independent given $Z$.
- `nonempty_condIndepNullSet`: inhabitation of `condIndepNullSet` on non-empty finite domains.
- `sliceCondDist`, `sliceMargProdDist`: the slice conditional distribution $p_z$ of $(X, Y)$ given
  $Z = z$ and the product $q_z$ of its marginals on
  $\mathrm{Fin}\,\ell_1 \times \mathrm{Fin}\,\ell_2$.
- `mem_condIndepNullSet_iff_forall_sliceCondDist_eq`, `mem_condIndepNullSet_iff_pmf`: equivalence
  between measure-theoretic conditional independence, slice factorization $p_z = q_z$ for all $z$,
  and the point-mass identity $p(x,y,z)\,p(Z=z) = p(X=x,Z=z)\,p(Y=y,Z=z)$.
- `probTvDist_eq_iSup_abs_sub_discrete`: discrete event-supremum formula
  $d_{\mathrm{TV}}(\mu, \nu) = \sup_A |\mu(A) - \nu(A)|$ over all subsets of a finite discrete
  product space.
- `condIndepTvGap`, `condIndepAltSet`: total-variation distance to $\mathcal{P}_0$ and the
  $\varepsilon$-separated alternative set $\mathcal{P}_1(\varepsilon)$, together with
  `mem_condIndepAltSet_iff_forall`, `disjoint_condIndepNullSet_condIndepAltSet`, and the concrete
  correlated witness `exists_mem_condIndepAltSet_fin_two` on
  $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$.
- `sliceTvDefect`, `scaledSliceTvDefect`: slice total-variation defect $\varepsilon_z =
  d_{\mathrm{TV}}(p_z, q_z)$ and scaled defect
  $\varepsilon_z' = \varepsilon_z / \sqrt{4\ell_1\ell_2}$, with
  `sliceTvDefect_eq_zero_of_fst_eq_one`, `sliceTvDefect_eq_zero_of_snd_eq_one`,
  `scaledSliceTvDefect_pow_four_mul_le_sq_quarter`, and `scaledSliceTvDefect_pow_four_mul_le_sq`.

## Source correspondence

In `main.tex` (`arXiv:2207.02819v1`):
-  (Section 1, lines 129–137, null hypothesis $\mathcal{P}_0$ and
  alternative hypothesis $\mathcal{P}_1(\varepsilon)$): `condIndepNullSet`,
  `nonempty_condIndepNullSet`, `probTvDist_eq_iSup_abs_sub_discrete`, `condIndepTvGap`,
  `condIndepAltSet`, `mem_condIndepAltSet_iff_forall`,
  `disjoint_condIndepNullSet_condIndepAltSet`, `exists_mem_condIndepAltSet_fin_two`.
- Section 2, lines 171–184 (slice distributions $p_z, q_z$, slice TV defect $\varepsilon_z$, and
  scaled defect $\varepsilon_z'$ used in ): `sliceCondDist`,
  `sliceMargProdDist`, `sliceCondDist_real_singleton`, `sliceMargProdDist_real_singleton`,
  `mem_condIndepNullSet_iff_forall_sliceCondDist_eq`, `mem_condIndepNullSet_iff_pmf`,
  `sliceTvDefect`, `sliceTvDefect_eq_iSup_set`,
  `mem_condIndepNullSet_iff_forall_sliceTvDefect_eq_zero`,
  `sliceTvDefect_eq_zero_of_fst_eq_one`, `sliceTvDefect_eq_zero_of_snd_eq_one`,
  `scaledSliceTvDefect`, `scaledSliceTvDefect_le`,
  `scaledSliceTvDefect_pow_four_mul_le_sq_quarter`,
  `scaledSliceTvDefect_pow_four_mul_le_sq`, `card_sliceDomain_ne_condCard_fin_two_one`.

## Formalization notes

- Section 2, line 171 writes $\varepsilon_z = \sup_{A \subseteq [n]} |p_z(A) - q_z(A)|$. Since
  $p_z$ and $q_z$ are the conditional joint distribution of $(X, Y)$ given $Z = z$ and the product
  of its marginals, their domain is $[\ell_1] \times [\ell_2]$ rather than $[n]$; `sliceTvDefect`
  and `sliceTvDefect_eq_iSup_set` take the supremum over $A \subseteq \mathrm{Fin}\,\ell_1 \times
  \mathrm{Fin}\,\ell_2$, and `card_sliceDomain_ne_condCard_fin_two_one` records that the two
  domains have distinct cardinalities already at $(\ell_1, \ell_2, n) = (2, 2, 1)$.
-/

public section

namespace Papers.arxiv_2207_02819

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-! ### 1. Conditional independence null set $\mathcal{P}_0$ -/

/-- The null set $\mathcal{P}_0$ of discrete probability distributions over
$\mathrm{Fin}\,\ell_1 \times \mathrm{Fin}\,\ell_2 \times \mathrm{Fin}\,n$ under which the first
coordinate $\omega \mapsto \omega.1$ and second coordinate $\omega \mapsto \omega.2.1$ are
conditionally independent given the third coordinate $\omega \mapsto \omega.2.2$. -/
def condIndepNullSet (ℓ₁ ℓ₂ n : ℕ) :
    Set (ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) :=
  {p | (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.1)
    ⟂ᵢ[fun ω ↦ ω.2.2, measurable_snd.snd; (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))]
    (fun ω ↦ ω.2.1)}

/-- Definitional unfolding of `condIndepNullSet`. -/
theorem condIndepNullSet_def (ℓ₁ ℓ₂ n : ℕ) :
    condIndepNullSet ℓ₁ ℓ₂ n =
      {p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n) |
        (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.1)
          ⟂ᵢ[fun ω ↦ ω.2.2, measurable_snd.snd; (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))]
          (fun ω ↦ ω.2.1)} := by rfl

@[simp, grind =]
theorem mem_condIndepNullSet_iff {ℓ₁ ℓ₂ n : ℕ}
    {p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)} :
    p ∈ condIndepNullSet ℓ₁ ℓ₂ n ↔
      (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.1)
        ⟂ᵢ[fun ω ↦ ω.2.2, measurable_snd.snd; (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))]
        (fun ω ↦ ω.2.1) := by rfl

private lemma condExp_indicator_fiber_ae_eq {ℓ₁ ℓ₂ n : ℕ}
    (μ : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) [IsFiniteMeasure μ]
    {u : Set (Fin ℓ₁ × Fin ℓ₂ × Fin n)} (hu : MeasurableSet u) :
    μ[u.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.2.2) inferInstance] =ᵐ[μ]
      fun ω ↦ (μ[|(fun ω' ↦ ω'.2.2) ⁻¹' {ω.2.2}]).real u := by
  have hsub : MeasurableSpace.comap (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.2.2) inferInstance ≤
      (inferInstance : MeasurableSpace (Fin ℓ₁ × Fin ℓ₂ × Fin n)) :=
    measurable_snd.snd.comap_le
  let g : Fin n → ℝ := fun z ↦ (μ[|(fun ω' ↦ ω'.2.2) ⁻¹' {z}]).real u
  have hg_meas : Measurable g := measurable_of_countable g
  have hg_comap : StronglyMeasurable[MeasurableSpace.comap
      (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.2.2) inferInstance]
      (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ g ω.2.2) :=
    hg_meas.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hsub
    ((integrable_indicator_iff hu).mpr integrableOn_const)
    (fun _ _ _ ↦ Integrable.of_finite) (fun v hv _ ↦ ?_)
    hg_comap.aestronglyMeasurable
  obtain ⟨w, _, rfl⟩ := hv
  classical
  let fw : Finset (Fin n) := Finset.univ.filter (· ∈ w)
  have hpart : (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.2.2) ⁻¹' w =
      ⋃ z ∈ fw, (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.2.2) ⁻¹' {z} := by
    ext ω
    simp [fw]
  have hdisj : Set.Pairwise (↑fw : Set (Fin n))
      (Function.onFun Disjoint fun z ↦ (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.2.2) ⁻¹' {z}) := by
    intro z₁ _ z₂ _ hz
    exact Disjoint.preimage _ (disjoint_singleton.mpr hz)
  have hmeas_z : ∀ z : Fin n,
      MeasurableSet ((fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.2.2) ⁻¹' {z}) :=
    fun z ↦ measurable_snd.snd (measurableSet_singleton z)
  rw [hpart,
    integral_biUnion_finset fw (fun z _ ↦ hmeas_z z) hdisj (fun _ _ ↦ Integrable.of_finite),
    integral_biUnion_finset fw (fun z _ ↦ hmeas_z z) hdisj (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hconst : EqOn (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ g ω.2.2) (fun _ ↦ g z)
      ((fun ω ↦ ω.2.2) ⁻¹' {z}) := fun ω hω ↦ by
    simp only [mem_preimage, mem_singleton_iff] at hω
    simp [g, hω]
  rw [setIntegral_congr_fun (hmeas_z z) hconst, setIntegral_const, smul_eq_mul,
    integral_indicator hu, Measure.restrict_restrict hu, setIntegral_const, smul_eq_mul, mul_one]
  simp only [g, Measure.real]
  rw [mul_comm, ← ENNReal.toReal_mul, cond_mul_eq_inter (hmeas_z z) u μ, inter_comm]

/-- Whenever $\ell_1, \ell_2, n > 0$, the conditional independence null set
`condIndepNullSet ℓ₁ ℓ₂ n` is nonempty. -/
theorem nonempty_condIndepNullSet {ℓ₁ ℓ₂ n : ℕ} (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (hn : 0 < n) :
    (condIndepNullSet ℓ₁ ℓ₂ n).Nonempty := by
  let ω₀ : Fin ℓ₁ × Fin ℓ₂ × Fin n := (⟨0, h₁⟩, (⟨0, h₂⟩, ⟨0, hn⟩))
  refine ⟨(Measure.dirac ω₀).toProbabilityMeasure, ?_⟩
  simp only [mem_condIndepNullSet_iff, Measure.coe_toProbabilityMeasure]
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst measurable_snd.fst]
  intro s t hs ht
  have hmeas_s : MeasurableSet ((fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.1) ⁻¹' s) :=
    measurable_fst hs
  have hmeas_t : MeasurableSet ((fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.2.1) ⁻¹' t) :=
    measurable_snd.fst ht
  filter_upwards [condExp_indicator_fiber_ae_eq (Measure.dirac ω₀) (hmeas_s.inter hmeas_t),
    condExp_indicator_fiber_ae_eq (Measure.dirac ω₀) hmeas_s,
    condExp_indicator_fiber_ae_eq (Measure.dirac ω₀) hmeas_t] with ω hst hs' ht'
  rw [hst, hs', ht']
  have hmeas_z : MeasurableSet ((fun ω' : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω'.2.2) ⁻¹' {ω.2.2}) :=
    measurable_snd.snd (measurableSet_singleton ω.2.2)
  by_cases hz : ω.2.2 = ω₀.2.2
  · have hcond : (Measure.dirac ω₀)[|(fun ω' ↦ ω'.2.2) ⁻¹' {ω.2.2}] = Measure.dirac ω₀ := by
      ext A hA
      rw [cond_apply hmeas_z, Measure.dirac_apply' _ hmeas_z,
        Measure.dirac_apply' _ (hmeas_z.inter hA), Measure.dirac_apply' _ hA]
      have hmem : ω₀ ∈ (fun ω' : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω'.2.2) ⁻¹' {ω.2.2} := by
        simp [hz]
      by_cases hAω : ω₀ ∈ A <;> simp [hmem, hAω]
    rw [hcond]
    by_cases h1 : ω₀.1 ∈ s <;> by_cases h2 : ω₀.2.1 ∈ t <;>
      simp [Measure.real, Measure.dirac_apply' _ (hmeas_s.inter hmeas_t),
        Measure.dirac_apply' _ hmeas_s, Measure.dirac_apply' _ hmeas_t, h1, h2]
  · have hzero : (Measure.dirac ω₀) ((fun ω' ↦ ω'.2.2) ⁻¹' {ω.2.2}) = 0 := by
      rw [Measure.dirac_apply' _ hmeas_z]
      have hnot : ω₀ ∉ (fun ω' : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω'.2.2) ⁻¹' {ω.2.2} := by
        simp [Ne.symm hz]
      simp [hnot]
    rw [cond_eq_zero_of_meas_eq_zero hzero]
    simp

/-! ### 2. Slice conditional distribution $p_z$ and marginal-product distribution $q_z$ -/

/-- The slice conditional distribution $p_z$ of $(X, Y)$ given $Z = z$ on
$\mathrm{Fin}\,\ell_1 \times \mathrm{Fin}\,\ell_2$, defined as the pushforward of the conditioned
measure $p(\cdot \mid Z = z)$ along $\omega \mapsto (\omega.1, \omega.2.1)$. When $p(Z = z) = 0$,
this is the zero measure. -/
def sliceCondDist {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    Measure (Fin ℓ₁ × Fin ℓ₂) :=
  ((p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))[|(fun ω ↦ ω.2.2) ⁻¹' {z}]).map
    (fun ω ↦ (ω.1, ω.2.1))

/-- Definitional unfolding of `sliceCondDist`. -/
theorem sliceCondDist_def {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    sliceCondDist p z =
      ((p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))[|(fun ω ↦ ω.2.2) ⁻¹' {z}]).map
        (fun ω ↦ (ω.1, ω.2.1)) := by rfl

/-- The slice marginal-product distribution $q_z$ on $\mathrm{Fin}\,\ell_1 \times
\mathrm{Fin}\,\ell_2$, defined as the product of the first and second marginals of
`sliceCondDist p z`. -/
def sliceMargProdDist {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    Measure (Fin ℓ₁ × Fin ℓ₂) :=
  ((sliceCondDist p z).map Prod.fst).prod ((sliceCondDist p z).map Prod.snd)

/-- Definitional unfolding of `sliceMargProdDist`. -/
theorem sliceMargProdDist_def {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    sliceMargProdDist p z =
      ((sliceCondDist p z).map Prod.fst).prod ((sliceCondDist p z).map Prod.snd) := by rfl

/-- The slice conditional distribution `sliceCondDist p z` is always a finite measure. -/
instance isFiniteMeasure_sliceCondDist {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    IsFiniteMeasure (sliceCondDist p z) := by
  rw [sliceCondDist_def]
  infer_instance

/-- The slice marginal-product distribution `sliceMargProdDist p z` is always a finite measure. -/
instance isFiniteMeasure_sliceMargProdDist {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    IsFiniteMeasure (sliceMargProdDist p z) := by
  rw [sliceMargProdDist_def]
  infer_instance

/-- When the conditioning fiber $Z = z$ has zero probability, `sliceCondDist p z` is zero. -/
theorem sliceCondDist_eq_zero_of_measure_eq_zero {ℓ₁ ℓ₂ n : ℕ}
    {p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)} {z : Fin n}
    (hz : (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) ((fun ω ↦ ω.2.2) ⁻¹' {z}) = 0) :
    sliceCondDist p z = 0 := by
  rw [sliceCondDist_def, cond_eq_zero_of_meas_eq_zero hz, Measure.map_zero]

/-- When the conditioning fiber $Z = z$ has zero probability, `sliceMargProdDist p z` is zero. -/
theorem sliceMargProdDist_eq_zero_of_measure_eq_zero {ℓ₁ ℓ₂ n : ℕ}
    {p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)} {z : Fin n}
    (hz : (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) ((fun ω ↦ ω.2.2) ⁻¹' {z}) = 0) :
    sliceMargProdDist p z = 0 := by
  rw [sliceMargProdDist_def, sliceCondDist_eq_zero_of_measure_eq_zero hz,
    Measure.map_zero, Measure.zero_prod]

/-- When the conditioning fiber $Z = z$ has positive probability, `sliceCondDist p z` is a
probability measure. -/
theorem isProbabilityMeasure_sliceCondDist {ℓ₁ ℓ₂ n : ℕ}
    {p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)} {z : Fin n}
    (hz : (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) ((fun ω ↦ ω.2.2) ⁻¹' {z}) ≠ 0) :
    IsProbabilityMeasure (sliceCondDist p z) := by
  have hprob : IsProbabilityMeasure
      ((p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))[|(fun ω ↦ ω.2.2) ⁻¹' {z}]) :=
    cond_isProbabilityMeasure hz
  rw [sliceCondDist_def]
  infer_instance

/-- When the conditioning fiber $Z = z$ has positive probability, `sliceMargProdDist p z` is a
probability measure. -/
theorem isProbabilityMeasure_sliceMargProdDist {ℓ₁ ℓ₂ n : ℕ}
    {p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)} {z : Fin n}
    (hz : (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) ((fun ω ↦ ω.2.2) ⁻¹' {z}) ≠ 0) :
    IsProbabilityMeasure (sliceMargProdDist p z) := by
  have hprob : IsProbabilityMeasure (sliceCondDist p z) := isProbabilityMeasure_sliceCondDist hz
  rw [sliceMargProdDist_def]
  infer_instance

private lemma sliceCondDist_real_apply {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n)
    (A : Set (Fin ℓ₁ × Fin ℓ₂)) :
    (sliceCondDist p z).real A =
      (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real
        (((fun ω ↦ ω.2.2) ⁻¹' {z}) ∩ ((fun ω ↦ (ω.1, ω.2.1)) ⁻¹' A)) /
      (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ ω.2.2) ⁻¹' {z}) := by
  have hA : MeasurableSet A := DiscreteMeasurableSpace.forall_measurableSet A
  have hz : MeasurableSet ((fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.2.2) ⁻¹' {z}) :=
    measurable_snd.snd (measurableSet_singleton z)
  have hmap : Measurable (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ (ω.1, ω.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  rw [sliceCondDist_def, Measure.real, Measure.map_apply hmap hA, cond_apply hz,
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, Measure.real, Measure.real]

/-- Singleton probability mass of the slice conditional distribution `sliceCondDist p z` at
$(x, y)$. -/
theorem sliceCondDist_real_singleton {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n)
    (x : Fin ℓ₁) (y : Fin ℓ₂) :
    (sliceCondDist p z).real {(x, y)} =
      (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real {(x, (y, z))} /
        (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ ω.2.2) ⁻¹' {z}) := by
  rw [sliceCondDist_real_apply]
  congr 2
  ext ⟨x', y', z'⟩
  simp [Prod.ext_iff, and_comm, and_assoc]

private lemma sliceCondDist_fst_real_apply {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) (s : Set (Fin ℓ₁)) :
    ((sliceCondDist p z).map Prod.fst).real s =
      ((p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))[|(fun ω ↦ ω.2.2) ⁻¹' {z}]).real
        ((fun ω ↦ ω.1) ⁻¹' s) := by
  have hs : MeasurableSet s := DiscreteMeasurableSpace.forall_measurableSet s
  have hmap : Measurable (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ (ω.1, ω.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  rw [sliceCondDist_def, Measure.real, Measure.map_apply measurable_fst hs,
    Measure.map_apply hmap (measurable_fst hs), ← Measure.real]
  rfl

private lemma sliceCondDist_snd_real_apply {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) (t : Set (Fin ℓ₂)) :
    ((sliceCondDist p z).map Prod.snd).real t =
      ((p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))[|(fun ω ↦ ω.2.2) ⁻¹' {z}]).real
        ((fun ω ↦ ω.2.1) ⁻¹' t) := by
  have ht : MeasurableSet t := DiscreteMeasurableSpace.forall_measurableSet t
  have hmap : Measurable (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ (ω.1, ω.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  rw [sliceCondDist_def, Measure.real, Measure.map_apply measurable_snd ht,
    Measure.map_apply hmap (measurable_snd ht), ← Measure.real]
  rfl

private lemma sliceCondDist_fst_real_singleton {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) (x : Fin ℓ₁) :
    ((sliceCondDist p z).map Prod.fst).real {x} =
      (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ (ω.1, ω.2.2)) ⁻¹' {(x, z)}) /
        (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ ω.2.2) ⁻¹' {z}) := by
  rw [Measure.real, Measure.map_apply measurable_fst (measurableSet_singleton x),
    ← Measure.real, sliceCondDist_real_apply]
  congr 2
  ext ⟨x', y', z'⟩
  simp [Prod.ext_iff, and_comm]

private lemma sliceCondDist_snd_real_singleton {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) (y : Fin ℓ₂) :
    ((sliceCondDist p z).map Prod.snd).real {y} =
      (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ (ω.2.1, ω.2.2)) ⁻¹' {(y, z)}) /
        (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ ω.2.2) ⁻¹' {z}) := by
  rw [Measure.real, Measure.map_apply measurable_snd (measurableSet_singleton y),
    ← Measure.real, sliceCondDist_real_apply]
  congr 2
  ext ⟨x', y', z'⟩
  simp [Prod.ext_iff, and_comm]

/-- Singleton probability mass of the slice marginal-product distribution `sliceMargProdDist p z`
at $(x, y)$. -/
theorem sliceMargProdDist_real_singleton {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n)
    (x : Fin ℓ₁) (y : Fin ℓ₂) :
    (sliceMargProdDist p z).real {(x, y)} =
      ((p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ (ω.1, ω.2.2)) ⁻¹' {(x, z)}) /
        (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ ω.2.2) ⁻¹' {z})) *
      ((p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ (ω.2.1, ω.2.2)) ⁻¹' {(y, z)}) /
        (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ ω.2.2) ⁻¹' {z})) := by
  have hsing : ({(x, y)} : Set (Fin ℓ₁ × Fin ℓ₂)) = {x} ×ˢ {y} := by
    ext ⟨x', y'⟩
    simp [Prod.ext_iff]
  rw [sliceMargProdDist_def, hsing, measureReal_prod_prod,
    sliceCondDist_fst_real_singleton, sliceCondDist_snd_real_singleton]

private lemma sliceCondDist_eq_sliceMargProdDist_iff_singleton {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    sliceCondDist p z = sliceMargProdDist p z ↔
      ∀ (x : Fin ℓ₁) (y : Fin ℓ₂),
        (sliceCondDist p z).real {(x, y)} = (sliceMargProdDist p z).real {(x, y)} := by
  refine ⟨fun h _ _ ↦ by rw [h], fun h ↦ Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_⟩
  exact (measureReal_eq_measureReal_iff
    (measure_ne_top (sliceCondDist p z) _) (measure_ne_top (sliceMargProdDist p z) _)).mp (h x y)

/-- A discrete distribution $p$ belongs to `condIndepNullSet ℓ₁ ℓ₂ n` if and only if on every
conditioning slice $z$, the conditional distribution `sliceCondDist p z` equals the product of its
marginals `sliceMargProdDist p z`. -/
theorem mem_condIndepNullSet_iff_forall_sliceCondDist_eq {ℓ₁ ℓ₂ n : ℕ}
    {p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)} :
    p ∈ condIndepNullSet ℓ₁ ℓ₂ n ↔
      ∀ z : Fin n, sliceCondDist p z = sliceMargProdDist p z := by
  let μ : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n) := (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))
  rw [mem_condIndepNullSet_iff,
    condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst measurable_snd.fst]
  refine ⟨fun h z ↦ ?_, fun h s t hs ht ↦ ?_⟩
  · by_cases hz0 : μ ((fun ω ↦ ω.2.2) ⁻¹' {z}) = 0
    · rw [sliceCondDist_eq_zero_of_measure_eq_zero hz0,
        sliceMargProdDist_eq_zero_of_measure_eq_zero hz0]
    · obtain ⟨ω₀, hω₀, hμω₀⟩ : ∃ ω₀ ∈ (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.2.2) ⁻¹' {z},
          μ {ω₀} ≠ 0 := by
        by_contra! hall
        apply hz0
        have hsub_empty : ∀ a : Fin ℓ₁ × Fin ℓ₂ × Fin n,
            ((fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.2.2) ⁻¹' {z}).indicator
              (fun b ↦ μ {b}) a = 0 := by
          intro a
          by_cases ha : a ∈ (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.2.2) ⁻¹' {z}
          · simp [ha, hall a ha]
          · simp [ha]
        rw [← μ.tsum_indicator_apply_singleton ((fun ω ↦ ω.2.2) ⁻¹' {z})
          (measurable_snd.snd (measurableSet_singleton z))]
        simp [hsub_empty]
      rw [sliceCondDist_eq_sliceMargProdDist_iff_singleton]
      intro x y
      have hmeas_x : MeasurableSet ((fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.1) ⁻¹' {x}) :=
        measurable_fst (measurableSet_singleton x)
      have hmeas_y : MeasurableSet ((fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.2.1) ⁻¹' {y}) :=
        measurable_snd.fst (measurableSet_singleton y)
      have hae := (condExp_indicator_fiber_ae_eq μ (hmeas_x.inter hmeas_y)).symm.trans
        ((h {x} {y} (measurableSet_singleton x) (measurableSet_singleton y)).trans
          ((condExp_indicator_fiber_ae_eq μ hmeas_x).mul
            (condExp_indicator_fiber_ae_eq μ hmeas_y)))
      have hpt : (μ[|(fun ω' ↦ ω'.2.2) ⁻¹' {ω₀.2.2}]).real
            (((fun ω ↦ ω.1) ⁻¹' {x}) ∩ ((fun ω ↦ ω.2.1) ⁻¹' {y})) =
          (μ[|(fun ω' ↦ ω'.2.2) ⁻¹' {ω₀.2.2}]).real ((fun ω ↦ ω.1) ⁻¹' {x}) *
            (μ[|(fun ω' ↦ ω'.2.2) ⁻¹' {ω₀.2.2}]).real ((fun ω ↦ ω.2.1) ⁻¹' {y}) :=
        ae_iff_of_countable.mp hae ω₀ hμω₀
      have hz_eq : ω₀.2.2 = z := by simpa using hω₀
      rw [hz_eq] at hpt
      have hmap : Measurable (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ (ω.1, ω.2.1)) :=
        measurable_fst.prodMk measurable_snd.fst
      have hpre : (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ (ω.1, ω.2.1)) ⁻¹' {(x, y)} =
          ((fun ω ↦ ω.1) ⁻¹' {x}) ∩ ((fun ω ↦ ω.2.1) ⁻¹' {y}) := by
        ext ⟨x', y', z'⟩
        simp [Prod.ext_iff]
      have hlhs : (sliceCondDist p z).real {(x, y)} =
          (μ[|(fun ω' ↦ ω'.2.2) ⁻¹' {z}]).real
            (((fun ω ↦ ω.1) ⁻¹' {x}) ∩ ((fun ω ↦ ω.2.1) ⁻¹' {y})) := by
        rw [sliceCondDist_def, Measure.real, Measure.map_apply hmap (measurableSet_singleton _),
          hpre, ← Measure.real]
      have hsing : ({(x, y)} : Set (Fin ℓ₁ × Fin ℓ₂)) = {x} ×ˢ {y} := by
        ext ⟨x', y'⟩
        simp [Prod.ext_iff]
      rw [hlhs, hpt, sliceMargProdDist_def, hsing, measureReal_prod_prod,
        sliceCondDist_fst_real_apply, sliceCondDist_snd_real_apply]
  · have hmeas_s : MeasurableSet ((fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.1) ⁻¹' s) :=
      measurable_fst hs
    have hmeas_t : MeasurableSet ((fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ ω.2.1) ⁻¹' t) :=
      measurable_snd.fst ht
    filter_upwards [condExp_indicator_fiber_ae_eq μ (hmeas_s.inter hmeas_t),
      condExp_indicator_fiber_ae_eq μ hmeas_s,
      condExp_indicator_fiber_ae_eq μ hmeas_t] with ω hst hs' ht'
    rw [hst, hs', ht']
    have hmap : Measurable (fun ω' : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ (ω'.1, ω'.2.1)) :=
      measurable_fst.prodMk measurable_snd.fst
    have hpre : (fun ω' : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ (ω'.1, ω'.2.1)) ⁻¹' (s ×ˢ t) =
        ((fun ω' ↦ ω'.1) ⁻¹' s) ∩ ((fun ω' ↦ ω'.2.1) ⁻¹' t) := by
      ext ⟨x', y', z'⟩
      simp
    have hlhs : (μ[|(fun ω' ↦ ω'.2.2) ⁻¹' {ω.2.2}]).real
          (((fun ω' ↦ ω'.1) ⁻¹' s) ∩ ((fun ω' ↦ ω'.2.1) ⁻¹' t)) =
        (sliceCondDist p ω.2.2).real (s ×ˢ t) := by
      rw [sliceCondDist_def, map_measureReal_apply hmap (hs.prod ht), hpre]
    rw [hlhs, h ω.2.2, sliceMargProdDist_def, measureReal_prod_prod,
      sliceCondDist_fst_real_apply, sliceCondDist_snd_real_apply]

/-- Point-mass factorization characterization of `condIndepNullSet`: $X$ and $Y$ are conditionally
independent given $Z$ under $p$ if and only if for all $(x, y, z)$,
$p(X=x, Y=y, Z=z)\,p(Z=z) = p(X=x, Z=z)\,p(Y=y, Z=z)$. -/
theorem mem_condIndepNullSet_iff_pmf {ℓ₁ ℓ₂ n : ℕ}
    {p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)} :
    p ∈ condIndepNullSet ℓ₁ ℓ₂ n ↔
      ∀ (x : Fin ℓ₁) (y : Fin ℓ₂) (z : Fin n),
        (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real {(x, (y, z))} *
            (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ ω.2.2) ⁻¹' {z}) =
        (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ (ω.1, ω.2.2)) ⁻¹' {(x, z)}) *
          (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real
            ((fun ω ↦ (ω.2.1, ω.2.2)) ⁻¹' {(y, z)}) := by
  let μ : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n) := (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))
  rw [mem_condIndepNullSet_iff_forall_sliceCondDist_eq]
  refine ⟨fun h x y z ↦ ?_, fun h z ↦ ?_⟩
  · by_cases hz : μ.real ((fun ω ↦ ω.2.2) ⁻¹' {z}) = 0
    · have hsubx : (fun ω : Fin ℓ₁ × Fin ℓ₂ × Fin n ↦ (ω.1, ω.2.2)) ⁻¹' {(x, z)} ⊆
          (fun ω ↦ ω.2.2) ⁻¹' {z} := by
        intro ⟨x', y', z'⟩ hω
        simp only [mem_preimage, mem_singleton_iff, Prod.ext_iff] at hω ⊢
        exact hω.2
      have hx0 : μ.real ((fun ω ↦ (ω.1, ω.2.2)) ⁻¹' {(x, z)}) = 0 :=
        le_antisymm ((measureReal_mono hsubx).trans_eq hz) measureReal_nonneg
      simp [μ, hz, hx0]
    · have hsing := congrArg (fun m : Measure (Fin ℓ₁ × Fin ℓ₂) ↦ m.real {(x, y)}) (h z)
      simp only [sliceCondDist_real_singleton, sliceMargProdDist_real_singleton] at hsing
      have hmul := congrArg (fun r : ℝ ↦ r * (μ.real ((fun ω ↦ ω.2.2) ⁻¹' {z})) ^ 2) hsing
      simp only [μ] at hz hmul ⊢
      field_simp [hz] at hmul
      linarith
  · rw [sliceCondDist_eq_sliceMargProdDist_iff_singleton]
    intro x y
    rw [sliceCondDist_real_singleton, sliceMargProdDist_real_singleton]
    by_cases hz : μ.real ((fun ω ↦ ω.2.2) ⁻¹' {z}) = 0
    · simp [μ, hz]
    · have hxyz := h x y z
      simp only [μ] at hz ⊢
      rw [div_mul_div_comm, div_eq_div_iff hz (mul_ne_zero hz hz)]
      calc
        (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real {(x, (y, z))} *
            ((p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ ω.2.2) ⁻¹' {z}) *
              (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ ω.2.2) ⁻¹' {z}))
          = ((p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real {(x, (y, z))} *
              (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ ω.2.2) ⁻¹' {z})) *
              (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ ω.2.2) ⁻¹' {z}) := by ring
        _ = (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ (ω.1, ω.2.2)) ⁻¹' {(x, z)}) *
              (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ (ω.2.1, ω.2.2)) ⁻¹' {(y, z)}) *
              (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ ω.2.2) ⁻¹' {z}) := by
            rw [hxyz]

/-! ### 3. Alternative set $\mathcal{P}_1(\varepsilon)$ -/

/-- On a discrete product space $\mathrm{Fin}\,\ell_1 \times \mathrm{Fin}\,\ell_2 \times
\mathrm{Fin}\,n$, the normalized total-variation distance between two probability measures equals
the supremum over all events $A$ of $|\mu(A) - \nu(A)|$. -/
theorem probTvDist_eq_iSup_abs_sub_discrete {ℓ₁ ℓ₂ n : ℕ}
    (μ ν : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist μ ν =
      ⨆ A : Set (Fin ℓ₁ × Fin ℓ₂ × Fin n), |μ.real A - ν.real A| := by
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine iSup_congr fun A ↦ ciSup_pos (DiscreteMeasurableSpace.forall_measurableSet A)

/-- The total-variation distance gap from a discrete distribution $p$ to the conditional
independence null set `condIndepNullSet ℓ₁ ℓ₂ n`. -/
def condIndepTvGap {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) : ℝ :=
  sInf ((fun q : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n) ↦
    probTvDist (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))
      (q : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))) '' condIndepNullSet ℓ₁ ℓ₂ n)

/-- Definitional unfolding of `condIndepTvGap`. -/
theorem condIndepTvGap_def {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) :
    condIndepTvGap p =
      sInf ((fun q : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n) ↦
        probTvDist (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))
          (q : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))) '' condIndepNullSet ℓ₁ ℓ₂ n) := by rfl

/-- The $\varepsilon$-separated conditional independence alternative set
$\mathcal{P}_1(\varepsilon)$ of discrete probability distributions whose total-variation distance
to `condIndepNullSet ℓ₁ ℓ₂ n` is at least $\varepsilon$ (guarded by nonemptiness of
`condIndepNullSet ℓ₁ ℓ₂ n`). -/
def condIndepAltSet (ℓ₁ ℓ₂ n : ℕ) (ε : ℝ) :
    Set (ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) :=
  {p | (condIndepNullSet ℓ₁ ℓ₂ n).Nonempty ∧ ε ≤ condIndepTvGap p}

/-- Definitional unfolding of `condIndepAltSet`. -/
theorem condIndepAltSet_def (ℓ₁ ℓ₂ n : ℕ) (ε : ℝ) :
    condIndepAltSet ℓ₁ ℓ₂ n ε =
      {p | (condIndepNullSet ℓ₁ ℓ₂ n).Nonempty ∧ ε ≤ condIndepTvGap p} := by rfl

@[simp, grind =]
theorem mem_condIndepAltSet_iff {ℓ₁ ℓ₂ n : ℕ} {ε : ℝ}
    {p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)} :
    p ∈ condIndepAltSet ℓ₁ ℓ₂ n ε ↔
      (condIndepNullSet ℓ₁ ℓ₂ n).Nonempty ∧ ε ≤ condIndepTvGap p := by rfl

private lemma bddBelow_image_probTvDist {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) :
    BddBelow ((fun q : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n) ↦
      probTvDist (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))
        (q : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n))) '' condIndepNullSet ℓ₁ ℓ₂ n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, _, rfl⟩
  exact probTvDist_nonneg _ _

/-- On a nonempty discrete product domain ($\ell_1, \ell_2, n > 0$), a distribution $p$ belongs to
`condIndepAltSet ℓ₁ ℓ₂ n ε` if and only if every null distribution $q \in \mathcal{P}_0$ has
eventwise supremum distance $\sup_A |p(A) - q(A)| \ge \varepsilon$. -/
theorem mem_condIndepAltSet_iff_forall {ℓ₁ ℓ₂ n : ℕ}
    (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (hn : 0 < n) (ε : ℝ)
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) :
    p ∈ condIndepAltSet ℓ₁ ℓ₂ n ε ↔
      ∀ q ∈ condIndepNullSet ℓ₁ ℓ₂ n,
        ε ≤ ⨆ A : Set (Fin ℓ₁ × Fin ℓ₂ × Fin n),
          |(p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real A -
            (q : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real A| := by
  have hne : (condIndepNullSet ℓ₁ ℓ₂ n).Nonempty := nonempty_condIndepNullSet h₁ h₂ hn
  rw [mem_condIndepAltSet_iff, and_iff_right hne, condIndepTvGap_def,
    le_csInf_iff (bddBelow_image_probTvDist p) (hne.image _)]
  constructor
  · intro h q hq
    rw [← probTvDist_eq_iSup_abs_sub_discrete]
    exact h _ ⟨q, hq, rfl⟩
  · rintro h _ ⟨q, hq, rfl⟩
    dsimp only
    rw [probTvDist_eq_iSup_abs_sub_discrete]
    exact h q hq

/-- Whenever $\varepsilon > 0$, the conditional independence null set `condIndepNullSet ℓ₁ ℓ₂ n` and
alternative set `condIndepAltSet ℓ₁ ℓ₂ n ε` are disjoint. -/
theorem disjoint_condIndepNullSet_condIndepAltSet {ℓ₁ ℓ₂ n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Disjoint (condIndepNullSet ℓ₁ ℓ₂ n) (condIndepAltSet ℓ₁ ℓ₂ n ε) := by
  rw [Set.disjoint_left]
  intro p hp₀ hp₁
  rw [mem_condIndepAltSet_iff] at hp₁
  have hle : condIndepTvGap p ≤ 0 := by
    rw [condIndepTvGap_def]
    refine (csInf_le (bddBelow_image_probTvDist p) ⟨p, hp₀, rfl⟩).trans_eq ?_
    exact probTvDist_self _
  linarith [hp₁.2]

private lemma correlated_tv_lower_bound {w a b : ℝ}
    (hw₀ : 0 ≤ w) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    (1 / 3 : ℝ) ≤ |1 / 2 - w * (a * b)| + |0 - w * (a * (1 - b))| +
      |0 - w * ((1 - a) * b)| + |1 / 2 - w * ((1 - a) * (1 - b))| := by
  have h1b : 0 ≤ 1 - b := sub_nonneg.mpr hb₁
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha₁
  have h1 : |0 - w * (a * (1 - b))| = w * (a * (1 - b)) := by
    rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hw₀ (mul_nonneg ha₀ h1b))]
  have h2 : |0 - w * ((1 - a) * b)| = w * ((1 - a) * b) := by
    rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hw₀ (mul_nonneg h1a hb₀))]
  rw [h1, h2]
  have habs_sum : 1 - w * (a * b + (1 - a) * (1 - b)) ≤
      |1 / 2 - w * (a * b)| + |1 / 2 - w * ((1 - a) * (1 - b))| := by
    have hle1 : 1 / 2 - w * (a * b) ≤ |1 / 2 - w * (a * b)| := le_abs_self _
    have hle2 : 1 / 2 - w * ((1 - a) * (1 - b)) ≤ |1 / 2 - w * ((1 - a) * (1 - b))| := le_abs_self _
    linarith
  have habs_diff : w * |a + b - 1| ≤
      |1 / 2 - w * (a * b)| + |1 / 2 - w * ((1 - a) * (1 - b))| := by
    have htri : |(1 / 2 - w * (a * b)) - (1 / 2 - w * ((1 - a) * (1 - b)))| ≤
        |1 / 2 - w * (a * b)| + |1 / 2 - w * ((1 - a) * (1 - b))| := abs_sub _ _
    have hid : (1 / 2 - w * (a * b)) - (1 / 2 - w * ((1 - a) * (1 - b))) = -(w * (a + b - 1)) := by
      ring
    rw [hid, abs_neg, abs_mul, abs_of_nonneg hw₀] at htri
    exact htri
  have hu_le : |a + b - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu_nonneg : 0 ≤ |a + b - 1| := abs_nonneg _
  have hsq : |a + b - 1| ^ 2 = (a + b - 1) ^ 2 := sq_abs _
  have hoff : (1 - (a + b - 1) ^ 2) ≤ 2 * (a * (1 - b) + (1 - a) * b) := by
    have hdiff : 2 * (a * (1 - b) + (1 - a) * b) - (1 - (a + b - 1) ^ 2) = (a - b) ^ 2 := by ring
    nlinarith [sq_nonneg (a - b)]
  by_cases hw : w ≤ 2 / 3
  · have hpart : a * b + (1 - a) * (1 - b) ≤ 1 := by
      have hid : 1 - (a * b + (1 - a) * (1 - b)) = a * (1 - b) + (1 - a) * b := by ring
      nlinarith
    nlinarith
  · have hquad : (1 / 2 : ℝ) ≤ |a + b - 1| + (1 - (a + b - 1) ^ 2) / 2 := by
      nlinarith [hsq]
    nlinarith

/-- On $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$, there exists a genuine
probability distribution $p$ outside `condIndepNullSet 2 2 2` belonging to the separated
alternative set `condIndepAltSet 2 2 2 (1 / 6)` (concretely, the uniform mixture of the point
masses at $(0, 0, 0)$ and $(1, 1, 0)$). -/
theorem exists_mem_condIndepAltSet_fin_two :
    ∃ p : ProbabilityMeasure (Fin 2 × Fin 2 × Fin 2),
      p ∉ condIndepNullSet 2 2 2 ∧ p ∈ condIndepAltSet 2 2 2 (1 / 6) := by
  let ω₀₀ : Fin 2 × Fin 2 × Fin 2 := (0, (0, 0))
  let ω₁₁ : Fin 2 × Fin 2 × Fin 2 := (1, (1, 0))
  let ω₀₁ : Fin 2 × Fin 2 × Fin 2 := (0, (1, 0))
  let ω₁₀ : Fin 2 × Fin 2 × Fin 2 := (1, (0, 0))
  let μ : Measure (Fin 2 × Fin 2 × Fin 2) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac ω₀₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac ω₁₁
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp [μ, ENNReal.inv_two_add_inv_two]
  let p : ProbabilityMeasure (Fin 2 × Fin 2 × Fin 2) := ⟨μ, hprob⟩
  have hp_coe : (p : Measure (Fin 2 × Fin 2 × Fin 2)) = μ := rfl
  have hp00 : μ.real {ω₀₀} = 1 / 2 := by
    simp [μ, ω₀₀, ω₁₁, Measure.real, ENNReal.toReal_inv]
  have hp11 : μ.real {ω₁₁} = 1 / 2 := by
    simp [μ, ω₀₀, ω₁₁, Measure.real, ENNReal.toReal_inv]
  have hp01 : μ.real {ω₀₁} = 0 := by
    simp [μ, ω₀₀, ω₁₁, ω₀₁, Measure.real]
  have hp10 : μ.real {ω₁₀} = 0 := by
    simp [μ, ω₀₀, ω₁₁, ω₁₀, Measure.real]
  refine ⟨p, ?_, ?_⟩
  · rw [mem_condIndepNullSet_iff_pmf]
    intro hnull
    have h01 := hnull 0 1 0
    have hxz : μ.real ((fun ω ↦ (ω.1, ω.2.2)) ⁻¹' {(0, 0)}) = 1 / 2 := by
      have hset : ((fun ω : Fin 2 × Fin 2 × Fin 2 ↦ (ω.1, ω.2.2)) ⁻¹' {(0, 0)}) =
          ({ω₀₀, ω₀₁} : Finset (Fin 2 × Fin 2 × Fin 2)) := by
        ext ⟨x, y, z⟩
        fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [ω₀₀, ω₀₁]
      rw [hset, ← sum_measureReal_singleton, Finset.sum_pair (by decide), hp00, hp01, add_zero]
    have hyz : μ.real ((fun ω ↦ (ω.2.1, ω.2.2)) ⁻¹' {(1, 0)}) = 1 / 2 := by
      have hset : ((fun ω : Fin 2 × Fin 2 × Fin 2 ↦ (ω.2.1, ω.2.2)) ⁻¹' {(1, 0)}) =
          ({ω₀₁, ω₁₁} : Finset (Fin 2 × Fin 2 × Fin 2)) := by
        ext ⟨x, y, z⟩
        fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [ω₀₁, ω₁₁]
      rw [hset, ← sum_measureReal_singleton, Finset.sum_pair (by decide), hp01, hp11, zero_add]
    rw [hp_coe, hp01, zero_mul, hxz, hyz] at h01
    norm_num at h01
  · rw [mem_condIndepAltSet_iff]
    refine ⟨nonempty_condIndepNullSet (by decide) (by decide) (by decide), ?_⟩
    rw [condIndepTvGap_def, le_csInf_iff (bddBelow_image_probTvDist p)
      ((nonempty_condIndepNullSet (by decide) (by decide) (by decide)).image _)]
    rintro _ ⟨q, hq, rfl⟩
    dsimp only
    let ν : Measure (Fin 2 × Fin 2 × Fin 2) := (q : Measure (Fin 2 × Fin 2 × Fin 2))
    rw [hp_coe, probTvDist_def, tvDist_eq_tsum_abs_singleton, tsum_fintype]
    let S : Finset (Fin 2 × Fin 2 × Fin 2) := {ω₀₀, ω₀₁, ω₁₀, ω₁₁}
    have hsub : ∑ x ∈ S, |μ.real {x} - ν.real {x}| ≤
        ∑ x : Fin 2 × Fin 2 × Fin 2, |μ.real {x} - ν.real {x}| :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
    have hS_sum : ∑ x ∈ S, |μ.real {x} - ν.real {x}| =
        |1 / 2 - ν.real {ω₀₀}| + |0 - ν.real {ω₀₁}| +
          |0 - ν.real {ω₁₀}| + |1 / 2 - ν.real {ω₁₁}| := by
      have h0 : ω₀₀ ∉ ({ω₀₁, ω₁₀, ω₁₁} : Finset (Fin 2 × Fin 2 × Fin 2)) := by decide
      have h1 : ω₀₁ ∉ ({ω₁₀, ω₁₁} : Finset (Fin 2 × Fin 2 × Fin 2)) := by decide
      have h2 : ω₁₀ ∉ ({ω₁₁} : Finset (Fin 2 × Fin 2 × Fin 2)) := by decide
      simp only [S, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
        Finset.sum_singleton, hp00, hp01, hp10, hp11]
      ring
    let w : ℝ := ν.real ((fun ω ↦ ω.2.2) ⁻¹' {0})
    have hw₀ : 0 ≤ w := measureReal_nonneg
    by_cases hwz : ν ((fun ω ↦ ω.2.2) ⁻¹' {0}) = 0
    · have hν0 : ∀ ω ∈ S, ν.real {ω} = 0 := by
        intro ω hω
        have hsub_z : ({ω} : Set (Fin 2 × Fin 2 × Fin 2)) ⊆ (fun ω' ↦ ω'.2.2) ⁻¹' {0} := by
          intro ω' hω'
          rw [mem_singleton_iff.mp hω']
          fin_cases ω <;> simp [S, ω₀₀, ω₀₁, ω₁₀, ω₁₁] at hω ⊢
        have hm0 : ν {ω} = 0 := measure_mono_null hsub_z hwz
        simp [Measure.real, hm0]
      have h1 : ν.real {ω₀₀} = 0 := hν0 ω₀₀ (by decide)
      have h2 : ν.real {ω₀₁} = 0 := hν0 ω₀₁ (by decide)
      have h3 : ν.real {ω₁₀} = 0 := hν0 ω₁₀ (by decide)
      have h4 : ν.real {ω₁₁} = 0 := hν0 ω₁₁ (by decide)
      rw [h1, h2, h3, h4] at hS_sum
      norm_num at hS_sum
      linarith
    · have hprob_slice : IsProbabilityMeasure (sliceCondDist q 0) :=
        isProbabilityMeasure_sliceCondDist hwz
      have hfst_prob : IsProbabilityMeasure ((sliceCondDist q 0).map Prod.fst) := inferInstance
      have hsnd_prob : IsProbabilityMeasure ((sliceCondDist q 0).map Prod.snd) := inferInstance
      let a : ℝ := ((sliceCondDist q 0).map Prod.fst).real {0}
      let b : ℝ := ((sliceCondDist q 0).map Prod.snd).real {0}
      have ha₀ : 0 ≤ a := measureReal_nonneg
      have ha₁ : a ≤ 1 := measureReal_le_one
      have hb₀ : 0 ≤ b := measureReal_nonneg
      have hb₁ : b ≤ 1 := measureReal_le_one
      have ha_compl : ((sliceCondDist q 0).map Prod.fst).real {1} = 1 - a := by
        have huniv :
            ((sliceCondDist q 0).map Prod.fst).real (↑(Finset.univ : Finset (Fin 2))) = 1 := by
          simp
        rw [← sum_measureReal_singleton, Fin.sum_univ_two] at huniv
        dsimp only [a] at *
        linarith
      have hb_compl : ((sliceCondDist q 0).map Prod.snd).real {1} = 1 - b := by
        have huniv :
            ((sliceCondDist q 0).map Prod.snd).real (↑(Finset.univ : Finset (Fin 2))) = 1 := by
          simp
        rw [← sum_measureReal_singleton, Fin.sum_univ_two] at huniv
        dsimp only [b] at *
        linarith
      have hslice_eq : sliceCondDist q 0 = sliceMargProdDist q 0 :=
        (mem_condIndepNullSet_iff_forall_sliceCondDist_eq.mp hq) 0
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hwz
        exact (measureReal_eq_zero_iff (measure_ne_top ν _)).mp hw0
      have hpt : ∀ (x y : Fin 2),
          ν.real {(x, (y, 0))} =
            w * (((sliceCondDist q 0).map Prod.fst).real {x} *
              ((sliceCondDist q 0).map Prod.snd).real {y}) := by
        intro x y
        have hxy : (sliceCondDist q 0).real {(x, y)} =
            ((sliceCondDist q 0).map Prod.fst).real {x} *
              ((sliceCondDist q 0).map Prod.snd).real {y} := by
          have hsing : ({(x, y)} : Set (Fin 2 × Fin 2)) = {x} ×ˢ {y} := by
            ext ⟨x', y'⟩
            simp [Prod.ext_iff]
          nth_rw 1 [hslice_eq]
          rw [sliceMargProdDist_def, hsing, measureReal_prod_prod]
        rw [sliceCondDist_real_singleton] at hxy
        dsimp only [ν, w] at hxy ⊢
        rw [div_eq_iff hw_ne] at hxy
        linarith
      have hν00 : ν.real {ω₀₀} = w * (a * b) := hpt 0 0
      have hν01 : ν.real {ω₀₁} = w * (a * (1 - b)) := by rw [hpt 0 1, hb_compl]
      have hν10 : ν.real {ω₁₀} = w * ((1 - a) * b) := by rw [hpt 1 0, ha_compl]
      have hν11 : ν.real {ω₁₁} = w * ((1 - a) * (1 - b)) := by rw [hpt 1 1, ha_compl, hb_compl]
      rw [hν00, hν01, hν10, hν11] at hS_sum
      have hbound := correlated_tv_lower_bound hw₀ ha₀ ha₁ hb₀ hb₁
      linarith

/-! ### 4. Slice TV defect $\varepsilon_z$ and scaled defect $\varepsilon_z'$ -/

/-- The slice total-variation defect $\varepsilon_z = d_{\mathrm{TV}}(p_z, q_z)$ measuring how far
the conditional distribution of $(X, Y)$ given $Z = z$ deviates from the product of its marginals.
When $p(Z = z) = 0$, both $p_z$ and $q_z$ are zero and `sliceTvDefect p z = 0`. -/
def sliceTvDefect {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) : ℝ :=
  probTvDist (sliceCondDist p z) (sliceMargProdDist p z)

/-- Definitional unfolding of `sliceTvDefect`. -/
theorem sliceTvDefect_def {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    sliceTvDefect p z = probTvDist (sliceCondDist p z) (sliceMargProdDist p z) := by rfl

/-- The slice total-variation defect equals the supremum over all subsets $A \subseteq
\mathrm{Fin}\,\ell_1 \times \mathrm{Fin}\,\ell_2$ of $|p_z(A) - q_z(A)|$. -/
theorem sliceTvDefect_eq_iSup_set {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    sliceTvDefect p z =
      ⨆ A : Set (Fin ℓ₁ × Fin ℓ₂),
        |(sliceCondDist p z).real A - (sliceMargProdDist p z).real A| := by
  by_cases hz : (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) ((fun ω ↦ ω.2.2) ⁻¹' {z}) = 0
  · rw [sliceTvDefect_def, sliceCondDist_eq_zero_of_measure_eq_zero hz,
      sliceMargProdDist_eq_zero_of_measure_eq_zero hz, probTvDist_self]
    simp
  · have hprob₁ : IsProbabilityMeasure (sliceCondDist p z) := isProbabilityMeasure_sliceCondDist hz
    have hprob₂ : IsProbabilityMeasure (sliceMargProdDist p z) :=
      isProbabilityMeasure_sliceMargProdDist hz
    rw [sliceTvDefect_def, probTvDist_eq_iSup_abs_measureReal_sub]
    refine iSup_congr fun A ↦ ciSup_pos (DiscreteMeasurableSpace.forall_measurableSet A)

/-- Nonnegativity of the slice total-variation defect $\varepsilon_z$. -/
theorem sliceTvDefect_nonneg {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    0 ≤ sliceTvDefect p z :=
  probTvDist_nonneg _ _

/-- The slice total-variation defect $\varepsilon_z$ is at most $1$. -/
theorem sliceTvDefect_le_one {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    sliceTvDefect p z ≤ 1 := by
  by_cases hz : (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) ((fun ω ↦ ω.2.2) ⁻¹' {z}) = 0
  · rw [sliceTvDefect_def, sliceCondDist_eq_zero_of_measure_eq_zero hz,
      sliceMargProdDist_eq_zero_of_measure_eq_zero hz, probTvDist_self]
    norm_num
  · have hprob₁ : IsProbabilityMeasure (sliceCondDist p z) := isProbabilityMeasure_sliceCondDist hz
    have hprob₂ : IsProbabilityMeasure (sliceMargProdDist p z) :=
      isProbabilityMeasure_sliceMargProdDist hz
    exact probTvDist_le_one _ _

/-- A discrete distribution $p$ belongs to `condIndepNullSet ℓ₁ ℓ₂ n` if and only if every slice
total-variation defect $\varepsilon_z$ vanishes. -/
theorem mem_condIndepNullSet_iff_forall_sliceTvDefect_eq_zero {ℓ₁ ℓ₂ n : ℕ}
    {p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)} :
    p ∈ condIndepNullSet ℓ₁ ℓ₂ n ↔ ∀ z : Fin n, sliceTvDefect p z = 0 := by
  rw [mem_condIndepNullSet_iff_forall_sliceCondDist_eq]
  refine forall_congr' fun z ↦ ?_
  rw [sliceTvDefect_def, probTvDist_def]
  refine ⟨fun h ↦ by rw [h, tvDist_self, mul_zero], fun h ↦ ?_⟩
  have htv : tvDist (sliceCondDist p z) (sliceMargProdDist p z) = 0 := by linarith
  exact tvDist_eq_zero_iff.mp htv

/-- The scaled slice total-variation defect
$\varepsilon_z' = \varepsilon_z / \sqrt{4\ell_1\ell_2}$. -/
def scaledSliceTvDefect {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) : ℝ :=
  sliceTvDefect p z / √(4 * (ℓ₁ : ℝ) * (ℓ₂ : ℝ))

/-- Definitional unfolding of `scaledSliceTvDefect`. -/
theorem scaledSliceTvDefect_def {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    scaledSliceTvDefect p z = sliceTvDefect p z / √(4 * (ℓ₁ : ℝ) * (ℓ₂ : ℝ)) := by rfl

/-- Nonnegativity of the scaled slice total-variation defect $\varepsilon_z'$. -/
theorem scaledSliceTvDefect_nonneg {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    0 ≤ scaledSliceTvDefect p z :=
  div_nonneg (sliceTvDefect_nonneg p z) (Real.sqrt_nonneg _)

/-- Upper bound $\varepsilon_z' \le 1 / \sqrt{4\ell_1\ell_2}$ derived from $\varepsilon_z \le 1$. -/
theorem scaledSliceTvDefect_le {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    scaledSliceTvDefect p z ≤ 1 / √(4 * (ℓ₁ : ℝ) * (ℓ₂ : ℝ)) :=
  div_le_div_of_nonneg_right (sliceTvDefect_le_one p z) (Real.sqrt_nonneg _)

/-- Sharp quartic-to-quadratic bound
$\varepsilon_z'^4 \ell_1 \ell_2 \le \frac{1}{4}\varepsilon_z'^2$ whenever $\ell_1, \ell_2 > 0$. -/
theorem scaledSliceTvDefect_pow_four_mul_le_sq_quarter {ℓ₁ ℓ₂ n : ℕ}
    (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂)
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    (scaledSliceTvDefect p z) ^ 4 * (ℓ₁ : ℝ) * (ℓ₂ : ℝ) ≤
      (1 / 4 : ℝ) * (scaledSliceTvDefect p z) ^ 2 := by
  have hpos₁ : (0 : ℝ) < (ℓ₁ : ℝ) := Nat.cast_pos.mpr h₁
  have hpos₂ : (0 : ℝ) < (ℓ₂ : ℝ) := Nat.cast_pos.mpr h₂
  have hprod_pos : 0 < 4 * (ℓ₁ : ℝ) * (ℓ₂ : ℝ) := by positivity
  have hle : scaledSliceTvDefect p z ≤ 1 / √(4 * (ℓ₁ : ℝ) * (ℓ₂ : ℝ)) :=
    scaledSliceTvDefect_le p z
  have hnn : 0 ≤ scaledSliceTvDefect p z := scaledSliceTvDefect_nonneg p z
  have hsq_le : (scaledSliceTvDefect p z) ^ 2 ≤ 1 / (4 * (ℓ₁ : ℝ) * (ℓ₂ : ℝ)) := by
    have h1 : (scaledSliceTvDefect p z) ^ 2 ≤ (1 / √(4 * (ℓ₁ : ℝ) * (ℓ₂ : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hnn hle 2
    rw [div_pow, one_pow, Real.sq_sqrt hprod_pos.le] at h1
    exact h1
  have hmul : (scaledSliceTvDefect p z) ^ 2 * (4 * (ℓ₁ : ℝ) * (ℓ₂ : ℝ)) ≤ 1 :=
    (le_div_iff₀ hprod_pos).mp (by simpa [one_div] using hsq_le)
  have hnonneg_sq : 0 ≤ (scaledSliceTvDefect p z) ^ 2 := sq_nonneg _
  nlinarith

/-- Quartic-to-quadratic bound $\varepsilon_z'^4 \ell_1 \ell_2 \le \varepsilon_z'^2$ whenever
$\ell_1, \ell_2 > 0$. -/
theorem scaledSliceTvDefect_pow_four_mul_le_sq {ℓ₁ ℓ₂ n : ℕ}
    (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂)
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    (scaledSliceTvDefect p z) ^ 4 * (ℓ₁ : ℝ) * (ℓ₂ : ℝ) ≤ (scaledSliceTvDefect p z) ^ 2 := by
  have hq := scaledSliceTvDefect_pow_four_mul_le_sq_quarter h₁ h₂ p z
  have hsq : 0 ≤ (scaledSliceTvDefect p z) ^ 2 := sq_nonneg _
  linarith

/-- When the first domain size is `ℓ₁ = 1`, every slice conditional distribution factors as the
product of its marginals, so `sliceTvDefect p z = 0`. -/
theorem sliceTvDefect_eq_zero_of_fst_eq_one {ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin 1 × Fin ℓ₂ × Fin n)) (z : Fin n) :
    sliceTvDefect p z = 0 := by
  rw [sliceTvDefect_def, probTvDist_def]
  suffices h : sliceCondDist p z = sliceMargProdDist p z by rw [h, tvDist_self, mul_zero]
  by_cases hz : (p : Measure (Fin 1 × Fin ℓ₂ × Fin n)) ((fun ω ↦ ω.2.2) ⁻¹' {z}) = 0
  · rw [sliceCondDist_eq_zero_of_measure_eq_zero hz,
      sliceMargProdDist_eq_zero_of_measure_eq_zero hz]
  · have hprob : IsProbabilityMeasure (sliceCondDist p z) := isProbabilityMeasure_sliceCondDist hz
    have hfst_prob : IsProbabilityMeasure ((sliceCondDist p z).map Prod.fst) := inferInstance
    rw [sliceCondDist_eq_sliceMargProdDist_iff_singleton]
    intro x y
    obtain rfl : x = 0 := Subsingleton.elim x 0
    have hfst : ((sliceCondDist p z).map Prod.fst).real {0} = 1 := by
      have huniv :
          ((sliceCondDist p z).map Prod.fst).real (↑(Finset.univ : Finset (Fin 1))) = 1 := by
        rw [Finset.coe_univ]; exact probReal_univ
      rwa [Finset.univ_unique, Fin.default_eq_zero, Finset.coe_singleton] at huniv
    have hsing : ({((0 : Fin 1), y)} : Set (Fin 1 × Fin ℓ₂)) = {0} ×ˢ {y} := by
      ext ⟨x', y'⟩; obtain rfl : x' = 0 := Subsingleton.elim x' 0; simp [Prod.ext_iff]
    rw [sliceMargProdDist_def, hsing, measureReal_prod_prod, hfst, one_mul,
      map_measureReal_apply measurable_snd (measurableSet_singleton y)]
    congr 1
    ext ⟨x', y'⟩; obtain rfl : x' = 0 := Subsingleton.elim x' 0; simp

/-- When the second domain size is `ℓ₂ = 1`, every slice conditional distribution factors as the
product of its marginals, so `sliceTvDefect p z = 0`. -/
theorem sliceTvDefect_eq_zero_of_snd_eq_one {ℓ₁ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin 1 × Fin n)) (z : Fin n) :
    sliceTvDefect p z = 0 := by
  rw [sliceTvDefect_def, probTvDist_def]
  suffices h : sliceCondDist p z = sliceMargProdDist p z by rw [h, tvDist_self, mul_zero]
  by_cases hz : (p : Measure (Fin ℓ₁ × Fin 1 × Fin n)) ((fun ω ↦ ω.2.2) ⁻¹' {z}) = 0
  · rw [sliceCondDist_eq_zero_of_measure_eq_zero hz,
      sliceMargProdDist_eq_zero_of_measure_eq_zero hz]
  · have hprob : IsProbabilityMeasure (sliceCondDist p z) := isProbabilityMeasure_sliceCondDist hz
    have hsnd_prob : IsProbabilityMeasure ((sliceCondDist p z).map Prod.snd) := inferInstance
    rw [sliceCondDist_eq_sliceMargProdDist_iff_singleton]
    intro x y
    obtain rfl : y = 0 := Subsingleton.elim y 0
    have hsnd : ((sliceCondDist p z).map Prod.snd).real {0} = 1 := by
      have huniv :
          ((sliceCondDist p z).map Prod.snd).real (↑(Finset.univ : Finset (Fin 1))) = 1 := by
        rw [Finset.coe_univ]; exact probReal_univ
      rwa [Finset.univ_unique, Fin.default_eq_zero, Finset.coe_singleton] at huniv
    have hsing : ({(x, (0 : Fin 1))} : Set (Fin ℓ₁ × Fin 1)) = {x} ×ˢ {0} := by
      ext ⟨x', y'⟩; obtain rfl : y' = 0 := Subsingleton.elim y' 0; simp [Prod.ext_iff]
    rw [sliceMargProdDist_def, hsing, measureReal_prod_prod, hsnd, mul_one,
      map_measureReal_apply measurable_fst (measurableSet_singleton x)]
    congr 1
    ext ⟨x', y'⟩; obtain rfl : y' = 0 := Subsingleton.elim y' 0; simp

/-- At $(\ell_1, \ell_2, n) = (2, 2, 1)$, the slice domain $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$
of `sliceCondDist` and `sliceMargProdDist` has cardinality $4$, whereas the conditioning index type
$\mathrm{Fin}\,1$ has cardinality $1$. -/
theorem card_sliceDomain_ne_condCard_fin_two_one :
    Fintype.card (Fin 2 × Fin 2) ≠ Fintype.card (Fin 1) := by
  decide

end

end Papers.arxiv_2207_02819
