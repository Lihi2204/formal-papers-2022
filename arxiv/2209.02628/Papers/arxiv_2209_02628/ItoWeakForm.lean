module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu,
   Pipi Hu, "Weak Collocation Regression method: fast reveal hidden stochastic dynamics from
   high-dimensional aggregate data", arXiv:2209.02628, https://arxiv.org/abs/2209.02628, DOI:
   https://doi.org/10.1016/j.jcp.2024.112799. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02628.Defs
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.Integral.L2
public import TauCeti.Probability.BrownianMotion.Integral.Integrable
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.BrownianMotion.Integral.Covariance
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Process.ElementaryDensity
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Predictable.Measure
import TauCeti.Probability.Process.TimeMeasure

/-!
# Stochastic Integral and Martingale Covariance Infrastructure

Predictable $L^2$ localization, weighted martingale orthogonality, weighted Itô isometry,
cross-Brownian orthogonality, and fourth-moment Brownian tail bounds over an arbitrary filtered
probability space, supporting the derivation of the Itô/Dynkin weak form (`lemma_fp_ito_integral_eq`
and `lemma_fp_ito_weak_form`) in `FokkerPlanck.lean` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_02628.itoIntegrandLp`, `Papers.arxiv_2209_02628.itoIocPred`:
  localized predictable $L^2$ representatives on `(0, u]` and `(s, t]`.
- `Papers.arxiv_2209_02628.integral_mul_l2Integral_itoIocPred_eq_zero`,
  `Papers.arxiv_2209_02628.integral_mul_l2Integral_mul_l2Integral_eq`, and
  `Papers.arxiv_2209_02628.integral_mul_l2Integral_mul_l2Integral_ne_eq_zero`: weighted
  martingale vanishing, weighted Itô isometry, and cross-Brownian orthogonality.
- `Papers.arxiv_2209_02628.sum_integral_sq_l2Integral_itoIocPred_le`,
  `Papers.arxiv_2209_02628.tendsto_integral_indicator_sum_sq_l2Integral_zero`, and
  `Papers.arxiv_2209_02628.ae_stronglyMeasurable_X_prod`: $L^2$ partition energy bound,
  fourth-moment tail vanishing, and joint product measurability of adapted continuous paths.
-/

public section

namespace Papers.arxiv_2209_02628

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter Set
open scoped BigOperators NNReal ENNReal Matrix Topology InnerProductSpace


/-- Canonical `Lp ℝ 2 (ℱ.predictableMeasure P u)` representative of a `BrownianIntegrable`
process on `(0, u]`. -/
noncomputable def itoIntegrandLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (u : ℝ≥0) : Lp ℝ 2 (ℱ.predictableMeasure P u) :=
  ((ℱ.memLp_predictableMeasure_iff P hH.isStronglyPredictable u 2).mpr
    (by simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using hH.memLp u)).toLp
    (Function.uncurry H)

/-- Almost-everywhere evaluation of `itoIntegrandLp hH u` under `ℱ.predictableMeasure P u`. -/
lemma coeFn_itoIntegrandLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (u : ℝ≥0) :
    ⇑(itoIntegrandLp hH u) =ᵐ[ℱ.predictableMeasure P u] Function.uncurry H :=
  MemLp.coeFn_toLp _

private lemma ae_mem_Ioc_predictableMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P] (u : ℝ≥0) :
    ∀ᵐ p ∂(ℱ.predictableMeasure P u), p.1 ∈ Set.Ioc 0 u := by
  have hb := ae_restrict_mem (μ := ℱ.predictableMeasure P u)
    (measurableSet_predictable_Ioc_prod 0 u (𝓕 := ℱ) MeasurableSet.univ)
  rw [ℱ.predictableMeasure_restrict, min_self] at hb
  exact hb.mono fun p hp ↦ hp.1

private lemma extendPred_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    {s u : ℝ≥0} (hsu : s ≤ u) (f : Lp ℝ 2 (ℱ.predictableMeasure P s)) :
    MemLp ((Set.Ioc 0 s ×ˢ (Set.univ : Set Ω)).indicator ⇑f) 2
      (ℱ.predictableMeasure P u) := by
  let S : Set (ℝ≥0 × Ω) := Set.Ioc 0 s ×ˢ Set.univ
  have hS : MeasurableSet[ℱ.predictable] S :=
    measurableSet_predictable_Ioc_prod 0 s (𝓕 := ℱ) MeasurableSet.univ
  have hres : (ℱ.predictableMeasure P u).restrict S = ℱ.predictableMeasure P s := by
    rw [ℱ.predictableMeasure_restrict, min_eq_left hsu]
  refine (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr ?_
  rw [hres]
  exact Lp.memLp f

private lemma indicator_ae_eq_of_restrict {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (u : ℝ≥0)
    {S : Set (ℝ≥0 × Ω)} (hS : MeasurableSet[ℱ.predictable] S)
    {f g : ℝ≥0 × Ω → ℝ} (h : f =ᵐ[(ℱ.predictableMeasure P u).restrict S] g) :
    S.indicator f =ᵐ[ℱ.predictableMeasure P u] S.indicator g := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (ae_eq_restrict_iff_indicator_ae_eq hS).mp h

private noncomputable def extendPred {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    {s u : ℝ≥0} (hsu : s ≤ u) :
    Lp ℝ 2 (ℱ.predictableMeasure P s) →L[ℝ] Lp ℝ 2 (ℱ.predictableMeasure P u) := by
  let S : Set (ℝ≥0 × Ω) := Set.Ioc 0 s ×ˢ Set.univ
  have hS : MeasurableSet[ℱ.predictable] S :=
    measurableSet_predictable_Ioc_prod 0 s (𝓕 := ℱ) MeasurableSet.univ
  have hres : (ℱ.predictableMeasure P u).restrict S = ℱ.predictableMeasure P s := by
    rw [ℱ.predictableMeasure_restrict, min_eq_left hsu]
  refine LinearMap.mkContinuous
    { toFun := fun f ↦ (extendPred_memLp ℱ P hsu f).toLp (S.indicator ⇑f)
      map_add' := fun f g ↦ Lp.ext ?_
      map_smul' := fun c f ↦ Lp.ext ?_ } 1 fun f ↦ ?_
  · have hadd_res : (⇑(f + g) : ℝ≥0 × Ω → ℝ) =ᵐ[(ℱ.predictableMeasure P u).restrict S]
        ⇑f + ⇑g := by
      rw [hres]; exact Lp.coeFn_add f g
    filter_upwards [(extendPred_memLp ℱ P hsu (f + g)).coeFn_toLp,
      Lp.coeFn_add ((extendPred_memLp ℱ P hsu f).toLp (S.indicator ⇑f))
        ((extendPred_memLp ℱ P hsu g).toLp (S.indicator ⇑g)),
      (extendPred_memLp ℱ P hsu f).coeFn_toLp, (extendPred_memLp ℱ P hsu g).coeFn_toLp,
      indicator_ae_eq_of_restrict ℱ P u hS hadd_res] with p h1 h2 h3 h4 h5
    dsimp only [S] at h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, indicator_add']; rfl
  · have hsmul_res : (⇑(c • f) : ℝ≥0 × Ω → ℝ) =ᵐ[(ℱ.predictableMeasure P u).restrict S]
        c • ⇑f := by
      rw [hres]; exact Lp.coeFn_smul c f
    filter_upwards [(extendPred_memLp ℱ P hsu (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((extendPred_memLp ℱ P hsu f).toLp (S.indicator ⇑f)),
      (extendPred_memLp ℱ P hsu f).coeFn_toLp,
      indicator_ae_eq_of_restrict ℱ P u hS hsmul_res] with p h1 h2 h3 h4
    dsimp only [S] at h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4]
    by_cases hp : p ∈ Set.Ioc 0 s ×ˢ (Set.univ : Set Ω) <;> simp [hp]
  · dsimp only [LinearMap.coe_mk, AddHom.coe_mk, S]
    rw [one_mul, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (extendPred_memLp ℱ P hsu f).coeFn_toLp,
      eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet, hres]

private lemma coeFn_extendPred {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {s u : ℝ≥0} (hsu : s ≤ u) (f : Lp ℝ 2 (ℱ.predictableMeasure P s)) :
    ⇑(extendPred ℱ P hsu f) =ᵐ[ℱ.predictableMeasure P u]
      (Set.Ioc 0 s ×ˢ (Set.univ : Set Ω)).indicator ⇑f :=
  (extendPred_memLp ℱ P hsu f).coeFn_toLp

private lemma extendPred_indicatorConstLp_Ioc_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a b s u : ℝ≥0} (hbs : b ≤ s) (hsu : s ≤ u)
    {A : Set Ω} (hA : MeasurableSet[ℱ a] A) (c : ℝ) :
    extendPred ℱ P hsu
        (indicatorConstLp 2 (measurableSet_predictable_Ioc_prod a b (𝓕 := ℱ) hA)
          (measure_ne_top _ _) c) =
      indicatorConstLp 2 (measurableSet_predictable_Ioc_prod a b (𝓕 := ℱ) hA)
        (measure_ne_top _ _) c := by
  let S : Set (ℝ≥0 × Ω) := Set.Ioc 0 s ×ˢ Set.univ
  have hS : MeasurableSet[ℱ.predictable] S :=
    measurableSet_predictable_Ioc_prod 0 s (𝓕 := ℱ) MeasurableSet.univ
  have hres : (ℱ.predictableMeasure P u).restrict S = ℱ.predictableMeasure P s := by
    rw [ℱ.predictableMeasure_restrict, min_eq_left hsu]
  have hcoe_ind : (⇑(indicatorConstLp (μ := ℱ.predictableMeasure P s) 2
        (measurableSet_predictable_Ioc_prod a b (𝓕 := ℱ) hA) (measure_ne_top _ _) c) :
        ℝ≥0 × Ω → ℝ) =ᵐ[(ℱ.predictableMeasure P u).restrict S]
      (Set.Ioc a b ×ˢ A).indicator (fun _ ↦ c) := by
    rw [hres]
    exact indicatorConstLp_coeFn (p := 2) (μ := ℱ.predictableMeasure P s)
      (hs := measurableSet_predictable_Ioc_prod a b (𝓕 := ℱ) hA)
      (hμs := measure_ne_top _ _) (c := c)
  have hcoe_s := indicator_ae_eq_of_restrict ℱ P u hS hcoe_ind
  apply Lp.ext
  filter_upwards [coeFn_extendPred hsu _, hcoe_s,
    indicatorConstLp_coeFn (p := 2) (μ := ℱ.predictableMeasure P u)
      (hs := measurableSet_predictable_Ioc_prod a b (𝓕 := ℱ) hA)
      (hμs := measure_ne_top _ _) (c := c)] with p hp1 hp2 hp3
  rw [hp1, hp2, hp3, indicator_indicator]
  have hinter : S ∩ (Set.Ioc a b ×ˢ A) = Set.Ioc a b ×ˢ A := by
    refine Set.inter_eq_self_of_subset_right ?_
    rintro ⟨t, ω⟩ ⟨ht, _⟩
    exact ⟨⟨(zero_le : 0 ≤ a).trans_lt ht.1, ht.2.trans hbs⟩, Set.mem_univ ω⟩
  rw [hinter]

/-- Canonical `Lp ℝ 2 (ℱ.predictableMeasure P u)` representative of a `BrownianIntegrable`
process restricted to `(s, t] × Ω`. -/
noncomputable def itoIocPred {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (s t u : ℝ≥0) :
    Lp ℝ 2 (ℱ.predictableMeasure P u) :=
  itoIntegrandLp (hH.indicator (measurableSet_predictable_Ioc_prod s t MeasurableSet.univ)) u

/-- Almost-everywhere evaluation of `itoIocPred hH s t u` under `ℱ.predictableMeasure P u`. -/
lemma coeFn_itoIocPred {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (s t u : ℝ≥0) :
    ⇑(itoIocPred hH s t u) =ᵐ[ℱ.predictableMeasure P u]
      (Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry H) :=
  coeFn_itoIntegrandLp _ u

private lemma l2Integral_comp_extendPred {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {t u : ℝ≥0} (htu : t ≤ u) :
    (hW.l2Integral u).toContinuousLinearMap.comp (extendPred ℱ P htu) =
      (hW.l2Integral t).toContinuousLinearMap := by
  apply hW.l2Integral_unique t
  intro a b hab hbt A hA
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [extendPred_indicatorConstLp_Ioc_prod hbt htu hA 1]
  exact hW.coeFn_l2Integral_indicatorConstLp_Ioc_prod_of_le hab.le (hbt.trans htu) hA 1

private lemma extendPred_itoIntegrandLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) {t u : ℝ≥0} (htu : t ≤ u) :
    extendPred ℱ P htu (itoIntegrandLp hH t) = itoIocPred hH 0 t u := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let S : Set (ℝ≥0 × Ω) := Set.Ioc 0 t ×ˢ Set.univ
  have hS : MeasurableSet[ℱ.predictable] S :=
    measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ
  have hres : (ℱ.predictableMeasure P u).restrict S = ℱ.predictableMeasure P t := by
    rw [ℱ.predictableMeasure_restrict, min_eq_left htu]
  have hcoe_t : ⇑(itoIntegrandLp hH t) =ᵐ[(ℱ.predictableMeasure P u).restrict S]
      Function.uncurry H := by
    rw [hres]
    exact coeFn_itoIntegrandLp hH t
  have hcoe := (ae_eq_restrict_iff_indicator_ae_eq hS).mp hcoe_t
  apply Lp.ext
  filter_upwards [coeFn_extendPred htu (itoIntegrandLp hH t), hcoe,
    coeFn_itoIocPred hH 0 t u] with p h1 h2 h3
  rw [h1, h2, h3]

private lemma itoIocPred_sub_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) {s t u : ℝ≥0} (hst : s ≤ t) :
    itoIocPred hH 0 t u - itoIocPred hH 0 s u = itoIocPred hH s t u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (itoIocPred hH 0 t u) (itoIocPred hH 0 s u),
    coeFn_itoIocPred hH 0 t u, coeFn_itoIocPred hH 0 s u, coeFn_itoIocPred hH s t u,
    ae_mem_Ioc_predictableMeasure ℱ P u] with p hsub ht hs hst' hp
  rw [hsub, Pi.sub_apply, ht, hs, hst']
  have h0p : 0 < p.1 := hp.1
  by_cases hps : p.1 ≤ s <;> by_cases hpt : p.1 ≤ t
  · simp [h0p, hps, hpt, not_lt.mpr hps]
  · exact absurd (hps.trans hst) hpt
  · simp [h0p, hps, hpt, lt_of_not_ge hps]
  · simp [h0p, hps, hpt]

lemma l2Integral_itoIocPred_eq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) {s t u : ℝ≥0} (hst : s ≤ t) (htu : t ≤ u) :
    hW.l2Integral t (itoIntegrandLp hH t) - hW.l2Integral s (itoIntegrandLp hH s) =
      hW.l2Integral u (itoIocPred hH s t u) := by
  let := hW.toIsPreBrownianReal.hasLaw_eval 0 |>.isProbabilityMeasure
  have ht_eq : hW.l2Integral t (itoIntegrandLp hH t) =
      hW.l2Integral u (itoIocPred hH 0 t u) := by
    have hc := congrArg (fun J : Lp ℝ 2 (ℱ.predictableMeasure P t) →L[ℝ] Lp ℝ 2 P ↦
      J (itoIntegrandLp hH t)) (l2Integral_comp_extendPred hW htu)
    simpa [extendPred_itoIntegrandLp hH htu] using hc.symm
  have hs_eq : hW.l2Integral s (itoIntegrandLp hH s) =
      hW.l2Integral u (itoIocPred hH 0 s u) := by
    have hc := congrArg (fun J : Lp ℝ 2 (ℱ.predictableMeasure P s) →L[ℝ] Lp ℝ 2 P ↦
      J (itoIntegrandLp hH s)) (l2Integral_comp_extendPred hW (hst.trans htu))
    simpa [extendPred_itoIntegrandLp hH (hst.trans htu)] using hc.symm
  rw [ht_eq, hs_eq, ← map_sub, itoIocPred_sub_eq hH hst]

private lemma stronglyMeasurable_pred_Ioc_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (s u : ℝ≥0) {g : Ω → ℝ} (hg : StronglyMeasurable[ℱ s] g) :
    @StronglyMeasurable (ℝ≥0 × Ω) ℝ _ ℱ.predictable
      (fun p ↦ (Set.Ioc s u ×ˢ (Set.univ : Set Ω)).indicator (fun q ↦ g q.2) p) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hsimple : ∀ φ : @SimpleFunc Ω (ℱ s) ℝ,
      StronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ (Set.Ioc s u ×ˢ (Set.univ : Set Ω)).indicator (fun q ↦ φ q.2) p) :=
    fun φ ↦ by
      apply @SimpleFunc.induction Ω ℝ (ℱ s) _
        (fun ψ ↦ StronglyMeasurable
          (fun p : ℝ≥0 × Ω ↦ (Set.Ioc s u ×ˢ (Set.univ : Set Ω)).indicator (fun q ↦ ψ q.2) p))
      · intro c B hB
        convert (stronglyMeasurable_const :
            @StronglyMeasurable (ℝ≥0 × Ω) ℝ _ ℱ.predictable (fun _ ↦ c)).indicator
            (measurableSet_predictable_Ioc_prod s u hB) using 1
        ext ⟨t, ω⟩
        simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
          FunLike.coe_zero, Set.piecewise_eq_indicator]
        by_cases ht : t ∈ Set.Ioc s u <;> by_cases hω : ω ∈ B <;> simp [ht, hω]
      · intro φ₁ φ₂ _ hφ₁ hφ₂
        have hEq : (fun p : ℝ≥0 × Ω ↦
            (Set.Ioc s u ×ˢ (Set.univ : Set Ω)).indicator (fun q ↦ (φ₁ + φ₂) q.2) p) =
            (fun p ↦ (Set.Ioc s u ×ˢ (Set.univ : Set Ω)).indicator (fun q ↦ φ₁ q.2) p +
              (Set.Ioc s u ×ˢ (Set.univ : Set Ω)).indicator (fun q ↦ φ₂ q.2) p) := by
          ext ⟨t, ω⟩
          by_cases ht : t ∈ Set.Ioc s u <;> simp [ht]
        rw [hEq]
        exact hφ₁.add hφ₂
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ hsimple (hg.approx n)) ?_
  rw [tendsto_pi_nhds]
  intro ⟨t, ω⟩
  by_cases ht : t ∈ Set.Ioc s u
  · have hmem : (t, ω) ∈ Set.Ioc s u ×ˢ (Set.univ : Set Ω) := ⟨ht, Set.mem_univ ω⟩
    simp only [Set.indicator_of_mem hmem]
    exact hg.tendsto_approx ω
  · have hnmem : (t, ω) ∉ Set.Ioc s u ×ˢ (Set.univ : Set Ω) := fun h ↦ ht h.1
    simp only [Set.indicator_of_notMem hnmem, tendsto_const_nhds_iff]

private lemma mulSampleCLM_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (g : Ω → ℝ) (hg : AEStronglyMeasurable g P)
    {C : ℝ} (hC : 0 ≤ C) (hgC : ∀ ω, |g ω| ≤ C) (Y : Lp ℝ 2 P) :
    MemLp (fun ω ↦ g ω * Y ω) 2 P := by
  refine ((Lp.memLp Y).const_mul C).of_le (hg.mul (Lp.aestronglyMeasurable Y)) ?_
  filter_upwards with ω
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hgC ω) (abs_nonneg _)

private noncomputable def mulSampleCLM {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (g : Ω → ℝ) (hg : AEStronglyMeasurable g P)
    {C : ℝ} (hC : 0 ≤ C) (hgC : ∀ ω, |g ω| ≤ C) :
    Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P := by
  refine LinearMap.mkContinuous
    { toFun := fun Y ↦ (mulSampleCLM_memLp P g hg hC hgC Y).toLp (fun ω ↦ g ω * Y ω)
      map_add' := fun Y₁ Y₂ ↦ Lp.ext ?_
      map_smul' := fun c Y ↦ Lp.ext ?_ } C fun Y ↦ ?_
  · filter_upwards [(mulSampleCLM_memLp P g hg hC hgC (Y₁ + Y₂)).coeFn_toLp,
      Lp.coeFn_add ((mulSampleCLM_memLp P g hg hC hgC Y₁).toLp _)
        ((mulSampleCLM_memLp P g hg hC hgC Y₂).toLp _),
      (mulSampleCLM_memLp P g hg hC hgC Y₁).coeFn_toLp,
      (mulSampleCLM_memLp P g hg hC hgC Y₂).coeFn_toLp,
      Lp.coeFn_add Y₁ Y₂] with ω h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
  · filter_upwards [(mulSampleCLM_memLp P g hg hC hgC (c • Y)).coeFn_toLp,
      Lp.coeFn_smul c ((mulSampleCLM_memLp P g hg hC hgC Y).toLp _),
      (mulSampleCLM_memLp P g hg hC hgC Y).coeFn_toLp,
      Lp.coeFn_smul c Y] with ω h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  · rw [Lp.norm_def, Lp.norm_def]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [eLpNorm_congr_ae (mulSampleCLM_memLp P g hg hC hgC Y).coeFn_toLp]
    have hle : eLpNorm (fun ω ↦ g ω * Y ω) 2 P ≤ eLpNorm (C • ⇑Y) 2 P := by
      refine eLpNorm_mono_ae (hg.mul (Lp.aestronglyMeasurable Y)) ?_
      filter_upwards with ω
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hgC ω) (abs_nonneg _)
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC] at hle
    calc
      (eLpNorm (fun ω ↦ g ω * Y ω) 2 P).toReal
        ≤ (ENNReal.ofReal C * eLpNorm ⇑Y 2 P).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top Y)) hle
      _ = C * (eLpNorm ⇑Y 2 P).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

private lemma coeFn_mulSampleCLM {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g : Ω → ℝ} (hg : AEStronglyMeasurable g P)
    {C : ℝ} (hC : 0 ≤ C) (hgC : ∀ ω, |g ω| ≤ C) (Y : Lp ℝ 2 P) :
    ⇑(mulSampleCLM P g hg hC hgC Y) =ᵐ[P] fun ω ↦ g ω * Y ω :=
  (mulSampleCLM_memLp P g hg hC hgC Y).coeFn_toLp

private lemma inner_mulSampleCLM_left {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g : Ω → ℝ} (hg : AEStronglyMeasurable g P)
    {C : ℝ} (hC : 0 ≤ C) (hgC : ∀ ω, |g ω| ≤ C) (Y₁ Y₂ : Lp ℝ 2 P) :
    ⟪mulSampleCLM P g hg hC hgC Y₁, Y₂⟫_ℝ = ⟪Y₁, mulSampleCLM P g hg hC hgC Y₂⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulSampleCLM hg hC hgC Y₁, coeFn_mulSampleCLM hg hC hgC Y₂]
    with ω h1 h2
  rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, h1, h2]
  ring

private noncomputable def indIoc2CLM {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (s t u : ℝ≥0) :
    Lp ℝ 2 (ℱ.predictableMeasure P u) →L[ℝ] Lp ℝ 2 (ℱ.predictableMeasure P u) :=
  let hS : MeasurableSet[ℱ.predictable] (Set.Ioc s t ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod s t (𝓕 := ℱ) MeasurableSet.univ
  mulSampleCLM (ℱ.predictableMeasure P u)
    ((Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator (fun _ ↦ (1 : ℝ)))
    (stronglyMeasurable_const.indicator hS).aestronglyMeasurable
    zero_le_one (fun p ↦ by by_cases hp : p ∈ Set.Ioc s t ×ˢ (Set.univ : Set Ω) <;> simp [hp])

private lemma coeFn_indIoc2CLM {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (s t u : ℝ≥0)
    (f : Lp ℝ 2 (ℱ.predictableMeasure P u)) :
    ⇑(indIoc2CLM ℱ P s t u f) =ᵐ[ℱ.predictableMeasure P u]
      (Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator ⇑f := by
  dsimp only [indIoc2CLM]
  filter_upwards [coeFn_mulSampleCLM _ zero_le_one _ f] with p hp
  rw [hp]
  by_cases hmem : p ∈ Set.Ioc s t ×ˢ (Set.univ : Set Ω) <;> simp [hmem]

private lemma indIoc2CLM_itoIntegrandLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (s t u : ℝ≥0) :
    indIoc2CLM ℱ P s t u (itoIntegrandLp hH u) = itoIocPred hH s t u := by
  apply Lp.ext
  filter_upwards [coeFn_indIoc2CLM ℱ P s t u (itoIntegrandLp hH u),
    coeFn_itoIntegrandLp hH u, coeFn_itoIocPred hH s t u] with p h1 h2 h3
  rw [h1, h3]
  by_cases hp : p ∈ Set.Ioc s t ×ˢ (Set.univ : Set Ω) <;> simp [hp, h2]

private lemma indIoc2CLM_indicatorConstLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (s t u a b : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ a] A) :
    indIoc2CLM ℱ P s t u
        (indicatorConstLp 2 (measurableSet_predictable_Ioc_prod a b (𝓕 := ℱ) hA)
          (measure_ne_top _ _) 1) =
      indicatorConstLp 2
        (measurableSet_predictable_Ioc_prod (max s a) (min t b) (𝓕 := ℱ)
          (ℱ.mono (le_max_right s a) _ hA))
        (measure_ne_top _ _) 1 := by
  have hinter : (Set.Ioc s t ×ˢ (Set.univ : Set Ω)) ∩ (Set.Ioc a b ×ˢ A) =
      Set.Ioc (max s a) (min t b) ×ˢ A := by
    ext ⟨r, ω⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true,
      max_lt_iff, le_min_iff]
    tauto
  apply Lp.ext
  filter_upwards [coeFn_indIoc2CLM ℱ P s t u _,
    indicatorConstLp_coeFn (p := 2) (μ := ℱ.predictableMeasure P u)
      (hs := measurableSet_predictable_Ioc_prod a b (𝓕 := ℱ) hA)
      (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (μ := ℱ.predictableMeasure P u)
      (hs := measurableSet_predictable_Ioc_prod (max s a) (min t b) (𝓕 := ℱ)
        (ℱ.mono (le_max_right s a) _ hA))
      (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with p h1 h2 h3
  rw [h1, h3]
  have h1' : (Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator
      (⇑(indicatorConstLp 2 (measurableSet_predictable_Ioc_prod a b (𝓕 := ℱ) hA)
        (measure_ne_top (ℱ.predictableMeasure P u) _) (1 : ℝ))) p =
      (Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator
        ((Set.Ioc a b ×ˢ A).indicator (fun _ ↦ (1 : ℝ))) p := by
    by_cases hp : p ∈ Set.Ioc s t ×ˢ (Set.univ : Set Ω) <;> simp [hp, h2]
  rw [h1', Set.indicator_indicator, hinter]

private noncomputable def indIocPredCLM {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (s u : ℝ≥0) :
    Lp ℝ 2 (ℱ.predictableMeasure P u) →L[ℝ] Lp ℝ 2 (ℱ.predictableMeasure P u) :=
  indIoc2CLM ℱ P s u u

private lemma indIocPredCLM_itoIocPred {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) {s t u : ℝ≥0} (htu : t ≤ u) :
    indIocPredCLM ℱ P s u (itoIocPred hH s t u) = itoIocPred hH s t u := by
  apply Lp.ext
  filter_upwards [coeFn_indIoc2CLM ℱ P s u u (itoIocPred hH s t u),
    coeFn_itoIocPred hH s t u] with p h1 h2
  dsimp only [indIocPredCLM]; rw [h1]
  by_cases hp : p.1 ∈ Set.Ioc s t
  · have hpu : p ∈ Set.Ioc s u ×ˢ (Set.univ : Set Ω) :=
      ⟨⟨hp.1, hp.2.trans htu⟩, Set.mem_univ p.2⟩
    rw [Set.indicator_of_mem hpu]
  · have hpt : p ∉ Set.Ioc s t ×ˢ (Set.univ : Set Ω) := fun h ↦ hp h.1
    rw [h2, Set.indicator_of_notMem hpt]
    by_cases hp' : p ∈ Set.Ioc s u ×ˢ (Set.univ : Set Ω)
    · rw [Set.indicator_of_mem hp', h2, Set.indicator_of_notMem hpt]
    · rw [Set.indicator_of_notMem hp']

private lemma indIocPredCLM_indicatorConstLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    {s u a b : ℝ≥0} (hbu : b ≤ u) {A : Set Ω} (hA : MeasurableSet[ℱ a] A) :
    indIocPredCLM ℱ P s u
        (indicatorConstLp 2 (measurableSet_predictable_Ioc_prod a b (𝓕 := ℱ) hA)
          (measure_ne_top _ _) 1) =
      indicatorConstLp 2
        (measurableSet_predictable_Ioc_prod (max a s) b (𝓕 := ℱ)
          (ℱ.mono (le_max_left a s) _ hA))
        (measure_ne_top _ _) 1 := by
  rw [indIocPredCLM, indIoc2CLM_indicatorConstLp ℱ P s u u a b hA]
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := ℱ.predictableMeasure P u)
      (hs := measurableSet_predictable_Ioc_prod (max s a) (min u b) (𝓕 := ℱ)
        (ℱ.mono (le_max_right s a) _ hA)) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (μ := ℱ.predictableMeasure P u)
      (hs := measurableSet_predictable_Ioc_prod (max a s) b (𝓕 := ℱ)
        (ℱ.mono (le_max_left a s) _ hA)) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with p h1 h2
  rw [h1, h2, min_eq_right hbu, max_comm s a]

lemma integral_mul_l2Integral_itoIocPred_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) {s t u : ℝ≥0} (htu : t ≤ u)
    {g : Ω → ℝ} (hg : StronglyMeasurable[ℱ s] g) {C : ℝ} (hgC : ∀ ω, |g ω| ≤ C) :
    ∫ ω, g ω * (hW.l2Integral u (itoIocPred hH s t u)) ω ∂P = 0 := by
  let := hW.toIsPreBrownianReal.hasLaw_eval 0 |>.isProbabilityMeasure
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hg_mem : MemLp g 2 P := MemLp.of_bound (hg.mono (ℱ.le s)).aestronglyMeasurable C
    (ae_of_all P fun ω ↦ by simpa only [Real.norm_eq_abs] using hgC ω)
  let gLp : Lp ℝ 2 P := hg_mem.toLp g
  let J : Lp ℝ 2 (ℱ.predictableMeasure P u) →L[ℝ] ℝ :=
    (innerSL ℝ gLp).comp ((hW.l2Integral u).toContinuousLinearMap.comp (indIocPredCLM ℱ P s u))
  have hJ : J = 0 := by
    apply ContinuousLinearMap.ext_indicatorConstLp_Ioc_prod_predictableMeasure u
    intro a b _ hbu A hA
    simp only [J, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      innerSL_apply_apply, zero_apply]
    rw [indIocPredCLM_indicatorConstLp ℱ P hbu hA]
    let a' : ℝ≥0 := max a s
    have hA' : MeasurableSet[ℱ a'] A := ℱ.mono (le_max_left a s) _ hA
    by_cases ha'b : a' ≤ b
    · rw [L2.inner_def]
      have hcongr : (∫ ω, ⟪gLp ω, (hW.l2Integral u (indicatorConstLp 2
            (measurableSet_predictable_Ioc_prod a' b hA') (measure_ne_top _ _) 1)) ω⟫_ℝ ∂P) =
          ∫ ω, (g ω * A.indicator (fun _ ↦ (1 : ℝ)) ω) * (W b ω - W a' ω) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp,
          hW.coeFn_l2Integral_indicatorConstLp_Ioc_prod_of_le ha'b hbu hA' 1] with ω h1 h2
        rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
      have hknown : StronglyMeasurable[ℱ a'] (fun ω ↦ g ω * A.indicator (fun _ ↦ (1 : ℝ)) ω) :=
        (hg.mono (ℱ.mono (le_max_right a s))).mul (stronglyMeasurable_const.indicator hA')
      rw [hcongr, hW.integral_mul_sub_eq_zero ha'b hknown]
    · have hempty : Set.Ioc a' b ×ˢ A = ∅ := by
        simp [Set.Ioc_eq_empty (not_le.mp ha'b).not_gt]
      have hz : indicatorConstLp (μ := ℱ.predictableMeasure P u) 2
          (measurableSet_predictable_Ioc_prod a' b hA') (measure_ne_top _ _) (1 : ℝ) = 0 := by
        simp [hempty]
      rw [hz, map_zero, inner_zero_right]
  have hval := congrArg (fun K : Lp ℝ 2 (ℱ.predictableMeasure P u) →L[ℝ] ℝ ↦
    K (itoIocPred hH s t u)) hJ
  simp only [J, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    innerSL_apply_apply, indIocPredCLM_itoIocPred hH htu, zero_apply,
    L2.inner_def] at hval
  have hcongr : (∫ ω, g ω * (hW.l2Integral u (itoIocPred hH s t u)) ω ∂P) =
      ∫ ω, ⟪gLp ω, (hW.l2Integral u (itoIocPred hH s t u)) ω⟫_ℝ ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp] with ω hω
    rw [RCLike.inner_apply, conj_trivial, hω]; ring
  rw [hcongr, hval]

private lemma integral_predictable_Ioc_prod_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    {s t u : ℝ≥0} (htu : t ≤ u) {F : ℝ≥0 → Ω → ℝ}
    (hF_sm : StronglyMeasurable[ℱ.predictable]
      ((Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry F)))
    (hF_int : Integrable
      ((Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry F))
      ((timeMeasure u).prod P)) :
    ∫ p, (Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry F) p
        ∂(ℱ.predictableMeasure P u) =
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ), ∫ ω, F r.toNNReal ω ∂P := by
  have hcoe : MeasurePreserving ((↑) : ℝ≥0 → ℝ)
      (timeMeasure u) (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))) :=
    { measurable := NNReal.continuous_coe.measurable
      map_eq := by
        rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
          NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap]
        refine Measure.restrict_eq_self_of_ae_mem ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact ⟨⟨r, hr.1.le⟩, rfl⟩ }
  let G : ℝ≥0 × Ω → ℝ := (Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry F)
  let ψ₁ : ℝ → ℝ :=
    (Set.Ioc (s : ℝ) (t : ℝ)).indicator (fun r ↦ ∫ ω, F r.toNNReal ω ∂P)
  have hψ₁_eq : ∀ r : ℝ≥0, ψ₁ (r : ℝ) = ∫ ω, G (r, ω) ∂P := fun r ↦ by
    by_cases hr : r ∈ Set.Ioc s t
    · have hr' : (r : ℝ) ∈ Set.Ioc (s : ℝ) (t : ℝ) :=
        ⟨NNReal.coe_lt_coe.mpr hr.1, NNReal.coe_le_coe.mpr hr.2⟩
      simp only [ψ₁, G, Set.indicator_of_mem hr', Real.toNNReal_coe]
      refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
      have hrw : (r, ω) ∈ Set.Ioc s t ×ˢ (Set.univ : Set Ω) := ⟨hr, Set.mem_univ ω⟩
      simp [hrw]
    · have hr' : (r : ℝ) ∉ Set.Ioc (s : ℝ) (t : ℝ) := fun h ↦
        hr ⟨NNReal.coe_lt_coe.mp h.1, NNReal.coe_le_coe.mp h.2⟩
      simp only [ψ₁, G, Set.indicator_of_notMem hr']
      symm
      refine integral_eq_zero_of_ae (ae_of_all P fun ω ↦ ?_)
      have hrw : (r, ω) ∉ Set.Ioc s t ×ˢ (Set.univ : Set Ω) := fun h ↦ hr h.1
      simp [hrw]
  rw [ℱ.integral_predictableMeasure P hF_sm u, integral_prod G hF_int]
  calc
    (∫ r : ℝ≥0, ∫ ω, G (r, ω) ∂P ∂(timeMeasure u))
      = ∫ r : ℝ≥0, ψ₁ (r : ℝ) ∂(timeMeasure u) := by simp_rw [hψ₁_eq]
    _ = ∫ r in Set.Ioc (0 : ℝ) (u : ℝ), ψ₁ r :=
          hcoe.integral_comp NNReal.isClosedEmbedding_coe.measurableEmbedding ψ₁
    _ = ∫ r in Set.Ioc (s : ℝ) (t : ℝ), ∫ ω, F r.toNNReal ω ∂P := by
          simp only [ψ₁, setIntegral_indicator measurableSet_Ioc]
          rw [Set.inter_eq_self_of_subset_right]
          intro r hr
          exact ⟨lt_of_le_of_lt s.coe_nonneg hr.1, hr.2.trans (NNReal.coe_le_coe.mpr htu)⟩


lemma integral_mul_l2Integral_mul_l2Integral_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {H₁ H₂ : ℝ≥0 → Ω → ℝ}
    (hH₁ : BrownianIntegrable ℱ P H₁) (hH₂ : BrownianIntegrable ℱ P H₂)
    {s t u : ℝ≥0} (htu : t ≤ u)
    {g : Ω → ℝ} (hg : StronglyMeasurable[ℱ s] g) {C : ℝ} (hC : 0 ≤ C) (hgC : ∀ ω, |g ω| ≤ C) :
    ∫ ω, g ω * (hW.l2Integral u (itoIocPred hH₁ s t u)) ω *
        (hW.l2Integral u (itoIocPred hH₂ s t u)) ω ∂P =
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ),
        ∫ ω, g ω * (H₁ r.toNNReal ω * H₂ r.toNNReal ω) ∂P := by
  let := hW.toIsPreBrownianReal.hasLaw_eval 0 |>.isProbabilityMeasure
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let χ : ℝ≥0 × Ω → ℝ := (Set.Ioc s u ×ˢ (Set.univ : Set Ω)).indicator (fun q ↦ g q.2)
  have hχ_sm : StronglyMeasurable[ℱ.predictable] χ := stronglyMeasurable_pred_Ioc_mul ℱ s u hg
  have hχ_bdd : ∀ p : ℝ≥0 × Ω, |χ p| ≤ C := fun p ↦ by
    by_cases hp : p ∈ Set.Ioc s u ×ˢ (Set.univ : Set Ω)
    · simp only [χ, Set.indicator_of_mem hp]; exact hgC p.2
    · simp only [χ, Set.indicator_of_notMem hp, abs_zero]; exact hC
  let Mg : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
    mulSampleCLM P g (hg.mono (ℱ.le s)).aestronglyMeasurable hC hgC
  let Mχ : Lp ℝ 2 (ℱ.predictableMeasure P u) →L[ℝ] Lp ℝ 2 (ℱ.predictableMeasure P u) :=
    mulSampleCLM (ℱ.predictableMeasure P u) χ hχ_sm.aestronglyMeasurable hC hχ_bdd
  let Iw : Lp ℝ 2 (ℱ.predictableMeasure P u) →L[ℝ] Lp ℝ 2 P :=
    (hW.l2Integral u).toContinuousLinearMap.comp (indIocPredCLM ℱ P s u)
  have hinner_eq : ∀ f₁ f₂ : Lp ℝ 2 (ℱ.predictableMeasure P u),
      ⟪Mg (Iw f₁), Iw f₂⟫_ℝ = ⟪Mχ (indIocPredCLM ℱ P s u f₁), indIocPredCLM ℱ P s u f₂⟫_ℝ := by
    intro f₁ f₂
    let J₁ : Lp ℝ 2 (ℱ.predictableMeasure P u) →L[ℝ] ℝ := (innerSL ℝ (Mg (Iw f₁))).comp Iw
    let K₁ : Lp ℝ 2 (ℱ.predictableMeasure P u) →L[ℝ] ℝ :=
      (innerSL ℝ (Mχ (indIocPredCLM ℱ P s u f₁))).comp (indIocPredCLM ℱ P s u)
    suffices hJK : J₁ = K₁ from congrArg (fun T : _ →L[ℝ] ℝ ↦ T f₂) hJK
    apply ContinuousLinearMap.ext_indicatorConstLp_Ioc_prod_predictableMeasure u
    intro c d _ hdu B hB
    let r₂ := indicatorConstLp (μ := ℱ.predictableMeasure P u) 2
      (measurableSet_predictable_Ioc_prod c d hB) (measure_ne_top _ _) (1 : ℝ)
    simp only [J₁, K₁, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    change ⟪Mg (Iw f₁), Iw r₂⟫_ℝ = ⟪Mχ (indIocPredCLM ℱ P s u f₁), indIocPredCLM ℱ P s u r₂⟫_ℝ
    rw [inner_mulSampleCLM_left, inner_mulSampleCLM_left]
    nth_rw 1 [real_inner_comm]; nth_rw 2 [real_inner_comm]
    let J₂ : Lp ℝ 2 (ℱ.predictableMeasure P u) →L[ℝ] ℝ := (innerSL ℝ (Mg (Iw r₂))).comp Iw
    let K₂ : Lp ℝ 2 (ℱ.predictableMeasure P u) →L[ℝ] ℝ :=
      (innerSL ℝ (Mχ (indIocPredCLM ℱ P s u r₂))).comp (indIocPredCLM ℱ P s u)
    suffices hJK₂ : J₂ = K₂ by
      have hc := congrArg (fun T : _ →L[ℝ] ℝ ↦ T f₁) hJK₂
      simp only [J₂, K₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hc
      exact hc
    apply ContinuousLinearMap.ext_indicatorConstLp_Ioc_prod_predictableMeasure u
    intro a b _ hbu A hA
    let r₁ := indicatorConstLp (μ := ℱ.predictableMeasure P u) 2
      (measurableSet_predictable_Ioc_prod a b hA) (measure_ne_top _ _) (1 : ℝ)
    simp only [J₂, K₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    change ⟪Mg (Iw r₂), Iw r₁⟫_ℝ = ⟪Mχ (indIocPredCLM ℱ P s u r₂), indIocPredCLM ℱ P s u r₁⟫_ℝ
    nth_rw 1 [real_inner_comm]; nth_rw 2 [real_inner_comm]
    simp only [Iw, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    rw [indIocPredCLM_indicatorConstLp ℱ P hbu hA, indIocPredCLM_indicatorConstLp ℱ P hdu hB]
    let a' : ℝ≥0 := max a s
    let c' : ℝ≥0 := max c s
    have hA' : MeasurableSet[ℱ a'] A := ℱ.mono (le_max_left a s) _ hA
    have hB' : MeasurableSet[ℱ c'] B := ℱ.mono (le_max_left c s) _ hB
    by_cases ha'b : a' < b
    · by_cases hc'd : c' < d
      · have hL : ⟪hW.l2Integral u (indicatorConstLp 2 (measurableSet_predictable_Ioc_prod a' b hA')
              (measure_ne_top _ _) 1),
            Mg (hW.l2Integral u (indicatorConstLp 2 (measurableSet_predictable_Ioc_prod c' d hB')
              (measure_ne_top _ _) 1))⟫_ℝ =
            (∫ ω, (g ω * A.indicator (fun _ ↦ (1 : ℝ)) ω) *
                B.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) *
              (↑(min b d - max a' c') : ℝ) := by
          rw [L2.inner_def]
          have hcongr : (∫ ω, ⟪(hW.l2Integral u (indicatorConstLp 2
                (measurableSet_predictable_Ioc_prod a' b hA') (measure_ne_top _ _) 1)) ω,
              (Mg (hW.l2Integral u (indicatorConstLp 2
                (measurableSet_predictable_Ioc_prod c' d hB') (measure_ne_top _ _) 1))) ω⟫_ℝ ∂P) =
              ∫ ω, ((g ω * A.indicator (fun _ ↦ (1 : ℝ)) ω) * (W b ω - W a' ω)) *
                (B.indicator (fun _ ↦ (1 : ℝ)) ω * (W d ω - W c' ω)) ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [coeFn_mulSampleCLM (hg.mono (ℱ.le s)).aestronglyMeasurable hC hgC _,
              hW.coeFn_l2Integral_indicatorConstLp_Ioc_prod_of_le ha'b.le hbu hA' 1,
              hW.coeFn_l2Integral_indicatorConstLp_Ioc_prod_of_le hc'd.le hdu hB' 1]
              with ω h1 h2 h3
            rw [RCLike.inner_apply, conj_trivial, h1, h2, h3]; ring
          have hξ_sm : StronglyMeasurable[ℱ a']
              (fun ω ↦ g ω * A.indicator (fun _ ↦ (1 : ℝ)) ω) :=
            (hg.mono (ℱ.mono (le_max_right a s))).mul (stronglyMeasurable_const.indicator hA')
          have hη_sm : StronglyMeasurable[ℱ c'] (B.indicator (fun _ ↦ (1 : ℝ))) :=
            stronglyMeasurable_const.indicator hB'
          have hξ_lp : MemLp (fun ω ↦ g ω * A.indicator (fun _ ↦ (1 : ℝ)) ω) 2 P :=
            MemLp.of_bound (hξ_sm.mono (ℱ.le a')).aestronglyMeasurable C (ae_of_all P fun ω ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              by_cases hω : ω ∈ A
              · simp [hω, hgC ω]
              · simp [hω, hC])
          have hη_lp : MemLp (B.indicator (fun _ ↦ (1 : ℝ))) 2 P :=
            (memLp_const (1 : ℝ)).indicator (ℱ.le _ _ hB').nullMeasurableSet
          rw [hcongr, hW.integral_mul_sub_mul_mul_sub ha'b.le hc'd.le hξ_sm hη_sm hξ_lp hη_lp]
        have hR : ⟪indicatorConstLp 2 (measurableSet_predictable_Ioc_prod a' b hA')
              (measure_ne_top (ℱ.predictableMeasure P u) _) (1 : ℝ),
            Mχ (indicatorConstLp 2 (measurableSet_predictable_Ioc_prod c' d hB')
              (measure_ne_top _ _) 1)⟫_ℝ =
            (∫ ω, (g ω * A.indicator (fun _ ↦ (1 : ℝ)) ω) *
                B.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) *
              (↑(min b d - max a' c') : ℝ) := by
          rw [L2.inner_def]
          let h : Ω → ℝ := fun ω ↦
            (g ω * A.indicator (fun _ ↦ (1 : ℝ)) ω) * B.indicator (fun _ ↦ (1 : ℝ)) ω
          let p' : ℝ≥0 := max a' c'
          let q' : ℝ≥0 := min b d
          let rectI : Set (ℝ≥0 × Ω) := Set.Ioc p' q' ×ˢ (A ∩ B)
          have hAB' : MeasurableSet[ℱ p'] (A ∩ B) :=
            (ℱ.mono (le_max_left a' c') _ hA').inter (ℱ.mono (le_max_right a' c') _ hB')
          have hcongr : (∫ p, ⟪(indicatorConstLp 2 (measurableSet_predictable_Ioc_prod a' b hA')
                (measure_ne_top (ℱ.predictableMeasure P u) _) (1 : ℝ)) p,
              (Mχ (indicatorConstLp 2
                (measurableSet_predictable_Ioc_prod c' d hB') (measure_ne_top _ _) 1)) p⟫_ℝ
              ∂(ℱ.predictableMeasure P u)) =
              ∫ p, χ p * rectI.indicator (fun _ ↦ (1 : ℝ)) p ∂(ℱ.predictableMeasure P u) := by
            refine integral_congr_ae ?_
            filter_upwards [coeFn_mulSampleCLM hχ_sm.aestronglyMeasurable hC hχ_bdd _,
              indicatorConstLp_coeFn (p := 2) (μ := ℱ.predictableMeasure P u)
                (hs := measurableSet_predictable_Ioc_prod a' b hA') (hμs := measure_ne_top _ _)
                (c := (1 : ℝ)),
              indicatorConstLp_coeFn (p := 2) (μ := ℱ.predictableMeasure P u)
                (hs := measurableSet_predictable_Ioc_prod c' d hB') (hμs := measure_ne_top _ _)
                (c := (1 : ℝ))] with p h1 h2 h3
            rw [RCLike.inner_apply, conj_trivial, h1, h2, h3]
            have hmem : p ∈ rectI ↔
                p.1 ∈ Set.Ioc a' b ∧ p.1 ∈ Set.Ioc c' d ∧ p.2 ∈ A ∧ p.2 ∈ B := by
              simp only [rectI, p', q', Set.mem_prod, Set.mem_Ioc, Set.mem_inter_iff,
                max_lt_iff, le_min_iff]
              tauto
            by_cases hp : p ∈ rectI
            · obtain ⟨hp1, hp2, hpA, hpB⟩ := hmem.mp hp
              simp [hp, hp1, hp2, hpA, hpB]
            · rw [Set.indicator_of_notMem hp, mul_zero]
              by_cases hp1 : p.1 ∈ Set.Ioc a' b <;> by_cases hp2 : p.1 ∈ Set.Ioc c' d <;>
                by_cases hpA : p.2 ∈ A <;> by_cases hpB : p.2 ∈ B
              · exact absurd (hmem.mpr ⟨hp1, hp2, hpA, hpB⟩) hp
              all_goals simp [hp1, hp2, hpA, hpB]
          have hsm : StronglyMeasurable[ℱ.predictable]
              (fun p ↦ χ p * rectI.indicator (fun _ ↦ (1 : ℝ)) p) :=
            hχ_sm.mul (stronglyMeasurable_const.indicator
              (measurableSet_predictable_Ioc_prod p' q' hAB'))
          have hcongr_prod : (fun p : ℝ≥0 × Ω ↦ χ p * rectI.indicator (fun _ ↦ (1 : ℝ)) p) =
              fun p ↦ (Set.Ioc p' q').indicator (fun _ ↦ (1 : ℝ)) p.1 * h p.2 := by
            ext ⟨r, ω⟩
            by_cases hr : r ∈ Set.Ioc p' q'
            · have hru : (r, ω) ∈ Set.Ioc s u ×ˢ (Set.univ : Set Ω) :=
                ⟨⟨(le_max_right a s |>.trans (le_max_left a' c')).trans_lt hr.1,
                  hr.2.trans ((min_le_left b d).trans hbu)⟩, Set.mem_univ ω⟩
              by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;>
                simp [χ, rectI, h, hr, hru, hωA, hωB]
            · simp [rectI, hr]
          rw [hcongr, ℱ.integral_predictableMeasure P hsm u, hcongr_prod,
            MeasureTheory.integral_prod_mul (μ := timeMeasure u) (ν := P), mul_comm]
          congr 1
          rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
            measureReal_def, timeMeasure_Ioc, min_eq_left ((min_le_left b d).trans hbu),
            ENNReal.toReal_ofReal']
          dsimp only [p', q']
          simp [NNReal.coe_sub_def]
        rw [hL, hR]
      · have hempty : Set.Ioc c' d ×ˢ B = ∅ := by simp [Set.Ioc_eq_empty hc'd]
        have hz : indicatorConstLp (μ := ℱ.predictableMeasure P u) 2
            (measurableSet_predictable_Ioc_prod c' d hB') (measure_ne_top _ _) (1 : ℝ) = 0 := by
          simp [hempty]
        simp only [hz, map_zero, inner_zero_right]
    · have hempty : Set.Ioc a' b ×ˢ A = ∅ := by simp [Set.Ioc_eq_empty ha'b]
      have hz : indicatorConstLp (μ := ℱ.predictableMeasure P u) 2
          (measurableSet_predictable_Ioc_prod a' b hA') (measure_ne_top _ _) (1 : ℝ) = 0 := by
        simp [hempty]
      simp only [hz, map_zero, inner_zero_left]
  have hspec := hinner_eq (itoIocPred hH₁ s t u) (itoIocPred hH₂ s t u)
  simp only [Iw, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    indIocPredCLM_itoIocPred hH₁ htu, indIocPredCLM_itoIocPred hH₂ htu] at hspec
  have hLHS : (∫ ω, g ω * (hW.l2Integral u (itoIocPred hH₁ s t u)) ω *
        (hW.l2Integral u (itoIocPred hH₂ s t u)) ω ∂P) =
      ⟪Mg (hW.l2Integral u (itoIocPred hH₁ s t u)),
        hW.l2Integral u (itoIocPred hH₂ s t u)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulSampleCLM (hg.mono (ℱ.le s)).aestronglyMeasurable hC hgC
      (hW.l2Integral u (itoIocPred hH₁ s t u))] with ω hω
    rw [RCLike.inner_apply, conj_trivial, hω]; ring
  have hRHS : ⟪Mχ (itoIocPred hH₁ s t u), itoIocPred hH₂ s t u⟫_ℝ =
      ∫ p, (Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator
        (Function.uncurry fun r ω ↦ g ω * (H₁ r ω * H₂ r ω)) p ∂(ℱ.predictableMeasure P u) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulSampleCLM hχ_sm.aestronglyMeasurable hC hχ_bdd (itoIocPred hH₁ s t u),
      coeFn_itoIocPred hH₁ s t u, coeFn_itoIocPred hH₂ s t u] with p h1 h2 h3
    rw [RCLike.inner_apply, conj_trivial, h1, h2, h3]
    rcases p with ⟨r, ω⟩
    by_cases hp : r ∈ Set.Ioc s t
    · have hpu : (r, ω) ∈ Set.Ioc s u ×ˢ (Set.univ : Set Ω) :=
        ⟨⟨hp.1, hp.2.trans htu⟩, Set.mem_univ ω⟩
      have hpt : (r, ω) ∈ Set.Ioc s t ×ˢ (Set.univ : Set Ω) := ⟨hp, Set.mem_univ ω⟩
      simp only [χ, Set.indicator_of_mem hpu, Set.indicator_of_mem hpt, Function.uncurry_apply_pair]
      ring
    · have hpt : (r, ω) ∉ Set.Ioc s t ×ˢ (Set.univ : Set Ω) := fun h ↦ hp h.1
      simp only [Set.indicator_of_notMem hpt, mul_zero]
  rw [hLHS, hspec, hRHS]
  have hsm_ind : StronglyMeasurable[ℱ.predictable]
      ((Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator
        (Function.uncurry fun r ω ↦ g ω * (H₁ r ω * H₂ r ω))) := by
    have hEq : (Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator
          (Function.uncurry fun r ω ↦ g ω * (H₁ r ω * H₂ r ω)) =
        fun q ↦ χ q * (Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator
          (Function.uncurry fun r ω ↦ H₁ r ω * H₂ r ω) q := by
      ext ⟨r, ω⟩
      by_cases hr : r ∈ Set.Ioc s t
      · have hru : (r, ω) ∈ Set.Ioc s u ×ˢ (Set.univ : Set Ω) :=
          ⟨⟨hr.1, hr.2.trans htu⟩, Set.mem_univ ω⟩
        have hrt : (r, ω) ∈ Set.Ioc s t ×ˢ (Set.univ : Set Ω) := ⟨hr, Set.mem_univ ω⟩
        simp only [χ, Set.indicator_of_mem hru, Set.indicator_of_mem hrt,
          Function.uncurry_apply_pair]
      · have hrt : (r, ω) ∉ Set.Ioc s t ×ˢ (Set.univ : Set Ω) := fun h ↦ hr h.1
        simp only [Set.indicator_of_notMem hrt, mul_zero]
    rw [hEq]
    exact hχ_sm.mul ((hH₁.isStronglyPredictable.mul hH₂.isStronglyPredictable).indicator
      (measurableSet_predictable_Ioc_prod s t MeasurableSet.univ))
  have hint_prod : Integrable
      ((Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator
        (Function.uncurry fun r ω ↦ g ω * (H₁ r ω * H₂ r ω)))
      ((timeMeasure u).prod P) := by
    have hm1 : MemLp (Function.uncurry H₁) 2 ((timeMeasure u).prod P) := by
      simpa only [timeMeasure_def, NNReal.comap_volume_restrict_Ioc] using hH₁.memLp u
    have hm2 : MemLp (Function.uncurry H₂) 2 ((timeMeasure u).prod P) := by
      simpa only [timeMeasure_def, NNReal.comap_volume_restrict_Ioc] using hH₂.memLp u
    refine ((hm1.integrable_mul hm2).const_mul C).mono
      (hsm_ind.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
    filter_upwards with q
    rcases q with ⟨r, ω⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [Pi.mul_apply, Function.uncurry_apply_pair, abs_mul, abs_of_nonneg hC]
    by_cases hqt : r ∈ Set.Ioc s t
    · have hqrt : (r, ω) ∈ Set.Ioc s t ×ˢ (Set.univ : Set Ω) := ⟨hqt, Set.mem_univ ω⟩
      simp only [Set.indicator_of_mem hqrt, Function.uncurry_apply_pair, abs_mul]
      exact mul_le_mul_of_nonneg_right (hgC ω) (by positivity)
    · have hqrt : (r, ω) ∉ Set.Ioc s t ×ˢ (Set.univ : Set Ω) := fun h ↦ hqt h.1
      simp only [Set.indicator_of_notMem hqrt, abs_zero]
      positivity
  exact integral_predictable_Ioc_prod_eq ℱ P htu hsm_ind hint_prod

lemma integral_mul_l2Integral_mul_l2Integral_ne_eq_zero {w : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin w → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin w, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      iIndepFun (fun k ω ↦ W k t ω - W k s ω) P ∧
      Indep (MeasurableSpace.comap (fun ω k ↦ W k t ω - W k s ω) inferInstance) (ℱ s) P)
    {k₁ k₂ : Fin w} (hne : k₁ ≠ k₂) {H₁ H₂ : ℝ≥0 → Ω → ℝ}
    (hH₁ : BrownianIntegrable ℱ P H₁) (hH₂ : BrownianIntegrable ℱ P H₂)
    {s t u : ℝ≥0} (htu : t ≤ u)
    {g : Ω → ℝ} (hg : StronglyMeasurable[ℱ s] g) {C : ℝ} (hC : 0 ≤ C) (hgC : ∀ ω, |g ω| ≤ C) :
    ∫ ω, g ω * ((hW k₁).l2Integral u (itoIocPred hH₁ s t u)) ω *
        ((hW k₂).l2Integral u (itoIocPred hH₂ s t u)) ω ∂P = 0 := by
  let := (hW k₁).toIsPreBrownianReal.hasLaw_eval 0 |>.isProbabilityMeasure
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let Mg : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
    mulSampleCLM P g (hg.mono (ℱ.le s)).aestronglyMeasurable hC hgC
  let I₁ : Lp ℝ 2 (ℱ.predictableMeasure P u) →L[ℝ] Lp ℝ 2 P :=
    (hW k₁).l2Integral u |>.toContinuousLinearMap.comp (indIocPredCLM ℱ P s u)
  let I₂ : Lp ℝ 2 (ℱ.predictableMeasure P u) →L[ℝ] Lp ℝ 2 P :=
    (hW k₂).l2Integral u |>.toContinuousLinearMap.comp (indIocPredCLM ℱ P s u)
  have hzero : ∀ f₁ f₂ : Lp ℝ 2 (ℱ.predictableMeasure P u), ⟪Mg (I₁ f₁), I₂ f₂⟫_ℝ = 0 := by
    intro f₁ f₂
    let J₁ : Lp ℝ 2 (ℱ.predictableMeasure P u) →L[ℝ] ℝ := (innerSL ℝ (Mg (I₁ f₁))).comp I₂
    suffices hJ₁ : J₁ = 0 from congrArg (fun T : _ →L[ℝ] ℝ ↦ T f₂) hJ₁
    apply ContinuousLinearMap.ext_indicatorConstLp_Ioc_prod_predictableMeasure u
    intro c d _ hdu B hB
    let r₂ := indicatorConstLp (μ := ℱ.predictableMeasure P u) 2
      (measurableSet_predictable_Ioc_prod c d hB) (measure_ne_top _ _) (1 : ℝ)
    simp only [J₁, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply]
    change ⟪Mg (I₁ f₁), I₂ r₂⟫_ℝ = 0
    rw [inner_mulSampleCLM_left, real_inner_comm]
    let J₂ : Lp ℝ 2 (ℱ.predictableMeasure P u) →L[ℝ] ℝ := (innerSL ℝ (Mg (I₂ r₂))).comp I₁
    suffices hJ₂ : J₂ = 0 by
      have hc := congrArg (fun T : _ →L[ℝ] ℝ ↦ T f₁) hJ₂
      simpa only [J₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        zero_apply] using hc
    apply ContinuousLinearMap.ext_indicatorConstLp_Ioc_prod_predictableMeasure u
    intro a b _ hbu A hA
    simp only [J₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply,
      I₁, I₂, LinearIsometry.coe_toContinuousLinearMap]
    rw [indIocPredCLM_indicatorConstLp ℱ P hbu hA, indIocPredCLM_indicatorConstLp ℱ P hdu hB]
    let a' : ℝ≥0 := max a s
    let c' : ℝ≥0 := max c s
    have hA' : MeasurableSet[ℱ a'] A := ℱ.mono (le_max_left a s) _ hA
    have hB' : MeasurableSet[ℱ c'] B := ℱ.mono (le_max_left c s) _ hB
    by_cases ha'b : a' < b
    · by_cases hc'd : c' < d
      · rw [L2.inner_def]
        have hcongr : (∫ ω, ⟪(Mg ((hW k₂).l2Integral u (indicatorConstLp 2
              (measurableSet_predictable_Ioc_prod c' d hB') (measure_ne_top _ _) 1))) ω,
            ((hW k₁).l2Integral u (indicatorConstLp 2
              (measurableSet_predictable_Ioc_prod a' b hA') (measure_ne_top _ _) 1)) ω⟫_ℝ ∂P) =
            ∫ ω, (g ω * A.indicator (fun _ ↦ (1 : ℝ)) ω * (W k₁ b ω - W k₁ a' ω)) *
              (B.indicator (fun _ ↦ (1 : ℝ)) ω * (W k₂ d ω - W k₂ c' ω)) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [coeFn_mulSampleCLM (hg.mono (ℱ.le s)).aestronglyMeasurable hC hgC _,
            (hW k₁).coeFn_l2Integral_indicatorConstLp_Ioc_prod_of_le ha'b.le hbu hA' 1,
            (hW k₂).coeFn_l2Integral_indicatorConstLp_Ioc_prod_of_le hc'd.le hdu hB' 1]
            with ω h1 h2 h3
          rw [RCLike.inner_apply, conj_trivial, h1, h2, h3]; ring
        rw [hcongr]
        let gA : Ω → ℝ := fun ω ↦ g ω * A.indicator (fun _ ↦ (1 : ℝ)) ω
        let gB : Ω → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
        have hgA_m : StronglyMeasurable[ℱ a'] gA :=
          (hg.mono (ℱ.mono (le_max_right a s))).mul (stronglyMeasurable_const.indicator hA')
        have hgB_m : StronglyMeasurable[ℱ c'] gB := stronglyMeasurable_const.indicator hB'
        by_cases hbc : b ≤ c'
        · have hknown : StronglyMeasurable[ℱ c']
              (fun ω ↦ (gA ω * (W k₁ b ω - W k₁ a' ω)) * gB ω) :=
            ((hgA_m.mono (ℱ.mono (ha'b.le.trans hbc))).mul
              (((hW k₁).adapted.stronglyAdapted.stronglyMeasurable_le hbc).sub
                ((hW k₁).adapted.stronglyAdapted.stronglyMeasurable_le
                  (ha'b.le.trans hbc)))).mul hgB_m
          have hEq : (fun ω ↦ (g ω * A.indicator (fun _ ↦ (1 : ℝ)) ω * (W k₁ b ω - W k₁ a' ω)) *
                (B.indicator (fun _ ↦ (1 : ℝ)) ω * (W k₂ d ω - W k₂ c' ω))) =
              fun ω ↦ ((gA ω * (W k₁ b ω - W k₁ a' ω)) * gB ω) * (W k₂ d ω - W k₂ c' ω) := by
            funext ω; dsimp only [gA, gB]; ring
          rw [hEq]
          exact (hW k₂).integral_mul_sub_eq_zero hc'd.le hknown
        · by_cases hda : d ≤ a'
          · have hknown : StronglyMeasurable[ℱ a']
                (fun ω ↦ (gB ω * (W k₂ d ω - W k₂ c' ω)) * gA ω) :=
              ((hgB_m.mono (ℱ.mono (hc'd.le.trans hda))).mul
                (((hW k₂).adapted.stronglyAdapted.stronglyMeasurable_le hda).sub
                  ((hW k₂).adapted.stronglyAdapted.stronglyMeasurable_le
                    (hc'd.le.trans hda)))).mul hgA_m
            have hEq : (fun ω ↦ (g ω * A.indicator (fun _ ↦ (1 : ℝ)) ω * (W k₁ b ω - W k₁ a' ω)) *
                  (B.indicator (fun _ ↦ (1 : ℝ)) ω * (W k₂ d ω - W k₂ c' ω))) =
                fun ω ↦ ((gB ω * (W k₂ d ω - W k₂ c' ω)) * gA ω) * (W k₁ b ω - W k₁ a' ω) := by
              funext ω; dsimp only [gA, gB]; ring
            rw [hEq]
            exact (hW k₁).integral_mul_sub_eq_zero ha'b.le hknown
          · have hcb : c' < b := lt_of_not_ge hbc
            have had : a' < d := lt_of_not_ge hda
            let p : ℝ≥0 := max a' c'
            let q : ℝ≥0 := min b d
            have hpq : p ≤ q := le_min (max_le ha'b.le hcb.le) (max_le had.le hc'd.le)
            have hap : a' ≤ p := le_max_left a' c'
            have hcp : c' ≤ p := le_max_right a' c'
            have hqb : q ≤ b := min_le_left b d
            have hqd : q ≤ d := min_le_right b d
            have hgA_2 : MemLp gA 2 P :=
              MemLp.of_bound (hgA_m.mono (ℱ.le a')).aestronglyMeasurable C (ae_of_all P fun ω ↦ by
                rw [Real.norm_eq_abs]
                by_cases hω : ω ∈ A
                · simp [gA, hω, hgC ω]
                · simp [gA, hω, hC])
            have hgB_2 : MemLp gB 2 P :=
              (memLp_const (1 : ℝ)).indicator (ℱ.le _ _ hB').nullMeasurableSet
            have hm1a := (hW k₁).memLp_mul_sub hap hgA_m hgA_2
            have hm1b := (hW k₁).memLp_mul_sub hpq (hgA_m.mono (ℱ.mono hap)) hgA_2
            have hm1c := (hW k₁).memLp_mul_sub hqb (hgA_m.mono (ℱ.mono (hap.trans hpq))) hgA_2
            have hm2a := (hW k₂).memLp_mul_sub hc'd.le hgB_m hgB_2
            have hm2b := (hW k₂).memLp_mul_sub hcp hgB_m hgB_2
            have hm2c := (hW k₂).memLp_mul_sub hpq (hgB_m.mono (ℱ.mono hcp)) hgB_2
            have hm2d := (hW k₂).memLp_mul_sub hqd (hgB_m.mono (ℱ.mono (hcp.trans hpq))) hgB_2
            let t1 : Ω → ℝ := (fun ω ↦ gA ω * (W k₁ p ω - W k₁ a' ω)) *
              fun ω ↦ gB ω * (W k₂ d ω - W k₂ c' ω)
            let t2 : Ω → ℝ := (fun ω ↦ gA ω * (W k₁ q ω - W k₁ p ω)) *
              fun ω ↦ gB ω * (W k₂ p ω - W k₂ c' ω)
            let t3 : Ω → ℝ := (fun ω ↦ gA ω * (W k₁ q ω - W k₁ p ω)) *
              fun ω ↦ gB ω * (W k₂ q ω - W k₂ p ω)
            let t4 : Ω → ℝ := (fun ω ↦ gA ω * (W k₁ q ω - W k₁ p ω)) *
              fun ω ↦ gB ω * (W k₂ d ω - W k₂ q ω)
            let t5 : Ω → ℝ := (fun ω ↦ gA ω * (W k₁ b ω - W k₁ q ω)) *
              fun ω ↦ gB ω * (W k₂ d ω - W k₂ c' ω)
            have hi1 : Integrable t1 P := hm1a.integrable_mul hm2a
            have hi2 : Integrable t2 P := hm1b.integrable_mul hm2b
            have hi3 : Integrable t3 P := hm1b.integrable_mul hm2c
            have hi4 : Integrable t4 P := hm1b.integrable_mul hm2d
            have hi5 : Integrable t5 P := hm1c.integrable_mul hm2a
            have hsplit : (fun ω ↦ (g ω * A.indicator (fun _ ↦ (1 : ℝ)) ω * (W k₁ b ω -
              W k₁ a' ω)) *
                  (B.indicator (fun _ ↦ (1 : ℝ)) ω * (W k₂ d ω - W k₂ c' ω))) =
                t1 + t2 + t3 + t4 + t5 := by
              funext ω; simp only [t1, t2, t3, t4, t5, gA, gB, Pi.add_apply, Pi.mul_apply]; ring
            have hz1 : ∫ ω, t1 ω ∂P = 0 := by
              by_cases hac : a' ≤ c'
              · have hpc : p = c' := max_eq_right hac
                have hknown : StronglyMeasurable[ℱ c']
                    (fun ω ↦ (gA ω * (W k₁ p ω - W k₁ a' ω)) * gB ω) :=
                  ((hgA_m.mono (ℱ.mono hac)).mul
                    (((hW k₁).adapted.stronglyAdapted.stronglyMeasurable_le (le_of_eq hpc)).sub
                      ((hW k₁).adapted.stronglyAdapted.stronglyMeasurable_le hac))).mul hgB_m
                have hEq : t1 = fun ω ↦
                    ((gA ω * (W k₁ p ω - W k₁ a' ω)) * gB ω) * (W k₂ d ω - W k₂ c' ω) := by
                  funext ω; simp only [t1, Pi.mul_apply]; ring
                rw [hEq]
                exact (hW k₂).integral_mul_sub_eq_zero hc'd.le hknown
              · have hpa : p = a' := max_eq_left (le_of_not_ge hac)
                simp [t1, hpa]
            have hz2 : ∫ ω, t2 ω ∂P = 0 := by
              have hknown : StronglyMeasurable[ℱ p]
                  (fun ω ↦ gA ω * (gB ω * (W k₂ p ω - W k₂ c' ω))) :=
                (hgA_m.mono (ℱ.mono hap)).mul ((hgB_m.mono (ℱ.mono hcp)).mul
                  (((hW k₂).adapted.stronglyAdapted p).sub
                    ((hW k₂).adapted.stronglyAdapted.stronglyMeasurable_le hcp)))
              have hEq : t2 = fun ω ↦
                  (gA ω * (gB ω * (W k₂ p ω - W k₂ c' ω))) * (W k₁ q ω - W k₁ p ω) := by
                funext ω; simp only [t2, Pi.mul_apply]; ring
              rw [hEq]
              exact (hW k₁).integral_mul_sub_eq_zero hpq hknown
            have hz4 : ∫ ω, t4 ω ∂P = 0 := by
              have hknown : StronglyMeasurable[ℱ q]
                  (fun ω ↦ (gA ω * (W k₁ q ω - W k₁ p ω)) * gB ω) :=
                ((hgA_m.mono (ℱ.mono (hap.trans hpq))).mul
                  (((hW k₁).adapted.stronglyAdapted q).sub
                    ((hW k₁).adapted.stronglyAdapted.stronglyMeasurable_le hpq))).mul
                  (hgB_m.mono (ℱ.mono (hcp.trans hpq)))
              have hEq : t4 = fun ω ↦
                  ((gA ω * (W k₁ q ω - W k₁ p ω)) * gB ω) * (W k₂ d ω - W k₂ q ω) := by
                funext ω; simp only [t4, Pi.mul_apply]; ring
              rw [hEq]
              exact (hW k₂).integral_mul_sub_eq_zero hqd hknown
            have hz5 : ∫ ω, t5 ω ∂P = 0 := by
              by_cases hbd : b ≤ d
              · have hqb' : q = b := min_eq_left hbd
                simp [t5, hqb']
              · have hqd' : q = d := min_eq_right (le_of_not_ge hbd)
                have hknown : StronglyMeasurable[ℱ d]
                    (fun ω ↦ gA ω * (gB ω * (W k₂ d ω - W k₂ c' ω))) :=
                  (hgA_m.mono (ℱ.mono had.le)).mul ((hgB_m.mono (ℱ.mono hc'd.le)).mul
                    (((hW k₂).adapted.stronglyAdapted d).sub
                      ((hW k₂).adapted.stronglyAdapted.stronglyMeasurable_le hc'd.le)))
                have hEq : t5 = fun ω ↦
                    (gA ω * (gB ω * (W k₂ d ω - W k₂ c' ω))) * (W k₁ b ω - W k₁ q ω) := by
                  funext ω; simp only [t5, Pi.mul_apply]; ring
                rw [hEq]
                exact (hW k₁).integral_mul_sub_eq_zero hqb
                  (hknown.mono (ℱ.mono (le_of_eq hqd'.symm)))
            have hz3 : ∫ ω, t3 ω ∂P = 0 := by
              let h : Ω → ℝ := fun ω ↦ gA ω * gB ω
              have hh_m : StronglyMeasurable[ℱ p] h :=
                (hgA_m.mono (ℱ.mono hap)).mul (hgB_m.mono (ℱ.mono hcp))
              have hind_p : IndepFun h (fun ω k ↦ W k q ω - W k p ω) P :=
                (IndepFun_iff_Indep _ _ _).2
                  (indep_of_indep_of_le_left (hW_indep hpq).2.symm hh_m.measurable.comap_le)
              have hind_prod : IndepFun h
                  (fun ω ↦ (W k₁ q ω - W k₁ p ω) * (W k₂ q ω - W k₂ p ω)) P :=
                hind_p.comp measurable_id ((measurable_pi_apply k₁).mul (measurable_pi_apply k₂))
              have hind_kk : IndepFun (fun ω ↦ W k₁ q ω - W k₁ p ω)
                  (fun ω ↦ W k₂ q ω - W k₂ p ω) P := (hW_indep hpq).1.indepFun hne
              have hmW1 : AEStronglyMeasurable (fun ω ↦ W k₁ q ω - W k₁ p ω) P :=
                ((hW k₁).adapted.measurable.sub (hW k₁).adapted.measurable).aestronglyMeasurable
              have hmW2 : AEStronglyMeasurable (fun ω ↦ W k₂ q ω - W k₂ p ω) P :=
                ((hW k₂).adapted.measurable.sub (hW k₂).adapted.measurable).aestronglyMeasurable
              have hmean1 : ∫ ω, W k₁ q ω - W k₁ p ω ∂P = 0 := by
                simpa only [one_mul] using (hW k₁).integral_mul_sub_eq_zero hpq
                  (stronglyMeasurable_const : StronglyMeasurable[ℱ p] (fun _ ↦ (1 : ℝ)))
              have hEq : t3 = fun ω ↦ h ω * ((W k₁ q ω - W k₁ p ω) * (W k₂ q ω - W k₂ p ω)) := by
                funext ω; simp only [t3, Pi.mul_apply]; ring
              rw [hEq, hind_prod.integral_fun_mul_eq_mul_integral
                  (hh_m.mono (ℱ.le p)).aestronglyMeasurable (hmW1.mul hmW2),
                hind_kk.integral_fun_mul_eq_mul_integral hmW1 hmW2, hmean1, zero_mul, mul_zero]
            have hadd (f g : Ω → ℝ) (hf : Integrable f P) (hg : Integrable g P)
                (h0f : ∫ ω, f ω ∂P = 0) (h0g : ∫ ω, g ω ∂P = 0) :
                Integrable (f + g) P ∧ ∫ ω, (f + g) ω ∂P = 0 :=
              ⟨hf.add hg, by simp only [Pi.add_apply, integral_add hf hg, h0f, h0g, add_zero]⟩
            have s12 := hadd t1 t2 hi1 hi2 hz1 hz2
            have s123 := hadd (t1 + t2) t3 s12.1 hi3 s12.2 hz3
            have s1234 := hadd (t1 + t2 + t3) t4 s123.1 hi4 s123.2 hz4
            have s12345 := hadd (t1 + t2 + t3 + t4) t5 s1234.1 hi5 s1234.2 hz5
            rw [hsplit]
            exact s12345.2
      · have hempty : Set.Ioc c' d ×ˢ B = ∅ := by simp [Set.Ioc_eq_empty hc'd]
        have hz : indicatorConstLp (μ := ℱ.predictableMeasure P u) 2
            (measurableSet_predictable_Ioc_prod c' d hB') (measure_ne_top _ _) (1 : ℝ) = 0 := by
          simp [hempty]
        rw [hz, map_zero, map_zero, inner_zero_left]
    · have hempty : Set.Ioc a' b ×ˢ A = ∅ := by simp [Set.Ioc_eq_empty ha'b]
      have hz : indicatorConstLp (μ := ℱ.predictableMeasure P u) 2
          (measurableSet_predictable_Ioc_prod a' b hA') (measure_ne_top _ _) (1 : ℝ) = 0 := by
        simp [hempty]
      rw [hz, map_zero, inner_zero_right]
  have hL : (∫ ω, g ω * ((hW k₁).l2Integral u (itoIocPred hH₁ s t u)) ω *
        ((hW k₂).l2Integral u (itoIocPred hH₂ s t u)) ω ∂P) =
      ⟪Mg (I₁ (itoIocPred hH₁ s t u)), I₂ (itoIocPred hH₂ s t u)⟫_ℝ := by
    simp only [I₁, I₂, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      indIocPredCLM_itoIocPred hH₁ htu, indIocPredCLM_itoIocPred hH₂ htu, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulSampleCLM (hg.mono (ℱ.le s)).aestronglyMeasurable hC hgC
      ((hW k₁).l2Integral u (itoIocPred hH₁ s t u))] with ω hω
    rw [RCLike.inner_apply, conj_trivial, hω]; ring
  rw [hL, hzero]

private lemma sum_integral_sq_l2Integral_indIoc2CLM_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (u : ℝ≥0) (N : ℕ) {τ : ℕ → ℝ≥0} (hτ : Monotone τ)
    (f : Lp ℝ 2 (ℱ.predictableMeasure P u)) :
    ∑ i ∈ Finset.range N,
        ∫ ω, ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u f)) ω) ^ 2 ∂P ≤
      ‖f‖ ^ 2 := by
  have heach : ∀ i : ℕ,
      ∫ ω, ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u f)) ω) ^ 2 ∂P =
        ∫ p, (Set.Ioc (τ i) (τ (i + 1)) ×ˢ (Set.univ : Set Ω)).indicator (fun q ↦ (f q) ^ 2) p
          ∂(ℱ.predictableMeasure P u) := fun i ↦ by
    have hin := (hW.l2Integral u).inner_map_map
      (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u f) (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u f)
    rw [L2.inner_def, L2.inner_def] at hin
    have hL : (∫ ω, ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u f)) ω) ^ 2 ∂P) =
        ∫ p, (⇑(indIoc2CLM ℱ P (τ i) (τ (i + 1)) u f) p) ^ 2 ∂(ℱ.predictableMeasure P u) := by
      simpa only [RCLike.inner_apply, conj_trivial, ← sq] using hin
    rw [hL]
    refine integral_congr_ae (coeFn_indIoc2CLM ℱ P (τ i) (τ (i + 1)) u f |>.mono fun p hp ↦ ?_)
    dsimp only; rw [hp]
    by_cases hp' : p ∈ Set.Ioc (τ i) (τ (i + 1)) ×ˢ (Set.univ : Set Ω) <;> simp [hp']
  have hint_i : ∀ i : ℕ, Integrable (fun p ↦
      (Set.Ioc (τ i) (τ (i + 1)) ×ˢ (Set.univ : Set Ω)).indicator (fun q ↦ (f q) ^ 2) p)
      (ℱ.predictableMeasure P u) := fun i ↦ by
    refine (Lp.memLp f).integrable_sq.mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · exact ((Lp.memLp (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u f)).integrable_sq.congr
        (coeFn_indIoc2CLM ℱ P (τ i) (τ (i + 1)) u f |>.mono fun p hp ↦ by
          dsimp only; rw [hp]; by_cases h : p ∈ Set.Ioc (τ i) (τ (i + 1)) ×ˢ Set.univ <;>
            simp [h])).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      by_cases h : p ∈ Set.Ioc (τ i) (τ (i + 1)) ×ˢ (Set.univ : Set Ω) <;> simp [h, sq_nonneg]
  simp_rw [heach]; rw [← integral_finsetSum _ fun i _ ↦ hint_i i]
  have hnorm_f : ‖f‖ ^ 2 = ∫ p, (f p) ^ 2 ∂(ℱ.predictableMeasure P u) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, ← sq]
  rw [hnorm_f]
  refine integral_mono (integrable_finsetSum _ fun i _ ↦ hint_i i) (Lp.memLp f).integrable_sq
    fun p ↦ ?_
  by_cases hp : ∃ i ∈ Finset.range N, p.1 ∈ Set.Ioc (τ i) (τ (i + 1))
  · obtain ⟨i₀, hi₀, hpi₀⟩ := hp
    rw [Finset.sum_eq_single i₀]
    · simp [hpi₀]
    · intro j _ hne
      have hdisj : p.1 ∉ Set.Ioc (τ j) (τ (j + 1)) := fun hpj ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hpj.2.trans (hτ (Nat.succ_le_of_lt hlt))).not_gt hpi₀.1
        · exact (hpi₀.2.trans (hτ (Nat.succ_le_of_lt hgt))).not_gt hpj.1
      simp [hdisj]
    · intro habs; exact absurd hi₀ habs
  · push Not at hp
    rw [Finset.sum_eq_zero fun i hi ↦ by
      have hnot : p ∉ Set.Ioc (τ i) (τ (i + 1)) ×ˢ (Set.univ : Set Ω) := fun h ↦ hp i hi h.1
      simp [hnot]]
    exact sq_nonneg _

lemma sum_integral_sq_l2Integral_itoIocPred_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    (u : ℝ≥0) (N : ℕ) {τ : ℕ → ℝ≥0} (hτ : Monotone τ) :
    ∑ i ∈ Finset.range N,
        ∫ ω, ((hW.l2Integral u (itoIocPred hH (τ i) (τ (i + 1)) u)) ω) ^ 2 ∂P ≤
      ‖itoIntegrandLp hH u‖ ^ 2 := by
  let := hW.toIsPreBrownianReal.hasLaw_eval 0 |>.isProbabilityMeasure
  simpa only [indIoc2CLM_itoIntegrandLp] using
    sum_integral_sq_l2Integral_indIoc2CLM_le hW u N hτ (itoIntegrandLp hH u)

private lemma integral_sq_sum_sq_brownian_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (N : ℕ) {t' : ℕ → ℝ≥0} (ht' : Monotone t') :
    Integrable (fun ω ↦ (∑ i ∈ Finset.range N, (W (t' (i + 1)) ω - W (t' i) ω) ^ 2) ^ 2) P ∧
      ∫ ω, (∑ i ∈ Finset.range N, (W (t' (i + 1)) ω - W (t' i) ω) ^ 2) ^ 2 ∂P ≤
        3 * ((t' N : ℝ) - t' 0) ^ 2 := by
  let := hW.toIsPreBrownianReal.hasLaw_eval 0 |>.isProbabilityMeasure
  let Z : ℕ → Ω → ℝ := fun i ω ↦ (W (t' (i + 1)) ω - W (t' i) ω) ^ 2
  have hZ : ∀ i : ℕ, MemLp (Z i) 2 P := fun i ↦
    hW.toIsPreBrownianReal.memLp_sq_sub (t' (i + 1)) (t' i)
  refine ⟨(memLp_finsetSum (Finset.range N) fun i _ ↦ hZ i).integrable_sq, ?_⟩
  have hpair_int : ∀ i j : ℕ, Integrable (fun ω ↦ Z i ω * Z j ω) P := fun i j ↦
    (hZ i).integrable_mul (hZ j)
  have hlt_le : ∀ i j : ℕ, i < j → ∫ ω, Z i ω * Z j ω ∂P ≤
      3 * ((t' (i + 1) : ℝ) - t' i) * ((t' (j + 1) : ℝ) - t' j) := fun i j hij ↦ by
    have hi1j : t' (i + 1) ≤ t' j := ht' (Nat.succ_le_of_lt hij)
    have hij' : t' i ≤ t' j := ht' ((Nat.le_succ i).trans (Nat.succ_le_of_lt hij))
    have hjj : t' j ≤ t' (j + 1) := ht' (Nat.le_succ j)
    have hii : t' i ≤ t' (i + 1) := ht' (Nat.le_succ i)
    have hZi_m : Measurable[ℱ (t' j)] (Z i) :=
      (((hW.adapted (t' (i + 1))).mono (ℱ.mono hi1j) le_rfl).sub
        ((hW.adapted (t' i)).mono (ℱ.mono hij') le_rfl)).pow_const 2
    have hind : IndepFun (Z i) (Z j) P :=
      (hW.indepFun_sub hjj hZi_m).comp measurable_id (measurable_id.pow_const 2)
    rw [hind.integral_fun_mul_eq_mul_integral
        (hZ i).aestronglyMeasurable (hZ j).aestronglyMeasurable,
      hW.toIsPreBrownianReal.integral_sq_sub_of_le hii,
      hW.toIsPreBrownianReal.integral_sq_sub_of_le hjj]
    have ha : 0 ≤ (t' (i + 1) : ℝ) - t' i := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hii)
    have hb : 0 ≤ (t' (j + 1) : ℝ) - t' j := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hjj)
    linarith [mul_nonneg ha hb]
  have hpair_le : ∀ i j : ℕ, ∫ ω, Z i ω * Z j ω ∂P ≤
      3 * ((t' (i + 1) : ℝ) - t' i) * ((t' (j + 1) : ℝ) - t' j) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt_le i j hij
    · have hii : t' i ≤ t' (i + 1) := ht' (Nat.le_succ i)
      have h4 : (fun ω ↦ Z i ω * Z i ω) = fun ω ↦ (W (t' (i + 1)) ω - W (t' i) ω) ^ 4 := by
        funext ω; simp only [Z]; ring
      rw [h4, hW.toIsPreBrownianReal.integral_pow_four_sub_of_le hii]; linarith
    · rw [integral_congr_ae (ae_of_all P fun ω ↦ mul_comm (Z i ω) (Z j ω))]
      exact (hlt_le j i hji).trans_eq (by ring)
  have hsq : (fun ω ↦ (∑ i ∈ Finset.range N, Z i ω) ^ 2) =
      fun ω ↦ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, Z i ω * Z j ω := by
    funext ω; simp only [sq, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
  rw [hsq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hpair_int i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hpair_int _ j]
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_le i j).trans_eq ?_
  have htel : ∑ i ∈ Finset.range N, ((t' (i + 1) : ℝ) - t' i) = (t' N : ℝ) - t' 0 :=
    Finset.sum_range_sub (fun i ↦ (t' i : ℝ)) N
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, htel, ← sq]

private def predRectSet {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P] (u : ℝ≥0) :
    Set (Lp ℝ 2 (ℱ.predictableMeasure P u)) :=
  {g | ∃ (a b : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[ℱ a] A),
    g = indicatorConstLp 2 (measurableSet_predictable_Ioc_prod a b (𝓕 := ℱ) hA)
      (measure_ne_top _ _) 1}

private lemma integral_set_sum_sq_add_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (N : ℕ) {f g h : ℕ → Lp ℝ 2 P}
    (hae : ∀ i ∈ Finset.range N, ∀ᵐ ω ∂P, (f i ω) ^ 2 ≤ 2 * (g i ω) ^ 2 + 2 * (h i ω) ^ 2)
    (B : Set Ω) :
    ∫ ω in B, ∑ i ∈ Finset.range N, (f i ω) ^ 2 ∂P ≤
      2 * (∫ ω in B, ∑ i ∈ Finset.range N, (g i ω) ^ 2 ∂P) +
        2 * (∫ ω in B, ∑ i ∈ Finset.range N, (h i ω) ^ 2 ∂P) := by
  rw [← Finset.eventually_all] at hae
  have hfi : Integrable (fun ω ↦ ∑ i ∈ Finset.range N, (f i ω) ^ 2) P :=
    integrable_finsetSum _ fun i _ ↦ (Lp.memLp _).integrable_sq
  have hgi : Integrable (fun ω ↦ ∑ i ∈ Finset.range N, (g i ω) ^ 2) P :=
    integrable_finsetSum _ fun i _ ↦ (Lp.memLp _).integrable_sq
  have hhi : Integrable (fun ω ↦ ∑ i ∈ Finset.range N, (h i ω) ^ 2) P :=
    integrable_finsetSum _ fun i _ ↦ (Lp.memLp _).integrable_sq
  have hle : (∫ ω in B, ∑ i ∈ Finset.range N, (f i ω) ^ 2 ∂P) ≤
      ∫ ω in B, 2 * ∑ i ∈ Finset.range N, (g i ω) ^ 2 +
        2 * ∑ i ∈ Finset.range N, (h i ω) ^ 2 ∂P :=
    setIntegral_mono_ae hfi.integrableOn ((hgi.const_mul 2).add (hhi.const_mul 2)).integrableOn
      (hae.mono fun ω hω ↦ (Finset.sum_le_sum hω).trans_eq
        (by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]))
  rwa [integral_add (hgi.const_mul 2).integrableOn (hhi.const_mul 2).integrableOn,
    integral_const_mul, integral_const_mul] at hle

private lemma setIntegral_le_sqrt_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Set Ω} (hB : MeasurableSet B) {S : Ω → ℝ}
    (hS : MemLp S 2 P) {C : ℝ} (hC : ∫ ω, S ω ^ 2 ∂P ≤ C) :
    ∫ ω in B, S ω ∂P ≤ Real.sqrt (P.real B) * Real.sqrt C := by
  let fLp : Lp ℝ 2 P :=
    ((memLp_const (1 : ℝ)).indicator hB.nullMeasurableSet).toLp (B.indicator (fun _ ↦ (1 : ℝ)))
  let gLp : Lp ℝ 2 P := hS.toLp S
  have hinner : ∫ ω in B, S ω ∂P = ⟪fLp, gLp⟫_ℝ := by
    rw [← integral_indicator hB, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [((memLp_const (1 : ℝ)).indicator hB.nullMeasurableSet).coeFn_toLp,
      hS.coeFn_toLp] with ω hf hg
    rw [RCLike.inner_apply, conj_trivial, hf, hg]; by_cases hω : ω ∈ B <;> simp [hω]
  have hf_sq : ‖fLp‖ ^ 2 = P.real B := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hc : (∫ ω, ⟪fLp ω, fLp ω⟫_ℝ ∂P) = ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
      integral_congr_ae (((memLp_const (1 : ℝ)).indicator hB.nullMeasurableSet).coeFn_toLp.mono
        fun ω hf ↦ by
          dsimp only; rw [RCLike.inner_apply, conj_trivial, hf]
          by_cases hω : ω ∈ B <;> simp [hω])
    rw [hc, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  have hg_sq : ‖gLp‖ ^ 2 ≤ C := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hc : (∫ ω, ⟪gLp ω, gLp ω⟫_ℝ ∂P) = ∫ ω, S ω ^ 2 ∂P :=
      integral_congr_ae (hS.coeFn_toLp.mono fun ω hg ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, hg, sq])
    exact hc ▸ hC
  rw [hinner]
  refine (real_inner_le_norm fLp gLp).trans ?_
  rw [← Real.sqrt_sq (norm_nonneg fLp), ← Real.sqrt_sq (norm_nonneg gLp), hf_sq]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg_sq) (Real.sqrt_nonneg _)

private lemma span_indicator_tail_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (u : ℝ≥0)
    {Φ : Lp ℝ 2 (ℱ.predictableMeasure P u)}
    (hΦ : Φ ∈ Submodule.span ℝ (predRectSet ℱ P u)) :
    ∃ M ≥ (0 : ℝ), ∀ (N : ℕ) (τ : ℕ → ℝ≥0), τ 0 = 0 → Monotone τ → τ N ≤ u →
      ∀ (B : Set Ω), MeasurableSet B →
        ∫ ω in B, ∑ i ∈ Finset.range N,
          ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u Φ)) ω) ^ 2 ∂P ≤
          Real.sqrt (P.real B) * M := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨a, b, A, hA, rfl⟩
    refine ⟨Real.sqrt (3 * (u : ℝ) ^ 2), Real.sqrt_nonneg _, fun N τ _ hτ hτN B hB ↦ ?_⟩
    let b' : ℝ≥0 := min b u; let a' : ℝ≥0 := min a b'
    let φ : ℝ≥0 → ℝ≥0 := fun z ↦ min (max z a') b'
    have hφ_mono : Monotone φ := fun _ _ hxy ↦ min_le_min_right b' (max_le_max_right a' hxy)
    have hφ_le : ∀ z, φ z ≤ u := fun z ↦ (min_le_right _ _).trans (min_le_right b u)
    have hae_i : ∀ i ∈ Finset.range N, ∀ᵐ ω ∂P,
        ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u
          (indicatorConstLp 2 (measurableSet_predictable_Ioc_prod a b (𝓕 := ℱ) hA)
            (measure_ne_top _ _) 1))) ω) ^ 2 ≤
          (W (φ (τ (i + 1))) ω - W (φ (τ i)) ω) ^ 2 := fun i hi ↦ by
      let s := τ i; let t := τ (i + 1)
      have htu : t ≤ u := (hτ (Finset.mem_range.mp hi)).trans hτN
      rw [indIoc2CLM_indicatorConstLp ℱ P s t u a b hA]
      by_cases hne : max s a < min t b
      · have hbu' : min t b ≤ u := (min_le_left t b).trans htu
        have ha'a : a' = a := min_eq_left
          (le_min ((le_max_right s a).trans hne.le |>.trans (min_le_right t b))
            ((le_max_right s a).trans hne.le |>.trans hbu'))
        have hφs : φ s = max s a := by
          simp only [φ, ha'a]
          exact min_eq_left (max_le ((le_max_left s a).trans hne.le |>.trans
            (le_min (min_le_right t b) hbu')) (le_min ((le_max_right s a).trans hne.le |>.trans
            (min_le_right t b)) ((le_max_right s a).trans hne.le |>.trans hbu')))
        have hφt : φ t = min t b := by
          simp only [φ, ha'a, b']
          rw [max_eq_left ((le_max_right s a).trans (hne.le.trans (min_le_left t b))),
            min_comm b u, ← min_assoc, min_eq_left htu]
        filter_upwards [hW.coeFn_l2Integral_indicatorConstLp_Ioc_prod_of_le hne.le hbu'
          (ℱ.mono (le_max_right s a) _ hA) 1] with ω hω
        rw [hω, ← hφs, ← hφt]
        by_cases hωA : ω ∈ A
        · simp only [hωA, Set.indicator_of_mem, one_mul]; rfl
        · simp [hωA, sq_nonneg]
      · have hempty : Set.Ioc (max s a) (min t b) ×ˢ A = ∅ := by simp [Set.Ioc_eq_empty hne]
        have hz : indicatorConstLp (μ := ℱ.predictableMeasure P u) 2
            (measurableSet_predictable_Ioc_prod (max s a) (min t b) (𝓕 := ℱ)
              (ℱ.mono (le_max_right s a) _ hA)) (measure_ne_top _ _) (1 : ℝ) = 0 := by
          simp [hempty]
        rw [hz, map_zero]
        filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω; rw [hω]; norm_num; positivity
    rw [← Finset.eventually_all] at hae_i
    obtain ⟨_, hS_le⟩ := integral_sq_sum_sq_brownian_le hW N (hφ_mono.comp hτ)
    let S : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range N, (W (φ (τ (i + 1))) ω - W (φ (τ i)) ω) ^ 2
    have hS_m : MemLp S 2 P := memLp_finsetSum (Finset.range N) fun i _ ↦
      hW.toIsPreBrownianReal.memLp_sq_sub (φ (τ (i + 1))) (φ (τ i))
    have hL_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range N,
        ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u
          (indicatorConstLp 2 (measurableSet_predictable_Ioc_prod a b (𝓕 := ℱ) hA)
            (measure_ne_top _ _) 1))) ω) ^ 2) P :=
      integrable_finsetSum _ fun i _ ↦ (Lp.memLp _).integrable_sq
    have hS_u : ∫ ω, S ω ^ 2 ∂P ≤ 3 * (u : ℝ) ^ 2 := by
      dsimp only [Function.comp_apply] at hS_le
      refine hS_le.trans ?_
      have hdiff_le : |(φ (τ N) : ℝ) - φ (τ 0)| ≤ (u : ℝ) := by
        rw [abs_le]; constructor <;>
          linarith [NNReal.coe_nonneg (φ (τ N)), NNReal.coe_nonneg (φ (τ 0)),
            NNReal.coe_le_coe.mpr (hφ_le (τ 0)), NNReal.coe_le_coe.mpr (hφ_le (τ N))]
      have hsq_le := pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
      rw [sq_abs] at hsq_le
      linarith
    exact (setIntegral_mono_ae hL_int.integrableOn (hS_m.integrable one_le_two).integrableOn
      (hae_i.mono fun ω hω ↦ Finset.sum_le_sum hω)).trans
      (setIntegral_le_sqrt_mul hB hS_m hS_u)
  · refine ⟨0, le_rfl, fun N τ _ _ _ B _ ↦ ?_⟩
    have h0 : ∀ i ∈ Finset.range N, ∀ᵐ ω ∂P,
        ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u 0)) ω) ^ 2 = 0 := fun i _ ↦ by
      simp only [map_zero]; exact (Lp.coeFn_zero ℝ 2 P).mono fun ω hω ↦ by rw [hω]; norm_num
    rw [← Finset.eventually_all] at h0
    rw [integral_eq_zero_of_ae (ae_restrict_of_ae (h0.mono fun ω hω ↦ Finset.sum_eq_zero hω))]
    positivity
  · rintro Φ₁ Φ₂ _ _ ⟨M₁, hM₁0, hM₁⟩ ⟨M₂, hM₂0, hM₂⟩
    refine ⟨2 * M₁ + 2 * M₂, by positivity, fun N τ hτ0 hτ hτN B hB ↦ ?_⟩
    have hae_add : ∀ i ∈ Finset.range N, ∀ᵐ ω ∂P,
        ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u (Φ₁ + Φ₂))) ω) ^ 2 ≤
          2 * ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u Φ₁)) ω) ^ 2 +
          2 * ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u Φ₂)) ω) ^ 2 := fun i _ ↦ by
      rw [map_add, map_add]
      filter_upwards [Lp.coeFn_add (hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u Φ₁))
        (hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u Φ₂))] with ω hω
      rw [hω, Pi.add_apply]
      nlinarith [sq_nonneg ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u Φ₁)) ω -
        (hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u Φ₂)) ω)]
    calc
      (∫ ω in B, ∑ i ∈ Finset.range N,
          ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u (Φ₁ + Φ₂))) ω) ^ 2 ∂P)
        ≤ 2 * (∫ ω in B, ∑ i ∈ Finset.range N,
            ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u Φ₁)) ω) ^ 2 ∂P) +
          2 * (∫ ω in B, ∑ i ∈ Finset.range N,
            ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u Φ₂)) ω) ^ 2 ∂P) :=
          integral_set_sum_sq_add_le N hae_add B
      _ ≤ 2 * (Real.sqrt (P.real B) * M₁) + 2 * (Real.sqrt (P.real B) * M₂) := by
          gcongr <;> [exact hM₁ N τ hτ0 hτ hτN B hB; exact hM₂ N τ hτ0 hτ hτN B hB]
      _ = Real.sqrt (P.real B) * (2 * M₁ + 2 * M₂) := by ring
  · rintro c Φ _ ⟨M, hM0, hM⟩
    refine ⟨c ^ 2 * M, mul_nonneg (sq_nonneg _) hM0, fun N τ hτ0 hτ hτN B hB ↦ ?_⟩
    have hae_smul : ∀ i ∈ Finset.range N, ∀ᵐ ω ∂P,
        ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u (c • Φ))) ω) ^ 2 =
          c ^ 2 * ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u Φ)) ω) ^ 2 := fun i _ ↦ by
      rw [map_smul, map_smul]
      exact (Lp.coeFn_smul c (hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u Φ))).mono
        fun ω hω ↦ by rw [hω, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [← Finset.eventually_all] at hae_smul
    have heq : (∫ ω in B, ∑ i ∈ Finset.range N,
          ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u (c • Φ))) ω) ^ 2 ∂P) =
        c ^ 2 * ∫ ω in B, ∑ i ∈ Finset.range N,
          ((hW.l2Integral u (indIoc2CLM ℱ P (τ i) (τ (i + 1)) u Φ)) ω) ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae hB (hae_smul.mono fun ω hω _ ↦ ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ hω i hi
    rw [heq]
    exact (mul_le_mul_of_nonneg_left (hM N τ hτ0 hτ hτN B hB) (sq_nonneg c)).trans_eq (by ring)

lemma tendsto_integral_indicator_sum_sq_l2Integral_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (u : ℝ≥0)
    (τ : ℕ → ℕ → ℝ≥0) (hτ0 : ∀ N, τ N 0 = 0) (hτ_mono : ∀ N, Monotone (τ N))
    (hτ_le : ∀ N, τ N N ≤ u) (B : ℕ → Set Ω) (hB_m : ∀ N, MeasurableSet (B N))
    (hB_ae : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∉ B N) :
    Tendsto (fun N : ℕ ↦ ∫ ω in B N, ∑ i ∈ Finset.range N,
      ((hW.l2Integral u (itoIocPred hH (τ N i) (τ N (i + 1)) u)) ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have hP_zero : Tendsto (fun N : ℕ ↦ P.real (B N)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ P.real (B N)) =
        fun N ↦ ∫ ω, (B N).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := funext fun N ↦ by
      rw [integral_indicator (hB_m N), setIntegral_const, smul_eq_mul, mul_one]
    rw [heq, (integral_zero Ω ℝ).symm]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (stronglyMeasurable_const.indicator (hB_m N)).aestronglyMeasurable)
      (integrable_const _) (fun N ↦ ae_of_all P fun ω ↦ by by_cases hω : ω ∈ B N <;> simp [hω])
      (hB_ae.mono fun ω hω ↦ tendsto_const_nhds.congr' (hω.mono fun N hN ↦ by simp [hN]))
  rw [Metric.tendsto_atTop]; intro ε hε
  have hdense : (Submodule.span ℝ (predRectSet ℱ P u)).topologicalClosure = ⊤ :=
    ℱ.topologicalClosure_span_indicatorConstLp_Ioc_prod_eq_top (ℱ.predictableMeasure P u)
      (fun _ _ _ _ ↦ measure_ne_top _ _)
      (ℱ.predictableMeasure_singleton_zero_prod P u MeasurableSet.univ)
  have hmem : itoIntegrandLp hH u ∈
      closure (Submodule.span ℝ (predRectSet ℱ P u) : Set (Lp ℝ 2 (ℱ.predictableMeasure P u))) := by
    rw [← Submodule.topologicalClosure_coe, hdense]; trivial
  obtain ⟨Φ, hΦ_mem, hdist⟩ := Metric.mem_closure_iff.mp hmem (Real.sqrt (ε / 4))
    (Real.sqrt_pos.mpr (by positivity))
  have herr_sq : ‖itoIntegrandLp hH u - Φ‖ ^ 2 < ε / 4 := by
    rw [dist_eq_norm] at hdist
    exact (pow_lt_pow_left₀ hdist (norm_nonneg _)
      (by norm_num)).trans_eq (Real.sq_sqrt (by positivity))
  obtain ⟨M, _, hM⟩ := span_indicator_tail_bound hW u hΦ_mem
  have hsqrt_tend : Tendsto (fun N : ℕ ↦ 2 * (Real.sqrt (P.real (B N)) * M)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ((hP_zero.sqrt).mul tendsto_const_nhds))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsqrt_tend (ε / 2) (by positivity)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hae : ∀ i ∈ Finset.range N, ∀ᵐ ω ∂P,
      ((hW.l2Integral u (itoIocPred hH (τ N i) (τ N (i + 1)) u)) ω) ^ 2 ≤
        2 * ((hW.l2Integral u (indIoc2CLM ℱ P (τ N i) (τ N (i + 1)) u Φ)) ω) ^ 2 +
        2 * ((hW.l2Integral u (indIoc2CLM ℱ P (τ N i) (τ N (i + 1)) u
          (itoIntegrandLp hH u - Φ))) ω) ^ 2 := fun i _ ↦ by
    have hdecomp : itoIocPred hH (τ N i) (τ N (i + 1)) u =
        indIoc2CLM ℱ P (τ N i) (τ N (i + 1)) u Φ +
          indIoc2CLM ℱ P (τ N i) (τ N (i + 1)) u (itoIntegrandLp hH u - Φ) := by
      rw [← indIoc2CLM_itoIntegrandLp hH (τ N i) (τ N (i + 1)) u, ← map_add, add_sub_cancel]
    rw [hdecomp, map_add]
    filter_upwards [Lp.coeFn_add (hW.l2Integral u (indIoc2CLM ℱ P (τ N i) (τ N (i + 1)) u Φ))
      (hW.l2Integral u (indIoc2CLM ℱ P (τ N i) (τ N (i + 1)) u (itoIntegrandLp hH u - Φ)))]
      with ω hω
    rw [hω, Pi.add_apply]
    nlinarith [sq_nonneg
      ((hW.l2Integral u (indIoc2CLM ℱ P (τ N i) (τ N (i + 1)) u Φ)) ω -
        (hW.l2Integral u (indIoc2CLM ℱ P (τ N i) (τ N (i + 1)) u (itoIntegrandLp hH u - Φ))) ω)]
  have hmono := integral_set_sum_sq_add_le N hae (B N)
  have hiE : Integrable (fun ω ↦ ∑ i ∈ Finset.range N,
      ((hW.l2Integral u (indIoc2CLM ℱ P (τ N i) (τ N (i + 1)) u
        (itoIntegrandLp hH u - Φ))) ω) ^ 2) P :=
    integrable_finsetSum _ fun i _ ↦ (Lp.memLp _).integrable_sq
  have hE_le : (∫ ω in B N, ∑ i ∈ Finset.range N,
        ((hW.l2Integral u (indIoc2CLM ℱ P (τ N i) (τ N (i + 1)) u
          (itoIntegrandLp hH u - Φ))) ω) ^ 2 ∂P) ≤
      ‖itoIntegrandLp hH u - Φ‖ ^ 2 := by
    refine (setIntegral_le_integral hiE (ae_of_all P fun ω ↦
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).trans ?_
    rw [integral_finsetSum _ fun i _ ↦ (Lp.memLp _).integrable_sq]
    exact sum_integral_sq_l2Integral_indIoc2CLM_le hW u N (hτ_mono N) (itoIntegrandLp hH u - Φ)
  have hΦ_le := hM N (τ N) (hτ0 N) (hτ_mono N) (hτ_le N) (B N) (hB_m N)
  have hN0_bound := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN0_bound
  have hnonneg : 0 ≤ ∫ ω in B N, ∑ i ∈ Finset.range N,
      ((hW.l2Integral u (itoIocPred hH (τ N i) (τ N (i + 1)) u)) ω) ^ 2 ∂P :=
    setIntegral_nonneg (hB_m N) fun ω _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; linarith

lemma ae_stronglyMeasurable_X_prod {d : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : Fin d → ℝ≥0 → Ω → ℝ}
    (hX_adapt : ∀ a : Fin d, Adapted ℱ (X a))
    (hX_cont : ∀ a : Fin d, ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X a t ω))
    (u : ℝ≥0) :
    AEStronglyMeasurable (fun q : ℝ × Ω ↦ fun a : Fin d ↦ X a q.1.toNNReal q.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P) := by
  have hcoord : ∀ a : Fin d, ∃ v : ℝ≥0 → Ω → ℝ,
      StronglyMeasurable (fun q : ℝ × Ω ↦ v q.1.toNNReal q.2) ∧
        ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod P),
          v q.1.toNNReal q.2 = X a q.1.toNNReal q.2 := fun a ↦ by
    obtain ⟨v, hv_pred, _, hv_eq⟩ :=
      (hX_adapt a).stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_continuous (hX_cont a)
    refine ⟨v, (hv_pred.mono ℱ.predictable_le_prod).comp_measurable
      (continuous_real_toNNReal.measurable.prodMap measurable_id), ?_⟩
    exact (Measure.quasiMeasurePreserving_snd.ae hv_eq).mono fun q hq ↦ hq q.1.toNNReal
  choose v hv_sm hv_ae using hcoord
  have hv_pi : StronglyMeasurable (fun q : ℝ × Ω ↦ fun a : Fin d ↦ v a q.1.toNNReal q.2) :=
    (measurable_pi_iff.mpr fun a ↦ (hv_sm a).measurable).stronglyMeasurable
  refine hv_pi.aestronglyMeasurable.congr
    ((ae_all_iff.mpr hv_ae).mono fun q hq ↦ funext fun a ↦ hq a)

end Papers.arxiv_2209_02628
