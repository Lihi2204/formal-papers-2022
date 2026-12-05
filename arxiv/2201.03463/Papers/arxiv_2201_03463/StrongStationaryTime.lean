module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Universality of cutoff for
   exclusion with reservoirs", arXiv:2201.03463, https://arxiv.org/abs/2201.03463, DOI:
   https://doi.org/10.1214/22-aop1600. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.StrongStationaryTime
public import Papers.arxiv_2201_03463.GraphicalCoupling

/-!
# Strong Stationary Time for the Exclusion Process with Reservoirs

Formalizes Remark 1 (`\label{rk:sst}`) of Justin Salez, *Universality of cutoff for exclusion
with reservoirs* (`arXiv:2201.03463`, `draft.tex`, lines 546–559):

- `absorptionTime`: the random time $T = \inf\{t \ge 0 : Z(t) = \mathbf{0}\}$ in `WithTop ℝ≥0`.
- `absorptionTime_le_iff`: right-continuity equivalence $T \le t \iff Z(t) = \mathbf{0}$.
- `absorptionTime_isStrongStationaryTime`: $T$ is a Diaconis–Fill strong stationary time for $X$.
- `sepDistVec_exclTransition_le_prob_absorptionTime_gt`: separation-distance upper bound
  $\mathrm{sep}(P_t(x, \cdot), \pi) \le \mathbb{P}(T > t)$.
- `absorptionTime_isSharpStrongStationaryTime_of_const` and `sepDistVec_exclTransition_extremal_eq`:
  sharpness at the extremal constant states $x = \mathbf{0}$ and $x = \mathbf{1}$.

## Main declarations

- `absorptionTime`, `absorptionTime_le_iff`, `absorptionTime_isStrongStationaryTime`,
  `sepDistVec_exclTransition_le_prob_absorptionTime_gt`,
  `absorptionTime_isSharpStrongStationaryTime_of_const`, `sepDistVec_exclTransition_extremal_eq`.

## Source correspondence

- `draft.tex` (`arXiv:2201.03463`):
  - Section 3.1 (`lines 546–559`, Remark 1 `\label{rk:sst}`): `absorptionTime`,
    `absorptionTime_le_iff`, `absorptionTime_isStrongStationaryTime`,
    `sepDistVec_exclTransition_le_prob_absorptionTime_gt`,
    `absorptionTime_isSharpStrongStationaryTime_of_const`,
    `sepDistVec_exclTransition_extremal_eq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_03463

noncomputable section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### Strong stationary time (Remark 1) -/

section StrongStationaryTime

/-- Strong stationary time `T = inf {t ≥ 0 : Z(t) = 0}` in `WithTop ℝ≥0`. -/
def absorptionTime {V : Type*} [DecidableEq V] (ω : GraphSpace V) : WithTop ℝ≥0 :=
  sInf {s : WithTop ℝ≥0 | ∃ t : ℝ≥0, s = (t : WithTop ℝ≥0) ∧
    graphicalZ t ω = fun _ ↦ false}

/-- Definitional expansion of `absorptionTime`. -/
theorem absorptionTime_def {V : Type*} [DecidableEq V] (ω : GraphSpace V) :
    absorptionTime ω = sInf {s : WithTop ℝ≥0 | ∃ t : ℝ≥0, s = (t : WithTop ℝ≥0) ∧
      graphicalZ t ω = fun _ ↦ false} := rfl

/-- Exact equivalence `absorptionTime ω ≤ (t : WithTop ℝ≥0) ↔ graphicalZ t ω = fun _ ↦ false`. -/
theorem absorptionTime_le_iff {V : Type*} [DecidableEq V] (t : ℝ≥0) (ω : GraphSpace V) :
    absorptionTime ω ≤ (t : WithTop ℝ≥0) ↔ graphicalZ t ω = fun _ ↦ false := by
  refine ⟨fun hle ↦ ?_, fun hz ↦ sInf_le ⟨t, rfl, hz⟩⟩
  by_contra hne
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp
    (eventually_renewalCountNat_eq_nhdsGE (T := fun k (w : ℕ → ℝ≥0) ↦ w k) t ω.1.1.1)
  let δ : ℝ≥0 := ⟨ε / 2, by positivity⟩
  have hδ_pos : 0 < δ := Subtype.mk_lt_mk.mpr (by positivity)
  have hδ_eq : ∀ u : ℝ≥0, t ≤ u → u < t + δ → graphicalCount u ω = graphicalCount t ω := by
    intro u htu hut
    apply hε
    refine ⟨?_, htu⟩
    rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr htu))]
    have hut' : (u : ℝ) < (t : ℝ) + ε / 2 := by exact_mod_cast hut
    linarith
  have hgt : ((t + δ : ℝ≥0) : WithTop ℝ≥0) ≤ absorptionTime ω := by
    refine le_sInf ?_
    rintro _ ⟨u, rfl, hu⟩
    rw [WithTop.coe_le_coe]
    by_contra! hlt
    by_cases hut : u ≤ t
    · exact hne (graphicalFold_false_eq_of_le ω.1.1.2
        (monotone_renewalCountNat (fun k (w : ℕ → ℝ≥0) ↦ w k) ω.1.1.1 hut) hu)
    · push Not at hut
      have hcnt : graphicalCount u ω = graphicalCount t ω := hδ_eq u hut.le hlt
      exact hne (by simpa [graphicalZ_def, hcnt] using hu)
  have hcontr : ((t + δ : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := hgt.trans hle
  rw [WithTop.coe_le_coe] at hcontr
  exact not_lt_of_ge hcontr (lt_add_of_pos_right t hδ_pos)

/-- **Strong stationary time property**: `absorptionTime` is a
`ProbabilityTheory.IsStrongStationaryTime` for `graphicalX x` with target measure
`(isProbDist_bernoulliProdDist h0 h1).toPMF.toMeasure`. -/
theorem absorptionTime_isStrongStationaryTime {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (x : V → Bool) :
    IsStrongStationaryTime (graphMeasure G h0 h1) (graphicalX x)
      ((isProbDist_bernoulliProdDist (V := V) h0 h1).toPMF.toMeasure) absorptionTime := by
  let P := graphMeasure G h0 h1
  let μPi := (isProbDist_bernoulliProdDist (V := V) h0 h1).toPMF.toMeasure
  have hev (t : ℝ≥0) : {ω : GraphSpace V | absorptionTime ω ≤ (t : WithTop ℝ≥0)} =
      {ω | graphicalZ t ω = fun _ ↦ false} := by
    ext ω; exact absorptionTime_le_iff t ω
  refine ⟨fun t ↦ ?_, fun t ↦ measurable_graphicalX x t, fun t A _ ↦ ?_⟩
  · rw [hev t]; exact (measurable_graphicalZ t) (measurableSet_singleton _)
  · rw [hev t]
    have hinter :
        {ω : GraphSpace V | graphicalZ t ω = fun _ ↦ false} ∩ graphicalX x t ⁻¹' A =
          {ω | graphicalZ t ω = fun _ ↦ false} ∩ graphicalXStar t ⁻¹' A := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      refine and_congr_right fun hz ↦ ?_
      have hx_eq : graphicalX x t ω = graphicalXStar t ω := by
        rw [graphicalX_eq_perturbMap, hz]; ext i; simp [perturbMap_apply]
      rw [hx_eq]
    rw [hinter]
    let AZ : Set ((ℕ → ℝ≥0) × (ℕ → GraphEvent V)) :=
      {q | graphicalFold q.2 (fun _ ↦ false) (renewalCountNat (fun k w ↦ w k) t q.1)
        (fun _ ↦ true) = fun _ ↦ false}
    have hAZ : MeasurableSet AZ :=
      ((measurable_uncurry_countable fun n ↦
        measurable_graphicalFold_false n (fun _ ↦ true)).comp
        (measurable_snd.prodMk
          ((measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) t).comp measurable_fst)))
        (measurableSet_singleton _)
    have hZ_pre : {ω : GraphSpace V | graphicalZ t ω = fun _ ↦ false} =
        {ω | ω.1.1 ∈ AZ} := rfl
    classical
    have hpart_inter :
        {ω : GraphSpace V | ω.1.1 ∈ AZ} ∩ graphicalXStar t ⁻¹' A =
          ⋃ y ∈ (Finset.univ.filter (· ∈ A) : Finset (V → Bool)),
            ({ω | ω.1.1 ∈ AZ} ∩ {ω | graphicalXStar t ω = y}) := by
      ext ω; simp [eq_comm]
    have hpart_A :
        μPi A = ∑ y ∈ (Finset.univ.filter (· ∈ A) : Finset (V → Bool)),
          ENNReal.ofReal (bernoulliProdDist V ρ y) := by
      dsimp only [μPi]
      rw [PMF.toMeasure_apply_fintype]
      simp_rw [Set.indicator_apply]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr rfl fun y _ ↦ IsProbDist.toPMF_apply _ y
    have hdisj : ∀ y₁ ∈ (Finset.univ.filter (· ∈ A) : Finset (V → Bool)),
        ∀ y₂ ∈ (Finset.univ.filter (· ∈ A) : Finset (V → Bool)), y₁ ≠ y₂ →
          Disjoint ({ω : GraphSpace V | ω.1.1 ∈ AZ} ∩ {ω | graphicalXStar t ω = y₁})
            ({ω : GraphSpace V | ω.1.1 ∈ AZ} ∩ {ω | graphicalXStar t ω = y₂}) := by
      intro y₁ _ y₂ _ hne; rw [Set.disjoint_left]; rintro ω ⟨_, h1'⟩ ⟨_, h2'⟩
      exact hne (h1'.symm.trans h2')
    have hm_y (y : V → Bool) :
        MeasurableSet ({ω : GraphSpace V | ω.1.1 ∈ AZ} ∩ {ω | graphicalXStar t ω = y}) :=
      (hAZ.preimage (measurable_fst.comp measurable_fst)).inter
        ((measurable_graphicalXStar t) (measurableSet_singleton y))
    rw [hZ_pre, hpart_inter, measure_biUnion_finset hdisj (fun y _ ↦ hm_y y)]
    simp_rw [measure_clock_event_inter_graphicalXStar G h0 h1 t hAZ]
    rw [← Finset.mul_sum, ← hpart_A, graphMeasure_preimage_clock_event G h0 h1]

/-- **Separation-distance tail upper bound**: for `0 < ρ < 1`, `x : V → Bool`, and `t : ℝ≥0`,
`sepDistVec (exclTransition G ρ t x) (bernoulliProdDist V ρ) ≤ P(T > t)`. -/
theorem sepDistVec_exclTransition_le_prob_absorptionTime_gt {V : Type*} [Fintype V]
    [DecidableEq V] (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    (x : V → Bool) (t : ℝ≥0) :
    sepDistVec (exclTransition G ρ (t : ℝ) x) (bernoulliProdDist V ρ) ≤
      (graphMeasure G h0.le h1.le).real {ω | (t : WithTop ℝ≥0) < absorptionTime ω} := by
  let P := graphMeasure G h0.le h1.le
  let μX := isProbDist_exclTransition G h0.le h1.le t.coe_nonneg x
  let μPi := isProbDist_bernoulliProdDist (V := V) h0.le h1.le
  have hpi_pos := bernoulliProdDist_pos (V := V) h0 h1
  have hmap : P.map (graphicalX x t) = μX.toPMF.toMeasure := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [Measure.map_apply (measurable_graphicalX x t) (measurableSet_singleton y),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), IsProbDist.toPMF_apply,
      ← prob_graphicalX_eq_exclTransition G h0.le h1.le t.coe_nonneg x y, ofReal_measureReal]
    rfl
  rw [sepDistVec_eq_separationDiscrepancy μX μPi hpi_pos, ← hmap]
  exact separationDiscrepancy_le_prob_gt_of_isStrongStationaryTime P
    (absorptionTime_isStrongStationaryTime G h0.le h1.le x) t

/-- **Sharpness of `absorptionTime` at extremal constant configurations** (`x = 0` or `x = 1`):
for `0 < ρ < 1`, `absorptionTime` is a `ProbabilityTheory.IsSharpStrongStationaryTime`. -/
theorem absorptionTime_isSharpStrongStationaryTime_of_const {V : Type*} [Fintype V]
    [DecidableEq V] (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {x : V → Bool} (hx : x = (fun _ ↦ false) ∨ x = (fun _ ↦ true)) :
    IsSharpStrongStationaryTime (graphMeasure G h0.le h1.le) (graphicalX x)
      ((isProbDist_bernoulliProdDist (V := V) h0.le h1.le).toPMF.toMeasure) absorptionTime := by
  let P := graphMeasure G h0.le h1.le
  have hpi_pos := bernoulliProdDist_pos (V := V) h0 h1
  refine isSharpStrongStationaryTime_of_atom_avoidance P
    (absorptionTime_isStrongStationaryTime G h0.le h1.le x) fun t ↦ ?_
  rcases hx with rfl | rfl
  · refine ⟨fun _ ↦ true, measurableSet_singleton _, ?_, ?_⟩
    · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), IsProbDist.toPMF_apply]
      exact (ENNReal.ofReal_pos.mpr (hpi_pos _)).ne'
    · have hemp : {ω : GraphSpace V | absorptionTime ω ≤ (t : WithTop ℝ≥0)}ᶜ ∩
          graphicalX (fun _ ↦ false) t ⁻¹' {fun _ ↦ true} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
          absorptionTime_le_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hzne hx_eq
        have hex : ∃ i : V, graphicalZ t ω i = true := by
          by_contra hall; push Not at hall; apply hzne; ext i
          exact Bool.eq_false_iff.mpr (hall i)
        obtain ⟨i, hi⟩ := hex
        have hxi := congrFun hx_eq i
        rw [graphicalX_eq_perturbMap, graphicalY_const_false, perturbMap_apply, hi] at hxi
        simp at hxi
      rw [hemp, measure_empty]
  · refine ⟨fun _ ↦ false, measurableSet_singleton _, ?_, ?_⟩
    · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), IsProbDist.toPMF_apply]
      exact (ENNReal.ofReal_pos.mpr (hpi_pos _)).ne'
    · have hemp : {ω : GraphSpace V | absorptionTime ω ≤ (t : WithTop ℝ≥0)}ᶜ ∩
          graphicalX (fun _ ↦ true) t ⁻¹' {fun _ ↦ false} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
          absorptionTime_le_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hzne hx_eq
        have hex : ∃ i : V, graphicalZ t ω i = true := by
          by_contra hall; push Not at hall; apply hzne; ext i
          exact Bool.eq_false_iff.mpr (hall i)
        obtain ⟨i, hi⟩ := hex
        have hxi := congrFun hx_eq i
        rw [graphicalX_eq_perturbMap, graphicalY_const_true, perturbMap_apply, hi] at hxi
        simp at hxi
      rw [hemp, measure_empty]

/-- **Exact separation distance from the extremal state `x_\star`**: for `0 < ρ < 1` and `0 ≤ t`,
`sepDistVec (exclTransition G ρ t (extremalState V ρ)) (bernoulliProdDist V ρ) =
∑ z ∈ Finset.univ.filter (fun z ↦ 0 < ∑ i, coordReal i z),
zMarginal (extremalNoiseLaw G ρ h0.le h1.le t) z`. -/
theorem sepDistVec_exclTransition_extremal_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {t : ℝ} (ht : 0 ≤ t) :
    sepDistVec (exclTransition G ρ t (extremalState V ρ)) (bernoulliProdDist V ρ) =
      ∑ z ∈ Finset.univ.filter (fun z : V → Bool ↦ 0 < ∑ i : V, coordReal i z),
        zMarginal (extremalNoiseLaw G ρ h0.le h1.le t) z := by
  let tNN : ℝ≥0 := ⟨t, ht⟩
  let P := graphMeasure G h0.le h1.le
  let μX := isProbDist_exclTransition G h0.le h1.le ht (extremalState V ρ)
  let μPi := isProbDist_bernoulliProdDist (V := V) h0.le h1.le
  have hpi_pos := bernoulliProdDist_pos (V := V) h0 h1
  have hext_const : extremalState V ρ = (fun _ ↦ false) ∨ extremalState V ρ = (fun _ ↦ true) := by
    by_cases hρ : ρ ≤ 1 / 2
    · right; ext i; simp only [extremalState_apply, decide_eq_true_eq]; exact hρ
    · left; ext i; simp only [extremalState_apply, decide_eq_false_iff_not]; exact hρ
  have hsharp := absorptionTime_isSharpStrongStationaryTime_of_const G h0 h1 hext_const
  have hmap : P.map (graphicalX (extremalState V ρ) tNN) = μX.toPMF.toMeasure := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [Measure.map_apply (measurable_graphicalX (extremalState V ρ) tNN)
        (measurableSet_singleton y),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), IsProbDist.toPMF_apply,
      ← prob_graphicalX_eq_exclTransition G h0.le h1.le ht (extremalState V ρ) y,
      ofReal_measureReal]
    rfl
  have hsep_eq : sepDistVec (exclTransition G ρ t (extremalState V ρ)) (bernoulliProdDist V ρ) =
      P.real {ω | absorptionTime ω ≤ (tNN : WithTop ℝ≥0)}ᶜ := by
    rw [sepDistVec_eq_separationDiscrepancy μX μPi hpi_pos, ← hmap]
    exact separationDiscrepancy_eq_of_isSharpStrongStationaryTime hsharp tNN
  rw [hsep_eq]
  have hev : {ω : GraphSpace V | absorptionTime ω ≤ (tNN : WithTop ℝ≥0)}ᶜ =
      ⋃ z ∈ Finset.univ.filter (fun z : V → Bool ↦ 0 < ∑ i : V, coordReal i z),
        {ω : GraphSpace V | graphicalZ tNN ω = z} := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, absorptionTime_le_iff,
      Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hne ↦ ?_, ?_⟩
    · have hex : ∃ i : V, graphicalZ tNN ω i = true := by
        by_contra hall; push Not at hall; apply hne; ext i; exact Bool.eq_false_iff.mpr (hall i)
      obtain ⟨i₀, hi₀⟩ := hex
      have h1_le : (1 : ℝ) ≤ ∑ i : V, coordReal i (graphicalZ tNN ω) := by
        simpa [hi₀] using Finset.single_le_sum (f := fun i : V ↦ coordReal i (graphicalZ tNN ω))
          (fun i _ ↦ coordReal_nonneg i _) (Finset.mem_univ i₀)
      exact ⟨graphicalZ tNN ω, by linarith, rfl⟩
    · rintro ⟨z, hpos, rfl⟩ heq
      rw [heq] at hpos; simp at hpos
  have hdisj : ∀ z₁ ∈ Finset.univ.filter (fun z : V → Bool ↦ 0 < ∑ i : V, coordReal i z),
      ∀ z₂ ∈ Finset.univ.filter (fun z : V → Bool ↦ 0 < ∑ i : V, coordReal i z), z₁ ≠ z₂ →
        Disjoint {ω : GraphSpace V | graphicalZ tNN ω = z₁}
          {ω : GraphSpace V | graphicalZ tNN ω = z₂} := by
    intro z₁ _ z₂ _ hne; rw [Set.disjoint_left]; rintro ω h1' h2'
    exact hne (h1'.symm.trans h2')
  rw [hev, measureReal_biUnion_finset hdisj (fun z _ ↦
    (measurable_graphicalZ tNN) (measurableSet_singleton z))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [zMarginal_extremalNoiseLaw, zMarginal_apply]
  have hy_union : {ω : GraphSpace V | graphicalZ tNN ω = z} =
      ⋃ y ∈ (Finset.univ : Finset (V → Bool)),
        {ω : GraphSpace V | graphicalY (extremalState V ρ) tNN ω = y ∧
          graphicalZ tNN ω = z} := by
    ext ω; simp
  have hy_disj : ∀ y₁ ∈ (Finset.univ : Finset (V → Bool)),
      ∀ y₂ ∈ (Finset.univ : Finset (V → Bool)), y₁ ≠ y₂ →
        Disjoint {ω : GraphSpace V | graphicalY (extremalState V ρ) tNN ω = y₁ ∧
            graphicalZ tNN ω = z}
          {ω : GraphSpace V | graphicalY (extremalState V ρ) tNN ω = y₂ ∧
            graphicalZ tNN ω = z} := by
    intro y₁ _ y₂ _ hne; rw [Set.disjoint_left]; rintro ω ⟨h1', _⟩ ⟨h2', _⟩
    exact hne (h1'.symm.trans h2')
  rw [hy_union, measureReal_biUnion_finset hy_disj (fun y _ ↦
    ((measurable_graphicalY (extremalState V ρ) tNN) (measurableSet_singleton y)).inter
      ((measurable_graphicalZ tNN) (measurableSet_singleton z)))]
  exact Finset.sum_congr rfl fun y _ ↦ (noiseLaw_of_nonneg G ρ h0.le h1.le _ ht (y, z)).symm

end StrongStationaryTime

end

end Papers.arxiv_2201_03463
