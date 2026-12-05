module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.FirstHitWeights

/-!
# One-Dimensional Ideal-Numbering Central Measures (`arXiv:2210.08543`)

Lean 4 formalization of the canonical probability measure `idealCentralMeasure` on ideal numberings
of any one-dimensional minimal ideal `I : MinOneIdealPoset (Fin d → ℕ)`, decomposed over First-Hit
prefix components `idealComponentMeasure` (`arXiv:2210.08543v1`,
`main.tex`, Section 1.3, lines 118–129, before `\end{document}`),
under standard Lean axioms.

## Main declarations
- `idealComponentMeasure`, `idealComponentMeasure_def`, `idealComponentMeasure_univ`,
  `idealComponentMeasure_compl_idealNumberingSeq`, `idealComponentMeasure_prefixCyl_eq_zero_of_ne`
- `idealCentralMeasure`, `idealCentralMeasure_def`, `isProbabilityMeasure_idealCentralMeasure`,
  `idealCentralMeasure_idealNumberingSeq_eq_one`, `idealCentralMeasure_prefixCyl_firstHit`,
  `idealCentralMeasure_cond_eq_map_encodeSeq`, `idealCentralMeasure_cond_map_decodeTail`

## Formalization notes
Uses the non-strict `offsetLatticeSequences` repair documented in `LatticeSequences.lean`
(`main.tex`, line 137).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### Construction of `idealCentralMeasure` and cylinder transfer -/

section IdealCentralMeasure

/-- Component measure supported on `prefixCyl p.1.2 ∩ IdealNumberingSeq I` associated with a
First-Hit prefix `p`. -/
def idealComponentMeasure {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ) (p : FirstHitCode I) :
    Measure (ℕ → Fin d → ℕ) :=
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  (∏ z ∈ (firstHitIdeal p).toFinset \ (overlapLowerSet I).toFinset,
    ENNReal.ofReal (Λ (tailRayProj I z))) •
      (((bernoulliSeqMeasure hΛ).restrict
        (offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p))).map (encodeSeq I p))

/-- Definitional unfolding of `idealComponentMeasure`. -/
theorem idealComponentMeasure_def {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ) (p : FirstHitCode I) :
    idealComponentMeasure I hΛ p =
      let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
      let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
        ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
      (∏ z ∈ (firstHitIdeal p).toFinset \ (overlapLowerSet I).toFinset,
        ENNReal.ofReal (Λ (tailRayProj I z))) •
          (((bernoulliSeqMeasure hΛ).restrict
            (offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p))).map
              (encodeSeq I p)) := by rfl

/-- Total mass of `idealComponentMeasure I hΛ p` equals `firstHitWeight I hΛ p`. -/
@[simp]
theorem idealComponentMeasure_univ {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ) (p : FirstHitCode I) :
    idealComponentMeasure I hΛ p Set.univ = firstHitWeight I hΛ p := by
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  rw [idealComponentMeasure_def, firstHitWeight_def]
  dsimp only
  rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_encodeSeq I p) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]

/-- When `∀ c, 0 < Λ c`, `idealComponentMeasure I hΛ p` is supported on `IdealNumberingSeq I`. -/
theorem idealComponentMeasure_compl_idealNumberingSeq {d : ℕ}
    (I : MinOneIdealPoset (Fin d → ℕ)) {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) (p : FirstHitCode I) :
    idealComponentMeasure I hΛ p (IdealNumberingSeq I)ᶜ = 0 := by
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  rw [idealComponentMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_encodeSeq I p) (measurableSet_idealNumberingSeq _).compl,
    Measure.restrict_apply ((measurable_encodeSeq I p) (measurableSet_idealNumberingSeq _).compl)]
  have hinf : ∀ d' : (RayIndex I)ᵒᵈ,
      bernoulliSeqMeasure hΛ { r : ℕ → (RayIndex I)ᵒᵈ |
        ¬ Set.Infinite { m : ℕ | r m = d' } } = 0 := fun d' ↦ by
    have hnull : bernoulliSeqMeasure hΛ { r : ℕ → (RayIndex I)ᵒᵈ |
        ¬ Tendsto (fun n : ℕ ↦ (prefixCount r n d' : ℝ) / n) atTop (𝓝 (Λ d')) } = 0 :=
      ae_iff.mp ((hasEmpiricalFreqs_iff _ _).mp (hasEmpiricalFreqs_bernoulliSeqMeasure hΛ) d')
    refine measure_mono_null ?_ hnull
    intro r hr hlim
    refine hr ?_
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hbd : ∃ M : ℕ, ∀ m : ℕ, r m = d' → m < M := by
      rcases ({ m : ℕ | r m = d' } : Set ℕ).eq_empty_or_nonempty with hemp | hne
      · exact ⟨0, fun m hm ↦ absurd hm (by
          have : m ∉ ({ m | r m = d' } : Set ℕ) := by rw [hemp]; exact Set.notMem_empty m
          exact this)⟩
      · exact ⟨hfin.toFinset.max' (by simpa using hne) + 1, fun m hm ↦
          Nat.lt_succ_of_le (Finset.le_max' _ m (hfin.mem_toFinset.mpr hm))⟩
    obtain ⟨M, hM⟩ := hbd
    have hcnt_le : ∀ n : ℕ, prefixCount r n d' ≤ M := fun n ↦ by
      classical
      rw [prefixCount_def]
      exact (Finset.card_le_card fun k hk ↦ Finset.mem_range.mpr
        (hM k (Finset.mem_filter.mp hk).2)).trans_eq (Finset.card_range M)
    have hzero : Tendsto (fun n : ℕ ↦ (prefixCount r n d' : ℝ) / n) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ by positivity)
        (fun n ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcnt_le n)) (Nat.cast_nonneg n))
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    exact (hpos d').ne' (tendsto_nhds_unique hlim hzero)
  have hsub : (encodeSeq I p ⁻¹' (IdealNumberingSeq I)ᶜ) ∩
      offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p) ⊆
      ⋃ d' : (RayIndex I)ᵒᵈ, { r : ℕ → (RayIndex I)ᵒᵈ | ¬ Set.Infinite { m : ℕ | r m = d' } } := by
    rintro r ⟨hr_not, hr_lat⟩
    rw [Set.mem_iUnion]; by_contra! hinf_all
    exact hr_not (encodeSeq_mem_idealNumberingSeq hr_lat hinf_all)
  rw [measure_mono_null hsub (measure_iUnion_null hinf), mul_zero]

/-- Distinct First-Hit components assign zero mass to one another's cylinders. -/
theorem idealComponentMeasure_prefixCyl_eq_zero_of_ne {d : ℕ}
    (I : MinOneIdealPoset (Fin d → ℕ)) {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) {p q : FirstHitCode I} (hne : q ≠ p) :
    idealComponentMeasure I hΛ q (prefixCyl p.1.2) = 0 := by
  have hsplit : prefixCyl p.1.2 ⊆
      (prefixCyl p.1.2 ∩ IdealNumberingSeq I) ∪ (IdealNumberingSeq I)ᶜ := fun x hx ↦ by
    by_cases hxI : x ∈ IdealNumberingSeq I
    · exact Or.inl ⟨hx, hxI⟩
    · exact Or.inr hxI
  refine le_antisymm ?_ zero_le
  calc idealComponentMeasure I hΛ q (prefixCyl p.1.2)
      ≤ idealComponentMeasure I hΛ q ((prefixCyl p.1.2 ∩ IdealNumberingSeq I) ∪
          (IdealNumberingSeq I)ᶜ) := measure_mono hsplit
    _ ≤ idealComponentMeasure I hΛ q (prefixCyl p.1.2 ∩ IdealNumberingSeq I) +
          idealComponentMeasure I hΛ q (IdealNumberingSeq I)ᶜ := measure_union_le _ _
    _ = 0 + 0 := by
        rw [idealComponentMeasure_compl_idealNumberingSeq I hΛ hpos q]
        congr 1
        let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
        let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
          ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
        have hdisj := firstHitCode_pairwiseDisjoint I (Set.mem_univ q) (Set.mem_univ p) hne
        have hemp : encodeSeq I q ⁻¹' (prefixCyl p.1.2 ∩ IdealNumberingSeq I) = ∅ := by
          ext r; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hr
          exact Set.disjoint_left.mp hdisj ⟨encodeSeq_mem_prefixCyl I q r, hr.2⟩ hr
        rw [idealComponentMeasure_def]; dsimp only
        rw [smul_apply, smul_eq_mul,
          Measure.map_apply (measurable_encodeSeq I q)
            ((measurableSet_prefixCyl p.1.2).inter (measurableSet_idealNumberingSeq _)),
          hemp, measure_empty, mul_zero]
    _ = 0 := add_zero 0

/-- Canonical one-dimensional ideal-numbering central measure `μ_{I, Λ}` on `ℕ → Fin d → ℕ`. -/
def idealCentralMeasure {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) {Λ : (RayIndex I)ᵒᵈ → ℝ}
    (hΛ : IsProbabilityVector Λ) : Measure (ℕ → Fin d → ℕ) :=
  (firstHitTotalWeight I hΛ)⁻¹ • Measure.sum (idealComponentMeasure I hΛ)

/-- Definitional unfolding of `idealCentralMeasure`. -/
theorem idealCentralMeasure_def {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ) :
    idealCentralMeasure I hΛ =
      (firstHitTotalWeight I hΛ)⁻¹ • Measure.sum (idealComponentMeasure I hΛ) := by rfl

/-- Under `∀ c, 0 < Λ c` and `AgreesWithOrder Λ`, `idealCentralMeasure I hΛ` is a probability
measure. -/
theorem isProbabilityMeasure_idealCentralMeasure {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) (hord : AgreesWithOrder Λ) :
    IsProbabilityMeasure (idealCentralMeasure I hΛ) := by
  refine ⟨?_⟩
  rw [idealCentralMeasure_def, smul_apply, smul_eq_mul,
    Measure.sum_apply _ MeasurableSet.univ]
  simp only [idealComponentMeasure_univ, ← firstHitTotalWeight_def]
  exact ENNReal.inv_mul_cancel (firstHitTotalWeight_pos I hΛ hpos hord).ne'
    (firstHitTotalWeight_ne_top I hΛ hpos)

/-- `idealCentralMeasure I hΛ` assigns full mass `1` to `IdealNumberingSeq I`. -/
theorem idealCentralMeasure_idealNumberingSeq_eq_one {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) (hord : AgreesWithOrder Λ) :
    idealCentralMeasure I hΛ (IdealNumberingSeq I) = 1 ∧
      idealCentralMeasure I hΛ (IdealNumberingSeq I)ᶜ = 0 := by
  have := isProbabilityMeasure_idealCentralMeasure I hΛ hpos hord
  have hcompl : idealCentralMeasure I hΛ (IdealNumberingSeq I)ᶜ = 0 := by
    rw [idealCentralMeasure_def, smul_apply, smul_eq_mul,
      Measure.sum_apply _ (measurableSet_idealNumberingSeq _).compl]
    simp [idealComponentMeasure_compl_idealNumberingSeq I hΛ hpos]
  refine ⟨?_, hcompl⟩
  have hadd := measure_add_measure_compl (μ := idealCentralMeasure I hΛ)
    (measurableSet_idealNumberingSeq I.1)
  rwa [hcompl, add_zero, measure_univ] at hadd

/-- Exact First-Hit cylinder probability under `idealCentralMeasure I hΛ`. -/
theorem idealCentralMeasure_prefixCyl_firstHit {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) (p : FirstHitCode I) :
    idealCentralMeasure I hΛ (prefixCyl p.1.2) =
      (firstHitTotalWeight I hΛ)⁻¹ * firstHitWeight I hΛ p := by
  rw [idealCentralMeasure_def, smul_apply, smul_eq_mul,
    Measure.sum_apply _ (measurableSet_prefixCyl p.1.2),
    tsum_eq_single p fun q hne ↦ idealComponentMeasure_prefixCyl_eq_zero_of_ne I hΛ hpos hne]
  congr 1
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  rw [idealComponentMeasure_def, firstHitWeight_def]
  dsimp only
  rw [smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_encodeSeq I p) (measurableSet_prefixCyl p.1.2),
    show encodeSeq I p ⁻¹' prefixCyl p.1.2 = Set.univ from Set.eq_univ_of_forall
      (encodeSeq_mem_prefixCyl I p),
    Measure.restrict_apply_univ]

/-- Conditioning `idealCentralMeasure I hΛ` on `prefixCyl p.1.2` recovers the pushforward of
`offsetLatticeBernoulliMeasure` via `encodeSeq I p`. -/
theorem idealCentralMeasure_cond_eq_map_encodeSeq {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) (hord : AgreesWithOrder Λ) (p : FirstHitCode I)
    [m : MeasurableSpace (RayIndex I)ᵒᵈ] [instD : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ] :
    (idealCentralMeasure I hΛ)[|prefixCyl p.1.2] =
      (offsetLatticeBernoulliMeasure hΛ (firstHitOffset I p)).map (encodeSeq I p) := by
  have hm_top : m = ⊤ :=
    MeasurableSpace.ext fun s ↦ ⟨fun _ ↦ MeasurableSpace.measurableSet_top,
      fun _ ↦ .of_discrete⟩
  clear instD; subst hm_top
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  ext A hA
  rw [cond_apply (measurableSet_prefixCyl p.1.2),
    Measure.map_apply (measurable_encodeSeq I p) hA,
    idealCentralMeasure_prefixCyl_firstHit I hΛ hpos p,
    offsetLatticeBernoulliMeasure_apply]
  have hinter : idealCentralMeasure I hΛ (prefixCyl p.1.2 ∩ A) =
      (firstHitTotalWeight I hΛ)⁻¹ * idealComponentMeasure I hΛ p A := by
    rw [idealCentralMeasure_def, smul_apply, smul_eq_mul,
      Measure.sum_apply _ ((measurableSet_prefixCyl p.1.2).inter hA),
      tsum_eq_single p fun q hne ↦ by
        refine le_antisymm ?_ zero_le
        exact (measure_mono Set.inter_subset_left).trans_eq
          (idealComponentMeasure_prefixCyl_eq_zero_of_ne I hΛ hpos hne)]
    congr 1
    rw [idealComponentMeasure_def]; dsimp only
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (measurable_encodeSeq I p) ((measurableSet_prefixCyl p.1.2).inter hA),
      Measure.map_apply (measurable_encodeSeq I p) hA,
      Set.preimage_inter,
      show encodeSeq I p ⁻¹' prefixCyl p.1.2 = Set.univ from Set.eq_univ_of_forall
        (encodeSeq_mem_prefixCyl I p),
      Set.univ_inter]
  rw [hinter]
  let Z := firstHitTotalWeight I hΛ
  let pref : ℝ≥0∞ := ∏ z ∈ (firstHitIdeal p).toFinset \ (overlapLowerSet I).toFinset,
    ENNReal.ofReal (Λ (tailRayProj I z))
  let lat := bernoulliSeqMeasure hΛ (offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p))
  have hZ0 : Z ≠ 0 := (firstHitTotalWeight_pos I hΛ hpos hord).ne'
  have hZt : Z ≠ ⊤ := firstHitTotalWeight_ne_top I hΛ hpos
  have hpref0 : pref ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; exact fun z _ ↦ (ENNReal.ofReal_pos.mpr (hpos _)).ne'
  have hpreft : pref ≠ ⊤ := ENNReal.prod_ne_top (by simp)
  have hW_eq : firstHitWeight I hΛ p = pref * lat := firstHitWeight_def I hΛ p
  have hcomp_eq : idealComponentMeasure I hΛ p A =
      pref * bernoulliSeqMeasure hΛ (offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p) ∩
        encodeSeq I p ⁻¹' A) := by
    rw [idealComponentMeasure_def]; dsimp only
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_encodeSeq I p) hA,
      Measure.restrict_apply ((measurable_encodeSeq I p) hA), Set.inter_comm]
  rw [hW_eq, hcomp_eq, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hZt))
    (Or.inl (ENNReal.inv_ne_top.mpr hZ0)), inv_inv,
    ENNReal.mul_inv (Or.inl hpref0) (Or.inl hpreft)]
  calc (Z * (pref⁻¹ * lat⁻¹)) * (Z⁻¹ * (pref *
          bernoulliSeqMeasure hΛ (offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p) ∩
            encodeSeq I p ⁻¹' A)))
      = (Z * Z⁻¹) * (pref⁻¹ * pref) * (lat⁻¹ *
          bernoulliSeqMeasure hΛ (offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p) ∩
            encodeSeq I p ⁻¹' A)) := by ring
    _ = 1 * 1 * (lat⁻¹ *
          bernoulliSeqMeasure hΛ (offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p) ∩
            encodeSeq I p ⁻¹' A)) := by
        rw [ENNReal.mul_inv_cancel hZ0 hZt, ENNReal.inv_mul_cancel hpref0 hpreft]
    _ = lat⁻¹ *
          bernoulliSeqMeasure hΛ (offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p) ∩
            encodeSeq I p ⁻¹' A) := by simp

/-- Decoding the conditioned `idealCentralMeasure` past `p.1.1` recovers
`offsetLatticeBernoulliMeasure`. -/
theorem idealCentralMeasure_cond_map_decodeTail {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) (hord : AgreesWithOrder Λ) (p : FirstHitCode I)
    [m : MeasurableSpace (RayIndex I)ᵒᵈ] [instD : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ] :
    ((idealCentralMeasure I hΛ)[|prefixCyl p.1.2]).map (decodeTail I p.1.1) =
      offsetLatticeBernoulliMeasure hΛ (firstHitOffset I p) := by
  have hm_top : m = ⊤ :=
    MeasurableSpace.ext fun s ↦ ⟨fun _ ↦ MeasurableSpace.measurableSet_top,
      fun _ ↦ .of_discrete⟩
  clear instD; subst hm_top
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  rw [idealCentralMeasure_cond_eq_map_encodeSeq I hΛ hpos hord p,
    Measure.map_map (measurable_decodeTail I p.1.1) (measurable_encodeSeq I p)]
  have hid : decodeTail I p.1.1 ∘ encodeSeq I p = id :=
    funext fun r ↦ decodeTail_encodeSeq_eq
  rw [hid, Measure.map_id]

end IdealCentralMeasure

end Papers.arxiv_2210_08543
