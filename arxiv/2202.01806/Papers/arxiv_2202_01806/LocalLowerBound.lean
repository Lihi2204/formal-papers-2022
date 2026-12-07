module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Jiang, Mohamed Seif, Ravi Tandon, Ming
   Li, "Answering Count Queries for Genomic Data with Perfect Privacy", arXiv:2202.01806 (v2),
   https://arxiv.org/abs/2202.01806, DOI: https://doi.org/10.1109/TIFS.2023.3288812. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01806.LocalPrivacy
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Local Privacy Error Lower Bound (Theorem 3)

Formalization of the binary entropy inverse and the Fano-based information-theoretic lower bound
on per-user error probability for any locally perfectly private mechanism from `arXiv:2202.01806v2`
(Section IV-A and Appendix B):

## Main declarations

- `invBinEntropy`: lower-branch inverse $h^{-1} : [0, \log 2] \to [0, 1/2]$ of `Real.binEntropy`,
  together with `shannonEntropyRVReal_bool_eq_binEntropy`.
- `indepFun_snd_restrict_of_isLocallyPerfectlyPrivate`,
  `toReal_mutualInfoRV_snd_restrict_eq_zero`, `toReal_mutualInfoRV_snd_overlap_eq_zero`: local
  perfect privacy implies independence and zero mutual information between the mechanism output
  and both sensitive coordinates and overlap.
- `toReal_mutualInfoRV_query_snd_le_condEntropy_sensitive`,
  `toReal_mutualInfoRV_query_snd_le_condEntropy_nonSensitive_overlap`: privacy data-processing
  inequalities.
- `localErrorLowerBound`, `localErrorLowerBound_arg_le_binEntropy_localErrorProb`,
  `localErrorLowerBound_le_localErrorProb`: Theorem 3.

## Source correspondence

- `main.tex`: Theorem 3 (, Equation `(10)`,
  `main.tex:378-385`) and Appendix B (`main.tex:826-874`, Equations `(28)`–`(35)`).

## Formalization Notes

- Appendix B (`main.tex:852`, Equation `(31)`) writes
  $I(A; Y) = I(A; Y \mid \mathbf{X}_{\mathcal{S}})$, whereas local perfect privacy yields
  $I(A; Y) \le I((A, \mathbf{X}_{\mathcal{S}}); Y) \le H(A \mid \mathbf{X}_{\mathcal{S}})$
  (`toReal_mutualInfoRV_query_snd_le_condEntropy_sensitive`); Theorem 3 holds as stated. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2202_01806

/-! ### Binary Entropy Inverse and Boolean Entropy -/

section BinaryEntropyInverse

/-- Lower-branch inverse $h^{-1}(y) \in [0, 1/2]$ of the natural-log binary entropy function
`Real.binEntropy`. -/
def invBinEntropy (y : ℝ) : ℝ :=
  sSup {p : ℝ | p ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) ∧ Real.binEntropy p ≤ y}

/-- Definitional unfolding of `invBinEntropy`. -/
lemma invBinEntropy_def (y : ℝ) :
    invBinEntropy y =
      sSup {p : ℝ | p ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) ∧ Real.binEntropy p ≤ y} := by
  rfl

private lemma invBinEntropy_set_nonempty {y : ℝ} (hy : 0 ≤ y) :
    {p : ℝ | p ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) ∧ Real.binEntropy p ≤ y}.Nonempty :=
  ⟨0, ⟨le_rfl, by norm_num⟩, by simpa using hy⟩

private lemma invBinEntropy_set_bddAbove (y : ℝ) :
    BddAbove {p : ℝ | p ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) ∧ Real.binEntropy p ≤ y} :=
  ⟨2⁻¹, fun _ hp ↦ hp.1.2⟩

/-- For any `y ≥ 0`, `invBinEntropy y` lies in `[0, 1/2]`. -/
theorem invBinEntropy_mem_Icc {y : ℝ} (hy : 0 ≤ y) :
    invBinEntropy y ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) :=
  ⟨le_csSup (invBinEntropy_set_bddAbove y) ⟨⟨le_rfl, by norm_num⟩, by simpa using hy⟩,
    csSup_le (invBinEntropy_set_nonempty hy) fun _ hp ↦ hp.1.2⟩

private lemma exists_binEntropy_eq {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (Real.log 2)) :
    ∃ p ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ), Real.binEntropy p = y := by
  have himg := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    Real.binEntropy_continuous.continuousOn
  rw [Real.binEntropy_zero, Real.binEntropy_two_inv] at himg
  exact himg hy

/-- On `[0, 1/2]`, `invBinEntropy` is a left inverse of `Real.binEntropy`. -/
theorem invBinEntropy_binEntropy {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ)) :
    invBinEntropy (Real.binEntropy p) = p := by
  rw [invBinEntropy_def]
  refine IsGreatest.csSup_eq ⟨⟨hp, le_rfl⟩, fun q hq ↦ ?_⟩
  by_contra! hlt
  exact absurd hq.2 (not_le.mpr (Real.binEntropy_strictMonoOn hp hq.1 hlt))

/-- On `[0, Real.log 2]`, `invBinEntropy` is a right inverse of `Real.binEntropy`. -/
theorem binEntropy_invBinEntropy {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (Real.log 2)) :
    Real.binEntropy (invBinEntropy y) = y := by
  obtain ⟨p, hp, rfl⟩ := exists_binEntropy_eq hy
  rw [invBinEntropy_binEntropy hp]

/-- `invBinEntropy 0 = 0`. -/
@[simp] theorem invBinEntropy_zero : invBinEntropy 0 = 0 := by
  simpa using invBinEntropy_binEntropy ⟨le_rfl, by norm_num⟩

/-- `invBinEntropy (Real.log 2) = 2⁻¹`. -/
@[simp] theorem invBinEntropy_log_two : invBinEntropy (Real.log 2) = 2⁻¹ := by
  simpa using invBinEntropy_binEntropy ⟨by norm_num, le_rfl⟩

/-- On `[0, 1]`, `invBinEntropy (Real.binEntropy p) = min p (1 - p)`. -/
theorem invBinEntropy_binEntropy_eq_min {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    invBinEntropy (Real.binEntropy p) = min p (1 - p) := by
  by_cases h : p ≤ 2⁻¹
  · rw [invBinEntropy_binEntropy ⟨hp.1, h⟩, min_eq_left (by linarith)]
  · have h' : 1 - p ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) := ⟨by linarith [hp.2], by linarith⟩
    rw [← Real.binEntropy_one_sub p, invBinEntropy_binEntropy h', min_eq_right (by linarith)]

/-- Monotonicity of `invBinEntropy` on `[0, ∞)`. -/
theorem invBinEntropy_mono {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (h : y₁ ≤ y₂) :
    invBinEntropy y₁ ≤ invBinEntropy y₂ :=
  csSup_le_csSup (invBinEntropy_set_bddAbove y₂) (invBinEntropy_set_nonempty hy₁)
    fun _ ⟨hp1, hp2⟩ ↦ ⟨hp1, hp2.trans h⟩

/-- Inversion inequality: if `y ∈ [0, Real.log 2]`, `p ∈ [0, 1]`, and `y ≤ Real.binEntropy p`,
then `invBinEntropy y ≤ p`. -/
theorem invBinEntropy_le_of_le_binEntropy {y p : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (Real.log 2))
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (h : y ≤ Real.binEntropy p) :
    invBinEntropy y ≤ p := by
  by_cases hp2 : p ≤ 2⁻¹
  · have hq : invBinEntropy y ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) := invBinEntropy_mem_Icc hy.1
    have hle : Real.binEntropy (invBinEntropy y) ≤ Real.binEntropy p := by
      rw [binEntropy_invBinEntropy hy]
      exact h
    by_contra! hlt
    exact absurd hle (not_le.mpr (Real.binEntropy_strictMonoOn ⟨hp.1, hp2⟩ hq hlt))
  · exact (invBinEntropy_mem_Icc hy.1).2.trans (le_of_not_ge hp2)

/-- Real-valued Shannon entropy of any a.e.-measurable `Bool`-valued random variable equals
`Real.binEntropy` of its `true` probability. -/
theorem shannonEntropyRVReal_bool_eq_binEntropy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {U : Ω → Bool} (hU : AEMeasurable U μ) :
    shannonEntropyRVReal U μ = Real.binEntropy (μ.real {ω | U ω = true}) := by
  have instMapU : IsProbabilityMeasure (μ.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool]
  have htrue : (μ.map U).real {true} = μ.real {ω | U ω = true} := by
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hU (measurableSet_singleton true)]
    rfl
  have hfalse : (μ.map U).real {false} = 1 - μ.real {ω | U ω = true} := by
    rw [← htrue,
      show ({false} : Set Bool) = ({true} : Set Bool)ᶜ by ext b; cases b <;> simp,
      MeasureTheory.probReal_compl_eq_one_sub (measurableSet_singleton true)]
  rw [htrue, hfalse, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

end BinaryEntropyInverse

/-! ### Theorem 3: Information-Theoretic Lower Bound on `localErrorProb` -/

section Theorem3LowerBound

variable {N : ℕ} {𝒳 : Type*}

/-- Fano-type information-theoretic lower bound on per-user error probability for any locally
perfectly private mechanism. -/
def localErrorLowerBound [Fintype 𝒳] [DecidableEq 𝒳] [MeasurableSpace 𝒳]
    (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳) : ℝ :=
  invBinEntropy
    (shannonEntropyRVReal (localQueryAns L v) P.toMeasure -
      min (condEntropyRVReal (localNonSensitiveAns L S v) (localOverlapAns L S v) P.toMeasure)
        (condEntropyRVReal (localQueryAns L v) S.restrict P.toMeasure))

/-- Definitional unfolding of `localErrorLowerBound`. -/
lemma localErrorLowerBound_def [Fintype 𝒳] [DecidableEq 𝒳] [MeasurableSpace 𝒳]
    (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳) :
    localErrorLowerBound P L S v =
      invBinEntropy
        (shannonEntropyRVReal (localQueryAns L v) P.toMeasure -
          min (condEntropyRVReal (localNonSensitiveAns L S v) (localOverlapAns L S v) P.toMeasure)
            (condEntropyRVReal (localQueryAns L v) S.restrict P.toMeasure)) := by
  rfl

/-- The argument to `invBinEntropy` in `localErrorLowerBound` unconditionally lies in
`[0, Real.log 2]`. -/
theorem localErrorLowerBound_arg_mem_Icc [Fintype 𝒳] [DecidableEq 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳) :
    shannonEntropyRVReal (localQueryAns L v) P.toMeasure -
        min (condEntropyRVReal (localNonSensitiveAns L S v) (localOverlapAns L S v) P.toMeasure)
          (condEntropyRVReal (localQueryAns L v) S.restrict P.toMeasure) ∈
      Set.Icc (0 : ℝ) (Real.log 2) := by
  have h1 :
      0 ≤ condEntropyRVReal (localNonSensitiveAns L S v) (localOverlapAns L S v) P.toMeasure :=
    condEntropyRVReal_nonneg _ _ _
  have h2 : 0 ≤ condEntropyRVReal (localQueryAns L v) S.restrict P.toMeasure :=
    condEntropyRVReal_nonneg _ _ _
  have hle :
      condEntropyRVReal (localQueryAns L v) S.restrict P.toMeasure ≤
        shannonEntropyRVReal (localQueryAns L v) P.toMeasure :=
    condEntropyRVReal_le_shannonEntropyRVReal Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
  have hcard : shannonEntropyRVReal (localQueryAns L v) P.toMeasure ≤ Real.log 2 := by
    have instMapQ : IsProbabilityMeasure (P.toMeasure.map (localQueryAns L v)) :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
    simpa [shannonEntropyRVReal_def, Fintype.card_bool] using
      shannonEntropyReal_le_log_card (P.toMeasure.map (localQueryAns L v))
  refine ⟨?_, ?_⟩
  · linarith [min_le_right
      (condEntropyRVReal (localNonSensitiveAns L S v) (localOverlapAns L S v) P.toMeasure)
      (condEntropyRVReal (localQueryAns L v) S.restrict P.toMeasure)]
  · linarith [le_min h1 h2]

/-- `localErrorLowerBound P L S v` lies in `[0, 1/2]`. -/
theorem localErrorLowerBound_mem_Icc [Fintype 𝒳] [DecidableEq 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳) :
    localErrorLowerBound P L S v ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) :=
  invBinEntropy_mem_Icc (localErrorLowerBound_arg_mem_Icc P L S v).1

/-- Per-user error probability `localErrorProb` always lies in `[0, 1]`. -/
theorem localErrorProb_mem_Icc [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L : Finset (Fin N)) (v : L → 𝒳) (W : DiscreteChannel (Fin N → 𝒳) Bool) :
    localErrorProb P L v W ∈ Set.Icc (0 : ℝ) 1 := by
  rw [localErrorProb_def, Set.mem_Icc]
  refine ⟨Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  refine (Finset.sum_le_sum fun x _ ↦ ?_).trans_eq (PMF.sum_toReal_eq_one P)
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg
    (ENNReal.toReal_mono ENNReal.one_ne_top ((W x).coe_le_one _))

private lemma measure_eq_of_singleton_real {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : α, μ.real {x} = ν.real {x}) : μ = ν := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  ext s _
  have hs : ∀ ρ : Measure α, ρ s = ∑ x ∈ Finset.univ.filter (· ∈ s), ρ {x} := fun ρ ↦ by
    have hset : s = ((Finset.univ.filter (· ∈ s) : Finset α) : Set α) := by ext x; simp
    conv_lhs => rw [hset]
    rw [← sum_measure_singleton]
  rw [hs μ, hs ν]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ {x}) (measure_ne_top ν {x})).mp (h x)

private lemma map_fst_channelJointPMF_toMeasure [MeasurableSpace 𝒳]
    (P : PMF (Fin N → 𝒳)) (W : DiscreteChannel (Fin N → 𝒳) Bool) :
    (channelJointPMF P W).toMeasure.map Prod.fst = P.toMeasure := by
  rw [PMF.toMeasure_map Prod.fst (channelJointPMF P W) measurable_fst, map_fst_channelJointPMF]

private lemma shannonEntropyRVReal_comp_fst [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : PMF (Fin N → 𝒳)) (W : DiscreteChannel (Fin N → 𝒳) Bool)
    {α : Type*} [Fintype α] [MeasurableSpace α] (f : (Fin N → 𝒳) → α) :
    shannonEntropyRVReal (fun p : (Fin N → 𝒳) × Bool ↦ f p.1) (channelJointPMF P W).toMeasure =
      shannonEntropyRVReal f P.toMeasure := by
  rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
    show (fun p : (Fin N → 𝒳) × Bool ↦ f p.1) = f ∘ Prod.fst from rfl,
    ← Measure.map_map Measurable.of_discrete measurable_fst, map_fst_channelJointPMF_toMeasure]

private lemma condEntropyRVReal_comp_fst [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : PMF (Fin N → 𝒳)) (W : DiscreteChannel (Fin N → 𝒳) Bool)
    {α β : Type*} [Fintype α] [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    (f : (Fin N → 𝒳) → α) (g : (Fin N → 𝒳) → β) :
    condEntropyRVReal (fun p : (Fin N → 𝒳) × Bool ↦ f p.1)
        (fun p : (Fin N → 𝒳) × Bool ↦ g p.1) (channelJointPMF P W).toMeasure =
      condEntropyRVReal f g P.toMeasure := by
  rw [condEntropyRVReal_def, condEntropyRVReal_def,
    show (fun p : (Fin N → 𝒳) × Bool ↦ (f p.1, g p.1)) = (fun x ↦ (f x, g x)) ∘ Prod.fst
      from rfl,
    ← Measure.map_map (Measurable.of_discrete.prodMk Measurable.of_discrete) measurable_fst,
    map_fst_channelJointPMF_toMeasure]

/-- Real-valued singleton measure of a `PMF` equals `(p x).toReal`. -/
lemma measureReal_toMeasure_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (x : α) :
    p.toMeasure.real {x} = (p x).toReal := by
  rw [Measure.real, p.toMeasure_apply_singleton x (measurableSet_singleton x)]

/-- Under local perfect privacy, the released output `Y = Prod.snd` is independent of the
sensitive coordinates `S.restrict ∘ Prod.fst` under `(channelJointPMF P W).toMeasure`. -/
theorem indepFun_snd_restrict_of_isLocallyPerfectlyPrivate [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {P : PMF (Fin N → 𝒳)} {S : Finset (Fin N)}
    {W : DiscreteChannel (Fin N → 𝒳) Bool} (hpriv : IsLocallyPerfectlyPrivate P S W) :
    Prod.snd ⟂ᵢ[(channelJointPMF P W).toMeasure]
      (fun p : (Fin N → 𝒳) × Bool ↦ S.restrict p.1) := by
  set μ := (channelJointPMF P W).toMeasure
  refine (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
    Measurable.of_discrete.aemeasurable).mpr ?_
  have instMapPair : IsProbabilityMeasure (μ.map fun p : (Fin N → 𝒳) × Bool ↦
      (p.2, S.restrict p.1)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have instMapSnd : IsProbabilityMeasure (μ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have instMapFst : IsProbabilityMeasure (μ.map fun p : (Fin N → 𝒳) × Bool ↦ S.restrict p.1) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  refine measure_eq_of_singleton_real fun ⟨y, xS⟩ ↦ ?_
  have h1 : (μ.map fun p : (Fin N → 𝒳) × Bool ↦ (p.2, S.restrict p.1)).real
        ({(y, xS)} : Set (Bool × (S → 𝒳))) =
      ((channelJointPMF P W).map (fun p ↦ (p.2, S.restrict p.1)) (y, xS)).toReal := by
    rw [PMF.toMeasure_map _ (channelJointPMF P W) Measurable.of_discrete,
      measureReal_toMeasure_singleton]
  have h2 : μ.map Prod.snd = (channelOutputPMF P W).toMeasure := by
    rw [PMF.toMeasure_map Prod.snd (channelJointPMF P W) measurable_snd,
      map_snd_channelJointPMF]
  have h3 : (μ.map fun p : (Fin N → 𝒳) × Bool ↦ S.restrict p.1) =
      (marginalPMF P S).toMeasure := by
    rw [show (fun p : (Fin N → 𝒳) × Bool ↦ S.restrict p.1) = S.restrict ∘ Prod.fst from rfl,
      ← Measure.map_map Measurable.of_discrete measurable_fst,
      map_fst_channelJointPMF_toMeasure, PMF.toMeasure_map _ P Measurable.of_discrete,
      marginalPMF_def]
  have hprod : ((μ.map Prod.snd).prod (μ.map fun p : (Fin N → 𝒳) × Bool ↦ S.restrict p.1)).real
        ({(y, xS)} : Set (Bool × (S → 𝒳))) =
      (channelOutputPMF P W y).toReal * blockProb P S xS := by
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      h2, h3, ← Measure.real, ← Measure.real, measureReal_toMeasure_singleton,
      measureReal_toMeasure_singleton, blockProb_def]
  rw [h1, hprod]
  rw [isLocallyPerfectlyPrivate_def] at hpriv
  exact hpriv y xS

/-- Under local perfect privacy, the mutual information between the output `Y` and the sensitive
subsequence `X_S` vanishes. -/
theorem toReal_mutualInfoRV_snd_restrict_eq_zero [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {P : PMF (Fin N → 𝒳)} {S : Finset (Fin N)}
    {W : DiscreteChannel (Fin N → 𝒳) Bool} (hpriv : IsLocallyPerfectlyPrivate P S W) :
    (mutualInfoRV Prod.snd (fun p : (Fin N → 𝒳) × Bool ↦ S.restrict p.1)
      (channelJointPMF P W).toMeasure).toReal = 0 := by
  have hmi : mutualInfoRV Prod.snd (fun p : (Fin N → 𝒳) × Bool ↦ S.restrict p.1)
      (channelJointPMF P W).toMeasure = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun measurable_snd.aemeasurable
      Measurable.of_discrete.aemeasurable).mpr
      (indepFun_snd_restrict_of_isLocallyPerfectlyPrivate hpriv)
  simp [hmi]

/-- Under local perfect privacy, the released output `Y` is independent of the overlap indicator
`localOverlapAns L S v`, so their mutual information vanishes. -/
theorem toReal_mutualInfoRV_snd_overlap_eq_zero [Finite 𝒳] [DecidableEq 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {P : PMF (Fin N → 𝒳)} {L S : Finset (Fin N)} {v : L → 𝒳}
    {W : DiscreteChannel (Fin N → 𝒳) Bool} (hpriv : IsLocallyPerfectlyPrivate P S W) :
    (mutualInfoRV Prod.snd (fun p : (Fin N → 𝒳) × Bool ↦ localOverlapAns L S v p.1)
      (channelJointPMF P W).toMeasure).toReal = 0 := by
  let gOv : (S → 𝒳) → Bool := fun xS ↦
    decide (restrictStoOverlap L S xS = restrictRefOverlap L S v)
  have hcomp : (fun p : (Fin N → 𝒳) × Bool ↦ localOverlapAns L S v p.1) =
      gOv ∘ (fun p : (Fin N → 𝒳) × Bool ↦ S.restrict p.1) := by
    funext p
    simp only [Function.comp_apply, localOverlapAns_def, gOv, restrictStoOverlap_restrict]
  have hind : Prod.snd ⟂ᵢ[(channelJointPMF P W).toMeasure]
      (fun p : (Fin N → 𝒳) × Bool ↦ localOverlapAns L S v p.1) := by
    rw [hcomp]
    exact (indepFun_snd_restrict_of_isLocallyPerfectlyPrivate hpriv).comp measurable_id
      Measurable.of_discrete
  have hmi : mutualInfoRV Prod.snd (fun p : (Fin N → 𝒳) × Bool ↦ localOverlapAns L S v p.1)
      (channelJointPMF P W).toMeasure = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun measurable_snd.aemeasurable
      Measurable.of_discrete.aemeasurable).mpr hind
  simp [hmi]

private lemma toReal_mutualInfoRV_prod_le_condEntropyRVReal
    {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Finite γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → α} {W : Ω → β} {Y : Ω → γ}
    (hU : AEMeasurable U μ) (hW : AEMeasurable W μ) (hY : AEMeasurable Y μ)
    (hind : Y ⟂ᵢ[μ] W) :
    (mutualInfoRV (fun ω ↦ (U ω, W ω)) Y μ).toReal ≤ condEntropyRVReal U W μ := by
  let _ : Fintype γ := Fintype.ofFinite γ
  rw [mutualInfoRV_comm (hU.prodMk hW) hY,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY (hU.prodMk hW)]
  have hYW : condEntropyRVReal Y W μ = shannonEntropyRVReal Y μ :=
    (condEntropyRVReal_eq_shannonEntropyRVReal_iff hY hW).mpr hind
  have hcmi : condMutualInfoRVReal Y U W μ = condMutualInfoRVReal U Y W μ :=
    condMutualInfoRVReal_comm hY hU hW
  rw [← hYW, ← condMutualInfoRVReal_eq_cond_sub hY hU hW, hcmi,
    condMutualInfoRVReal_eq_cond_sub hU hY hW]
  linarith [condEntropyRVReal_nonneg U (fun ω ↦ (Y ω, W ω)) μ]

/-- Privacy data-processing inequality:
$I(A; Y) \le I((A, \mathbf{X}_{\mathcal{S}}); Y) \le H(A \mid \mathbf{X}_{\mathcal{S}})$. -/
theorem toReal_mutualInfoRV_query_snd_le_condEntropy_sensitive [Fintype 𝒳] [DecidableEq 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] {P : PMF (Fin N → 𝒳)}
    (L S : Finset (Fin N)) (v : L → 𝒳) {W : DiscreteChannel (Fin N → 𝒳) Bool}
    (hpriv : IsLocallyPerfectlyPrivate P S W) :
    (mutualInfoRV (fun p : (Fin N → 𝒳) × Bool ↦ localQueryAns L v p.1) Prod.snd
      (channelJointPMF P W).toMeasure).toReal ≤
      condEntropyRVReal (localQueryAns L v) S.restrict P.toMeasure := by
  set μ := (channelJointPMF P W).toMeasure
  let rvA : (Fin N → 𝒳) × Bool → Bool := fun p ↦ localQueryAns L v p.1
  let rvXS : (Fin N → 𝒳) × Bool → (S → 𝒳) := fun p ↦ S.restrict p.1
  have hdpi : mutualInfoRV rvA Prod.snd μ ≤ mutualInfoRV (fun p ↦ (rvA p, rvXS p)) Prod.snd μ :=
    mutualInfoRV_comp_le (f := Prod.fst) (g := id)
      (Measurable.of_discrete.prodMk Measurable.of_discrete).aemeasurable
      measurable_snd.aemeasurable measurable_fst measurable_id
  have hle : (mutualInfoRV rvA Prod.snd μ).toReal ≤
      (mutualInfoRV (fun p ↦ (rvA p, rvXS p)) Prod.snd μ).toReal :=
    ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype _ _ μ) hdpi
  have hcr : (mutualInfoRV (fun p ↦ (rvA p, rvXS p)) Prod.snd μ).toReal ≤
      condEntropyRVReal rvA rvXS μ :=
    toReal_mutualInfoRV_prod_le_condEntropyRVReal Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable measurable_snd.aemeasurable
      (indepFun_snd_restrict_of_isLocallyPerfectlyPrivate hpriv)
  have hred : condEntropyRVReal rvA rvXS μ =
      condEntropyRVReal (localQueryAns L v) S.restrict P.toMeasure :=
    condEntropyRVReal_comp_fst P W (localQueryAns L v) S.restrict
  exact hle.trans (hcr.trans_eq hred)

/-- Privacy data-processing inequality for non-sensitive and overlap indicators:
$I(A; Y) \le I((A_{\bar{\mathcal{L}}}, A_{\mathcal{L}\cap\mathcal{S}}); Y) \le
H(A_{\bar{\mathcal{L}}} \mid A_{\mathcal{L}\cap\mathcal{S}})$. -/
theorem toReal_mutualInfoRV_query_snd_le_condEntropy_nonSensitive_overlap [Finite 𝒳]
    [DecidableEq 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] {P : PMF (Fin N → 𝒳)}
    (L S : Finset (Fin N)) (v : L → 𝒳) {W : DiscreteChannel (Fin N → 𝒳) Bool}
    (hpriv : IsLocallyPerfectlyPrivate P S W) :
    (mutualInfoRV (fun p : (Fin N → 𝒳) × Bool ↦ localQueryAns L v p.1) Prod.snd
      (channelJointPMF P W).toMeasure).toReal ≤
      condEntropyRVReal (localNonSensitiveAns L S v) (localOverlapAns L S v) P.toMeasure := by
  set μ := (channelJointPMF P W).toMeasure
  let rvALbar : (Fin N → 𝒳) × Bool → Bool := fun p ↦ localNonSensitiveAns L S v p.1
  let rvAov : (Fin N → 𝒳) × Bool → Bool := fun p ↦ localOverlapAns L S v p.1
  have hcomp : (fun p : (Fin N → 𝒳) × Bool ↦ localQueryAns L v p.1) =
      (fun z : Bool × Bool ↦ z.1 && z.2) ∘ (fun p ↦ (rvALbar p, rvAov p)) := by
    funext p; exact localQueryAns_eq_and L S v p.1
  have hdpi : mutualInfoRV (fun p ↦ localQueryAns L v p.1) Prod.snd μ ≤
      mutualInfoRV (fun p ↦ (rvALbar p, rvAov p)) Prod.snd μ := by
    rw [hcomp]
    exact mutualInfoRV_comp_le (g := id)
      (Measurable.of_discrete.prodMk Measurable.of_discrete).aemeasurable
      measurable_snd.aemeasurable Measurable.of_discrete measurable_id
  have hle : (mutualInfoRV (fun p ↦ localQueryAns L v p.1) Prod.snd μ).toReal ≤
      (mutualInfoRV (fun p ↦ (rvALbar p, rvAov p)) Prod.snd μ).toReal :=
    ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype _ _ μ) hdpi
  let gOv : (S → 𝒳) → Bool := fun xS ↦
    decide (restrictStoOverlap L S xS = restrictRefOverlap L S v)
  have hov_eq : rvAov = gOv ∘ (fun p : (Fin N → 𝒳) × Bool ↦ S.restrict p.1) := by
    funext p; simp only [rvAov, gOv, Function.comp_apply, localOverlapAns_def,
      restrictStoOverlap_restrict]
  have hind : Prod.snd ⟂ᵢ[μ] rvAov := by
    rw [hov_eq]
    exact (indepFun_snd_restrict_of_isLocallyPerfectlyPrivate hpriv).comp measurable_id
      Measurable.of_discrete
  have hcr : (mutualInfoRV (fun p ↦ (rvALbar p, rvAov p)) Prod.snd μ).toReal ≤
      condEntropyRVReal rvALbar rvAov μ :=
    toReal_mutualInfoRV_prod_le_condEntropyRVReal Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable measurable_snd.aemeasurable hind
  have hred : condEntropyRVReal rvALbar rvAov μ =
      condEntropyRVReal (localNonSensitiveAns L S v) (localOverlapAns L S v) P.toMeasure :=
    condEntropyRVReal_comp_fst P W (localNonSensitiveAns L S v) (localOverlapAns L S v)
  exact hle.trans (hcr.trans_eq hred)

private lemma measureReal_ne_channelJointPMF [Fintype 𝒳] [DecidableEq 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : PMF (Fin N → 𝒳)) (L : Finset (Fin N)) (v : L → 𝒳)
    (W : DiscreteChannel (Fin N → 𝒳) Bool) :
    (channelJointPMF P W).toMeasure.real
        {p : (Fin N → 𝒳) × Bool | p.2 ≠ localQueryAns L v p.1} =
      localErrorProb P L v W := by
  let s : Set ((Fin N → 𝒳) × Bool) := {p | p.2 ≠ localQueryAns L v p.1}
  rw [Measure.real, (channelJointPMF P W).toMeasure_apply (s := s) MeasurableSet.of_discrete,
    tsum_fintype,
    ENNReal.toReal_sum fun p _ ↦ by
      by_cases hp : p ∈ s
      · simp [hp, (channelJointPMF P W).apply_ne_top p]
      · simp [hp],
    Fintype.sum_prod_type, localErrorProb_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (!localQueryAns L v x)]
  · have hmem : (x, !localQueryAns L v x) ∈ s := by
      cases hq : localQueryAns L v x <;> simp [s, hq]
    simp [hmem, channelJointPMF_apply, ENNReal.toReal_mul]
  · intro y _ hy
    have hnot : (x, y) ∉ s := by
      cases y <;> cases hq : localQueryAns L v x <;> simp_all [s]
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Entropy form of the privacy error lower bound:
$h(A) - \min\{h(A_{\bar{\mathcal{L}}} \mid A_{\mathcal{L}\cap\mathcal{S}}),
h(A \mid \mathbf{X}_{\mathcal{S}})\} \le h(P_e)$. -/
theorem localErrorLowerBound_arg_le_binEntropy_localErrorProb [Fintype 𝒳] [DecidableEq 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) {W : DiscreteChannel (Fin N → 𝒳) Bool}
    (hpriv : IsLocallyPerfectlyPrivate P S W) :
    shannonEntropyRVReal (localQueryAns L v) P.toMeasure -
        min (condEntropyRVReal (localNonSensitiveAns L S v) (localOverlapAns L S v) P.toMeasure)
          (condEntropyRVReal (localQueryAns L v) S.restrict P.toMeasure) ≤
      Real.binEntropy (localErrorProb P L v W) := by
  set μ := (channelJointPMF P W).toMeasure
  let rvA : (Fin N → 𝒳) × Bool → Bool := fun p ↦ localQueryAns L v p.1
  have hfano := condEntropyRVReal_le_binEntropy_of_card_two
    (X := Bool) (Y := Bool) (U := rvA) (V := Prod.snd) (P := μ) (gHat := id)
    Fintype.card_bool Measurable.of_discrete.aemeasurable measurable_snd.aemeasurable
    measurable_id
  dsimp only [id_eq] at hfano
  rw [measureReal_ne_channelJointPMF P L v W] at hfano
  have hmi : condEntropyRVReal rvA Prod.snd μ =
      shannonEntropyRVReal rvA μ - (mutualInfoRV rvA Prod.snd μ).toReal := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal Measurable.of_discrete.aemeasurable
      measurable_snd.aemeasurable]
    ring
  have hA : shannonEntropyRVReal rvA μ = shannonEntropyRVReal (localQueryAns L v) P.toMeasure :=
    shannonEntropyRVReal_comp_fst P W (localQueryAns L v)
  have hmin : (mutualInfoRV rvA Prod.snd μ).toReal ≤
      min (condEntropyRVReal (localNonSensitiveAns L S v) (localOverlapAns L S v) P.toMeasure)
        (condEntropyRVReal (localQueryAns L v) S.restrict P.toMeasure) :=
    le_min (toReal_mutualInfoRV_query_snd_le_condEntropy_nonSensitive_overlap L S v hpriv)
      (toReal_mutualInfoRV_query_snd_le_condEntropy_sensitive L S v hpriv)
  linarith

/-- Information-theoretic error lower bound: for every locally perfectly private mechanism `W`,
`localErrorLowerBound P L S v ≤ localErrorProb P L v W`. -/
theorem localErrorLowerBound_le_localErrorProb [Fintype 𝒳] [DecidableEq 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    {W : DiscreteChannel (Fin N → 𝒳) Bool} (hpriv : IsLocallyPerfectlyPrivate P S W) :
    localErrorLowerBound P L S v ≤ localErrorProb P L v W :=
  invBinEntropy_le_of_le_binEntropy (localErrorLowerBound_arg_mem_Icc P L S v)
    (localErrorProb_mem_Icc P L v W)
    (localErrorLowerBound_arg_le_binEntropy_localErrorProb P L S v hpriv)

end Theorem3LowerBound

end Papers.arxiv_2202_01806
end
end
