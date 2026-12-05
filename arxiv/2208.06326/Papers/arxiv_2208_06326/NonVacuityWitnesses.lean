module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengnan Gao, Tengyao Wang, "Sparse change
   detection in high-dimensional linear regression", arXiv:2208.06326,
   https://arxiv.org/abs/2208.06326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06326.MultipleChangepoints
public import Papers.arxiv_2208_06326.PropositionWtWz
public import Papers.arxiv_2208_06326.SingleChangepoint
public import Papers.arxiv_2208_06326.SingleChangepointSampleSplit

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Unconditional Non-Vacuity Witnesses for Headline Theorems

This module provides unconditional, non-degenerate joint-hypothesis witness theorems (with zero
unproved `: Prop` hypotheses and nontrivial dimensions/signals `p ≥ 2`, `θ ≠ 0`, `ν ≥ 1`, `M ≥ 1`)
showing that the hypotheses of `prop_WtWz`, `thm_test`, `prop_projAngle`, `thm_localisationRate2`,
`thm_localisationRate3`, `thm_multiple_prob_ge_of_twelve_le`, and `cor_multiple` are simultaneously
satisfiable.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix

/-! ### 1. Deterministic Regime and Sequence Witnesses -/

private def witnessN (p : ℕ) : ℕ := 10 * p + 20

private def witnessSingleZ (p : ℕ) : ℕ := 5 * p + 10

private theorem witnessSingleRegime :
    IsSingleChangepointRegime witnessN witnessSingleZ (1 / 2) (9 / 10) := by
  rw [isSingleChangepointRegime_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · refine eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩
    dsimp [witnessN, witnessSingleZ]; omega
  · have hfun : (fun p : ℕ ↦ (witnessSingleZ p : ℝ) / (witnessN p : ℝ)) =
        fun _ : ℕ ↦ (1 / 2 : ℝ) := by
      funext p
      have hpos : (0 : ℝ) < (p : ℝ) + 2 := by positivity
      calc ((5 * p + 10 : ℕ) : ℝ) / ((10 * p + 20 : ℕ) : ℝ)
          = (5 * ((p : ℝ) + 2)) / (10 * ((p : ℝ) + 2)) := by push_cast; ring
        _ = 1 / 2 := by field_simp [hpos.ne']; norm_num
    rw [hfun]; exact tendsto_const_nhds
  · have hlim : Tendsto (fun p : ℕ ↦ (9 / 10 : ℝ) + (2 : ℝ) / (10 * (p : ℝ) + 20))
        atTop (𝓝 ((9 / 10 : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add
          tendsto_const_nhds))
    rw [add_zero] at hlim
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun p _ ↦ ?_⟩)
    have hp0 : (0 : ℝ) < (p : ℝ) + 2 := by positivity
    dsimp [witnessN]
    push_cast
    field_simp [hp0.ne']
    ring

private def witnessMultiZ (p : ℕ) : Fin 3 → ℕ := ![0, 5 * p + 10, 10 * p + 20]

private def witnessMultiTau : Fin 3 → ℝ := ![0, 1 / 2, 1]

private theorem witnessMultiRegime :
    IsMultipleChangepointRegime (ν := 1) witnessN witnessMultiZ
      witnessMultiTau (9 / 10) (1 / 3) := by
  rw [isMultipleChangepointRegime_iff]
  have hsingle := (isSingleChangepointRegime_iff.mp witnessSingleRegime).2.2.2.2.2.2
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, hsingle, ?_⟩
  · refine eventually_atTop.mpr ⟨1, fun p hp ↦ ⟨by dsimp [witnessN]; omega, ?_, fun r ↦ ?_⟩⟩
    · rw [isChangepointGrid_iff]
      refine ⟨rfl, rfl, fun a b hab ↦ ?_⟩
      fin_cases a <;> fin_cases b <;> simp_all [witnessMultiZ, witnessN]; omega
    · fin_cases r
      · dsimp [witnessMultiZ, witnessN]; push_cast; linarith
      · dsimp [witnessMultiZ, witnessN]; push_cast; linarith
  · intro i
    fin_cases i
    · simp [witnessMultiZ, witnessMultiTau]
    · have hsingle_z := (isSingleChangepointRegime_iff.mp witnessSingleRegime).2.2.2.2.2.1
      simpa [witnessMultiZ, witnessMultiTau, witnessSingleZ] using hsingle_z
    · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun p _ ↦ ?_⟩)
      have hpos : (0 : ℝ) < ((10 * p + 20 : ℕ) : ℝ) := by positivity
      dsimp [witnessMultiZ, witnessN]
      exact (div_self hpos.ne').symm

private def witnessUnitVec (p : ℕ) : EuclideanSpace ℝ (Fin p) :=
  if h : 0 < p then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0

private theorem norm_witnessUnitVec {p : ℕ} (hp : 1 ≤ p) : ‖witnessUnitVec p‖ = 1 := by
  have hp0 : 0 < p := hp
  simp [witnessUnitVec, hp0]

private theorem l0Norm_witnessUnitVec {p : ℕ} (hp : 1 ≤ p) : l0Norm (witnessUnitVec p) ≤ 1 := by
  have hp0 : 0 < p := hp
  rw [l0Norm_def]
  simp only [witnessUnitVec, hp0, ↓reduceDIte]
  refine (Finset.card_le_card (Finset.subset_singleton_iff.mpr ?_)).trans
    (Finset.card_singleton ⟨0, hp0⟩).le
  refine Or.inr (Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun j hj ↦ ?_⟩)
  · simp [mem_l0Support_iff]
  · rw [mem_l0Support_iff] at hj
    by_contra hne
    have h0 : (EuclideanSpace.single ⟨0, hp0⟩ (1 : ℝ)) j = 0 := by
      simp [Ne.symm hne]
    exact hj h0

private theorem tendsto_one_mul_log_div_witnessN :
    Tendsto (fun p : ℕ ↦ ((1 : ℕ) : ℝ) * Real.log (p : ℝ) / (witnessN p : ℝ))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun p : ℕ ↦ Real.log (p : ℝ) / (p : ℝ)) atTop (𝓝 0) :=
    (((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).congr fun p ↦ by simp [Real.rpow_one]
  have hmul : Tendsto (fun p : ℕ ↦ (1 / 10 : ℝ) * (Real.log (p : ℝ) / (p : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
    (eventually_atTop.mpr ⟨1, fun p hp ↦ div_nonneg
      (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hp)))
      (Nat.cast_nonneg _)⟩)
    (eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hn_pos : (0 : ℝ) < (witnessN p : ℝ) := by dsimp [witnessN]; positivity
  calc ((1 : ℕ) : ℝ) * Real.log (p : ℝ) / (witnessN p : ℝ)
      = Real.log (p : ℝ) / (10 * (p : ℝ) + 20) := by dsimp [witnessN]; push_cast; ring
    _ ≤ Real.log (p : ℝ) / (10 * (p : ℝ)) :=
        div_le_div_of_nonneg_left hlog_nn (by positivity) (by linarith)
    _ = (1 / 10 : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by ring

/-! ### 2. Independent Probability Space Construction for Gaussian Sequences and Unit Triangle -/

private theorem iIndepFun_pi_one {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] :
    iIndepFun (fun (m : Fin 1) (f : Fin 1 → α) ↦ f m) (Measure.pi fun _ : Fin 1 ↦ ν) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s _
  by_cases h0 : (0 : Fin 1) ∈ S
  · have hS : S = {0} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, fun i _ ↦ Subsingleton.elim i 0⟩
    subst hS
    simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton]
  · have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
      h0 (Subsingleton.elim i 0 ▸ hi)
    subst hS
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, measure_univ,
      Finset.prod_empty]

private theorem iIndepFun_precomp {ι Ω Ω' : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {μ : Measure Ω} {ν : Measure Ω'} {φ : Ω → Ω'} {f : (i : ι) → Ω' → β i}
    (hmp : MeasurePreserving φ μ ν) (hfm : ∀ i, Measurable (f i)) (hf : iIndepFun f ν) :
    iIndepFun (fun i ω ↦ f i (φ ω)) μ := by
  have hf_eq := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hf
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s hs
  have h1 : (⋂ i ∈ S, (fun ω ↦ f i (φ ω)) ⁻¹' s i) = φ ⁻¹' (⋂ i ∈ S, f i ⁻¹' s i) := by
    ext ω; simp
  have hm_pre : MeasurableSet (⋂ i ∈ S, f i ⁻¹' s i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ (hfm i) (hs i hi)
  rw [h1, hmp.measure_preimage hm_pre.nullMeasurableSet, hf_eq S hs]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [show (fun ω ↦ f i (φ ω)) ⁻¹' s i = φ ⁻¹' (f i ⁻¹' s i) from rfl,
    hmp.measure_preimage ((hfm i) (hs i hi)).nullMeasurableSet]

private theorem indepFun_precomp {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} {ν : Measure Ω'}
    {φ : Ω → Ω'} {f : Ω' → α} {g : Ω' → β}
    (hmp : MeasurePreserving φ μ ν) (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hfg : IndepFun f g ν) :
    IndepFun (f ∘ φ) (g ∘ φ) μ := by
  have hfg_eq := indepFun_iff_measure_inter_preimage_eq_mul.mp hfg
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 : (f ∘ φ) ⁻¹' s ∩ (g ∘ φ) ⁻¹' t = φ ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) := by
    ext ω; simp
  rw [h1, hmp.measure_preimage ((hf_meas hs).inter (hg_meas ht)).nullMeasurableSet,
    Set.preimage_comp, Set.preimage_comp,
    hmp.measure_preimage (hf_meas hs).nullMeasurableSet,
    hmp.measure_preimage (hg_meas ht).nullMeasurableSet,
    hfg_eq s t hs ht]

private theorem measurePreserving_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.fst (μ.prod ν) μ :=
  ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩

private theorem measurePreserving_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SFinite ν] :
    MeasurePreserving Prod.snd (μ.prod ν) ν :=
  ⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

private def seqBlockLaw (p : ℕ) :
    Measure ((Matrix (Fin (witnessN p)) (Fin p) ℝ × EuclideanSpace ℝ (Fin (witnessN p))) ×
      (Matrix (Fin (witnessN p)) (Fin p) ℝ × EuclideanSpace ℝ (Fin (witnessN p)))) :=
  ((stdGaussianMatrix (witnessN p) p).prod (stdGaussian (EuclideanSpace ℝ (Fin (witnessN p))))).prod
    ((stdGaussianMatrix (witnessN p) p).prod (stdGaussian (EuclideanSpace ℝ (Fin (witnessN p)))))

private instance instIsProbabilityMeasureSeqBlockLaw (p : ℕ) :
    IsProbabilityMeasure (seqBlockLaw p) := by
  dsimp [seqBlockLaw]; infer_instance

private def jointSampleSpace (M : ℕ) : Type :=
  (Fin M → ℝ × ℝ) ×
    ((p : ℕ) →
      (Matrix (Fin (witnessN p)) (Fin p) ℝ × EuclideanSpace ℝ (Fin (witnessN p))) ×
      (Matrix (Fin (witnessN p)) (Fin p) ℝ × EuclideanSpace ℝ (Fin (witnessN p))))

private instance instMeasurableSpaceJointSampleSpace (M : ℕ) :
    MeasurableSpace (jointSampleSpace M) := by
  dsimp [jointSampleSpace]; infer_instance

private def jointSampleMeasure (M : ℕ) : Measure (jointSampleSpace M) :=
  (Measure.pi fun _ : Fin M ↦ uniformUnitTriangle).prod (Measure.infinitePi seqBlockLaw)

private instance instIsProbabilityMeasureJointSampleMeasure (M : ℕ) :
    IsProbabilityMeasure (jointSampleMeasure M) := by
  dsimp [jointSampleMeasure]
  exact Measure.prod.instIsProbabilityMeasure _ _

private theorem measurePreserving_jointSampleSpace_eval (M p : ℕ) :
    MeasurePreserving (fun ω : jointSampleSpace M ↦ ω.2 p)
      (jointSampleMeasure M) (seqBlockLaw p) :=
  (measurePreserving_eval_infinitePi seqBlockLaw p).comp
    (measurePreserving_prod_snd _ _)

/-! ### 3. Unconditional Joint-Hypothesis Non-Vacuity Theorems -/

/-- **Non-vacuity witness for `cor_multiple` (and `IsMultipleChangepointRegime`)**: constructs an
explicit non-degenerate probability space `(Ω, μ)`, i.i.d. `uniformUnitTriangle` interval draws `u`,
independent standard Gaussian design/noise sequences `(X, ε, X_aux, ε_aux)` with `n p = 10 p + 20`
(`p ≥ 2`), `ν = 1`, `M = 1`, `α = 1 / 12`, `η = 9 / 10`, `Δτ = 1 / 3`, and 1-sparse jump vectors
satisfying all hypotheses of `cor_multiple` simultaneously. -/
theorem nonvacuity_cor_multiple_hypotheses :
    let α : ℝ := 1 / 12
    let η : ℝ := 9 / 10
    let Δτ : ℝ := 1 / 3
    0 < α ∧ α < 1 / 6 ∧ 0 < Δτ ∧ 3 * (1 - η) < Δτ ∧
      ∀ c C c' C' : ℝ, 0 < c → 0 < C → 0 < c' → 0 < C' →
        ∃ (ν M : ℕ) (n : ℕ → ℕ) (z : ℕ → Fin (ν + 2) → ℕ) (τ : Fin (ν + 2) → ℝ),
          1 ≤ ν ∧ 1 ≤ M ∧ (∀ p : ℕ, 2 ≤ n p) ∧
          IsMultipleChangepointRegime n z τ η Δτ ∧
          ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
            (u : Ω → Fin M → ℝ × ℝ)
            (X X_aux : (p : ℕ) → Ω → Matrix (Fin (n p)) (Fin p) ℝ)
            (ε ε_aux : (p : ℕ) → Ω → EuclideanSpace ℝ (Fin (n p)))
            (k : ℕ → ℕ) (β : (p : ℕ) → Fin (ν + 1) → EuclideanSpace ℝ (Fin p)),
            iIndepFun (fun m ω ↦ u ω m) μ ∧
            (∀ m : Fin M, HasLaw (fun ω ↦ u ω m) uniformUnitTriangle μ) ∧
            (∀ᶠ p in atTop, IsGaussianDesign (X p) μ) ∧
            (∀ᶠ p in atTop, HasLaw (ε p) (stdGaussian (EuclideanSpace ℝ (Fin (n p)))) μ) ∧
            (∀ᶠ p in atTop, IndepFun (X p) (ε p) μ) ∧
            (∀ᶠ p in atTop, IsGaussianDesign (X_aux p) μ) ∧
            (∀ᶠ p in atTop, HasLaw (ε_aux p) (stdGaussian (EuclideanSpace ℝ (Fin (n p)))) μ) ∧
            (∀ᶠ p in atTop, IndepFun (X_aux p) (ε_aux p) μ) ∧
            (∀ᶠ p in atTop,
              IndepFun (fun ω ↦ (X_aux p ω, ε_aux p ω)) (fun ω ↦ (X p ω, ε p ω)) μ) ∧
            (∀ᶠ p in atTop,
              IndepFun u (fun ω ↦ ((X p ω, ε p ω), (X_aux p ω, ε_aux p ω))) μ) ∧
            (∀ᶠ p in atTop, 1 ≤ k p) ∧
            Tendsto (fun p : ℕ ↦ (k p : ℝ) * Real.log (p : ℝ) / (n p : ℝ)) atTop (𝓝 0) ∧
            (∀ᶠ p in atTop, ∀ i : Fin ν,
              c' * √(k p : ℝ) * Real.log (p : ℝ) / √(n p : ℝ) ≤ ‖multiChangeDiff (β p) i‖) ∧
            (∀ᶠ p in atTop, ∀ i : Fin ν, ‖multiChangeDiff (β p) i‖ ≤ 1) ∧
            (∀ᶠ p in atTop, ∀ i : Fin ν, l0Norm (multiChangeDiff (β p) i) ≤ k p) ∧
            (∀ᶠ p in atTop, ∀ i : Fin ν, multiChangeDiff (β p) i ≠ 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro c C c' C' _ _ _ _
  refine ⟨1, 1, witnessN, witnessMultiZ, witnessMultiTau, le_rfl, le_rfl,
    fun p ↦ by dsimp [witnessN]; omega, witnessMultiRegime, ?_⟩
  let u : jointSampleSpace 1 → Fin 1 → ℝ × ℝ := fun ω ↦ ω.1
  let X : (p : ℕ) → jointSampleSpace 1 → Matrix (Fin (witnessN p)) (Fin p) ℝ :=
    fun p ω ↦ (ω.2 p).1.1
  let ε : (p : ℕ) → jointSampleSpace 1 → EuclideanSpace ℝ (Fin (witnessN p)) :=
    fun p ω ↦ (ω.2 p).1.2
  let X_aux : (p : ℕ) → jointSampleSpace 1 → Matrix (Fin (witnessN p)) (Fin p) ℝ :=
    fun p ω ↦ (ω.2 p).2.1
  let ε_aux : (p : ℕ) → jointSampleSpace 1 → EuclideanSpace ℝ (Fin (witnessN p)) :=
    fun p ω ↦ (ω.2 p).2.2
  let k : ℕ → ℕ := fun _ ↦ 1
  let β : (p : ℕ) → Fin 2 → EuclideanSpace ℝ (Fin p) := fun p r ↦
    if r = 0 then 0 else (2 : ℝ) • witnessUnitVec p
  refine ⟨jointSampleSpace 1, inferInstance, jointSampleMeasure 1, inferInstance,
    u, X, X_aux, ε, ε_aux, k, β, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_precomp (measurePreserving_prod_fst _ _) measurable_pi_apply
      (iIndepFun_pi_one uniformUnitTriangle)
  · intro m
    exact ((measurePreserving_eval (fun _ : Fin 1 ↦ uniformUnitTriangle) m).comp
      (measurePreserving_prod_fst _ _)).hasLaw
  · refine eventually_atTop.mpr ⟨2, fun p _ ↦ ?_⟩
    rw [isGaussianDesign_iff]
    exact (((measurePreserving_prod_fst _ _).comp (measurePreserving_prod_fst _ _)).comp
      (measurePreserving_jointSampleSpace_eval 1 p)).hasLaw
  · refine eventually_atTop.mpr ⟨2, fun p _ ↦ ?_⟩
    exact (((measurePreserving_prod_snd _ _).comp (measurePreserving_prod_fst _ _)).comp
      (measurePreserving_jointSampleSpace_eval 1 p)).hasLaw
  · refine eventually_atTop.mpr ⟨2, fun p _ ↦ ?_⟩
    have hind_pair := indepFun_prod (μ := stdGaussianMatrix (witnessN p) p)
      (ν := stdGaussian (EuclideanSpace ℝ (Fin (witnessN p)))) measurable_id measurable_id
    exact indepFun_precomp
      ((measurePreserving_prod_fst _ _).comp (measurePreserving_jointSampleSpace_eval 1 p))
      measurable_fst measurable_snd hind_pair
  · refine eventually_atTop.mpr ⟨2, fun p _ ↦ ?_⟩
    rw [isGaussianDesign_iff]
    exact (((measurePreserving_prod_fst _ _).comp (measurePreserving_prod_snd _ _)).comp
      (measurePreserving_jointSampleSpace_eval 1 p)).hasLaw
  · refine eventually_atTop.mpr ⟨2, fun p _ ↦ ?_⟩
    exact (((measurePreserving_prod_snd _ _).comp (measurePreserving_prod_snd _ _)).comp
      (measurePreserving_jointSampleSpace_eval 1 p)).hasLaw
  · refine eventually_atTop.mpr ⟨2, fun p _ ↦ ?_⟩
    have hind_pair := indepFun_prod (μ := stdGaussianMatrix (witnessN p) p)
      (ν := stdGaussian (EuclideanSpace ℝ (Fin (witnessN p)))) measurable_id measurable_id
    exact indepFun_precomp
      ((measurePreserving_prod_snd _ _).comp (measurePreserving_jointSampleSpace_eval 1 p))
      measurable_fst measurable_snd hind_pair
  · refine eventually_atTop.mpr ⟨2, fun p _ ↦ ?_⟩
    have hind_block := (indepFun_prod
      (μ := (stdGaussianMatrix (witnessN p) p).prod
        (stdGaussian (EuclideanSpace ℝ (Fin (witnessN p)))))
      (ν := (stdGaussianMatrix (witnessN p) p).prod
        (stdGaussian (EuclideanSpace ℝ (Fin (witnessN p))))) measurable_id measurable_id).symm
    exact indepFun_precomp (measurePreserving_jointSampleSpace_eval 1 p)
      measurable_snd measurable_fst hind_block
  · refine eventually_atTop.mpr ⟨2, fun p _ ↦ ?_⟩
    have hind_top := indepFun_prod
      (μ := Measure.pi fun _ : Fin 1 ↦ uniformUnitTriangle)
      (ν := Measure.infinitePi seqBlockLaw) measurable_id measurable_id
    exact hind_top.comp measurable_id (measurable_pi_apply p)
  · exact eventually_atTop.mpr ⟨1, fun _ _ ↦ le_rfl⟩
  · exact tendsto_one_mul_log_div_witnessN
  · have hlim : Tendsto (fun p : ℕ ↦ c' * √((1 : ℕ) : ℝ) * Real.log (p : ℝ) / √(witnessN p : ℝ))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun p : ℕ ↦ Real.log (p : ℝ) / √(p : ℝ)) atTop (𝓝 0) :=
        (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
          tendsto_natCast_atTop_atTop).congr fun p ↦ by rw [Function.comp_apply, Real.sqrt_eq_rpow]
      have hmul : Tendsto (fun p : ℕ ↦ (c' / √10) * (Real.log (p : ℝ) / √(p : ℝ)))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hdiv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
        (eventually_atTop.mpr ⟨1, fun p hp ↦ div_nonneg
          (mul_nonneg (mul_nonneg (by positivity : 0 ≤ c') (Real.sqrt_nonneg _))
            (Real.log_nonneg (by exact_mod_cast hp)))
          (Real.sqrt_nonneg _)⟩)
        (eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
      have hrt_ge : √10 * √(p : ℝ) ≤ √(witnessN p : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by dsimp [witnessN]; push_cast; linarith)
      calc c' * √((1 : ℕ) : ℝ) * Real.log (p : ℝ) / √(witnessN p : ℝ)
          = c' * Real.log (p : ℝ) / √(witnessN p : ℝ) := by simp
        _ ≤ c' * Real.log (p : ℝ) / (√10 * √(p : ℝ)) :=
            div_le_div_of_nonneg_left (mul_nonneg (by positivity : 0 ≤ c') hlog_nn)
              (by positivity) hrt_ge
        _ = (c' / √10) * (Real.log (p : ℝ) / √(p : ℝ)) := by ring
    refine ((tendsto_order.mp hlim).2 1 one_pos).and (eventually_atTop.mpr ⟨2, fun _ h ↦ h⟩) |>.mono
      fun p ⟨hlt, hp2⟩ i ↦ ?_
    have hdiff : multiChangeDiff (β p) i = witnessUnitVec p := by
      fin_cases i
      ext j
      rw [multiChangeDiff_def]
      simp [β, smul_smul]
    rw [hdiff, norm_witnessUnitVec (by omega)]
    exact hlt.le
  · refine eventually_atTop.mpr ⟨2, fun p hp2 i ↦ ?_⟩
    have hdiff : multiChangeDiff (β p) i = witnessUnitVec p := by
      fin_cases i; ext j; rw [multiChangeDiff_def]; simp [β, smul_smul]
    rw [hdiff, norm_witnessUnitVec (by omega)]
  · refine eventually_atTop.mpr ⟨2, fun p hp2 i ↦ ?_⟩
    have hdiff : multiChangeDiff (β p) i = witnessUnitVec p := by
      fin_cases i; ext j; rw [multiChangeDiff_def]; simp [β, smul_smul]
    rw [hdiff]
    exact l0Norm_witnessUnitVec (by omega)
  · refine eventually_atTop.mpr ⟨2, fun p hp2 i ↦ ?_⟩
    have hdiff : multiChangeDiff (β p) i = witnessUnitVec p := by
      fin_cases i; ext j; rw [multiChangeDiff_def]; simp [β, smul_smul]
    rw [hdiff]
    intro h0
    have hn := norm_witnessUnitVec (by omega : 1 ≤ p)
    rw [h0, norm_zero] at hn
    norm_num at hn

/-- **Non-vacuity witness for single-changepoint theorems (`thm_test`, `prop_projAngle`,
`thm_localisationRate2`, `thm_localisationRate3`, and `prop_WtWz`)**: constructs an explicit
non-degenerate probability space and Gaussian/sparse regression sequence with `n p = 10 p + 20`
(`p ≥ 2`), `z p = 5 p + 10`, `τ = 1 / 2`, `η = 9 / 10`, `α = 1 / 4`, and `‖θ(p)‖ = 1` satisfying
all single-changepoint hypotheses simultaneously. -/
theorem nonvacuity_singleChangepoint_hypotheses :
    let τ : ℝ := 1 / 2
    let η : ℝ := 9 / 10
    let α : ℝ := 1 / 4
    0 < α ∧ α < min τ (1 - τ) ∧
      ∃ (n z : ℕ → ℕ),
        IsSingleChangepointRegime n z τ η ∧
        ∀ c' > 0,
          ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
            (X X_aux : (p : ℕ) → Ω → Matrix (Fin (n p)) (Fin p) ℝ)
            (ε ε_aux : (p : ℕ) → Ω → EuclideanSpace ℝ (Fin (n p)))
            (k : ℕ → ℕ) (β₁ β₂ : (p : ℕ) → EuclideanSpace ℝ (Fin p)),
            (∀ᶠ p in atTop, IsGaussianDesign (X p) μ) ∧
            (∀ᶠ p in atTop, HasLaw (ε p) (stdGaussian (EuclideanSpace ℝ (Fin (n p)))) μ) ∧
            (∀ᶠ p in atTop, IndepFun (X p) (ε p) μ) ∧
            (∀ᶠ p in atTop, IsGaussianDesign (X_aux p) μ) ∧
            (∀ᶠ p in atTop,
              HasLaw (ε_aux p) (stdGaussian (EuclideanSpace ℝ (Fin (n p)))) μ) ∧
            (∀ᶠ p in atTop, IndepFun (X_aux p) (ε_aux p) μ) ∧
            (∀ᶠ p in atTop,
              IndepFun (fun ω ↦ (X_aux p ω, ε_aux p ω)) (fun ω ↦ (X p ω, ε p ω)) μ) ∧
            (∀ᶠ p in atTop, 1 ≤ k p) ∧
            Tendsto (fun p : ℕ ↦ (k p : ℝ) * Real.log (p : ℝ) / (n p : ℝ)) atTop (𝓝 0) ∧
            (∀ᶠ p in atTop, singleChangeDiff (β₁ p) (β₂ p) ≠ 0) ∧
            (∀ᶠ p in atTop, ‖singleChangeDiff (β₁ p) (β₂ p)‖ ≤ 1) ∧
            (∀ᶠ p in atTop, l0Norm (singleChangeDiff (β₁ p) (β₂ p)) ≤ k p) ∧
            (∀ᶠ p in atTop,
              c' * √(k p : ℝ) * Real.log (p : ℝ) / √(n p : ℝ) <
                ‖singleChangeDiff (β₁ p) (β₂ p)‖) := by
  refine ⟨by norm_num, by norm_num, witnessN, witnessSingleZ, witnessSingleRegime, fun c' hc' ↦ ?_⟩
  let X : (p : ℕ) → jointSampleSpace 1 → Matrix (Fin (witnessN p)) (Fin p) ℝ :=
    fun p ω ↦ (ω.2 p).1.1
  let ε : (p : ℕ) → jointSampleSpace 1 → EuclideanSpace ℝ (Fin (witnessN p)) :=
    fun p ω ↦ (ω.2 p).1.2
  let X_aux : (p : ℕ) → jointSampleSpace 1 → Matrix (Fin (witnessN p)) (Fin p) ℝ :=
    fun p ω ↦ (ω.2 p).2.1
  let ε_aux : (p : ℕ) → jointSampleSpace 1 → EuclideanSpace ℝ (Fin (witnessN p)) :=
    fun p ω ↦ (ω.2 p).2.2
  let k : ℕ → ℕ := fun _ ↦ 1
  let β₁ : (p : ℕ) → EuclideanSpace ℝ (Fin p) := fun p ↦ (2 : ℝ) • witnessUnitVec p
  let β₂ : (p : ℕ) → EuclideanSpace ℝ (Fin p) := fun _ ↦ 0
  have hθ_eq : ∀ p : ℕ, singleChangeDiff (β₁ p) (β₂ p) = witnessUnitVec p := fun p ↦ by
    ext j; rw [singleChangeDiff_def]; simp [β₁, β₂, smul_smul]
  refine ⟨jointSampleSpace 1, inferInstance, jointSampleMeasure 1, inferInstance,
    X, X_aux, ε, ε_aux, k, β₁, β₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    eventually_atTop.mpr ⟨1, fun _ _ ↦ le_rfl⟩, tendsto_one_mul_log_div_witnessN,
    ?_, ?_, ?_, ?_⟩
  · refine eventually_atTop.mpr ⟨2, fun p _ ↦ ?_⟩
    rw [isGaussianDesign_iff]
    exact (((measurePreserving_prod_fst _ _).comp (measurePreserving_prod_fst _ _)).comp
      (measurePreserving_jointSampleSpace_eval 1 p)).hasLaw
  · refine eventually_atTop.mpr ⟨2, fun p _ ↦ ?_⟩
    exact (((measurePreserving_prod_snd _ _).comp (measurePreserving_prod_fst _ _)).comp
      (measurePreserving_jointSampleSpace_eval 1 p)).hasLaw
  · refine eventually_atTop.mpr ⟨2, fun p _ ↦ ?_⟩
    have hind_pair := indepFun_prod (μ := stdGaussianMatrix (witnessN p) p)
      (ν := stdGaussian (EuclideanSpace ℝ (Fin (witnessN p)))) measurable_id measurable_id
    exact indepFun_precomp
      ((measurePreserving_prod_fst _ _).comp (measurePreserving_jointSampleSpace_eval 1 p))
      measurable_fst measurable_snd hind_pair
  · refine eventually_atTop.mpr ⟨2, fun p _ ↦ ?_⟩
    rw [isGaussianDesign_iff]
    exact (((measurePreserving_prod_fst _ _).comp (measurePreserving_prod_snd _ _)).comp
      (measurePreserving_jointSampleSpace_eval 1 p)).hasLaw
  · refine eventually_atTop.mpr ⟨2, fun p _ ↦ ?_⟩
    exact (((measurePreserving_prod_snd _ _).comp (measurePreserving_prod_snd _ _)).comp
      (measurePreserving_jointSampleSpace_eval 1 p)).hasLaw
  · refine eventually_atTop.mpr ⟨2, fun p _ ↦ ?_⟩
    have hind_pair := indepFun_prod (μ := stdGaussianMatrix (witnessN p) p)
      (ν := stdGaussian (EuclideanSpace ℝ (Fin (witnessN p)))) measurable_id measurable_id
    exact indepFun_precomp
      ((measurePreserving_prod_snd _ _).comp (measurePreserving_jointSampleSpace_eval 1 p))
      measurable_fst measurable_snd hind_pair
  · refine eventually_atTop.mpr ⟨2, fun p _ ↦ ?_⟩
    have hind_block := (indepFun_prod
      (μ := (stdGaussianMatrix (witnessN p) p).prod
        (stdGaussian (EuclideanSpace ℝ (Fin (witnessN p)))))
      (ν := (stdGaussianMatrix (witnessN p) p).prod
        (stdGaussian (EuclideanSpace ℝ (Fin (witnessN p))))) measurable_id measurable_id).symm
    exact indepFun_precomp (measurePreserving_jointSampleSpace_eval 1 p)
      measurable_snd measurable_fst hind_block
  · refine eventually_atTop.mpr ⟨2, fun p hp2 h0 ↦ ?_⟩
    have hn := norm_witnessUnitVec (by omega : 1 ≤ p)
    rw [← hθ_eq p, h0, norm_zero] at hn
    norm_num at hn
  · refine eventually_atTop.mpr ⟨2, fun p hp2 ↦ ?_⟩
    rw [hθ_eq p, norm_witnessUnitVec (by omega)]
  · refine eventually_atTop.mpr ⟨2, fun p hp2 ↦ ?_⟩
    rw [hθ_eq p]
    exact l0Norm_witnessUnitVec (by omega)
  · have hlim : Tendsto (fun p : ℕ ↦ c' * √((1 : ℕ) : ℝ) * Real.log (p : ℝ) / √(witnessN p : ℝ))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun p : ℕ ↦ Real.log (p : ℝ) / √(p : ℝ)) atTop (𝓝 0) :=
        (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
          tendsto_natCast_atTop_atTop).congr fun p ↦ by rw [Function.comp_apply, Real.sqrt_eq_rpow]
      have hmul : Tendsto (fun p : ℕ ↦ (c' / √10) * (Real.log (p : ℝ) / √(p : ℝ)))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hdiv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
        (eventually_atTop.mpr ⟨1, fun p hp ↦ div_nonneg
          (mul_nonneg (mul_nonneg hc'.le (Real.sqrt_nonneg _))
            (Real.log_nonneg (by exact_mod_cast hp)))
          (Real.sqrt_nonneg _)⟩)
        (eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
      have hrt_ge : √10 * √(p : ℝ) ≤ √(witnessN p : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by dsimp [witnessN]; push_cast; linarith)
      calc c' * √((1 : ℕ) : ℝ) * Real.log (p : ℝ) / √(witnessN p : ℝ)
          = c' * Real.log (p : ℝ) / √(witnessN p : ℝ) := by simp
        _ ≤ c' * Real.log (p : ℝ) / (√10 * √(p : ℝ)) :=
            div_le_div_of_nonneg_left (mul_nonneg hc'.le hlog_nn) (by positivity) hrt_ge
        _ = (c' / √10) * (Real.log (p : ℝ) / √(p : ℝ)) := by ring
    refine ((tendsto_order.mp hlim).2 1 one_pos).and (eventually_atTop.mpr ⟨2, fun _ h ↦ h⟩) |>.mono
      fun p ⟨hlt, hp2⟩ ↦ ?_
    rw [hθ_eq p, norm_witnessUnitVec (by omega)]
    exact hlt

/-- **Non-vacuity witness for discrete `thm_multiple_prob_ge_of_twelve_le`**: exhibits explicit
`ν = 1`, `M = 1`, `n = 24`, `z = ![0, 12, 24]`, `Δτ = 1 / 2`, `ϖ = 1 / 12`, `φ = fun _ ↦ 1 / 24`,
and an i.i.d. `uniformDiscreteIntervalLaw 24` family satisfying all hypotheses of
`thm_multiple_prob_ge_of_twelve_le`. -/
theorem nonvacuity_thm_multiple_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ν M n : ℕ) (z : Fin (ν + 2) → ℕ) (Δτ ϖ : ℝ) (φ : Fin ν → ℝ)
      (intervals : Ω → Fin M → ℕ × ℕ) (_psiOnTrimmed _zHatOnInterval : Ω → Fin M → ℕ),
      1 ≤ ν ∧ 1 ≤ M ∧
      IsChangepointGrid n z ∧
      (∀ r : Fin (ν + 1), (n : ℝ) * Δτ ≤ (z r.succ : ℝ) - (z r.castSucc : ℝ)) ∧
      0 < Δτ ∧ 12 ≤ (n : ℝ) * Δτ ∧ ϖ = Δτ / 6 ∧ (∀ i : Fin ν, φ i < ϖ) ∧
      iIndepFun (fun m ω ↦ intervals ω m) μ ∧
      (∀ m : Fin M, HasLaw (fun ω ↦ intervals ω m) (uniformDiscreteIntervalLaw n) μ) := by
  have : IsProbabilityMeasure (uniformDiscreteIntervalLaw 24) :=
    isProbabilityMeasure_uniformDiscreteIntervalLaw (by omega)
  let μD : Measure (Fin 1 → ℕ × ℕ) := Measure.pi fun _ : Fin 1 ↦ uniformDiscreteIntervalLaw 24
  refine ⟨Fin 1 → ℕ × ℕ, inferInstance, μD, inferInstance,
    1, 1, 24, ![0, 12, 24], 1 / 2, 1 / 12, fun _ ↦ 1 / 24,
    id, fun _ _ ↦ 0, fun _ _ ↦ 12, le_rfl, le_rfl, ?_, ?_, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num, ?_, ?_⟩
  · rw [isChangepointGrid_iff]
    refine ⟨rfl, rfl, fun a b hab ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all
  · intro r
    fin_cases r <;> norm_num
  · exact iIndepFun_pi_one (uniformDiscreteIntervalLaw 24)
  · intro m
    exact (measurePreserving_eval (fun _ : Fin 1 ↦ uniformDiscreteIntervalLaw 24) m).hasLaw

end Papers.arxiv_2208_06326

end
