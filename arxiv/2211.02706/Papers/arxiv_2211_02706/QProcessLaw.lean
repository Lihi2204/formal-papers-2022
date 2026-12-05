module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Champagnat, Denis Villemonais,
   "Quasi-limiting estimates for periodic absorbed Markov chains", arXiv:2211.02706,
   https://arxiv.org/abs/2211.02706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2211_02706.QProcess

/-! # Penalization Law Bridge for the `Q`-Process (Theorem 5.1 (i), `\eqref{eq:Q-proc-sg}`)

Bridges the penalization limit `thm_Q_process_penalization_tendsto` and the canonical trajectory
law `qProbX` of the `Q`-process in Section 5 (`\label{cor:Q-proc-periodic}`, `\eqref{eq:Q-proc-sg}`,
`note_periodic_2022_10_21.tex` lines 686–696 & 734–767):

- `thm_Q_process_martingale_law`: proves `\eqref{eq:Q-proc-sg}`, i.e. for `x ∈ posEtaSet P t A η`,
  `k : ℕ`, and `S : Set (PathSpace E)` measurable with respect to `Filtration.piLE k`,
  `(qProbX P t A θ₀ η hQ x).real S = ∫ ω in S, qMartingaleDensity P t A θ₀ η x k ω ∂(probX ...)`.
- `thm_Q_process_existence`: unified headline Theorem 5.1 (i) asserting that for every
  `x ∈ posEtaSet P t A η`, `qProbX P t A θ₀ η hQ x` is a probability law under which `coordX` is a
  Markov chain on `posEtaSet P t A η` with transition kernel `qProcKernel`, satisfying
  `\eqref{eq:Q-proc-sg}` and the direct penalization limit
  `ℙ_x(S | m < τ_∂) → ℚ_x(S)` as `m → ∞` for every `k : ℕ` and `Filtration.piLE k`-measurable `S`.
-/

public section

namespace Papers.arxiv_2211_02706

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E] {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
  {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}

private theorem filtration_piLE_eq_iSup (k : ℕ) :
    Filtration.piLE (X := fun _ : ℕ ↦ Option E) k =
      ⨆ i : Finset.Iic k, MeasurableSpace.comap (fun ω : PathSpace E ↦ ω i.1) inferInstance := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  change (⨆ i : Finset.Iic k,
    MeasurableSpace.comap (fun f : (j : Finset.Iic k) → (fun _ : ℕ ↦ Option E) j.1 ↦ f i)
      inferInstance).comap (Preorder.frestrictLe (π := fun _ : ℕ ↦ Option E) k) = _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_congr fun i ↦ ?_
  rw [MeasurableSpace.comap_comp]
  rfl

private theorem filtration_piLE_zero_eq_comap :
    Filtration.piLE (X := fun _ : ℕ ↦ Option E) 0 =
      MeasurableSpace.comap (fun ω : PathSpace E ↦ ω 0) inferInstance := by
  rw [filtration_piLE_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun i ↦ ?_
    have hi0 : i.1 = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp i.2)
    rw [hi0]
  · exact le_iSup (fun i : Finset.Iic (0 : ℕ) ↦
      MeasurableSpace.comap (fun ω : PathSpace E ↦ ω i.1) inferInstance)
      ⟨0, Finset.mem_Iic.mpr le_rfl⟩

private theorem filtration_piLE_succ_eq_sup (k : ℕ) :
    Filtration.piLE (X := fun _ : ℕ ↦ Option E) (k + 1) =
      Filtration.piLE (X := fun _ : ℕ ↦ Option E) k ⊔
        MeasurableSpace.comap (fun ω : PathSpace E ↦ ω (k + 1)) inferInstance := by
  apply le_antisymm
  · rw [filtration_piLE_eq_iSup (k + 1)]
    refine iSup_le fun i ↦ ?_
    rcases Nat.of_le_succ (Finset.mem_Iic.mp i.2) with hik | hik
    · rw [filtration_piLE_eq_iSup k]
      exact (le_iSup (fun j : Finset.Iic k ↦
        MeasurableSpace.comap (fun ω : PathSpace E ↦ ω j.1) inferInstance)
        ⟨i.1, Finset.mem_Iic.mpr hik⟩).trans le_sup_left
    · rw [hik]; exact le_sup_right
  · refine sup_le ((Filtration.piLE (X := fun _ : ℕ ↦ Option E)).mono (Nat.le_succ k)) ?_
    rw [filtration_piLE_eq_iSup (k + 1)]
    exact le_iSup (fun i : Finset.Iic (k + 1) ↦
      MeasurableSpace.comap (fun ω : PathSpace E ↦ ω i.1) inferInstance)
      ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩

private theorem measurable_qMartingaleDensity_piLE
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (x : E) (k : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ Option E) k]
      (qMartingaleDensity P t A θ₀ η x k) := by
  classical
  have hdef : qMartingaleDensity P t A θ₀ η x k =
      {ω : PathSpace E | (k : ℕ∞) < tauPartial ω}.indicator
        (fun ω ↦ (θ₀ ^ k)⁻¹ * Option.elim (ω k) 0 (periodicHarmonic P t A θ₀ η) /
          periodicHarmonic P t A θ₀ η x) := by
    ext ω; rw [qMartingaleDensity_def]
    by_cases htau : (k : ℕ∞) < tauPartial ω
    · have hmem : ω ∈ {ω : PathSpace E | (k : ℕ∞) < tauPartial ω} := htau
      rw [ite_eq_left htau, Set.indicator_of_mem hmem]
    · have hnot : ω ∉ {ω : PathSpace E | (k : ℕ∞) < tauPartial ω} := htau
      rw [ite_eq_right htau, Set.indicator_of_notMem hnot]
  rw [hdef]
  have hopt : Measurable (fun z : Option E ↦ Option.elim z 0 (periodicHarmonic P t A θ₀ η)) := by
    rw [Option.measurable_iff]; exact hQ.measurable_periodicHarmonic
  have hadapt : @Measurable (PathSpace E) (Option E) (Filtration.piLE k) _ (fun ω ↦ ω k) :=
    Filtration.adapted_piLE (X := fun _ : ℕ ↦ Option E) k
  exact ((measurable_const.mul (hopt.comp hadapt)).div_const _).indicator
    (measurableSet_lt_tauPartial_piLE k)

private theorem qMartingaleDensity_nonneg
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (x : E) (k : ℕ)
    (ω : PathSpace E) : 0 ≤ qMartingaleDensity P t A θ₀ η x k ω := by
  classical
  rw [qMartingaleDensity_def]
  split_ifs
  · refine div_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le k)) ?_)
      (hQ.periodicHarmonic_nonneg x)
    rcases ω k with _ | y
    · simp
    · exact hQ.periodicHarmonic_nonneg y
  · exact le_rfl

private theorem integrable_qMartingaleDensity
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (x : E) (k : ℕ) :
    Integrable (qMartingaleDensity P t A θ₀ η x k) (probX P hQ.periodic.subMarkov (some x)) := by
  classical
  have hdef : qMartingaleDensity P t A θ₀ η x k =
      {ω : PathSpace E | (k : ℕ∞) < tauPartial ω}.indicator
        (fun ω ↦ (θ₀ ^ k)⁻¹ * Option.elim (ω k) 0 (periodicHarmonic P t A θ₀ η) /
          periodicHarmonic P t A θ₀ η x) := by
    ext ω; rw [qMartingaleDensity_def]
    by_cases htau : (k : ℕ∞) < tauPartial ω
    · have hmem : ω ∈ {ω : PathSpace E | (k : ℕ∞) < tauPartial ω} := htau
      rw [ite_eq_left htau, Set.indicator_of_mem hmem]
    · have hnot : ω ∉ {ω : PathSpace E | (k : ℕ∞) < tauPartial ω} := htau
      rw [ite_eq_right htau, Set.indicator_of_notMem hnot]
  rw [hdef, integrable_indicator_iff (measurableSet_lt_tauPartial k)]
  have hopt : Measurable (fun z : Option E ↦ Option.elim z 0 (periodicHarmonic P t A θ₀ η)) := by
    rw [Option.measurable_iff]; exact hQ.measurable_periodicHarmonic
  have hmap : ((probX P hQ.periodic.subMarkov (some x)).restrict
      {ω : PathSpace E | (k : ℕ∞) < tauPartial ω}).map (fun ω ↦ ω k) =
      ((P ^ k) x).map Option.some := by
    rw [← probMeasure_dirac, probMeasure_restrict_lt_tauPartial_map_eval hQ.periodic.subMarkov
      (Measure.dirac x) k, measureAct_def, Measure.dirac_bind (P ^ k).measurable]
  have hInt_map : Integrable (fun z : Option E ↦ Option.elim z 0 (periodicHarmonic P t A θ₀ η))
      (((P ^ k) x).map Option.some) := by
    refine (integrable_map_measure hopt.aestronglyMeasurable
      Option.measurable_some.aemeasurable).mpr ?_
    have hcomp : ((fun z : Option E ↦ Option.elim z 0 (periodicHarmonic P t A θ₀ η)) ∘
        Option.some) = periodicHarmonic P t A θ₀ η := rfl
    rw [hcomp]
    exact hQ.integrable_periodicHarmonic_pow k x
  have hInt_opt : Integrable (fun ω : PathSpace E ↦ Option.elim (ω k) 0
      (periodicHarmonic P t A θ₀ η))
      ((probX P hQ.periodic.subMarkov (some x)).restrict
        {ω : PathSpace E | (k : ℕ∞) < tauPartial ω}) :=
    (integrable_map_measure hopt.aestronglyMeasurable
      (measurable_pi_apply k).aemeasurable).mp (hmap ▸ hInt_map)
  exact (hInt_opt.const_mul (θ₀ ^ k)⁻¹).div_const _

private theorem setLIntegral_markovChainLaw_eval_succ {α : Type*} [MeasurableSpace α]
    (ν₀ : Measure α) [SFinite ν₀] (κ : Kernel α α) [IsMarkovKernel κ] (k : ℕ)
    {S : Set (ℕ → α)} (hS : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ α) k] S)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in S, f (ω (k + 1)) ∂(markovChainLaw ν₀ κ) =
      ∫⁻ ω in S, (∫⁻ z, f z ∂(κ (ω k))) ∂(markovChainLaw ν₀ κ) := by
  have hmap : ((markovChainLaw ν₀ κ).restrict S).map (fun ω ↦ ω (k + 1)) =
      (((markovChainLaw ν₀ κ).restrict S).map (fun ω ↦ ω k)).bind κ := by
    ext U hU
    rw [Measure.map_apply (measurable_pi_apply (k + 1)) hU,
      Measure.restrict_apply ((measurable_pi_apply (k + 1)) hU), Set.inter_comm,
      Measure.markovChainLaw_inter_preimage_eval_succ ν₀ κ k hS hU,
      Measure.bind_apply hU κ.aemeasurable,
      lintegral_map (κ.measurable_coe hU) (measurable_pi_apply k)]
  rw [← lintegral_map hf (measurable_pi_apply (k + 1)), hmap,
    Measure.lintegral_bind κ.aemeasurable hf.aemeasurable,
    lintegral_map hf.lintegral_kernel (measurable_pi_apply k)]

private theorem lintegral_extMeasure_of_none_eq_zero (ρ : Measure E) {f : Option E → ℝ≥0∞}
    (hf : Measurable f) (hf_none : f none = 0) :
    ∫⁻ z, f z ∂(extMeasure ρ) = ∫⁻ y, f (some y) ∂ρ := by
  rw [extMeasure_def, lintegral_add_measure, lintegral_map hf Option.measurable_some,
    lintegral_smul_measure, lintegral_dirac' _ hf, hf_none, smul_zero, add_zero]

private theorem lintegral_eq_of_trim_eq {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ₁ μ₂ : Measure Ω} (h : μ₁.trim hm = μ₂.trim hm)
    {f : Ω → ℝ≥0∞} (hf : Measurable[m] f) :
    ∫⁻ ω, f ω ∂μ₁ = ∫⁻ ω, f ω ∂μ₂ := by
  rw [← lintegral_trim hm hf, h, lintegral_trim hm hf]

private theorem sup_eq_generateFrom_inter {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) :
    m₁ ⊔ m₂ = MeasurableSpace.generateFrom
      {S : Set Ω | ∃ S₁ S₂ : Set Ω,
        MeasurableSet[m₁] S₁ ∧ MeasurableSet[m₂] S₂ ∧ S = S₁ ∩ S₂} := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · intro S₁ hS₁
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨S₁, Set.univ, hS₁, MeasurableSet.univ, (Set.inter_univ S₁).symm⟩
    · intro S₂ hS₂
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, S₂, MeasurableSet.univ, hS₂, (Set.univ_inter S₂).symm⟩
  · refine MeasurableSpace.generateFrom_le fun S ⟨S₁, S₂, hS₁, hS₂, hEq⟩ ↦ ?_
    rw [hEq]
    have h1 : MeasurableSet[m₁ ⊔ m₂] S₁ := (le_sup_left : m₁ ≤ m₁ ⊔ m₂) S₁ hS₁
    have h2 : MeasurableSet[m₁ ⊔ m₂] S₂ := (le_sup_right : m₂ ≤ m₁ ⊔ m₂) S₂ hS₂
    exact h1.inter h2

private theorem isPiSystem_inter {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) :
    IsPiSystem
      {S : Set Ω | ∃ S₁ S₂ : Set Ω,
        MeasurableSet[m₁] S₁ ∧ MeasurableSet[m₂] S₂ ∧ S = S₁ ∩ S₂} := by
  rintro _ ⟨S₁, S₂, hS₁, hS₂, rfl⟩ _ ⟨T₁, T₂, hT₁, hT₂, rfl⟩ _
  refine ⟨S₁ ∩ T₁, S₂ ∩ T₂, hS₁.inter hT₁, hS₂.inter hT₂, ?_⟩
  ext ω; simp [and_left_comm, and_assoc]

private theorem qProbX_trim_eq_withDensity
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {x : E}
    (hx : x ∈ posEtaSet P t A η) (k : ℕ) :
    (qProbX P t A θ₀ η hQ x).trim (Filtration.piLE.le k) =
      ((probX P hQ.periodic.subMarkov (some x)).withDensity
        (fun ω ↦ ENNReal.ofReal (qMartingaleDensity P t A θ₀ η x k ω))).trim
        (Filtration.piLE.le k) := by
  classical
  have : IsMarkovKernel (extKernel P) := hQ.periodic.subMarkov.isMarkovKernel_extKernel
  have : IsMarkovKernel (qProcKernel P t A θ₀ η) := hQ.isMarkovKernel_qProcKernel
  have : IsMarkovKernel (extKernel (qProcKernel P t A θ₀ η)) :=
    hQ.isSubMarkovKernel_qProcKernel.isMarkovKernel_extKernel
  have : IsProbabilityMeasure (qProbX P t A θ₀ η hQ x) := hQ.isProbabilityMeasure_qProbX x
  have hHx : 0 < periodicHarmonic P t A θ₀ η x :=
    (hQ.mem_posEtaSet_iff_periodicHarmonic_pos x).mp hx
  have hwd_univ : ∀ m : ℕ,
      ((probX P hQ.periodic.subMarkov (some x)).withDensity
        (fun ω ↦ ENNReal.ofReal (qMartingaleDensity P t A θ₀ η x m ω))) Set.univ = 1 := fun m ↦ by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_qMartingaleDensity hQ x m)
        (Eventually.of_forall (qMartingaleDensity_nonneg hQ x m)),
      hQ.integral_qMartingaleDensity hx m, ENNReal.ofReal_one]
  induction k with
  | zero =>
    refine @Measure.ext (PathSpace E) (Filtration.piLE (X := fun _ : ℕ ↦ Option E) 0) _ _
      fun S hS ↦ ?_
    rw [trim_measurableSet_eq (Filtration.piLE.le 0) hS,
      trim_measurableSet_eq (Filtration.piLE.le 0) hS,
      withDensity_apply _ ((Filtration.piLE.le 0) S hS)]
    rw [filtration_piLE_zero_eq_comap] at hS
    rcases hS with ⟨U, hU, rfl⟩
    have hQ_eval : qProbX P t A θ₀ η hQ x ((fun ω : PathSpace E ↦ ω 0) ⁻¹' U) =
        Measure.dirac (some x) U := by
      rw [← Measure.map_apply (measurable_pi_apply 0) hU, qProbX_def, markovChainLaw_map_eval_zero]
    let g₀ : Option E → ℝ≥0∞ :=
      U.indicator fun z ↦ match z with
        | none => 0
        | some y => ENNReal.ofReal (periodicHarmonic P t A θ₀ η y / periodicHarmonic P t A θ₀ η x)
    have hg₀_meas : Measurable g₀ := by
      refine Measurable.indicator ?_ hU
      rw [Option.measurable_iff]
      exact (hQ.measurable_periodicHarmonic.div_const _).ennreal_ofReal
    have hcongr : ((fun ω : PathSpace E ↦ ω 0) ⁻¹' U).indicator
        (fun ω ↦ ENNReal.ofReal (qMartingaleDensity P t A θ₀ η x 0 ω)) =
        fun ω ↦ g₀ (ω 0) := by
      ext ω
      by_cases hω : ω 0 ∈ U
      · have hω' : ω ∈ (fun ω : PathSpace E ↦ ω 0) ⁻¹' U := hω
        rw [Set.indicator_of_mem hω', qMartingaleDensity_def]
        rcases h0 : ω 0 with _ | y
        · have hnot : ¬ ((0 : ℕ) : ℕ∞) < tauPartial ω := by
            rw [lt_tauPartial_iff]; push Not; exact ⟨0, le_rfl, h0⟩
          rw [ite_eq_right hnot, ENNReal.ofReal_zero]
          dsimp [g₀]; rw [Set.indicator_of_mem (h0 ▸ hω)]
        · have hlt : ((0 : ℕ) : ℕ∞) < tauPartial ω := by
            rw [lt_tauPartial_iff]
            intro r hr; rw [Nat.le_zero.mp hr, h0]; exact Option.some_ne_none y
          rw [ite_eq_left hlt, pow_zero, inv_one, one_mul, Option.elim_some]
          dsimp [g₀]; rw [Set.indicator_of_mem (h0 ▸ hω)]
      · have hω' : ω ∉ (fun ω : PathSpace E ↦ ω 0) ⁻¹' U := hω
        rw [Set.indicator_of_notMem hω']
        dsimp [g₀]; rw [Set.indicator_of_notMem hω]
    rw [hQ_eval, ← lintegral_indicator ((measurable_pi_apply 0) hU), hcongr,
      ← lintegral_map hg₀_meas (measurable_pi_apply 0), probX_def, markovChainLaw_map_eval_zero,
      lintegral_dirac' _ hg₀_meas]
    dsimp [g₀]
    by_cases hxU : some x ∈ U
    · simp [hxU, div_self hHx.ne', Measure.dirac_apply' _ hU]
    · simp [hxU, Measure.dirac_apply' _ hU]
  | succ k ih =>
    have hfin_Q : IsFiniteMeasure ((qProbX P t A θ₀ η hQ x).trim (Filtration.piLE.le (k + 1))) := by
      constructor
      rw [trim_measurableSet_eq (Filtration.piLE.le (k + 1)) MeasurableSet.univ, measure_univ]
      exact ENNReal.one_lt_top
    refine ext_of_generate_finite
      {S : Set (PathSpace E) | ∃ S₁ S₂ : Set (PathSpace E),
        MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Option E) k] S₁ ∧
        MeasurableSet[MeasurableSpace.comap (fun ω : PathSpace E ↦ ω (k + 1)) inferInstance] S₂ ∧
        S = S₁ ∩ S₂}
      (by rw [filtration_piLE_succ_eq_sup, sup_eq_generateFrom_inter])
      (isPiSystem_inter _ _) ?_ ?_
    · rintro S ⟨S₁, S₂, hS₁, ⟨U, hU, rfl⟩, rfl⟩
      have hS₁_succ : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Option E) (k + 1)] S₁ :=
        (Filtration.piLE (X := fun _ : ℕ ↦ Option E)).mono (Nat.le_succ k) S₁ hS₁
      have hS₂_succ : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Option E) (k + 1)]
          ((fun ω : PathSpace E ↦ ω (k + 1)) ⁻¹' U) :=
        Filtration.adapted_piLE (X := fun _ : ℕ ↦ Option E) (k + 1) hU
      have hS_succ : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Option E) (k + 1)]
          (S₁ ∩ (fun ω : PathSpace E ↦ ω (k + 1)) ⁻¹' U) := hS₁_succ.inter hS₂_succ
      rw [trim_measurableSet_eq (Filtration.piLE.le (k + 1)) hS_succ,
        trim_measurableSet_eq (Filtration.piLE.le (k + 1)) hS_succ,
        withDensity_apply _ ((Filtration.piLE.le (k + 1)) _ hS_succ)]
      have hLHS : qProbX P t A θ₀ η hQ x (S₁ ∩ (fun ω : PathSpace E ↦ ω (k + 1)) ⁻¹' U) =
          ∫⁻ ω in S₁, ENNReal.ofReal (qMartingaleDensity P t A θ₀ η x k ω) *
            extKernel (qProcKernel P t A θ₀ η) (ω k) U
            ∂(probX P hQ.periodic.subMarkov (some x)) := by
        rw [qProbX_def P t A θ₀ η hQ x,
          Measure.markovChainLaw_inter_preimage_eval_succ _ _ k hS₁ hU,
          ← qProbX_def P t A θ₀ η hQ x,
          ← lintegral_indicator ((Filtration.piLE.le k) S₁ hS₁)]
        have hg_piLE : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ Option E) k]
            (S₁.indicator fun ω : PathSpace E ↦
              extKernel (qProcKernel P t A θ₀ η) (ω k) U) :=
          (((extKernel (qProcKernel P t A θ₀ η)).measurable_coe hU).comp
            (Filtration.adapted_piLE (X := fun _ : ℕ ↦ Option E) k)).indicator hS₁
        rw [lintegral_eq_of_trim_eq (Filtration.piLE.le k) ih hg_piLE,
          lintegral_withDensity_eq_lintegral_mul _
            ((measurable_qMartingaleDensity_piLE hQ x k).mono
              (Filtration.piLE.le k) le_rfl).ennreal_ofReal
            (hg_piLE.mono (Filtration.piLE.le k) le_rfl),
          ← lintegral_indicator ((Filtration.piLE.le k) S₁ hS₁)]
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : ω ∈ S₁ <;> simp [hω]
      let fU : Option E → ℝ≥0∞ := U.indicator fun z ↦
        ENNReal.ofReal ((θ₀ ^ (k + 1))⁻¹ *
          Option.elim z 0 (periodicHarmonic P t A θ₀ η) / periodicHarmonic P t A θ₀ η x)
      have hfU_meas : Measurable fU := by
        refine Measurable.indicator ?_ hU
        have hopt : Measurable (fun z : Option E ↦
            Option.elim z 0 (periodicHarmonic P t A θ₀ η)) := by
          rw [Option.measurable_iff]; exact hQ.measurable_periodicHarmonic
        exact ((measurable_const.mul hopt).div_const _).ennreal_ofReal
      have hfU_none : fU none = 0 := by
        dsimp [fU]; by_cases h : (none : Option E) ∈ U <;> simp [h]
      let A_k : Set (PathSpace E) := S₁ ∩ {ω : PathSpace E | (k : ℕ∞) < tauPartial ω}
      have hAk_piLE : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Option E) k] A_k :=
        hS₁.inter (measurableSet_lt_tauPartial_piLE k)
      have hAk_meas : MeasurableSet A_k := (Filtration.piLE.le k) A_k hAk_piLE
      have hRHS : ∫⁻ ω in S₁ ∩ (fun ω : PathSpace E ↦ ω (k + 1)) ⁻¹' U,
            ENNReal.ofReal (qMartingaleDensity P t A θ₀ η x (k + 1) ω)
            ∂(probX P hQ.periodic.subMarkov (some x)) =
          ∫⁻ ω in A_k, (∫⁻ z, fU z ∂(extKernel P (ω k)))
            ∂(probX P hQ.periodic.subMarkov (some x)) := by
        have hcongr : (S₁ ∩ (fun ω : PathSpace E ↦ ω (k + 1)) ⁻¹' U).indicator
            (fun ω ↦ ENNReal.ofReal (qMartingaleDensity P t A θ₀ η x (k + 1) ω)) =
            A_k.indicator (fun ω ↦ fU (ω (k + 1))) := by
          ext ω
          by_cases hω1 : ω ∈ S₁
          · by_cases htau : (k : ℕ∞) < tauPartial ω
            · have hmemA : ω ∈ A_k := ⟨hω1, htau⟩
              rw [Set.indicator_of_mem hmemA]
              by_cases hU' : ω (k + 1) ∈ U
              · have hmemSU : ω ∈ S₁ ∩ (fun ω : PathSpace E ↦ ω (k + 1)) ⁻¹' U := ⟨hω1, hU'⟩
                rw [Set.indicator_of_mem hmemSU, qMartingaleDensity_def]
                rcases h1 : ω (k + 1) with _ | y
                · have hnot : ¬ ((k + 1 : ℕ) : ℕ∞) < tauPartial ω := by
                    rw [lt_tauPartial_iff]; push Not; exact ⟨k + 1, le_rfl, h1⟩
                  rw [ite_eq_right hnot, ENNReal.ofReal_zero, hfU_none]
                · have hlt : ((k + 1 : ℕ) : ℕ∞) < tauPartial ω := by
                    rw [lt_tauPartial_iff]
                    intro r hr
                    rcases Nat.of_le_succ hr with hrk | rfl
                    · exact (lt_tauPartial_iff ω k).mp htau r hrk
                    · rw [h1]; exact Option.some_ne_none y
                  rw [ite_eq_left hlt]
                  dsimp [fU]; rw [Set.indicator_of_mem (h1 ▸ hU')]; rfl
              · have hnotSU : ω ∉ S₁ ∩ (fun ω : PathSpace E ↦ ω (k + 1)) ⁻¹' U := fun h ↦ hU' h.2
                rw [Set.indicator_of_notMem hnotSU]
                dsimp [fU]; rw [Set.indicator_of_notMem hU']
            · have hnotA : ω ∉ A_k := fun h ↦ htau h.2
              rw [Set.indicator_of_notMem hnotA]
              by_cases hU' : ω (k + 1) ∈ U
              · have hmemSU : ω ∈ S₁ ∩ (fun ω : PathSpace E ↦ ω (k + 1)) ⁻¹' U := ⟨hω1, hU'⟩
                rw [Set.indicator_of_mem hmemSU, qMartingaleDensity_def]
                have hnot : ¬ ((k + 1 : ℕ) : ℕ∞) < tauPartial ω := fun h ↦
                  htau ((lt_tauPartial_iff ω k).mpr fun r hr ↦
                    (lt_tauPartial_iff ω (k + 1)).mp h r (Nat.le_succ_of_le hr))
                rw [ite_eq_right hnot, ENNReal.ofReal_zero]
              · have hnotSU : ω ∉ S₁ ∩ (fun ω : PathSpace E ↦ ω (k + 1)) ⁻¹' U := fun h ↦ hU' h.2
                rw [Set.indicator_of_notMem hnotSU]
          · have hnotSU : ω ∉ S₁ ∩ (fun ω : PathSpace E ↦ ω (k + 1)) ⁻¹' U := fun h ↦ hω1 h.1
            have hnotA : ω ∉ A_k := fun h ↦ hω1 h.1
            rw [Set.indicator_of_notMem hnotSU, Set.indicator_of_notMem hnotA]
        rw [← lintegral_indicator ((Filtration.piLE.le (k + 1)) _ hS_succ), hcongr,
          lintegral_indicator hAk_meas, probX_def P hQ.periodic.subMarkov (some x),
          setLIntegral_markovChainLaw_eval_succ _ _ k hAk_piLE hfU_meas,
          ← probX_def P hQ.periodic.subMarkov (some x)]
      rw [hLHS, hRHS, ← lintegral_indicator ((Filtration.piLE.le k) S₁ hS₁),
        ← lintegral_indicator hAk_meas]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω1 : ω ∈ S₁
      · by_cases htau : (k : ℕ∞) < tauPartial ω
        · have hmemA : ω ∈ A_k := ⟨hω1, htau⟩
          rw [Set.indicator_of_mem hω1, Set.indicator_of_mem hmemA]
          rcases hk : ω k with _ | y
          · exact (((lt_tauPartial_iff ω k).mp htau k le_rfl) hk).elim
          · rw [qMartingaleDensity_def, ite_eq_left htau, hk, Option.elim_some,
              extKernel_apply_some, extKernel_apply_some,
              lintegral_extMeasure_of_none_eq_zero (P y) hfU_meas hfU_none]
            by_cases hy : y ∈ posEtaSet P t A η
            · have hHy : 0 < periodicHarmonic P t A θ₀ η y :=
                (hQ.mem_posEtaSet_iff_periodicHarmonic_pos y).mp hy
              have hq_prob : qProcKernel P t A θ₀ η y Set.univ = 1 := measure_univ
              have hmeas_d : Measurable (fun a : E ↦
                  ENNReal.ofReal ((θ₀ * periodicHarmonic P t A θ₀ η y)⁻¹ *
                    periodicHarmonic P t A θ₀ η a)) :=
                (measurable_const.mul hQ.measurable_periodicHarmonic).ennreal_ofReal
              rw [extMeasure_def, add_apply, Measure.map_apply Option.measurable_some hU,
                smul_apply, hq_prob, tsub_self, zero_smul, add_zero,
                hQ.qProcKernel_apply_of_mem hy, withDensity_apply _ (Option.measurable_some hU),
                ← lintegral_const_mul _ hmeas_d,
                ← lintegral_indicator (Option.measurable_some hU)]
              refine lintegral_congr fun w ↦ ?_
              by_cases hw : some w ∈ U
              · have hw' : w ∈ Option.some ⁻¹' U := hw
                rw [Set.indicator_of_mem hw']
                dsimp [fU]
                rw [Set.indicator_of_mem hw, Option.elim_some,
                  ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (inv_nonneg.mpr
                    (pow_nonneg hQ.theta0_pos.le k)) hHy.le) hHx.le)]
                congr 1
                have hθ_ne : θ₀ ≠ 0 := hQ.theta0_pos.ne'
                have hθk_ne : θ₀ ^ k ≠ 0 := pow_ne_zero k hθ_ne
                rw [pow_succ]
                field_simp [hθ_ne, hθk_ne, hHy.ne', hHx.ne']
              · have hw' : w ∉ Option.some ⁻¹' U := hw
                rw [Set.indicator_of_notMem hw']
                dsimp [fU]; rw [Set.indicator_of_notMem hw]
            · have hHy0 : periodicHarmonic P t A θ₀ η y = 0 :=
                (hQ.notMem_posEtaSet_iff_periodicHarmonic_eq_zero y).mp hy
              rw [hHy0, mul_zero, zero_div, ENNReal.ofReal_zero, zero_mul]
              symm
              refine le_antisymm ?_ bot_le
              have hle : ∫⁻ w, fU (some w) ∂(P y) ≤
                  ENNReal.ofReal ((θ₀ ^ (k + 1))⁻¹ / periodicHarmonic P t A θ₀ η x) *
                    ∫⁻ w, ENNReal.ofReal (periodicHarmonic P t A θ₀ η w) ∂(P y) := by
                rw [← lintegral_const_mul _ hQ.measurable_periodicHarmonic.ennreal_ofReal]
                refine lintegral_mono fun w ↦ ?_
                have hmul : ENNReal.ofReal ((θ₀ ^ (k + 1))⁻¹ / periodicHarmonic P t A θ₀ η x) *
                    ENNReal.ofReal (periodicHarmonic P t A θ₀ η w) =
                    ENNReal.ofReal ((θ₀ ^ (k + 1))⁻¹ * periodicHarmonic P t A θ₀ η w /
                      periodicHarmonic P t A θ₀ η x) := by
                  rw [← ENNReal.ofReal_mul (div_nonneg (inv_nonneg.mpr
                    (pow_nonneg hQ.theta0_pos.le (k + 1))) hHx.le)]
                  congr 1; ring
                rw [hmul]; dsimp [fU]
                by_cases hw : some w ∈ U
                · simp [hw]
                · simp [hw]
              have hint_zero : ∫⁻ w, ENNReal.ofReal (periodicHarmonic P t A θ₀ η w) ∂(P y) = 0 := by
                have hInt1 : Integrable (periodicHarmonic P t A θ₀ η) (P y) := by
                  simpa [pow_one] using hQ.integrable_periodicHarmonic_pow 1 y
                rw [← ofReal_integral_eq_lintegral_ofReal hInt1
                    (Eventually.of_forall hQ.periodicHarmonic_nonneg)]
                have hsem : ∫ w, periodicHarmonic P t A θ₀ η w ∂(P y) =
                    semigrpOp P 1 (periodicHarmonic P t A θ₀ η) y := by
                  rw [semigrpOp_def, pow_one]
                rw [hsem, hQ.semigrpOp_one_periodicHarmonic y, hHy0, mul_zero, ENNReal.ofReal_zero]
              exact hle.trans (by rw [hint_zero, mul_zero])
        · have hnotA : ω ∉ A_k := fun h ↦ htau h.2
          rw [Set.indicator_of_mem hω1, Set.indicator_of_notMem hnotA,
            qMartingaleDensity_def, ite_eq_right htau, ENNReal.ofReal_zero, zero_mul]
      · have hnotA : ω ∉ A_k := fun h ↦ hω1 h.1
        rw [Set.indicator_of_notMem hω1, Set.indicator_of_notMem hnotA]
    · rw [trim_measurableSet_eq (Filtration.piLE.le (k + 1)) MeasurableSet.univ,
        trim_measurableSet_eq (Filtration.piLE.le (k + 1)) MeasurableSet.univ,
        measure_univ, hwd_univ (k + 1)]

/-- **Theorem 5.1 (i): Martingale Change-of-Measure Identity (`\eqref{eq:Q-proc-sg}`,
`note_periodic_2022_10_21.tex` lines 694–696 & 764–767)**:
For every `x ∈ posEtaSet P t A η`, `k : ℕ`, and `S : Set (PathSpace E)` measurable with respect to
`Filtration.piLE k`,
`(qProbX P t A θ₀ η hQ x).real S =
  ∫ ω in S, qMartingaleDensity P t A θ₀ η x k ω ∂(probX P hQ.periodic.subMarkov (some x))`. -/
theorem thm_Q_process_martingale_law
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {x : E}
    (hx : x ∈ posEtaSet P t A η) (k : ℕ) {S : Set (PathSpace E)}
    (hS : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Option E) k] S) :
    (qProbX P t A θ₀ η hQ x).real S =
      ∫ ω in S, qMartingaleDensity P t A θ₀ η x k ω
        ∂(probX P hQ.periodic.subMarkov (some x)) := by
  have htrim := congrArg
    (fun ρ : @Measure (PathSpace E) (Filtration.piLE (X := fun _ : ℕ ↦ Option E) k) ↦ ρ S)
    (qProbX_trim_eq_withDensity hQ hx k)
  rw [trim_measurableSet_eq (Filtration.piLE.le k) hS,
    trim_measurableSet_eq (Filtration.piLE.le k) hS,
    withDensity_apply _ ((Filtration.piLE.le k) S hS)] at htrim
  have hInt : Integrable (qMartingaleDensity P t A θ₀ η x k)
      ((probX P hQ.periodic.subMarkov (some x)).restrict S) :=
    (integrable_qMartingaleDensity hQ x k).restrict
  have hnn : 0 ≤ ∫ ω in S, qMartingaleDensity P t A θ₀ η x k ω
      ∂(probX P hQ.periodic.subMarkov (some x)) :=
    integral_nonneg (qMartingaleDensity_nonneg hQ x k)
  rw [measureReal_def, htrim,
    ← ofReal_integral_eq_lintegral_ofReal hInt
      (Eventually.of_forall (qMartingaleDensity_nonneg hQ x k)),
    ENNReal.toReal_ofReal hnn]

/-- **Theorem 5.1 (i): Unified Existence, Markov Property, and Penalization Convergence of the
`Q`-Process (`\label{cor:Q-proc-periodic}`, `\eqref{eq:Q-proc-sg}`,
`note_periodic_2022_10_21.tex` lines 686–696)**:
For every `x ∈ posEtaSet P t A η`, the canonical trajectory law `qProbX P t A θ₀ η hQ x` is a
probability measure on `PathSpace E` under which:
1. `coordX` is a time-homogeneous Markov chain with transition kernel
   `extKernel (qProcKernel P t A θ₀ η)`;
2. the trajectory remains almost surely in `Option.some '' posEtaSet P t A η` at every step `k`;
3. for every `k : ℕ` and every `Filtration.piLE k`-measurable event `S`,
   `(qProbX P t A θ₀ η hQ x).real S` satisfies the martingale change-of-measure identity
   `\eqref{eq:Q-proc-sg}` and equals the penalization limit
   `\lim_{m → ∞} ℙ_x(S | m < τ_∂)`. -/
theorem thm_Q_process_existence
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {x : E}
    (hx : x ∈ posEtaSet P t A η) :
    IsProbabilityMeasure (qProbX P t A θ₀ η hQ x) ∧
      @IsMarkovChain (PathSpace E) (Option E) _ _ Filtration.piLE coordX
        (extKernel (qProcKernel P t A θ₀ η))
        hQ.isSubMarkovKernel_qProcKernel.isMarkovKernel_extKernel (qProbX P t A θ₀ η hQ x) ∧
      (∀ k : ℕ,
        qProbX P t A θ₀ η hQ x {ω : PathSpace E | ω k ∉ Option.some '' posEtaSet P t A η} = 0) ∧
      (∀ (k : ℕ) {S : Set (PathSpace E)},
        MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Option E) k] S →
        (qProbX P t A θ₀ η hQ x).real S =
          ∫ ω in S, qMartingaleDensity P t A θ₀ η x k ω
            ∂(probX P hQ.periodic.subMarkov (some x)) ∧
        Tendsto (fun m : ℕ ↦
            (probX P hQ.periodic.subMarkov (some x)).real
                (S ∩ {ω : PathSpace E | (m : ℕ∞) < tauPartial ω}) /
              (probX P hQ.periodic.subMarkov (some x)).real
                {ω : PathSpace E | (m : ℕ∞) < tauPartial ω})
          atTop (𝓝 ((qProbX P t A θ₀ η hQ x).real S))) :=
  ⟨hQ.isProbabilityMeasure_qProbX x,
    hQ.isMarkovChain_qProbX x,
    fun k ↦ hQ.qProbX_coord_supported_on_posEtaSet hx k,
    fun k _ hS ↦ ⟨thm_Q_process_martingale_law hQ hx k hS,
      (thm_Q_process_martingale_law hQ hx k hS).symm ▸
        thm_Q_process_penalization_tendsto hQ hx k hS⟩⟩

end Papers.arxiv_2211_02706
