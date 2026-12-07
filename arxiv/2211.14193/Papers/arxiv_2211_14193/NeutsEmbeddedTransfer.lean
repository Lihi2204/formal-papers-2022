module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Null recurrence and transience for a binomial catastrophe model in
   random environment", arXiv:2211.14193v2, https://arxiv.org/abs/2211.14193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14193.NeutsProcessLaw
public import Papers.arxiv_2211_14193.Recurrence
public import Papers.arxiv_2211_14193.Transience
public import Papers.arxiv_2211_14193.PositiveRecurrence
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Embedded Catastrophe Chain: Compound-Tail Transfers and Phase Classification

Transfers the logarithmic moment and logarithmic tail conditions of Theorems 1, 2, and 3
(`main.tex:83-109`) between `μZ` and
`compoundRandomSumMeasure (geometricMeasure ⟨1 - p, ...⟩) μZ`, and derives the recurrence,
transience, positive recurrence, and null recurrence criteria for the embedded catastrophe chain
`catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure ⟨1 - p, ...⟩) μZ))`
(`main.tex:144-151`, `584-615`) of Fontes, Machado, and Schinazi (`arXiv:2211.14193v2`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_14193

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal NNReal Topology unitInterval MeasureTheory

/-! ### Part 1: Log-moment & tail transfer on `compoundRandomSumMeasure` (`main.tex:612-615`) -/

private noncomputable def compGeomSpace (q : unitInterval) (μZ : Measure ℕ) :
    Measure (ℕ × (ℕ → ℕ)) :=
  (geometricMeasure q).prod (Measure.infinitePi (fun _ : ℕ ↦ μZ))

private def compZ (i : ℕ) (ω : ℕ × (ℕ → ℕ)) : ℕ := max 1 (ω.2 i)

private lemma measurable_compZ (i : ℕ) : Measurable (compZ i) :=
  (measurable_from_top : Measurable (max 1 : ℕ → ℕ)).comp
    ((measurable_pi_apply i).comp measurable_snd)

private instance instIsProbabilityMeasureCompGeomSpace (q : unitInterval) (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] : IsProbabilityMeasure (compGeomSpace q μZ) := by
  dsimp only [compGeomSpace]; infer_instance

private lemma map_maxOne_eq_self {μZ : Measure ℕ} (hμZ0 : μZ {0} = 0) :
    μZ.map (max 1 : ℕ → ℕ) = μZ := by
  have h_ae : (max 1 : ℕ → ℕ) =ᵐ[μZ] id := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (fun k (hk : max 1 k ≠ k) ↦ by simp only [Set.mem_singleton_iff]; omega)
      hμZ0
  rw [Measure.map_congr h_ae, Measure.map_id]

private lemma hasLaw_compZ (q : unitInterval) (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hμZ0 : μZ {0} = 0) (i : ℕ) :
    HasLaw (compZ i) μZ (compGeomSpace q μZ) := by
  refine ⟨(measurable_compZ i).aemeasurable, ?_⟩
  have hc : compZ i = (max 1 : ℕ → ℕ) ∘ ((fun u : ℕ → ℕ ↦ u i) ∘ Prod.snd) := rfl
  rw [compGeomSpace, hc, ← Measure.map_map measurable_from_top ((measurable_pi_apply i).comp
      measurable_snd), ← Measure.map_map (measurable_pi_apply i) measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval,
    map_maxOne_eq_self hμZ0]

private lemma ident_compZ (q : unitInterval) (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hμZ0 : μZ {0} = 0) (i : ℕ) :
    IdentDistrib (compZ i) (compZ 1) (compGeomSpace q μZ) (compGeomSpace q μZ) :=
  ⟨(measurable_compZ i).aemeasurable, (measurable_compZ 1).aemeasurable,
    (hasLaw_compZ q μZ hμZ0 i).map_eq.trans (hasLaw_compZ q μZ hμZ0 1).map_eq.symm⟩

private lemma iIndepFun_compZ (q : unitInterval) (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hμZ0 : μZ {0} = 0) : iIndepFun compZ (compGeomSpace q μZ) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_compZ]
  have hf : Measurable (fun (u : ℕ → ℕ) (i : ℕ) ↦ max 1 (u i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_from_top.comp (measurable_pi_apply i)
  have h1 : (fun ω i ↦ compZ i ω) = (fun (u : ℕ → ℕ) (i : ℕ) ↦ max 1 (u i)) ∘ Prod.snd := rfl
  rw [compGeomSpace, h1, ← Measure.map_map hf measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.infinitePi_map_pi (fun _ ↦ μZ) (fun _ ↦ measurable_from_top)]
  exact congrArg Measure.infinitePi (funext fun i ↦ by
    have hm := (hasLaw_compZ q μZ hμZ0 i).map_eq
    dsimp only [compGeomSpace] at hm; rw [map_maxOne_eq_self hμZ0, hm])

private lemma indep_fst_compZ (q : unitInterval) (μZ : Measure ℕ) [IsProbabilityMeasure μZ] :
    IndepFun Prod.fst (fun ω i ↦ compZ i ω) (compGeomSpace q μZ) :=
  indepFun_prod measurable_id
    (measurable_pi_iff.mpr fun i ↦ measurable_from_top.comp (measurable_pi_apply i))

private lemma hasLaw_compSum (q : unitInterval) (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hμZ0 : μZ {0} = 0) :
    HasLaw (fun ω : ℕ × (ℕ → ℕ) ↦ ∑ i ∈ Finset.Icc 1 ω.1, compZ i ω)
      (compoundRandomSumMeasure (geometricMeasure q) μZ) (compGeomSpace q μZ) := by
  have hm : Measurable (fun (u : ℕ → ℕ) (i : ℕ) ↦ max 1 (u (i + 1))) :=
    measurable_pi_iff.mpr fun i ↦ measurable_from_top.comp (measurable_pi_apply (i + 1))
  exact hasLaw_compoundSum_eq_compoundRandomSumMeasure ⟨measurable_fst.aemeasurable,
      by rw [compGeomSpace, Measure.map_fst_prod, measure_univ, one_smul]⟩
    ((iIndepFun_compZ q μZ hμZ0).precomp Nat.succ_injective)
    (fun i _ ↦ hasLaw_compZ q μZ hμZ0 i) (indepFun_prod measurable_id hm)

private lemma logTailProb_eq_of_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℕ} {μZ' : Measure ℕ} (hm : AEMeasurable Z P) (hmap : P.map Z = μZ') (t : ℝ) :
    logTailProb P Z t = μZ'.real {k : ℕ | t < Real.log (k : ℝ)} := by
  have h := Measure.map_apply_of_aemeasurable hm
    (MeasurableSet.of_discrete (s := {k : ℕ | t < Real.log (k : ℝ)}))
  rw [hmap] at h; rw [logTailProb_apply, Measure.real_def, Measure.real_def, h]; rfl

private lemma logTail_compZ1 (q : unitInterval) (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hμZ0 : μZ {0} = 0) (t : ℝ) :
    logTailProb (compGeomSpace q μZ) (compZ 1) t = μZ.real {k : ℕ | t < Real.log (k : ℝ)} :=
  logTailProb_eq_of_map (hasLaw_compZ q μZ hμZ0 1).aemeasurable
    (hasLaw_compZ q μZ hμZ0 1).map_eq t

private lemma compGeomSpace_real_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (m : ℕ) :
    (compGeomSpace ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩ μZ).real
      {ω : ℕ × (ℕ → ℕ) | ω.1 = m} = (1 - p) * p ^ m := by
  have hq0 : (⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩ : unitInterval) ≠ 0 :=
    ne_of_apply_ne Subtype.val (sub_pos.mpr hp1).ne'
  rw [show {ω : ℕ × (ℕ → ℕ) | ω.1 = m} = ({m} : Set ℕ) ×ˢ Set.univ by ext; simp,
    compGeomSpace, Measure.real_def, Measure.prod_prod, measure_univ, mul_one, ← Measure.real_def,
    geometricMeasure_real_singleton hq0 m]
  simp only [sub_sub_cancel]; ring

private lemma hasSum_neutsGeomWeight_coe {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    HasSum (fun m : ℕ ↦ ((1 - p) * p ^ m) * (m : ℝ)) (p / (1 - p)) := by
  have hs : Summable (fun m : ℕ ↦ ((1 - p) * p ^ m) * (m : ℝ)) :=
    ((hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg hp0]; exact hp1))
      |>.summable.mul_left (1 - p)).congr fun m ↦ by ring
  convert hs.hasSum using 1
  rw [← tsum_mul_neutsGeomWeight hp0 hp1]; exact tsum_congr fun m ↦ by ring

private lemma t_mul_qC_tsum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hμZ0 : μZ {0} = 0) {t : ℝ} (ht0 : 0 ≤ t) :
    Summable (fun m : ℕ ↦ ((1 - p) * p ^ m) * (t * logTailProb
        (compGeomSpace ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩ μZ)
        (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, compZ i ω) t)) ∧
      t * (compoundRandomSumMeasure (geometricMeasure
          ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩) μZ).real
          {k : ℕ | t < Real.log (k : ℝ)} = ∑' m : ℕ, ((1 - p) * p ^ m) * (t * logTailProb
          (compGeomSpace ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩ μZ)
          (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, compZ i ω) t) := by
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩
  have hlaw := hasLaw_compSum q μZ hμZ0
  have hsum : Summable (fun m : ℕ ↦ ((1 - p) * p ^ m) * (t * logTailProb (compGeomSpace q μZ)
      (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, compZ i ω) t)) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (mul_nonneg (sub_pos.mpr hp1).le
      (pow_nonneg hp0 m)) (mul_nonneg ht0 (by rw [logTailProb_apply]; exact measureReal_nonneg)))
      (fun m ↦ mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht0
        (by rw [logTailProb_apply]; exact measureReal_le_one))
        (mul_nonneg (sub_pos.mpr hp1).le (pow_nonneg hp0 m)))
      (((summable_geometric_of_lt_one hp0 hp1).mul_left (1 - p)).mul_right t)
  refine ⟨hsum, ?_⟩
  rw [← logTailProb_eq_of_map hlaw.aemeasurable hlaw.map_eq t, logTailProb_compoundSum_eq_tsum
    measurable_fst measurable_compZ (indep_fst_compZ q μZ) (compGeomSpace_real_eq hp0 hp1 μZ) t,
    ← tsum_mul_left]
  exact tsum_congr fun m ↦ by ring

/-- Equivalence of logarithmic moments between
`compoundRandomSumMeasure (geometricMeasure ⟨1 - p, ...⟩) μZ` and `μZ`
(`main.tex:150`, `main.tex:612-615`). -/
theorem integrable_log_compoundGeomMeasure_iff {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (μZ : Measure ℕ) [IsProbabilityMeasure μZ] (hμZ0 : μZ {0} = 0) :
    Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) (compoundRandomSumMeasure
        (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ) ↔
      Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μZ := by
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
  have hq0 : q ≠ 0 := ne_of_apply_ne Subtype.val (sub_pos.mpr hp.2).ne'
  have hlaw_S := hasLaw_compSum q μZ hμZ0; have hlaw_Z1 := hasLaw_compZ q μZ hμZ0 1
  have hf_meas : Measurable (fun k : ℕ ↦ Real.log (k : ℝ)) := Measurable.of_discrete
  have hS_int : Integrable (fun k : ℕ ↦ Real.log (k : ℝ))
        (compoundRandomSumMeasure (geometricMeasure q) μZ) ↔
      Integrable (fun ω : ℕ × (ℕ → ℕ) ↦
        Real.log ((max 1 (∑ i ∈ Finset.Icc 1 ω.1, compZ i ω) : ℕ) : ℝ))
        (compGeomSpace q μZ) := by
    have hiff := integrable_map_measure (μ := compGeomSpace q μZ) hf_meas.aestronglyMeasurable
      hlaw_S.aemeasurable
    rw [hlaw_S.map_eq] at hiff; rw [hiff]
    exact iff_of_eq (congrArg (fun f ↦ Integrable f (compGeomSpace q μZ)) (funext fun ω ↦ by
      rcases Nat.eq_zero_or_pos (∑ i ∈ Finset.Icc 1 ω.1, compZ i ω) with h | h
      · simp [h]
      · simp [Nat.max_eq_right h]))
  have hZ1_int : Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μZ ↔
      Integrable (fun ω : ℕ × (ℕ → ℕ) ↦ Real.log (compZ 1 ω : ℝ)) (compGeomSpace q μZ) := by
    have hiff := integrable_map_measure (μ := compGeomSpace q μZ) hf_meas.aestronglyMeasurable
      hlaw_Z1.aemeasurable
    rw [hlaw_Z1.map_eq] at hiff; exact hiff
  have hG'_pos : 0 < compGeomSpace q μZ {ω : ℕ × (ℕ → ℕ) | 1 ≤ ω.1} := by
    refine lt_of_lt_of_le ?_ (measure_mono (show {ω : ℕ × (ℕ → ℕ) | ω.1 = 1} ⊆ {ω | 1 ≤ ω.1}
      from fun ω h ↦ by simp only [Set.mem_ofPred_eq] at h ⊢; omega))
    rw [show {ω : ℕ × (ℕ → ℕ) | ω.1 = 1} = ({1} : Set ℕ) ×ˢ Set.univ by ext; simp, compGeomSpace,
      Measure.prod_prod, measure_univ, mul_one, geometricMeasure_singleton hq0 1, pow_one,
      ENNReal.ofReal_pos]
    simp only [q, sub_sub_cancel]
    exact mul_pos hp.1 (sub_pos.mpr hp.2)
  have hG'_int : Integrable (fun ω : ℕ × (ℕ → ℕ) ↦ (ω.1 : ℝ)) (compGeomSpace q μZ) := by
    have hlaw : HasLaw Prod.fst (geometricMeasure q) (compGeomSpace q μZ) :=
      ⟨measurable_fst.aemeasurable, by rw [compGeomSpace, Measure.map_fst_prod, measure_univ,
        one_smul]⟩
    have hiff := integrable_map_measure (μ := compGeomSpace q μZ)
      (Measurable.of_discrete (α := ℕ) (f := fun m : ℕ ↦ (m : ℝ))).aestronglyMeasurable
      hlaw.aemeasurable
    rw [hlaw.map_eq] at hiff
    exact hiff.mp TauCeti.Probability.integrable_cast_geometricMeasure
  exact hS_int.trans ((integrable_log_compoundSum_iff measurable_fst measurable_compZ
    (fun _ _ _ ↦ le_max_left 1 _)
    (fun i _ ↦ (indep_fst_compZ q μZ).comp measurable_id (measurable_pi_apply i))
    (fun i _ ↦ ident_compZ q μZ hμZ0 i) hG'_pos hG'_int).trans hZ1_int.symm)

private lemma logTailProb_sum_Icc_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 0, Z i ω) t = 0 := by
  rw [logTailProb_apply, show {ω : Ω | t < Real.log ((∑ i ∈ Finset.Icc 1 0, Z i ω : ℕ) : ℝ)} = ∅
    from Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ by simp at h; linarith, measureReal_empty]

private lemma mul_logTail_sum_Icc_le_lin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZ_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ Z i ω)
    (hident : ∀ i ≥ 1, IdentDistrib (Z i) (Z 1) P P) {M : ℝ}
    (hbound : ∀ u : ℝ, 0 ≤ u → u * logTailProb P (Z 1) u ≤ M) {t : ℝ} (ht1 : 1 ≤ t) (m : ℕ) :
    t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) t ≤ (2 * M + 2) * (m : ℝ) := by
  have ht0 : 0 ≤ t := by linarith
  have hM0 : 0 ≤ M := by simpa using hbound 0 le_rfl
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [logTailProb_sum_Icc_zero P Z ht0, mul_zero, Nat.cast_zero, mul_zero]
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    by_cases hlog : Real.log (m : ℝ) ≤ t / 2
    · have hq0 : 0 ≤ logTailProb P (Z 1) (t - Real.log (m : ℝ)) := by
        rw [logTailProb_apply]; exact measureReal_nonneg
      calc t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) t
          ≤ t * ((m : ℝ) * logTailProb P (Z 1) (t - Real.log (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (logTailProb_sum_Icc_le P hm hZ_pos hident t) ht0
        _ ≤ 2 * (m : ℝ) * ((t - Real.log (m : ℝ)) * logTailProb P (Z 1) (t - Real.log (m : ℝ))) :=
            by nlinarith [mul_nonneg hm_pos.le hq0]
        _ ≤ 2 * (m : ℝ) * M := mul_le_mul_of_nonneg_left (hbound _ (by linarith)) (by positivity)
        _ ≤ (2 * M + 2) * (m : ℝ) := by nlinarith
    · have hle1 : logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) t ≤ 1 := by
        rw [logTailProb_apply]; exact measureReal_le_one
      nlinarith [mul_le_mul_of_nonneg_left hle1 ht0, Real.log_le_sub_one_of_pos hm_pos]

private lemma mul_logTail_sum_Icc_le_scaled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZ_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ Z i ω)
    (hident : ∀ i ≥ 1, IdentDistrib (Z i) (Z 1) P P) {C₀ δ T₀ : ℝ} (hC₀ : 0 < C₀) (hδ : 0 < δ)
    (hT₀ : ∀ u, T₀ ≤ u → u * logTailProb P (Z 1) u < C₀) {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t)
    (htT₀ : T₀ + Real.log (N : ℝ) ≤ t) (ht_rat : Real.log (N : ℝ) * (1 + C₀ / δ) + 1 ≤ t)
    {m : ℕ} (hmN : m < N) :
    t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) t ≤ (m : ℝ) * (C₀ + δ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [logTailProb_sum_Icc_zero P Z ht0, mul_zero, Nat.cast_zero, zero_mul]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hlog_m : Real.log (m : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmN.le)
    have hsub_pos : 0 < t - Real.log (m : ℝ) := by
      have : Real.log (N : ℝ) ≤ Real.log (N : ℝ) * (1 + C₀ / δ) := by
        nlinarith [(Real.log_nonneg (by exact_mod_cast hm1)).trans hlog_m, div_nonneg hC₀.le hδ.le]
      linarith
    have hrat : t / (t - Real.log (m : ℝ)) ≤ 1 + δ / C₀ := by
      rw [div_le_iff₀ hsub_pos]
      have h1 : Real.log (m : ℝ) * (1 + C₀ / δ) ≤ t := by
        nlinarith [mul_le_mul_of_nonneg_right hlog_m (show 0 ≤ 1 + C₀ / δ by positivity)]
      have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hδ.le hC₀.le)
      have hcan : (δ / C₀) * (Real.log (m : ℝ) * (1 + C₀ / δ)) =
          Real.log (m : ℝ) * (1 + δ / C₀) := by field_simp [hδ.ne', hC₀.ne']; ring
      linarith
    have hq0 : 0 ≤ logTailProb P (Z 1) (t - Real.log (m : ℝ)) := by
      rw [logTailProb_apply]; exact measureReal_nonneg
    calc t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) t
        ≤ t * ((m : ℝ) * logTailProb P (Z 1) (t - Real.log (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (logTailProb_sum_Icc_le P hm1 hZ_pos hident t) ht0
      _ = (m : ℝ) * ((t / (t - Real.log (m : ℝ))) *
          ((t - Real.log (m : ℝ)) * logTailProb P (Z 1) (t - Real.log (m : ℝ)))) := by
          field_simp [hsub_pos.ne']
      _ ≤ (m : ℝ) * ((1 + δ / C₀) * C₀) := mul_le_mul_of_nonneg_left (mul_le_mul hrat
          (hT₀ _ (by linarith)).le (mul_nonneg hsub_pos.le hq0) (by positivity)) (Nat.cast_nonneg m)
      _ = (m : ℝ) * (C₀ + δ) := by field_simp [hC₀.ne']

/-- Transfer of the Theorem 1 `limsup < ((1 - p) / p) * μ` condition from `μZ` to
`compoundRandomSumMeasure (geometricMeasure ⟨1 - p, ...⟩) μZ` (`main.tex:612-615`). -/
theorem limsup_logTail_compoundGeomMeasure_lt_of_scaled {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (μZ : Measure ℕ) [IsProbabilityMeasure μZ] (hμZ0 : μZ {0} = 0)
    {μ : ℝ} (hμ : 0 < μ)
    (hlim : limsup (fun t : ℝ ↦ t * μZ.real {k : ℕ | t < Real.log (k : ℝ)}) atTop <
      ((1 - p) / p) * μ)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun t : ℝ ↦ t * μZ.real {k : ℕ | t < Real.log (k : ℝ)}) := by isBoundedDefault) :
    limsup (fun t : ℝ ↦ t * (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ).real
        {k : ℕ | t < Real.log (k : ℝ)}) atTop < μ ∧
      IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ t * (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ).real
        {k : ℕ | t < Real.log (k : ℝ)}) := by
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
  let P := compGeomSpace q μZ
  let qZ : ℝ → ℝ := fun t ↦ μZ.real {k : ℕ | t < Real.log (k : ℝ)}
  let qC : ℝ → ℝ := fun t ↦
    (compoundRandomSumMeasure (geometricMeasure q) μZ).real {k : ℕ | t < Real.log (k : ℝ)}
  have hC_target : 0 < ((1 - p) / p) * μ := mul_pos (div_pos (sub_pos.mpr hp.2) hp.1) hμ
  let L : ℝ := max 0 (limsup (fun t : ℝ ↦ t * qZ t) atTop)
  have hL_lt : L < ((1 - p) / p) * μ := max_lt hC_target hlim
  let C₀ : ℝ := (L + ((1 - p) / p) * μ) / 2
  have hC₀_pos : 0 < C₀ := by
    have := le_max_left 0 (limsup (fun t ↦ t * qZ t) atTop); dsimp [C₀]; linarith
  have hC₀_lt : C₀ < ((1 - p) / p) * μ := by dsimp [C₀]; linarith
  have hev_C₀ : ∀ᶠ u : ℝ in atTop, u * qZ u < C₀ := by
    refine (Filter.eventually_lt_add_pos_of_limsup_le hbdd (le_max_right 0 _)
      (show 0 < (((1 - p) / p) * μ - L) / 2 by linarith)).mono fun u hu ↦ ?_
    dsimp only [qZ, C₀, L] at *; linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev_C₀
  let M : ℝ := max 1 (max T₀ C₀)
  have hbound : ∀ u : ℝ, 0 ≤ u → u * logTailProb P (compZ 1) u ≤ M := fun u hu ↦ by
    rw [logTail_compZ1 q μZ hμZ0 u]; by_cases hTu : T₀ ≤ u
    · exact (hT₀ u hTu).le.trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (mul_le_of_le_one_right hu measureReal_le_one).trans
        ((not_le.mp hTu).le.trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hmean_C₀ : (p / (1 - p)) * C₀ < μ :=
    (mul_lt_mul_of_pos_left hC₀_lt (div_pos hp.1 (sub_pos.mpr hp.2))).trans_eq
      (by field_simp [hp.1.ne', (sub_pos.mpr hp.2).ne'])
  let μ' : ℝ := ((p / (1 - p)) * C₀ + μ) / 2; let η : ℝ := (μ' - (p / (1 - p)) * C₀) / 2
  have hη : 0 < η := by dsimp [η, μ']; linarith
  let B : ℝ := 2 * M + 2
  have hdom_sum : Summable (fun m : ℕ ↦ ((1 - p) * p ^ m) * (B * (m : ℝ))) :=
    ((hasSum_neutsGeomWeight_coe hp.1.le hp.2).summable.mul_right B).congr fun m ↦ by ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdom_sum.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds
    (show (∑' m : ℕ, ((1 - p) * p ^ m) * (B * (m : ℝ))) - η < _ by linarith)))
  have htail_lt : (∑' k : ℕ, ((1 - p) * p ^ (k + N)) * (B * ((k + N : ℕ) : ℝ))) < η := by
    linarith [hdom_sum.sum_add_tsum_nat_add N, hN N le_rfl]
  let δ : ℝ := η * (1 - p) / (2 * p)
  have hδ : 0 < δ := div_pos (mul_pos hη (sub_pos.mpr hp.2)) (by linarith [hp.1])
  have hpδ : (p / (1 - p)) * δ < η := by
    rw [show (p / (1 - p)) * δ = η / 2 by dsimp [δ]; field_simp [hp.1.ne', (sub_pos.mpr hp.2).ne']]
    linarith
  let T₁ : ℝ := max (max 1 (T₀ + Real.log (N : ℝ))) (Real.log (N : ℝ) * (1 + C₀ / δ) + 1)
  have hev_le : ∀ᶠ t : ℝ in atTop, t * qC t ≤ μ' := by
    filter_upwards [eventually_ge_atTop T₁] with t ht
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
    have ht0 : 0 ≤ t := by linarith
    have htT₀ : T₀ + Real.log (N : ℝ) ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
    have ht_rat : Real.log (N : ℝ) * (1 + C₀ / δ) + 1 ≤ t := (le_max_right _ _).trans ht
    have hZ_ident : ∀ i ≥ 1, IdentDistrib (compZ i) (compZ 1) P P :=
      fun i _ ↦ ident_compZ q μZ hμZ0 i
    obtain ⟨hterm_sum, hqC_eq⟩ := t_mul_qC_tsum hp.1.le hp.2 μZ hμZ0 ht0
    dsimp only [qC]; rw [hqC_eq, ← hterm_sum.sum_add_tsum_nat_add N]
    have hT₀' : ∀ u, T₀ ≤ u → u * logTailProb P (compZ 1) u < C₀ := fun u hu ↦ by
      rw [logTail_compZ1 q μZ hμZ0 u]; exact hT₀ u hu
    have hfin_le : (∑ m ∈ Finset.range N, ((1 - p) * p ^ m) *
        (t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, compZ i ω) t)) ≤
        (p / (1 - p)) * (C₀ + δ) := by
      calc _ ≤ ∑ m ∈ Finset.range N, ((1 - p) * p ^ m * (m : ℝ)) * (C₀ + δ) :=
            Finset.sum_le_sum fun m hm ↦ (mul_le_mul_of_nonneg_left
              (mul_logTail_sum_Icc_le_scaled (fun _ _ _ ↦ le_max_left 1 _) hZ_ident hC₀_pos
                hδ hT₀' ht0 htT₀ ht_rat (Finset.mem_range.mp hm))
              (mul_nonneg (sub_pos.mpr hp.2).le (pow_nonneg hp.1.le m))).trans_eq (by ring)
        _ = (∑ m ∈ Finset.range N, ((1 - p) * p ^ m) * (m : ℝ)) * (C₀ + δ) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (p / (1 - p)) * (C₀ + δ) := by
            rw [← (hasSum_neutsGeomWeight_coe hp.1.le hp.2).tsum_eq]
            exact mul_le_mul_of_nonneg_right ((hasSum_neutsGeomWeight_coe hp.1.le hp.2).summable
              |>.sum_le_tsum (Finset.range N) fun m _ ↦ mul_nonneg (mul_nonneg
              (sub_pos.mpr hp.2).le (pow_nonneg hp.1.le m)) (Nat.cast_nonneg m)) (by linarith)
    have htail_le : (∑' k : ℕ, ((1 - p) * p ^ (k + N)) *
        (t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 (k + N), compZ i ω) t)) ≤
        ∑' k : ℕ, ((1 - p) * p ^ (k + N)) * (B * ((k + N : ℕ) : ℝ)) :=
      Summable.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
        (mul_logTail_sum_Icc_le_lin (fun _ _ _ ↦ le_max_left 1 _) hZ_ident hbound ht1 (k + N))
        (mul_nonneg (sub_pos.mpr hp.2).le (pow_nonneg hp.1.le (k + N))))
        (hterm_sum.comp_injective (add_left_injective N))
        (hdom_sum.comp_injective (add_left_injective N))
    linarith [show μ' = (p / (1 - p)) * C₀ + 2 * η by dsimp [η]; ring]
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ t * qC t) :=
    Filter.IsBoundedUnder.isCoboundedUnder_le
      ⟨0, eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ mul_nonneg ht measureReal_nonneg⟩
  exact ⟨lt_of_le_of_lt (Filter.limsup_le_of_le hcobdd hev_le)
    (by dsimp [μ']; linarith [hmean_C₀]), ⟨μ', hev_le⟩⟩

/-- Transfer of `t * μZ(ln Z > t) → 0` to
`compoundRandomSumMeasure (geometricMeasure ⟨1 - p, ...⟩) μZ` (`main.tex:612-615`). -/
theorem tendsto_logTail_compoundGeomMeasure_zero {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (μZ : Measure ℕ) [IsProbabilityMeasure μZ] (hμZ0 : μZ {0} = 0)
    (hc : Tendsto (fun t : ℝ ↦ t * μZ.real {k : ℕ | t < Real.log (k : ℝ)}) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ t * (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ).real
        {k : ℕ | t < Real.log (k : ℝ)}) atTop (𝓝 0) := by
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
  have hlogS := fun t ↦ logTailProb_eq_of_map (hasLaw_compSum q μZ hμZ0).aemeasurable
    (hasLaw_compSum q μZ hμZ0).map_eq t
  have hlog1 := logTail_compZ1 q μZ hμZ0
  dsimp only [q] at hlogS hlog1
  have hcomp := tendsto_compoundSum_logTail_zero hp.1.le hp.2 measurable_fst
    (compGeomSpace_real_eq hp.1.le hp.2 μZ) measurable_compZ (iIndepFun_compZ q μZ hμZ0)
    (fun _ _ _ ↦ le_max_left 1 _) (fun i _ ↦ ident_compZ q μZ hμZ0 i)
    (indep_fst_compZ q μZ) (by simpa only [hlog1] using hc)
  simpa only [hlogS] using hcomp

private lemma tendsto_logTail_real_zero (μZ : Measure ℕ) [IsProbabilityMeasure μZ] :
    Tendsto (fun t : ℝ ↦ μZ.real {k : ℕ | t < Real.log (k : ℝ)}) atTop (𝓝 0) := by
  have hinter : (⋂ n : ℕ, {k : ℕ | (n : ℝ) < Real.log (k : ℝ)}) = ∅ := by
    ext k; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall, not_lt]; exact exists_nat_ge (Real.log (k : ℝ))
  have hnat_enn : Tendsto (fun n : ℕ ↦ μZ {k : ℕ | (n : ℝ) < Real.log (k : ℝ)}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μZ) (fun n : ℕ ↦ (MeasurableSet.of_discrete
      (s := {k : ℕ | (n : ℝ) < Real.log (k : ℝ)})).nullMeasurableSet) (fun m n hmn k (hk :
      (n : ℝ) < Real.log (k : ℝ)) ↦ lt_of_le_of_lt (Nat.cast_le.mpr hmn) hk)
      ⟨0, measure_ne_top μZ _⟩
    rwa [hinter, measure_empty] at h
  have hnat : Tendsto (fun n : ℕ ↦ μZ.real {k : ℕ | (n : ℝ) < Real.log (k : ℝ)}) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hnat_enn
    rw [ENNReal.toReal_zero] at h; simp only [Measure.real_def]; exact h
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnat) ε hε
  refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
  have hle : μZ.real {k : ℕ | t < Real.log (k : ℝ)} ≤
      μZ.real {k : ℕ | (N : ℝ) < Real.log (k : ℝ)} :=
    measureReal_mono (fun k (hk : t < Real.log (k : ℝ)) ↦ lt_of_le_of_lt ht hk)
      (measure_ne_top μZ _)
  have hN_abs := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN_abs ⊢
  exact hle.trans_lt hN_abs

private lemma tendsto_geom_finset_sum {q : ℝ → ℝ} (hq : Tendsto q atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range m, (1 - q t) ^ j) atTop (𝓝 (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    exact ih.add (by simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hq).pow k)

private lemma one_sub_one_sub_pow_eq (q : ℝ) (m : ℕ) :
    1 - (1 - q) ^ m = q * ∑ j ∈ Finset.range m, (1 - q) ^ j := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]; ring

/-- Transfer of the Theorem 2 `liminf > ((1 - p) / p) * μ` condition in `EReal` from `μZ` to
`compoundRandomSumMeasure (geometricMeasure ⟨1 - p, ...⟩) μZ` (`main.tex:612-615`). -/
theorem lt_liminf_logTail_compoundGeomMeasure_of_scaled {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (μZ : Measure ℕ) [IsProbabilityMeasure μZ] (hμZ0 : μZ {0} = 0)
    {μ : ℝ} (hμ : 0 < μ)
    (hlim : (((1 - p) / p) * μ : EReal) <
      liminf (fun t : ℝ ↦ ((t * μZ.real {k : ℕ | t < Real.log (k : ℝ)} : ℝ) : EReal)) atTop) :
    (μ : EReal) < liminf (fun t : ℝ ↦ ((t * (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ).real
        {k : ℕ | t < Real.log (k : ℝ)} : ℝ) : EReal)) atTop := by
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
  let P := compGeomSpace q μZ
  let qZ : ℝ → ℝ := fun t ↦ μZ.real {k : ℕ | t < Real.log (k : ℝ)}
  let qC : ℝ → ℝ := fun t ↦
    (compoundRandomSumMeasure (geometricMeasure q) μZ).real {k : ℕ | t < Real.log (k : ℝ)}
  have hC_target : 0 < ((1 - p) / p) * μ := mul_pos (div_pos (sub_pos.mpr hp.2) hp.1) hμ
  have hC'_exists : ∃ C' : ℝ, ((1 - p) / p) * μ < C' ∧
      (C' : EReal) < liminf (fun t : ℝ ↦ ((t * qZ t : ℝ) : EReal)) atTop := by
    generalize hL : liminf (fun t : ℝ ↦ ((t * qZ t : ℝ) : EReal)) atTop = L at hlim
    induction L using EReal.rec with
    | bot => exact (not_lt_bot hlim).elim
    | coe r =>
      have hr : ((1 - p) / p) * μ < r := EReal.coe_lt_coe_iff.mp hlim
      exact ⟨(r + ((1 - p) / p) * μ) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨((1 - p) / p) * μ + 1, by linarith, EReal.coe_lt_top _⟩
  obtain ⟨C', hC'_gt, hC'_lt⟩ := hC'_exists
  have hC'_pos : 0 < C' := hC_target.trans hC'_gt
  have hev_C' : ∀ᶠ t : ℝ in atTop, C' < t * qZ t :=
    (Filter.eventually_lt_of_lt_liminf hC'_lt).mono fun _ ht ↦ EReal.coe_lt_coe_iff.mp ht
  have hmean_C' : μ < (p / (1 - p)) * C' :=
    (show μ = (p / (1 - p)) * (((1 - p) / p) * μ) by
      field_simp [hp.1.ne', (sub_pos.mpr hp.2).ne']).trans_lt
      (mul_lt_mul_of_pos_left hC'_gt (div_pos hp.1 (sub_pos.mpr hp.2)))
  let μ' : ℝ := (μ + (p / (1 - p)) * C') / 2
  have hμμ' : μ < μ' := by dsimp [μ']; linarith
  have hsum_target : HasSum (fun m : ℕ ↦ ((1 - p) * p ^ m) * ((m : ℝ) * C'))
      ((p / (1 - p)) * C') :=
    ((hasSum_neutsGeomWeight_coe hp.1.le hp.2).mul_right C').congr_fun fun m ↦ by ring
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hsum_target.tendsto_sum_nat.eventually (lt_mem_nhds
    (show μ' < (p / (1 - p)) * C' by dsimp [μ']; linarith)))
  let S_sum : ℝ := ∑ m ∈ Finset.range (M + 1), ((1 - p) * p ^ m) * ((m : ℝ) * C')
  have hS_gt : μ' < S_sum := hM (M + 1) (Nat.le_succ M)
  have hS_pos : 0 < S_sum := (hμ.trans hμμ').trans hS_gt
  let η : ℝ := (1 + μ' / S_sum) / 2
  have hη_lt : η < 1 := by have := (div_lt_one hS_pos).mpr hS_gt; dsimp [η]; linarith
  have hη_gt : μ' < η * S_sum := by
    have h1 : μ' / S_sum < η := by have := (div_lt_one hS_pos).mpr hS_gt; dsimp [η]; linarith
    exact (div_mul_cancel₀ μ' hS_pos.ne').symm.trans_lt (mul_lt_mul_of_pos_right h1 hS_pos)
  have hev_sum : ∀ᶠ t : ℝ in atTop, ∀ m ∈ Finset.range (M + 1),
      η * (m : ℝ) ≤ ∑ j ∈ Finset.range m, (1 - qZ t) ^ j := by
    rw [Filter.eventually_all_finset]; intro m _
    rcases eq_or_ne m 0 with rfl | hm0
    · exact Eventually.of_forall fun _ ↦ by simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      exact ((tendsto_geom_finset_sum (tendsto_logTail_real_zero μZ) m).eventually
        (lt_mem_nhds (by nlinarith))).mono fun _ ht ↦ ht.le
  have hev_μ' : ∀ᶠ t : ℝ in atTop, (μ' : EReal) ≤ ((t * qC t : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), hev_C', hev_sum] with t ht0 htC' htsum
    refine EReal.coe_le_coe_iff.mpr ?_
    obtain ⟨hterm_sum, hqC_eq⟩ := t_mul_qC_tsum hp.1.le hp.2 μZ hμZ0 ht0
    have hfin_le : (∑ m ∈ Finset.range (M + 1), ((1 - p) * p ^ m) *
        (t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, compZ i ω) t)) ≤ t * qC t := by
      dsimp only [qC]; rw [hqC_eq]
      refine hterm_sum.sum_le_tsum (Finset.range (M + 1)) fun m _ ↦ ?_
      exact mul_nonneg (mul_nonneg (sub_pos.mpr hp.2).le (pow_nonneg hp.1.le m))
        (mul_nonneg ht0 (by rw [logTailProb_apply]; exact measureReal_nonneg))
    have hlow_sum : η * S_sum ≤ ∑ m ∈ Finset.range (M + 1), ((1 - p) * p ^ m) *
        (t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, compZ i ω) t) := by
      dsimp [S_sum]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
      have h1 : η * ((m : ℝ) * C') ≤
          t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, compZ i ω) t := by
        have hlower := one_sub_one_sub_pow_eq (logTailProb P (compZ 1) t) m ▸
          one_sub_one_sub_logTailProb_pow_le_sum_Icc P (m := m) measurable_compZ
            (iIndepFun_compZ q μZ hμZ0) (fun _ _ _ ↦ le_max_left 1 _)
            (fun i _ ↦ ident_compZ q μZ hμZ0 i) t
        have htsum_m : η * (m : ℝ) ≤
            ∑ j ∈ Finset.range m, (1 - logTailProb P (compZ 1) t) ^ j := by
          dsimp only [P]; rw [logTail_compZ1 q μZ hμZ0 t]; exact htsum m hm
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, (1 - logTailProb P (compZ 1) t) ^ j := by
          have : 0 ≤ η := by have := (hμ.trans hμμ').le; dsimp [η]; positivity
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have hC'_t : C' < t * logTailProb P (compZ 1) t := by
          dsimp only [P]; rw [logTail_compZ1 q μZ hμZ0 t]; exact htC'
        calc η * ((m : ℝ) * C') = (η * (m : ℝ)) * C' := by ring
          _ ≤ (∑ j ∈ Finset.range m, (1 - logTailProb P (compZ 1) t) ^ j) *
                (t * logTailProb P (compZ 1) t) := mul_le_mul htsum_m hC'_t.le hC'_pos.le hsum_nn
          _ = t * (logTailProb P (compZ 1) t *
                ∑ j ∈ Finset.range m, (1 - logTailProb P (compZ 1) t) ^ j) := by ring
          _ ≤ t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, compZ i ω) t :=
              mul_le_mul_of_nonneg_left hlower ht0
      calc η * (((1 - p) * p ^ m) * ((m : ℝ) * C'))
          = ((1 - p) * p ^ m) * (η * ((m : ℝ) * C')) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1
            (mul_nonneg (sub_pos.mpr hp.2).le (pow_nonneg hp.1.le m))
    linarith
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hμμ')
    (Filter.le_liminf_of_le (by isBoundedDefault) hev_μ')

/-- Transfer of `t * μZ(ln Z > t) → +∞` to
`compoundRandomSumMeasure (geometricMeasure ⟨1 - p, ...⟩) μZ` (`main.tex:612-615`). -/
theorem tendsto_logTail_compoundGeomMeasure_atTop {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (μZ : Measure ℕ) [IsProbabilityMeasure μZ] (hμZ0 : μZ {0} = 0)
    (hinf : Tendsto (fun t : ℝ ↦ t * μZ.real {k : ℕ | t < Real.log (k : ℝ)}) atTop atTop) :
    Tendsto (fun t : ℝ ↦ t * (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ).real
        {k : ℕ | t < Real.log (k : ℝ)}) atTop atTop := by
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
  have hlogS := fun t ↦ logTailProb_eq_of_map (hasLaw_compSum q μZ hμZ0).aemeasurable
    (hasLaw_compSum q μZ hμZ0).map_eq t
  have hlog1 := logTail_compZ1 q μZ hμZ0
  dsimp only [q] at hlogS hlog1
  have hcomp := tendsto_compoundSum_logTail_atTop hp.1 hp.2 (compGeomSpace_real_eq hp.1.le hp.2 μZ)
    (indep_fst_compZ q μZ) (by simpa only [hlog1] using hinf)
  simpa only [hlogS] using hcomp

/-! ### Part 2: Theorems 1, 2, 3 and Null Recurrence for `(X'_n)` (`main.tex:144-151`, `584-615`) -/

private abbrev IooUnit : Type := ↥{b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1}

private lemma measurableSet_IooUnit :
    MeasurableSet {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} :=
  measurableSet_Ioo.preimage measurable_subtype_coe

private noncomputable def nuBetaSub (νβ : Measure unitInterval) : Measure IooUnit :=
  νβ.comap Subtype.val

private lemma isProb_nuBetaSub (νβ : Measure unitInterval)
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1) :
    IsProbabilityMeasure (nuBetaSub νβ) := by
  have hEmb := MeasurableEmbedding.subtype_coe measurableSet_IooUnit
  refine ⟨by
    rw [nuBetaSub, hEmb.comap_apply, Set.image_univ, Subtype.range_coe_subtype]
    simpa only [Set.mem_ofPred_eq] using hνβ_Ioo⟩

private lemma map_subtype_nuBetaSub (νβ : Measure unitInterval) [IsProbabilityMeasure νβ]
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1) :
    (nuBetaSub νβ).map Subtype.val = νβ := by
  have hEmb := MeasurableEmbedding.subtype_coe measurableSet_IooUnit
  have hnull : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1}ᶜ = 0 :=
    (prob_compl_eq_zero_iff measurableSet_IooUnit).mpr hνβ_Ioo
  ext s hs; rw [nuBetaSub, hEmb.map_comap, Subtype.range_coe_subtype, Measure.restrict_apply hs]
  exact measure_eq_measure_of_null_sdiff Set.inter_subset_left (measure_mono_null (fun b hb ↦ by
    simp only [Set.mem_sdiff, Set.mem_inter_iff, not_and] at hb; exact hb.2 hb.1) hnull)

private noncomputable def embSpace (νβ : Measure unitInterval) (μZ' : Measure ℕ) :
    Measure ((ℕ → IooUnit) × (ℕ → ℕ)) :=
  (Measure.infinitePi (fun _ : ℕ ↦ nuBetaSub νβ)).prod (Measure.infinitePi (fun _ : ℕ ↦ μZ'))

private lemma isProb_embSpace (νβ : Measure unitInterval)
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1)
    (μZ' : Measure ℕ) [IsProbabilityMeasure μZ'] : IsProbabilityMeasure (embSpace νβ μZ') := by
  have := isProb_nuBetaSub νβ hνβ_Ioo; dsimp only [embSpace]; infer_instance

private def embQ (i : ℕ) (ω : (ℕ → IooUnit) × (ℕ → ℕ)) : unitInterval × ℕ := ((ω.1 i).1, ω.2 i)
private def embBeta (i : ℕ) (ω : (ℕ → IooUnit) × (ℕ → ℕ)) : ℝ := ((ω.1 i).1 : ℝ)
private def embZ (i : ℕ) (ω : (ℕ → IooUnit) × (ℕ → ℕ)) : ℕ := ω.2 i

private lemma measurable_embQ (i : ℕ) : Measurable (embQ i) :=
  (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
    ((measurable_pi_apply i).comp measurable_snd)

private lemma map_infinitePi_nuBetaSub (νβ : Measure unitInterval) [IsProbabilityMeasure νβ]
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1) (i : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ nuBetaSub νβ)).map (fun u : ℕ → IooUnit ↦ (u i).1) = νβ := by
  have := isProb_nuBetaSub νβ hνβ_Ioo
  have h1 : (fun u : ℕ → IooUnit ↦ (u i).1) = Subtype.val ∘ (fun u : ℕ → IooUnit ↦ u i) := rfl
  rw [h1, ← Measure.map_map measurable_subtype_coe (measurable_pi_apply i),
    Measure.infinitePi_map_eval, map_subtype_nuBetaSub νβ hνβ_Ioo]

private lemma map_embQ_eq (νβ : Measure unitInterval) [IsProbabilityMeasure νβ]
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1)
    (μZ' : Measure ℕ) [IsProbabilityMeasure μZ'] (i : ℕ) :
    (embSpace νβ μZ').map (embQ i) = νβ.prod μZ' := by
  have := isProb_nuBetaSub νβ hνβ_Ioo
  have hm1 : Measurable (fun u : ℕ → IooUnit ↦ (u i).1) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  have hcomp : embQ i = Prod.map (fun u : ℕ → IooUnit ↦ (u i).1) (fun v : ℕ → ℕ ↦ v i) := rfl
  rw [embSpace, hcomp, ← Measure.map_prod_map _ _ hm1 (measurable_pi_apply i),
    map_infinitePi_nuBetaSub νβ hνβ_Ioo i, Measure.infinitePi_map_eval]

private lemma iIndepFun_embQ (νβ : Measure unitInterval) [IsProbabilityMeasure νβ]
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1)
    (μZ' : Measure ℕ) [IsProbabilityMeasure μZ'] : iIndepFun embQ (embSpace νβ μZ') := by
  have := isProb_nuBetaSub νβ hνβ_Ioo; have := isProb_embSpace νβ hνβ_Ioo μZ'
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets hsets
  let P₁ := Measure.infinitePi (fun _ : ℕ ↦ nuBetaSub νβ)
  let P₂ := Measure.infinitePi (fun _ : ℕ ↦ μZ')
  let t : ℕ → Set (unitInterval × ℕ) := fun i ↦ if i ∈ s then sets i else Set.univ
  have ht_m : ∀ i, MeasurableSet (t i) := fun i ↦ by
    by_cases hi : i ∈ s <;> simp only [t, hi, ↓reduceIte]; exacts [hsets i hi, MeasurableSet.univ]
  have hpre_eq : (⋂ i ∈ s, embQ i ⁻¹' sets i) = ⋂ i ∈ s, embQ i ⁻¹' t i := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h i hi ↦ by simpa only [t, hi, ↓reduceIte] using h i hi,
      fun h i hi ↦ by simpa only [t, hi, ↓reduceIte] using h i hi⟩
  have hpre_m : MeasurableSet (⋂ i ∈ s, embQ i ⁻¹' sets i) :=
    MeasurableSet.biInter s.countable_toSet fun i hi ↦ (measurable_embQ i) (hsets i hi)
  have hP2 : ∀ u : ℕ → IooUnit, P₂ (Prod.mk u ⁻¹' (⋂ i ∈ s, embQ i ⁻¹' sets i)) =
      ∏ i ∈ s, μZ' (Prod.mk (u i).1 ⁻¹' t i) := fun u ↦ by
    rw [show Prod.mk u ⁻¹' (⋂ i ∈ s, embQ i ⁻¹' sets i) = Set.pi s (fun i ↦ Prod.mk (u i).1 ⁻¹'
      t i) from by rw [hpre_eq]; ext v; simp [embQ],
      Measure.infinitePi_pi (fun _ : ℕ ↦ μZ') fun i _ ↦ (ht_m i).preimage measurable_prodMk_left]
  rw [embSpace, Measure.prod_apply hpre_m, lintegral_congr hP2]
  have hX_ind : iIndepFun (fun i (u : ℕ → IooUnit) ↦ μZ' (Prod.mk (u i).1 ⁻¹' t i)) P₁ :=
    (iIndepFun_infinitePi (X := fun _ b ↦ b) (fun _ ↦ measurable_id)).comp
      (fun i (b : IooUnit) ↦ μZ' (Prod.mk b.1 ⁻¹' t i))
      fun i ↦ (measurable_measure_prodMk_left (ht_m i)).comp measurable_subtype_coe
  have hX_m : ∀ i : ℕ, Measurable (fun u : ℕ → IooUnit ↦ μZ' (Prod.mk (u i).1 ⁻¹' t i)) :=
    fun i ↦ ((measurable_measure_prodMk_left (ht_m i)).comp measurable_subtype_coe).comp
      (measurable_pi_apply i)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ hX_ind hX_m]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hm_u : Measurable (fun u : ℕ → IooUnit ↦ (u i).1) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  have hl_eq : (∫⁻ u : ℕ → IooUnit, μZ' (Prod.mk (u i).1 ⁻¹' t i) ∂P₁) =
      ∫⁻ b : unitInterval, μZ' (Prod.mk b ⁻¹' sets i) ∂νβ := by
    simp only [t, hi, ↓reduceIte]
    rw [← map_infinitePi_nuBetaSub νβ hνβ_Ioo i,
      lintegral_map (measurable_measure_prodMk_left (hsets i hi)) hm_u]
  rw [hl_eq, ← Measure.prod_apply (hsets i hi), ← map_embQ_eq νβ hνβ_Ioo μZ' i,
    Measure.map_apply (measurable_embQ i) (hsets i hi)]; rfl

private lemma map_emb1_fst {νβ : Measure unitInterval} [IsProbabilityMeasure νβ]
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1)
    (μZ' : Measure ℕ) [IsProbabilityMeasure μZ'] :
    (embSpace νβ μZ').map (fun ω : (ℕ → IooUnit) × (ℕ → ℕ) ↦ (ω.1 1).1) = νβ := by
  have := isProb_nuBetaSub νβ hνβ_Ioo
  have hcomp : (fun ω : (ℕ → IooUnit) × (ℕ → ℕ) ↦ (ω.1 1).1) = Prod.fst ∘ embQ 1 := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_embQ 1), map_embQ_eq νβ hνβ_Ioo μZ' 1,
    Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_embZ1 {νβ : Measure unitInterval} [IsProbabilityMeasure νβ]
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1)
    (μZ' : Measure ℕ) [IsProbabilityMeasure μZ'] : (embSpace νβ μZ').map (embZ 1) = μZ' := by
  have := isProb_nuBetaSub νβ hνβ_Ioo
  have hcomp : embZ 1 = Prod.snd ∘ embQ 1 := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (measurable_embQ 1), map_embQ_eq νβ hνβ_Ioo μZ' 1,
    Measure.map_snd_prod, measure_univ, one_smul]

private lemma logTailProb_embZ1 (νβ : Measure unitInterval) [IsProbabilityMeasure νβ]
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1)
    (μZ' : Measure ℕ) [IsProbabilityMeasure μZ'] (t : ℝ) :
    logTailProb (embSpace νβ μZ') (embZ 1) t = μZ'.real {k : ℕ | t < Real.log (k : ℝ)} :=
  logTailProb_eq_of_map ((measurable_pi_apply 1).comp measurable_snd).aemeasurable
    (map_embZ1 hνβ_Ioo μZ') t

private lemma hasFiniteLogEnv_embSpace {νβ : Measure unitInterval} [IsProbabilityMeasure νβ]
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1)
    (μZ' : Measure ℕ) [IsProbabilityMeasure μZ'] {μ : ℝ}
    (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ) :
    HasFiniteLogEnvironmentMoment (embSpace νβ μZ') (embBeta 1) μ := by
  have hmap := map_emb1_fst hνβ_Ioo μZ'
  have hm : Measurable (fun ω : (ℕ → IooUnit) × (ℕ → ℕ) ↦ (ω.1 1).1) :=
    measurable_subtype_coe.comp ((measurable_pi_apply 1).comp measurable_fst)
  have hg : Measurable (fun b : unitInterval ↦ -Real.log (b : ℝ)) :=
    (Real.measurable_log.comp measurable_subtype_coe).neg
  have hiff := integrable_map_measure (μ := embSpace νβ μZ') hg.aestronglyMeasurable hm.aemeasurable
  rw [hmap] at hiff
  have hint : ∫ ω, -Real.log (embBeta 1 ω) ∂embSpace νβ μZ' =
      ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ := by
    have h1 := integral_map (μ := embSpace νβ μZ') hm.aemeasurable hg.aestronglyMeasurable
    rw [hmap] at h1; change ∫ ω, -Real.log (((ω.1 1).1 : unitInterval) : ℝ) ∂embSpace νβ μZ' = _
    exact h1.symm
  exact (hasFiniteLogEnvironmentMoment_iff _ _ _).mpr ⟨hiff.mp hμ.1, hμ.2.1.trans hint.symm, hμ.2.2⟩

private lemma embedded_base_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {νβ : Measure unitInterval}
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1)
    {μZ : Measure ℕ} [SFinite μZ] (hμZ_pos : 0 < μZ {k : ℕ | 1 ≤ k}) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ 0 < μZ {k₀} ∧ 0 < νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} ∧
      0 < (νβ.prod (compoundRandomSumMeasure
          (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))
        {r : unitInterval × ℕ | (r.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ r.2 = k₀} := by
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
  have hq0 : q ≠ 0 := ne_of_apply_ne Subtype.val (sub_pos.mpr hp.2).ne'
  obtain ⟨k₀, hk₀, hμZ_k₀⟩ := exists_pos_singleton_of_pos_Ici hμZ_pos
  have hνβ_pos : 0 < νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} := by
    rw [hνβ_Ioo]; exact zero_lt_one
  refine ⟨k₀, hk₀, hμZ_k₀, hνβ_pos, lt_of_lt_of_le ?_ (measure_mono (show
    {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} ×ˢ ({k₀} : Set ℕ) ⊆
      {r : unitInterval × ℕ | (r.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ r.2 = k₀} from fun _ h ↦ h))⟩
  rw [Measure.prod_prod]
  refine ENNReal.mul_pos hνβ_pos.ne' (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
    (by simp only [q, sub_sub_cancel]; exact mul_pos hp.1 (sub_pos.mpr hp.2))).ne'
    hμZ_k₀.ne') (compoundRandomSum_geometricMeasure_singleton_ge_succ hq0 μZ k₀)).ne'

private lemma pos_Ici_of_zero_eq_zero {μZ : Measure ℕ} [IsProbabilityMeasure μZ]
    (hμZ0 : μZ {0} = 0) : 0 < μZ {k : ℕ | 1 ≤ k} := by
  rw [show {k : ℕ | 1 ≤ k} = ({0} : Set ℕ)ᶜ by ext k; simp; omega,
    measure_compl (measurableSet_singleton 0) (measure_ne_top μZ _), hμZ0, measure_univ, tsub_zero]
  exact zero_lt_one

/-- **Theorem 1 for the embedded chain** (`main.tex:83-90`, `144-151`, `602-615`): recurrence for
all states `y : ℕ` under a compound-tail `limsup < μ` bound. -/
theorem thm1_embeddedX_isRecurrent_of_compoundTail {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ]
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ)
    (hμZ_pos : 0 < μZ {k : ℕ | 1 ≤ k})
    (hlim : limsup (fun t : ℝ ↦ t * (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ).real
        {k : ℕ | t < Real.log (k : ℝ)}) atTop < μ)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ t * (compoundRandomSumMeasure
        (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ).real
        {k : ℕ | t < Real.log (k : ℝ)}) := by isBoundedDefault) :
    ∀ y : ℕ, (catastropheKernel (νβ.prod (compoundRandomSumMeasure
      (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).IsRecurrent
      y := by
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
  have hq0 : q ≠ 0 := ne_of_apply_ne Subtype.val (sub_pos.mpr hp.2).ne'
  have hq1 : q ≠ 1 := ne_of_apply_ne Subtype.val (sub_lt_self 1 hp.1).ne
  have := isProb_nuBetaSub νβ hνβ_Ioo
  have := isProb_embSpace νβ hνβ_Ioo (compoundRandomSumMeasure (geometricMeasure q) μZ)
  obtain ⟨k₀, hk₀, hμZ_k₀, hνβ_pos, hν_pos⟩ := embedded_base_pos hp hνβ_Ioo hμZ_pos
  have hH1 : Hypothesis1 (embSpace νβ (compoundRandomSumMeasure (geometricMeasure q) μZ))
      embBeta embZ := by
    rw [hypothesis1_iff]
    exact indepFun_prod (Measurable.of_eval fun i ↦ measurable_subtype_coe.comp
      (measurable_subtype_coe.comp (measurable_pi_apply i)))
      (Measurable.of_eval fun i ↦ measurable_pi_apply i)
  have hrec_k₀ : (catastropheKernel (νβ.prod (compoundRandomSumMeasure
      (geometricMeasure q) μZ))).IsRecurrent k₀ :=
    thm1_isRecurrent hk₀ hν_pos measurable_embQ (iIndepFun_embQ νβ hνβ_Ioo _)
      (map_embQ_eq νβ hνβ_Ioo _) hH1 (fun _ ↦ Eventually.of_forall fun ω ↦ (ω.1 _).2)
      (hasFiniteLogEnv_embSpace hνβ_Ioo _ hμ)
      (by simpa only [show (fun ω ↦ (embQ 1 ω).2) = embZ 1 from rfl,
        logTailProb_embZ1 νβ hνβ_Ioo _] using hlim)
      (by simpa only [show (fun ω ↦ (embQ 1 ω).2) = embZ 1 from rfl,
        logTailProb_embZ1 νβ hνβ_Ioo _] using hbdd) le_rfl
  exact fun y ↦ (communicates_catastropheKernel_compoundRandomSum_geometricMeasure hq0 hq1 hνβ_pos
    hk₀ hμZ_k₀ y k₀).isRecurrent_iff.mpr hrec_k₀

/-- **Theorem 1 for the embedded chain (scaled form)** (`main.tex:83-90`, `144-151`, `612-615`):
if `μZ {0} = 0` and `limsup t μZ(ln Z > t) < ((1 - p) / p) μ`, every state `y : ℕ` is recurrent
for `catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure ⟨1 - p, ...⟩) μZ))`.
-/
theorem thm1_embeddedX_isRecurrent_of_scaled {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ]
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ)
    (hμZ0 : μZ {0} = 0)
    (hlim : limsup (fun t : ℝ ↦ t * μZ.real {k : ℕ | t < Real.log (k : ℝ)}) atTop <
      ((1 - p) / p) * μ)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun t : ℝ ↦ t * μZ.real {k : ℕ | t < Real.log (k : ℝ)}) := by isBoundedDefault) :
    ∀ y : ℕ, (catastropheKernel (νβ.prod (compoundRandomSumMeasure
      (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).IsRecurrent
      y := by
  rcases limsup_logTail_compoundGeomMeasure_lt_of_scaled hp μZ hμZ0 hμ.2.2 hlim hbdd with
    ⟨hlim', hbdd'⟩
  exact thm1_embeddedX_isRecurrent_of_compoundTail hp νβ μZ hνβ_Ioo hμ
    (pos_Ici_of_zero_eq_zero hμZ0) hlim' hbdd'

/-- **Theorem 2 for the embedded chain** (`main.tex:96-102`, `144-151`, `602-615`): transience for
all states `y : ℕ` under Hypothesis 2 and a compound-tail `liminf > μ` bound. -/
theorem thm2_embeddedX_isTransient_of_compoundTail {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ]
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ)
    (hμZ_pos : 0 < μZ {k : ℕ | 1 ≤ k})
    (hH2 : ∃ θ : ℝ, 0 < θ ∧ Integrable (fun b : unitInterval ↦ (b : ℝ) ^ (-θ)) νβ)
    (hlim : (μ : EReal) < liminf (fun t : ℝ ↦ ((t * (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ).real
        {k : ℕ | t < Real.log (k : ℝ)} : ℝ) : EReal)) atTop) :
    ∀ y : ℕ, (catastropheKernel (νβ.prod (compoundRandomSumMeasure
      (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).IsTransient
      y := by
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
  have hq0 : q ≠ 0 := ne_of_apply_ne Subtype.val (sub_pos.mpr hp.2).ne'
  have hq1 : q ≠ 1 := ne_of_apply_ne Subtype.val (sub_lt_self 1 hp.1).ne
  have := isProb_embSpace νβ hνβ_Ioo (compoundRandomSumMeasure (geometricMeasure q) μZ)
  obtain ⟨k₀, hk₀, hμZ_k₀, hνβ_pos, hν_pos⟩ := embedded_base_pos hp hνβ_Ioo hμZ_pos
  have hH2' : Hypothesis2 (embSpace νβ (compoundRandomSumMeasure (geometricMeasure q) μZ))
      (fun ω ↦ ((embQ 1 ω).1 : ℝ)) := by
    rcases hH2 with ⟨θ, hθ, hθ_int⟩
    have hm : Measurable (fun ω : (ℕ → IooUnit) × (ℕ → ℕ) ↦ (ω.1 1).1) :=
      measurable_subtype_coe.comp ((measurable_pi_apply 1).comp measurable_fst)
    have hiff := integrable_map_measure (μ := embSpace νβ
      (compoundRandomSumMeasure (geometricMeasure q) μZ))
      (measurable_subtype_coe.pow_const (-θ)).aestronglyMeasurable hm.aemeasurable
    rw [map_emb1_fst hνβ_Ioo (compoundRandomSumMeasure (geometricMeasure q) μZ)] at hiff
    exact (hypothesis2_iff _ _).mpr ⟨θ, hθ, hiff.mp hθ_int⟩
  have htr_k₀ : (catastropheKernel (νβ.prod (compoundRandomSumMeasure
      (geometricMeasure q) μZ))).IsTransient k₀ :=
    thm2_isTransient hk₀ hν_pos measurable_embQ (iIndepFun_embQ νβ hνβ_Ioo _)
      (map_embQ_eq νβ hνβ_Ioo _) (fun _ ↦ Eventually.of_forall fun ω ↦ (ω.1 _).2)
      (hasFiniteLogEnv_embSpace hνβ_Ioo _ hμ) hH2'
      (by simpa only [show (fun ω ↦ (embQ 1 ω).2) = embZ 1 from rfl,
        logTailProb_embZ1 νβ hνβ_Ioo _] using hlim) le_rfl
  exact fun y ↦ (communicates_catastropheKernel_compoundRandomSum_geometricMeasure hq0 hq1 hνβ_pos
    hk₀ hμZ_k₀ y k₀).isTransient_iff.mpr htr_k₀

/-- **Theorem 2 for the embedded chain (scaled form)** (`main.tex:96-102`, `144-151`, `612-615`):
if `μZ {0} = 0`, Hypothesis 2 holds, and `((1 - p) / p) μ < liminf t μZ(ln Z > t)`, every state
`y : ℕ` is transient for
`catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure ⟨1 - p, ...⟩) μZ))`. -/
theorem thm2_embeddedX_isTransient_of_scaled {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ]
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ)
    (hμZ0 : μZ {0} = 0)
    (hH2 : ∃ θ : ℝ, 0 < θ ∧ Integrable (fun b : unitInterval ↦ (b : ℝ) ^ (-θ)) νβ)
    (hlim : (((1 - p) / p) * μ : EReal) <
      liminf (fun t : ℝ ↦ ((t * μZ.real {k : ℕ | t < Real.log (k : ℝ)} : ℝ) : EReal)) atTop) :
    ∀ y : ℕ, (catastropheKernel (νβ.prod (compoundRandomSumMeasure
      (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).IsTransient
      y :=
  thm2_embeddedX_isTransient_of_compoundTail hp νβ μZ hνβ_Ioo hμ
    (pos_Ici_of_zero_eq_zero hμZ0) hH2
    (lt_liminf_logTail_compoundGeomMeasure_of_scaled hp μZ hμZ0 hμ.2.2 hlim)

/-- **Theorem 3 for the embedded chain** (`main.tex:107-109`, `144-151`, `612-615`): under
`μZ {0} = 0`, every state `y : ℕ` is positive recurrent for
`catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure ⟨1 - p, ...⟩) μZ))` iff
`E[ln Z] < +∞`. -/
theorem thm3_embeddedX_isPositiveRecurrent_iff {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ]
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ)
    (hμZ0 : μZ {0} = 0) :
    ∀ y : ℕ, (catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).IsPositiveRecurrent y ↔
      Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μZ := by
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
  have hq0 : q ≠ 0 := ne_of_apply_ne Subtype.val (sub_pos.mpr hp.2).ne'
  have hq1 : q ≠ 1 := ne_of_apply_ne Subtype.val (sub_lt_self 1 hp.1).ne
  have := isProb_embSpace νβ hνβ_Ioo (compoundRandomSumMeasure (geometricMeasure q) μZ)
  obtain ⟨k₀, hk₀, hμZ_k₀, hνβ_pos, hν_pos⟩ :=
    embedded_base_pos hp hνβ_Ioo (pos_Ici_of_zero_eq_zero hμZ0)
  have hm_map : Measurable (Prod.map (Subtype.val : unitInterval → ℝ) (id : ℕ → ℕ)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hind : iIndepFun (fun i ω ↦ (embBeta (i + 1) ω, embZ (i + 1) ω))
      (embSpace νβ (compoundRandomSumMeasure (geometricMeasure q) μZ)) :=
    ((iIndepFun_embQ νβ hνβ_Ioo _).precomp Nat.succ_injective).comp
      (fun _ ↦ Prod.map (Subtype.val : unitInterval → ℝ) (id : ℕ → ℕ)) (fun _ ↦ hm_map)
  have hlaw : ∀ i : ℕ, (embSpace νβ (compoundRandomSumMeasure (geometricMeasure q) μZ)).map
      (fun ω ↦ (embBeta (i + 1) ω, embZ (i + 1) ω)) =
      (νβ.prod (compoundRandomSumMeasure (geometricMeasure q) μZ)).map
        (Prod.map Subtype.val id) := fun i ↦ by
    have hcomp : (fun ω ↦ (embBeta (i + 1) ω, embZ (i + 1) ω)) =
        Prod.map (Subtype.val : unitInterval → ℝ) (id : ℕ → ℕ) ∘ embQ (i + 1) := rfl
    rw [hcomp, ← Measure.map_map hm_map (measurable_embQ (i + 1)), map_embQ_eq νβ hνβ_Ioo _ (i + 1)]
  have hpos_k₀ : (catastropheKernel (νβ.prod (compoundRandomSumMeasure
      (geometricMeasure q) μZ))).IsPositiveRecurrent k₀ ↔
      HasFiniteLogInfluxMoment
        (embSpace νβ (compoundRandomSumMeasure (geometricMeasure q) μZ)) (embZ 1) :=
    thm3_isPositiveRecurrent_iff hk₀ hν_pos (fun i ↦ measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply (i + 1)).comp measurable_fst)))
      (fun i ↦ (measurable_pi_apply (i + 1)).comp measurable_snd)
      (fun i ω ↦ (ω.1 (i + 1)).2) hind hlaw (hasFiniteLogEnv_embSpace hνβ_Ioo _ hμ) le_rfl
  have hlog_iff : HasFiniteLogInfluxMoment
      (embSpace νβ (compoundRandomSumMeasure (geometricMeasure q) μZ)) (embZ 1) ↔
      Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μZ := by
    have hZ1_m : Measurable (embZ 1) := (measurable_pi_apply 1).comp measurable_snd
    have hiff := integrable_map_measure (μ := embSpace νβ
      (compoundRandomSumMeasure (geometricMeasure q) μZ))
      (Measurable.of_discrete (f := fun k : ℕ ↦ Real.log (k : ℝ))).aestronglyMeasurable
      hZ1_m.aemeasurable
    rw [map_embZ1 hνβ_Ioo (compoundRandomSumMeasure (geometricMeasure q) μZ)] at hiff
    rw [hasFiniteLogInfluxMoment_iff]
    change Integrable ((fun k : ℕ ↦ Real.log (k : ℝ)) ∘ embZ 1) _ ↔ _
    rw [← hiff]; exact integrable_log_compoundGeomMeasure_iff hp μZ hμZ0
  intro y
  have hcomm := communicates_catastropheKernel_compoundRandomSum_geometricMeasure
    hq0 hq1 hνβ_pos hk₀ hμZ_k₀ y k₀
  rw [hcomm.isPositiveRecurrent_iff]; exact hpos_k₀.trans hlog_iff

/-- Null recurrence dichotomy for the embedded chain (`main.tex:107-109`, `144-151`, `612-615`):
under `μZ {0} = 0`, every state `y : ℕ` is null recurrent iff it is recurrent and
`¬ Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μZ`. -/
theorem embeddedX_isNullRecurrent_iff {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ]
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ)
    (hμZ0 : μZ {0} = 0) :
    ∀ y : ℕ, (catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).IsNullRecurrent y ↔
      (catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).IsRecurrent y ∧
        ¬ Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μZ := by
  intro y
  rw [Kernel.isNullRecurrent_iff_isRecurrent_and_not_isPositiveRecurrent,
    thm3_embeddedX_isPositiveRecurrent_iff hp νβ μZ hνβ_Ioo hμ hμZ0 y]

end Papers.arxiv_2211_14193
