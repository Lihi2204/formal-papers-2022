module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Classical gases with singular densities", arXiv:2212.11902 (v3),
   https://arxiv.org/abs/2212.11902. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2212_11902.DiscreteRadonCone
public import Papers.arxiv_2212_11902.FinitePlato
public import Papers.arxiv_2212_11902.SingularVelocity

import PaperLib.Probability.PointProcess.ExponentialTilting
import PaperLib.Probability.PointProcess.KingmanCharacteristic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Phase and Plato Poisson Measures and Pushforward to `𝕂(ℝ^d)`

This module formalizes Sections 2.2 and 2.3 of *Classical gases with singular densities*
(`arXiv:2212.11902v3`): phase-space intensity `σ = λ ⊗ m`, Lebesgue–Poisson measure `ℒ_σ` on
`Π_0`, Poisson measure `π_σ` on `Γ` and its concentration on `Π` (Lemma 2.1), and the reflected
Poisson measure `μ_λ` on `𝕂(ℝ^d)` with its Laplace transform, proved under standard Lean axioms.

## Main declarations

- `intensityMeasure`, `lebesguePoissonMeasurePi0`, `configPoissonMeasure`, `configPair`,
  `integral_configPair_configPoissonMeasure`, `integral_exp_configPair_configPoissonMeasure`.
- `configPoissonMeasure_isPlatoConfig_eq_one`, `platoPoissonMeasure`, `conePoissonMeasure`,
  `velocityLaplaceFactor`, `integral_exp_pairTest_conePoissonMeasure_eq_velocityLaplaceFactor`.

## Source correspondence

- `main.tex` (`arXiv:2212.11902v3`, Sections 2.2 & 2.3,
  lines 290–451): intensity/Poisson measures (290–386), `ℒ_σ` (364–369), Lemma 2.1 (390–412),
  `μ_λ` and Laplace transform on `𝕂(ℝ^d)` (430–451).

## Formalization Notes

None.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open TauCeti.Probability
open scoped CompactlySupported ENNReal NNReal

namespace Papers.arxiv_2212_11902

/-! ### 2. Intensity measure `σ = λ ⊗ m`, Lebesgue–Poisson `ℒ_σ` on `Π_0`, and Poisson `π_σ` -/

section IntensityAndLebesguePoisson

/-- Phase-space intensity measure `σ(dv, dx) = λ(dv) m(dx)` on `ℝ^d_0 × ℝ^d`. -/
def intensityMeasure {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) : Measure (PhaseSpace d) := lam.prod m
/-- Defining equation for `intensityMeasure`. -/
theorem intensityMeasure_def {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) : intensityMeasure lam m = lam.prod m := (rfl)
/-- `intensityMeasure lam m` is σ-finite whenever `lam` and `m` are σ-finite. -/
instance instSigmaFiniteIntensityMeasure {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite lam] [SigmaFinite m] :
    SigmaFinite (intensityMeasure lam m) := by rw [intensityMeasure_def]; infer_instance
/-- `intensityMeasure lam m` is locally finite whenever `lam` and `m` are locally finite. -/
instance instIsLocallyFiniteMeasureIntensityMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] :
    IsLocallyFiniteMeasure (intensityMeasure lam m) := by
  rw [intensityMeasure_def]; infer_instance
/-- `intensityMeasure lam m` is atomless (`NullSingletonClass`) whenever `m` is atomless. -/
instance instNullSingletonClassIntensityMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite m] [NullSingletonClass m] :
    NullSingletonClass (intensityMeasure lam m) where
  measure_singleton p := by
    rcases p with ⟨v, x⟩
    rw [intensityMeasure_def,
      show ({(v, x)} : Set (PhaseSpace d)) = {v} ×ˢ {x} by ext ⟨_, _⟩; simp,
      Measure.prod_prod, measure_singleton x, mul_zero]

/-- For `α < d + 1` and `β > 1`, `exp(φ(x) ⟨h, v⟩) - 1` is integrable with respect to
`intensityMeasure (singularVelocityMeasure d α β) m` for every `φ ∈ C_c(ℝ^d)` and `h ∈ ℝ^d`. -/
theorem integrable_exp_inner_sub_one_singularVelocityMeasure {d : ℕ} (hd : 0 < d) {α β : ℝ}
    (hα : α < d + 1) (hβ : 1 < β) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure m] (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    Integrable (fun p : PhaseSpace d ↦ Real.exp (φ p.2 * inner ℝ h p.1.val) - 1)
      (intensityMeasure (singularVelocityMeasure d α β) m) := by
  let C : ℝ := ‖φ.toBoundedContinuousFunction‖ * ‖h‖
  let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)
  have hv_int : Integrable (fun v : PuncturedEuclidean d ↦
      (Real.exp (C * ‖v.val‖) - 1) + (1 - Real.exp (-(C * ‖v.val‖))))
      (singularVelocityMeasure d α β) := by
    refine ((integrable_exp_mul_norm_sub_one_singularVelocityMeasure hd hα hβ C).add
      (integrable_exp_mul_norm_sub_one_singularVelocityMeasure hd hα hβ (-C)).neg).congr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [Pi.add_apply, Pi.neg_apply, neg_mul]; ring
  have hx_int : Integrable (K.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) m :=
    (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr
      (integrableOn_const φ.hasCompactSupport.measure_lt_top.ne)
  have hcont : Continuous fun p : PhaseSpace d ↦ Real.exp (φ p.2 * inner ℝ h p.1.val) - 1 :=
    (Real.continuous_exp.comp ((φ.continuous.comp continuous_snd).mul
      (continuous_const.inner (PuncturedEuclidean.continuous_val.comp continuous_fst)))).sub
      continuous_const
  rw [intensityMeasure_def]
  refine (hv_int.mul_prod hx_int).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ⟨v, x⟩ ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hxK : x ∈ K
  · simp only [hxK, indicator_of_mem, Pi.one_apply, mul_one]
    have hφx : |φ x| ≤ ‖φ.toBoundedContinuousFunction‖ := by
      simpa [Real.norm_eq_abs] using φ.toBoundedContinuousFunction.norm_coe_le_norm x
    have ht_abs : |φ x * inner ℝ h v.val| ≤ C * ‖v.val‖ := by
      rw [abs_mul]
      exact (mul_le_mul hφx (abs_real_inner_le_norm h v.val)
        (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    have hnn1 : 0 ≤ Real.exp (C * ‖v.val‖) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
    have hnn2 : 0 ≤ 1 - Real.exp (-(C * ‖v.val‖)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    rcases le_or_gt 0 (φ x * inner ℝ h v.val) with ht | ht
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht))]
      have hle := sub_le_sub_right (Real.exp_le_exp.mpr ((le_abs_self _).trans ht_abs)) 1
      linarith
    · rw [show Real.exp (φ x * inner ℝ h v.val) - 1 =
          -(1 - Real.exp (φ x * inner ℝ h v.val)) by ring,
        abs_neg, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ht.le))]
      have hle := Real.exp_le_exp.mpr (neg_le_of_abs_le ht_abs); linarith
  · simp [hxK, image_eq_zero_of_notMem_tsupport hxK]

/-- Non-pinpointed `n`-tuples form a null set under `(intensityMeasure lam m)^⊗n`. -/
theorem measure_pi_not_injective_snd_eq_zero {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] [NullSingletonClass m] (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ intensityMeasure lam m)
      {u : Fin n → PhaseSpace d | ¬ Injective (fun i ↦ (u i).2)} = 0 := by
  have hsub : {u : Fin n → PhaseSpace d | ¬ Injective (fun i ↦ (u i).2)} ⊆
      ⋃ (i : Fin n) (j : Fin n) (_ : i ≠ j), {u : Fin n → PhaseSpace d | (u i).2 = (u j).2} := by
    intro u hnot; rw [mem_ofPred_eq, Function.Injective] at hnot; push Not at hnot
    rcases hnot with ⟨i, j, heq, hij⟩
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hij, heq⟩⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦
    measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦ ?_)
  rcases n with _ | k
  · exact Fin.elim0 i
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ PhaseSpace d) i
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ intensityMeasure lam m) i
  have himg : {u : Fin (k + 1) → PhaseSpace d | (u i).2 = (u (i.succAbove j')).2} =
      e ⁻¹' {q : PhaseSpace d × (Fin k → PhaseSpace d) | q.1.2 = (q.2 j').2} := by
    ext u; simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
      Fin.removeNth_apply]
  have hmeas_prod :
      MeasurableSet {q : PhaseSpace d × (Fin k → PhaseSpace d) | q.1.2 = (q.2 j').2} :=
    (isClosed_eq (continuous_snd.comp continuous_fst)
      (continuous_snd.comp ((continuous_apply j').comp continuous_snd))).measurableSet
  rw [himg, hmp.measure_preimage hmeas_prod.nullMeasurableSet, Measure.prod_apply_symm hmeas_prod]
  have h0 : ∀ w : Fin k → PhaseSpace d,
      intensityMeasure lam m {a : PhaseSpace d | a.2 = (w j').2} = 0 := fun w ↦ by
    rw [show {a : PhaseSpace d | a.2 = (w j').2} = univ ×ˢ {(w j').2} by ext ⟨_, _⟩; simp,
      intensityMeasure_def, Measure.prod_prod, measure_singleton, mul_zero]
  simp [h0]

private lemma measurableSet_injective_snd (d n : ℕ) :
    MeasurableSet {u : Fin n → PhaseSpace d | Injective (fun i ↦ (u i).2)} := by
  rw [show {u : Fin n → PhaseSpace d | Injective (fun i ↦ (u i).2)} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {u : Fin n → PhaseSpace d | (u i).2 ≠ (u j).2} by
    ext u; simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun hinj i j hij h ↦ hij (hinj h), fun h i j h' ↦ by_contra fun hij ↦ h i j hij h'⟩]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ (isOpen_ne_fun (continuous_snd.comp (continuous_apply i))
      (continuous_snd.comp (continuous_apply j))).measurableSet
private lemma measurableEmbedding_pinpointedTuple_val (d n : ℕ) :
    MeasurableEmbedding (Subtype.val : PinpointedTuple d n → Fin n → PhaseSpace d) :=
  MeasurableEmbedding.subtype_coe (measurableSet_injective_snd d n)

/-- Integrating over `PinpointedTuple d n` coincides with integrating over `(PhaseSpace d)^n`
under `(intensityMeasure lam m)^⊗n`. -/
theorem lintegral_comap_pinpointedTuple_eq_pi {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] [NullSingletonClass m] (n : ℕ)
    {F : (Fin n → PhaseSpace d) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u : PinpointedTuple d n, F u.1
        ∂((Measure.pi fun _ : Fin n ↦ intensityMeasure lam m).comap Subtype.val) =
      ∫⁻ u : Fin n → PhaseSpace d, F u
        ∂(Measure.pi fun _ : Fin n ↦ intensityMeasure lam m) := by
  let μ := Measure.pi fun _ : Fin n ↦ intensityMeasure lam m
  have he := measurableEmbedding_pinpointedTuple_val d n
  rw [← lintegral_map hF he.measurable, he.map_comap μ]
  have hae : ∀ᵐ u ∂μ, u ∈ range (Subtype.val : PinpointedTuple d n → Fin n → PhaseSpace d) := by
    rw [Subtype.range_coe_subtype, ae_iff]; exact measure_pi_not_injective_snd_eq_zero lam m n
  rw [Measure.restrict_eq_self_of_ae_mem hae]

/-- The **Lebesgue–Poisson measure** `ℒ_σ = ∑_{n=0}^∞ (1 / n!) σ^{(n)}` on `Π_0(ℝ^d_0 × ℝ^d)`. -/
def lebesguePoissonMeasurePi0 {d : ℕ} (σ : Measure (PhaseSpace d)) :
    Measure (FinitePlatoSpace d) :=
  Measure.sum fun n : ℕ ↦ ((n.factorial : ℝ≥0∞)⁻¹) •
    ((Measure.pi fun _ : Fin n ↦ σ).comap Subtype.val).map (tupleToFinitePlato n)
/-- Defining equation for `lebesguePoissonMeasurePi0`. -/
theorem lebesguePoissonMeasurePi0_def {d : ℕ} (σ : Measure (PhaseSpace d)) :
    lebesguePoissonMeasurePi0 σ = Measure.sum fun n : ℕ ↦ ((n.factorial : ℝ≥0∞)⁻¹) •
      ((Measure.pi fun _ : Fin n ↦ σ).comap Subtype.val).map (tupleToFinitePlato n) := (rfl)
/-- Lebesgue integral formula against `lebesguePoissonMeasurePi0 σ`. -/
theorem lintegral_lebesguePoissonMeasurePi0 {d : ℕ} (σ : Measure (PhaseSpace d))
    {G : FinitePlatoSpace d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ γ, G γ ∂lebesguePoissonMeasurePi0 σ =
      ∑' n : ℕ, ((n.factorial : ℝ≥0∞)⁻¹) * ∫⁻ u : PinpointedTuple d n, G (tupleToFinitePlato n u)
        ∂((Measure.pi fun _ : Fin n ↦ σ).comap Subtype.val) := by
  rw [lebesguePoissonMeasurePi0_def, lintegral_sum_measure]
  exact tsum_congr fun n ↦ by rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_map hG (FinitePlatoSpace.continuous_tupleToFinitePlato n).measurable]
/-- Vacuum mass `ℒ_σ({∅}) = 1` of `lebesguePoissonMeasurePi0 σ`. -/
@[simp] theorem lebesguePoissonMeasurePi0_singleton_empty {d : ℕ} (σ : Measure (PhaseSpace d)) :
    lebesguePoissonMeasurePi0 σ {FinitePlatoSpace.empty} = 1 := by
  have hm_empty : MeasurableSet ({FinitePlatoSpace.empty} : Set (FinitePlatoSpace d)) :=
    measurableSet_singleton _
  rw [lebesguePoissonMeasurePi0_def, Measure.sum_apply _ hm_empty, tsum_eq_single 0]
  · have hpre0 : tupleToFinitePlato 0 ⁻¹' ({FinitePlatoSpace.empty} : Set (FinitePlatoSpace d)) =
        univ := by ext u; simp [← FinitePlatoSpace.card_eq_zero_iff]
    have himg0 : Subtype.val '' (univ : Set (PinpointedTuple d 0)) = univ := by
      ext u; simp only [mem_image, mem_univ, true_and, Subtype.exists, iff_true]
      exact ⟨u, fun i _ ↦ Fin.elim0 i, rfl⟩
    rw [smul_apply, smul_eq_mul, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      Measure.map_apply (FinitePlatoSpace.continuous_tupleToFinitePlato 0).measurable hm_empty,
      hpre0, Measure.comap_apply _ Subtype.val_injective
        (measurableEmbedding_pinpointedTuple_val d 0).measurableSet_image' _ MeasurableSet.univ,
      himg0, Measure.pi_of_empty]
    simp
  · intro n hn
    have hpre : tupleToFinitePlato n ⁻¹' ({FinitePlatoSpace.empty} : Set (FinitePlatoSpace d)) =
        ∅ := by ext u; simp [← FinitePlatoSpace.card_eq_zero_iff, hn]
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (FinitePlatoSpace.continuous_tupleToFinitePlato n).measurable hm_empty,
      hpre, measure_empty, mul_zero]

/-- Whenever `σ` is locally finite, `lebesguePoissonMeasurePi0 σ` belongs to `ℳ_lf(Π_0)`. -/
theorem isLocallyFiniteMeasurePi0_lebesguePoissonMeasurePi0 {d : ℕ}
    (σ : Measure (PhaseSpace d)) [IsLocallyFiniteMeasure σ] :
    IsLocallyFiniteMeasurePi0 (lebesguePoissonMeasurePi0 σ) := by
  rw [isLocallyFiniteMeasurePi0_def]; intro Λ hΛm hΛc m
  have hmS : MeasurableSet (platoNPoint d m ∩ platoSupportedIn d Λ) :=
    (measurableSet_platoNPoint d m).inter (measurableSet_platoSupportedIn hΛm)
  rw [lebesguePoissonMeasurePi0_def, Measure.sum_apply _ hmS, tsum_eq_single m]
  · rw [smul_apply, smul_eq_mul,
      Measure.map_apply (FinitePlatoSpace.continuous_tupleToFinitePlato m).measurable hmS,
      Measure.comap_apply _ Subtype.val_injective
        (measurableEmbedding_pinpointedTuple_val d m).measurableSet_image' _
        ((FinitePlatoSpace.continuous_tupleToFinitePlato m).measurable hmS)]
    have hsub : Subtype.val ''
        (tupleToFinitePlato m ⁻¹' (platoNPoint d m ∩ platoSupportedIn d Λ)) ⊆
        univ.pi fun _ : Fin m ↦ closure Λ := by
      rintro _ ⟨u, ⟨_, huΛ⟩, rfl⟩ i -
      exact subset_closure ((mem_platoSupportedIn.mp huΛ) (by simp))
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by positivity))
      ((measure_mono hsub).trans_lt ?_)
    rw [Measure.pi_pi]; simpa using ENNReal.pow_lt_top hΛc.measure_lt_top
  · intro n hnm
    have hpre : tupleToFinitePlato n ⁻¹' (platoNPoint d m ∩ platoSupportedIn d Λ) = ∅ := by
      ext u; simp [hnm]
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (FinitePlatoSpace.continuous_tupleToFinitePlato n).measurable hmS,
      hpre, measure_empty, mul_zero]

private def compactPhaseExhaustion (d k : ℕ) : Set (PhaseSpace d) :=
  {v : PuncturedEuclidean d | ((k + 1 : ℝ)⁻¹) ≤ ‖v.val‖ ∧ ‖v.val‖ ≤ k + 1} ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) k
private lemma isCompact_compactPhaseExhaustion (d k : ℕ) :
    IsCompact (compactPhaseExhaustion d k) :=
  (PuncturedEuclidean.isCompact_annulus (by positivity)).prod (isCompact_closedBall 0 k)
private lemma monotone_compactPhaseExhaustion (d : ℕ) :
    Monotone (compactPhaseExhaustion d) := fun j k hjk ⟨v, x⟩ ⟨⟨hv1, hv2⟩, hx⟩ ↦ by
  have hle : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk
  exact ⟨⟨(inv_anti₀ (by positivity) (by linarith)).trans hv1, hv2.trans (by linarith)⟩,
    Metric.closedBall_subset_closedBall hle hx⟩
private lemma iUnion_compactPhaseExhaustion (d : ℕ) :
    (⋃ k : ℕ, compactPhaseExhaustion d k) = univ := by
  ext ⟨v, x⟩; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt v.norm_pos
  obtain ⟨k₂, hk₂⟩ := exists_nat_ge ‖v.val‖
  obtain ⟨k₃, hk₃⟩ := exists_nat_ge ‖x‖
  let k := max k₁ (max k₂ k₃)
  have hk1_le : (k₁ : ℝ) ≤ k := Nat.cast_le.mpr (le_max_left _ _)
  have hk2_le : (k₂ : ℝ) ≤ k := Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
  have hk3_le : (k₃ : ℝ) ≤ k := Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
  have hinv : (k + 1 : ℝ)⁻¹ ≤ (k₁ + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  exact ⟨k, ⟨hinv.trans (by simpa [one_div] using hk₁.le), hk₂.trans (by linarith)⟩,
    by simpa [Metric.mem_closedBall, dist_zero_right] using hk₃.trans hk3_le⟩

/-- Every measure `ρ` in `ℳ_lf(Π_0)` (`IsLocallyFiniteMeasurePi0 ρ`) is σ-finite. -/
theorem IsLocallyFiniteMeasurePi0.sigmaFinite {d : ℕ} {ρ : Measure (FinitePlatoSpace d)}
    (hρ : IsLocallyFiniteMeasurePi0 ρ) : SigmaFinite ρ := by
  let E : ℕ → Set (FinitePlatoSpace d) :=
    fun k ↦ ⋃ n ≤ k, platoNPoint d n ∩ platoSupportedIn d (compactPhaseExhaustion d k)
  refine ⟨⟨{
    set := E, set_mem := fun _ ↦ trivial
    finite := fun k ↦ by
      refine (isLocallyFiniteMeasurePi0_iff_forall_isBoundedFinitePlatoSet.mp hρ) (E k) ?_
      have hK := isCompact_compactPhaseExhaustion d k
      have hmE : MeasurableSet (E k) := by
        rw [show E k = ⋃ n ∈ Finset.range (k + 1),
          platoNPoint d n ∩ platoSupportedIn d (compactPhaseExhaustion d k) by ext; simp [E]]
        exact Finset.measurableSet_biUnion _ fun n _ ↦ (measurableSet_platoNPoint d n).inter
          (measurableSet_platoSupportedIn hK.isClosed.measurableSet)
      exact isBoundedFinitePlatoSet_iff.mpr ⟨hmE, compactPhaseExhaustion d k, hK, k, Subset.rfl⟩
    spanning := by
      ext γ; simp only [mem_iUnion, mem_univ, iff_true, E]
      have hmem : ∀ p : γ.toFinset, ∃ k : ℕ, p.1 ∈ compactPhaseExhaustion d k := fun p ↦ by
        have := mem_univ p.1; rwa [← iUnion_compactPhaseExhaustion d, mem_iUnion] at this
      choose f hf using hmem; classical
      let k := max γ.card (γ.toFinset.attach.sup f)
      refine ⟨k, γ.card, le_max_left _ _, mem_platoNPoint.mpr rfl,
        mem_platoSupportedIn.mpr fun p hp ↦ ?_⟩
      have hp' : p ∈ γ.toFinset := FinitePlatoSpace.mem_toFinset.mpr hp
      exact monotone_compactPhaseExhaustion d
        ((Finset.le_sup (Finset.mem_attach _ ⟨p, hp'⟩)).trans (le_max_right _ _))
        (hf ⟨p, hp'⟩) }⟩⟩
/-- `lebesguePoissonMeasurePi0 σ` is σ-finite whenever `σ` is locally finite. -/
instance instSigmaFiniteLebesguePoissonMeasurePi0 {d : ℕ}
    (σ : Measure (PhaseSpace d)) [IsLocallyFiniteMeasure σ] :
    SigmaFinite (lebesguePoissonMeasurePi0 σ) :=
  (isLocallyFiniteMeasurePi0_lebesguePoissonMeasurePi0 σ).sigmaFinite

/-- The **Poisson measure** `π_{λ ⊗ m}` on the phase configuration space `Γ(ℝ^d_0 × ℝ^d)`. -/
def configPoissonMeasure {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite lam] [SigmaFinite m] :
    Measure (ConfigSpace d) := poissonConfigMeasure 1 (intensityMeasure lam m)
/-- Defining equation for `configPoissonMeasure`. -/
theorem configPoissonMeasure_def {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite lam] [SigmaFinite m] :
    configPoissonMeasure lam m = poissonConfigMeasure 1 (intensityMeasure lam m) := (rfl)
/-- `configPoissonMeasure lam m` is a probability measure. -/
instance instIsProbabilityMeasureConfigPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] : IsProbabilityMeasure (configPoissonMeasure lam m) := by
  rw [configPoissonMeasure_def]; infer_instance
/-- Windowed Poisson measure `π_{λ ⊗ m}^Λ` on `Γ(ℝ^d_0 × ℝ^d)`. -/
def configWindowPoissonMeasure {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite lam] [SigmaFinite m]
    (Λ : Set (PhaseSpace d)) : Measure (ConfigSpace d) :=
  windowPoissonConfigMeasure 1 (intensityMeasure lam m) Λ
/-- Defining equation for `configWindowPoissonMeasure`. -/
theorem configWindowPoissonMeasure_def {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite lam] [SigmaFinite m]
    (Λ : Set (PhaseSpace d)) : configWindowPoissonMeasure lam m Λ =
      windowPoissonConfigMeasure 1 (intensityMeasure lam m) Λ := (rfl)
/-- `configWindowPoissonMeasure lam m Λ` is a probability measure. -/
instance instIsProbabilityMeasureConfigWindowPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] (Λ : Set (PhaseSpace d)) :
    IsProbabilityMeasure (configWindowPoissonMeasure lam m Λ) := by
  rw [configWindowPoissonMeasure_def]; infer_instance
/-- Under `configPoissonMeasure lam m`, `PointConfig.toMeasure` is a Poisson random measure with
intensity `intensityMeasure lam m`. -/
theorem isPoissonRandomMeasure_toMeasure_configPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m] :
    IsPoissonRandomMeasure (configPoissonMeasure lam m) PointConfig.toMeasure
      (intensityMeasure lam m) := by
  simpa [configPoissonMeasure_def, one_smul] using
    isPoissonRandomMeasure_toMeasure_poissonConfigMeasure 1 (intensityMeasure lam m)

/-- Linear configuration pairing `⟨ψ, γ⟩ = ∑_{(v, x) ∈ γ} ψ(v, x)` on `Γ(ℝ^d_0 × ℝ^d)`. -/
def configPair {d : ℕ} (ψ : PhaseSpace d → ℝ) (γ : ConfigSpace d) : ℝ := ∑' p : γ.pts, ψ p.1
/-- Defining equation for `configPair`. -/
theorem configPair_def {d : ℕ} (ψ : PhaseSpace d → ℝ) (γ : ConfigSpace d) :
    configPair ψ γ = ∑' p : γ.pts, ψ p.1 := (rfl)
/-- `configPair ψ` on the empty configuration vanishes. -/
@[simp] theorem configPair_empty {d : ℕ} (ψ : PhaseSpace d → ℝ) :
    configPair ψ (PointConfig.empty : ConfigSpace d) = 0 := by
  rw [configPair_def]
  have : IsEmpty (PointConfig.empty : ConfigSpace d).pts := ⟨fun p ↦ by have := p.2; simp at this⟩
  exact tsum_empty

/-- **Campbell's formula (integrability)**: for `ψ ∈ L^1(λ ⊗ m)`, `⟨ψ, ·⟩` is integrable under
`configPoissonMeasure lam m`. -/
theorem integrable_configPair_configPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {ψ : PhaseSpace d → ℝ} (hψ : Measurable ψ)
    (hint : Integrable ψ (intensityMeasure lam m)) :
    Integrable (configPair ψ) (configPoissonMeasure lam m) := by
  have hP := isPoissonRandomMeasure_toMeasure_configPoissonMeasure lam m
  refine (hP.integrable_integral hψ hint).congr ?_
  filter_upwards [hP.ae_integrable hψ hint] with γ hγ; exact γ.integral_toMeasure hψ hγ
/-- **Campbell's formula**: `∫_Γ ⟨ψ, γ⟩ π_σ(dγ) = ∫_{ℝ^d_0 × ℝ^d} ψ(v, x) λ(dv) m(dx)`. -/
theorem integral_configPair_configPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {ψ : PhaseSpace d → ℝ} (hψ : Measurable ψ)
    (hint : Integrable ψ (intensityMeasure lam m)) :
    ∫ γ, configPair ψ γ ∂configPoissonMeasure lam m = ∫ p, ψ p ∂intensityMeasure lam m := by
  have hP := isPoissonRandomMeasure_toMeasure_configPoissonMeasure lam m
  have hae : configPair ψ =ᵐ[configPoissonMeasure lam m] fun γ ↦ ∫ p, ψ p ∂γ.toMeasure := by
    filter_upwards [hP.ae_integrable hψ hint] with γ hγ; exact (γ.integral_toMeasure hψ hγ).symm
  rw [integral_congr_ae hae, hP.integral_integral_eq hψ hint]

private lemma min_abs_one_le_exp_one_mul_abs_exp_sub_one (t : ℝ) :
    min |t| 1 ≤ Real.exp 1 * |Real.exp t - 1| := by
  rcases le_or_gt 0 t with ht | ht
  · have h1 : min |t| 1 ≤ t := (min_le_left _ _).trans_eq (abs_of_nonneg ht)
    have h2 : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht))]
    exact (by linarith : min |t| 1 ≤ 1 * (Real.exp t - 1)).trans
      (mul_le_mul_of_nonneg_right (Real.one_le_exp zero_le_one) (by linarith))
  · have hnn : 0 ≤ 1 - Real.exp t := sub_nonneg.mpr (Real.exp_le_one_iff.mpr ht.le)
    rw [show Real.exp t - 1 = -(1 - Real.exp t) by ring, abs_neg, abs_of_nonneg hnn]
    rcases le_or_gt (-1) t with ht1 | ht1
    · have hmin : min |t| 1 ≤ -t := (min_le_left _ _).trans_eq (abs_of_neg ht)
      have he1 : 1 ≤ Real.exp (1 + t) := Real.one_le_exp (by linarith)
      have he2 : -t ≤ Real.exp (-t) - 1 := by linarith [Real.add_one_le_exp (-t)]
      calc min |t| 1 ≤ Real.exp (1 + t) * (Real.exp (-t) - 1) :=
            (by linarith : min |t| 1 ≤ 1 * (Real.exp (-t) - 1)).trans
              (mul_le_mul_of_nonneg_right he1 (by linarith))
        _ = Real.exp 1 * (1 - Real.exp t) := by
          rw [mul_sub, ← Real.exp_add, add_neg_cancel_right, mul_one, mul_sub, mul_one,
            ← Real.exp_add]
    · have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have het : Real.exp t ≤ Real.exp (-1) := Real.exp_le_exp.mpr ht1.le
      calc min |t| 1 ≤ Real.exp 1 - 1 := (min_le_right _ _).trans (by linarith)
        _ = Real.exp 1 * (1 - Real.exp (-1)) := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ Real.exp 1 * (1 - Real.exp t) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
private lemma integrable_min_abs_one_of_exp_sub_one {X : Type*} [MeasurableSpace X]
    {Λ : Measure X} {g : X → ℝ} (hg : Measurable g)
    (hexp : Integrable (fun x ↦ Real.exp (g x) - 1) Λ) :
    Integrable (fun x ↦ min |g x| 1) Λ := by
  refine (hexp.norm.const_mul (Real.exp 1)).mono'
    (((continuous_abs.comp continuous_id).measurable.comp hg).min
      measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one), Real.norm_eq_abs]
  exact min_abs_one_le_exp_one_mul_abs_exp_sub_one (g x)

private lemma exp_integral_isPoissonRandomMeasure_bddAbove {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤)
    {M : ℝ} {g : X → ℝ} (hg : Measurable g) (hexp : Integrable (fun x ↦ Real.exp (g x) - 1) Λ)
    (hg_le : ∀ x, g x ≤ M * A.indicator 1 x) :
    Integrable (fun ω ↦ Real.exp (∫ x, g x ∂N ω)) P ∧
      ∫ ω, Real.exp (∫ x, g x ∂N ω) ∂P = Real.exp (∫ x, (Real.exp (g x) - 1) ∂Λ) := by
  let f : X → ℝ := fun x ↦ M * A.indicator 1 x - g x
  have hf : Measurable f := (measurable_const.mul (measurable_one.indicator hA)).sub hg
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ sub_nonneg.mpr (hg_le x)
  have hg_min := integrable_min_abs_one_of_exp_sub_one hg hexp
  have hA_ind_int : Integrable (A.indicator (1 : X → ℝ)) Λ :=
    (integrable_indicator_iff hA).mpr (integrableOn_const hA_fin)
  have hf_int : Integrable (fun x ↦ min |f x| 1) Λ := by
    refine (hA_ind_int.add hg_min).mono'
      (((continuous_abs.comp continuous_id).measurable.comp hf).min
        measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
    by_cases hxA : x ∈ A
    · simp only [Pi.add_apply, hxA, indicator_of_mem, Pi.one_apply]
      have hnn : 0 ≤ min |g x| 1 := le_min (abs_nonneg _) zero_le_one
      linarith [min_le_right |f x| 1]
    · simp [f, hxA]
  have hNA_lt : ∀ᵐ ω ∂P, N ω A < ⊤ := by
    have hlint := h.lintegral_lintegral_eq (measurable_one.indicator hA)
    have hlhs : ∫⁻ ω, ∫⁻ x, (A.indicator (1 : X → ℝ≥0∞)) x ∂N ω ∂P = ∫⁻ ω, N ω A ∂P :=
      lintegral_congr fun ω ↦ lintegral_indicator_one hA
    rw [hlhs, lintegral_indicator_one hA] at hlint
    exact ae_lt_top ((Measure.measurable_coe hA).comp h.measurable)
      (hlint.trans_lt hA_fin.lt_top).ne
  let c : ℝ := Real.exp ((1 - Real.exp M) * Λ.real A)
  have hc_ne : c ≠ 0 := Real.exp_ne_zero _
  have hae_eq : (fun ω ↦ poissonTiltedDensity N Λ (-M) A ω * Real.exp (- ∫ x, f x ∂N ω)) =ᵐ[P]
      fun ω ↦ c * Real.exp (∫ x, g x ∂N ω) := by
    filter_upwards [hNA_lt, h.ae_integrable_of_integrable_min hg hg_min] with ω hωA hωg
    have hMA_int : Integrable (fun x ↦ M * A.indicator (1 : X → ℝ) x) (N ω) :=
      ((integrable_indicator_iff hA).mpr (integrableOn_const hωA.ne)).const_mul M
    have hf_eq : ∫ x, f x ∂N ω = M * (N ω).real A - ∫ x, g x ∂N ω := by
      rw [integral_sub hMA_int hωg, integral_const_mul, integral_indicator_one hA]
    rw [poissonTiltedDensity_eq_of_lt_top N (-M) hA ω, neg_neg, neg_mul, sub_neg_eq_add, hf_eq,
      ← Real.exp_add]
    dsimp only [c]; rw [← Real.exp_add]; ring_nf
  have htilted_int : Integrable
      (fun ω ↦ poissonTiltedDensity N Λ (-M) A ω * Real.exp (- ∫ x, f x ∂N ω)) P := by
    have hdens_int := h.integrable_poissonTiltedDensity (-M) hA hA_fin
    have hmeas_fint : Measurable fun ω ↦ ∫ x, f x ∂N ω := by
      rw [show (fun ω ↦ ∫ x, f x ∂N ω) = fun ω ↦ (∫⁻ x, ENNReal.ofReal (f x) ∂N ω).toReal from
        funext fun ω ↦ integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
          hf.aestronglyMeasurable]
      exact ENNReal.measurable_toReal.comp
        ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf)).comp h.measurable)
    refine hdens_int.mono' (hdens_int.aestronglyMeasurable.mul
      (Real.continuous_exp.measurable.comp hmeas_fint.neg).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonTiltedDensity_pos N Λ (-M) A ω),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (poissonTiltedDensity_pos N Λ (-M) A ω).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf0)))
  have hg_exp_int : Integrable (fun ω ↦ Real.exp (∫ x, g x ∂N ω)) P := by
    simpa [← mul_assoc, inv_mul_cancel₀ hc_ne] using (htilted_int.congr hae_eq).const_mul c⁻¹
  refine ⟨hg_exp_int, ?_⟩
  have hlap := h.laplace_poissonTiltedProb_eq_neg (-M) hA hA_fin hf hf0 hf_int
  rw [h.integral_poissonTiltedProb (-M) hA] at hlap; simp_rw [smul_eq_mul] at hlap
  have hrhs_fn : (fun x ↦ Real.exp (-(-M) * A.indicator 1 x) • (1 - Real.exp (-f x))) =
      fun x ↦ (Real.exp M - 1) * A.indicator (1 : X → ℝ) x - (Real.exp (g x) - 1) := by
    ext x; simp only [smul_eq_mul, neg_neg, f]
    by_cases hxA : x ∈ A
    · simp only [hxA, indicator_of_mem, Pi.one_apply, mul_one]
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    · simp [hxA]
  have hrhs : Real.exp (- ∫ x, (1 - Real.exp (-f x)) ∂poissonTiltedIntensity Λ (-M) A) =
      c * Real.exp (∫ x, (Real.exp (g x) - 1) ∂Λ) := by
    rw [integral_poissonTiltedIntensity Λ (-M) hA, hrhs_fn,
      integral_sub (hA_ind_int.const_mul (Real.exp M - 1)) hexp,
      integral_const_mul, integral_indicator_one hA]
    dsimp only [c]; rw [← Real.exp_add]; congr 1; ring
  rw [integral_congr_ae hae_eq, integral_const_mul, hrhs] at hlap
  exact mul_left_cancel₀ hc_ne hlap

private lemma exp_integral_isPoissonRandomMeasure {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    [SigmaFinite Λ] (h : IsPoissonRandomMeasure P N Λ) {g : X → ℝ} (hg : Measurable g)
    (hexp : Integrable (fun x ↦ Real.exp (g x) - 1) Λ) :
    Integrable (fun ω ↦ Real.exp (∫ x, g x ∂N ω)) P ∧
      ∫ ω, Real.exp (∫ x, g x ∂N ω) ∂P = Real.exp (∫ x, (Real.exp (g x) - 1) ∂Λ) := by
  let B : ℕ → Set X := spanningSets Λ
  have hBm : ∀ n, MeasurableSet (B n) := measurableSet_spanningSets Λ
  have hBfin : ∀ n, Λ (B n) ≠ ⊤ := fun n ↦ (measure_spanningSets_lt_top Λ n).ne
  let u : ℕ → X → ℝ := fun n x ↦ (n : ℝ) * (B n).indicator 1 x
  have hu_nn : ∀ n x, 0 ≤ u n x := fun n x ↦
    mul_nonneg (Nat.cast_nonneg n) (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  let gn : ℕ → X → ℝ := fun n x ↦ min (g x) (u n x)
  have hgn_meas : ∀ n, Measurable (gn n) := fun n ↦
    hg.min (measurable_const.mul (measurable_one.indicator (hBm n)))
  have hgn_abs_le : ∀ n x, |gn n x| ≤ |g x| := fun n x ↦ by
    rcases le_or_gt (g x) 0 with hg0 | hg0
    · rw [show gn n x = g x from min_eq_left (hg0.trans (hu_nn n x))]
    · rw [abs_of_nonneg (le_min hg0.le (hu_nn n x)), abs_of_pos hg0]; exact min_le_left _ _
  have hgn_mono : ∀ x, Monotone (fun n ↦ gn n x) := fun x j k hjk ↦ by
    refine min_le_min_left (g x) (mul_le_mul (Nat.cast_le.mpr hjk) ?_
      (indicator_nonneg (fun _ _ ↦ zero_le_one) x) (Nat.cast_nonneg k))
    by_cases hxj : x ∈ B j
    · rw [indicator_of_mem hxj, indicator_of_mem (monotone_spanningSets Λ hjk hxj)]
    · simp only [hxj, indicator_of_notMem, not_false_eq_true]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hgn_ev : ∀ x, ∀ᶠ n in atTop, gn n x = g x := fun x ↦ by
    have hxB : x ∈ ⋃ k, B k := by rw [iUnion_spanningSets]; trivial
    rcases mem_iUnion.mp hxB with ⟨k₀, hk₀⟩
    obtain ⟨k₁, hk₁⟩ := exists_nat_ge (g x)
    refine eventually_atTop.mpr ⟨max k₀ k₁, fun n hn ↦ min_eq_left ?_⟩
    have hxBn : x ∈ B n := monotone_spanningSets Λ ((le_max_left _ _).trans hn) hk₀
    simpa [u, hxBn] using hk₁.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hgn_exp_bd : ∀ n x, ‖Real.exp (gn n x) - 1‖ ≤ ‖Real.exp (g x) - 1‖ := fun n x ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_or_gt (g x) 0 with hg0 | hg0
    · rw [show gn n x = g x from min_eq_left (hg0.trans (hu_nn n x))]
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (le_min hg0.le (hu_nn n x)))),
        abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hg0.le))]
      exact sub_le_sub_right (Real.exp_le_exp.mpr (min_le_left _ _)) 1
  have hgn_exp_int : ∀ n, Integrable (fun x ↦ Real.exp (gn n x) - 1) Λ := fun n ↦
    hexp.norm.mono' ((Real.continuous_exp.measurable.comp (hgn_meas n)).sub
      measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall (hgn_exp_bd n))
  have hstep : ∀ n, Integrable (fun ω ↦ Real.exp (∫ x, gn n x ∂N ω)) P ∧
      ∫ ω, Real.exp (∫ x, gn n x ∂N ω) ∂P = Real.exp (∫ x, (Real.exp (gn n x) - 1) ∂Λ) :=
    fun n ↦ exp_integral_isPoissonRandomMeasure_bddAbove h (hBm n) (hBfin n)
      (hgn_meas n) (hgn_exp_int n) (fun _ ↦ min_le_right _ _)
  let Rfn : (X → ℝ) → Ω → ℝ := fun φ ω ↦ Real.exp
    ((∫⁻ x, ENNReal.ofReal (φ x) ∂N ω).toReal - (∫⁻ x, ENNReal.ofReal (-φ x) ∂N ω).toReal)
  have hRfn_meas : ∀ {φ : X → ℝ}, Measurable φ → Measurable (Rfn φ) := fun {φ} hφ ↦
    Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp
      ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hφ)).comp h.measurable)).sub
      (ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral
        (ENNReal.measurable_ofReal.comp hφ.neg)).comp h.measurable)))
  let Mfn : (X → ℝ) → Ω → ℝ≥0∞ := fun φ ω ↦ ENNReal.ofReal (Rfn φ ω)
  have hMfn_meas : ∀ {φ : X → ℝ}, Measurable φ → Measurable (Mfn φ) := fun hφ ↦
    ENNReal.measurable_ofReal.comp (hRfn_meas hφ)
  have hae_g : ∀ᵐ ω ∂P, Integrable g (N ω) :=
    h.ae_integrable_of_integrable_min hg (integrable_min_abs_one_of_exp_sub_one hg hexp)
  have hae_M_eq : ∀ᵐ ω ∂P, Mfn g ω = ENNReal.ofReal (Real.exp (∫ x, g x ∂N ω)) ∧
      (∀ n, Mfn (gn n) ω = ENNReal.ofReal (Real.exp (∫ x, gn n x ∂N ω))) ∧
      Monotone (fun n ↦ Mfn (gn n) ω) ∧ Mfn g ω = ⨆ n, Mfn (gn n) ω := by
    filter_upwards [hae_g] with ω hωg
    have hgn_int : ∀ n, Integrable (gn n) (N ω) := fun n ↦
      hωg.norm.mono' (hgn_meas n).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hgn_abs_le n x)
    have hMg : Mfn g ω = ENNReal.ofReal (Real.exp (∫ x, g x ∂N ω)) := by
      dsimp only [Mfn, Rfn]; rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hωg]
    have hMgn : ∀ n, Mfn (gn n) ω = ENNReal.ofReal (Real.exp (∫ x, gn n x ∂N ω)) := fun n ↦ by
      dsimp only [Mfn, Rfn]
      rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hgn_int n)]
    have hmono : Monotone (fun n ↦ Mfn (gn n) ω) := fun j k hjk ↦ by
      dsimp only; rw [hMgn j, hMgn k]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (integral_mono (hgn_int j) (hgn_int k) fun x ↦ hgn_mono x hjk))
    have htend_int : Tendsto (fun n ↦ ∫ x, gn n x ∂N ω) atTop (𝓝 (∫ x, g x ∂N ω)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
        (fun n ↦ (hgn_meas n).aestronglyMeasurable) hωg.norm
        (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
          simpa [Real.norm_eq_abs] using hgn_abs_le n x)
        (Filter.Eventually.of_forall fun x ↦ tendsto_atTop_of_eventually_const
          (eventually_atTop.mp (hgn_ev x)).choose_spec)
    have htend_M : Tendsto (fun n ↦ Mfn (gn n) ω) atTop (𝓝 (Mfn g ω)) := by
      rw [hMg]
      exact Tendsto.congr (fun n ↦ (hMgn n).symm)
        ((ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp htend_int)
    exact ⟨hMg, hMgn, hmono, tendsto_nhds_unique htend_M (tendsto_atTop_iSup hmono)⟩
  have hlint_n : ∀ n, ∫⁻ ω, Mfn (gn n) ω ∂P =
      ENNReal.ofReal (Real.exp (∫ x, (Real.exp (gn n x) - 1) ∂Λ)) := fun n ↦ by
    rw [lintegral_congr_ae (hae_M_eq.mono fun ω hω ↦ hω.2.1 n),
      ← ofReal_integral_eq_lintegral_ofReal (hstep n).1
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), (hstep n).2]
  have htend_rhs : Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (∫ x, (Real.exp (gn n x) - 1) ∂Λ)))
      atTop (𝓝 (ENNReal.ofReal (Real.exp (∫ x, (Real.exp (g x) - 1) ∂Λ)))) := by
    have htend_lam : Tendsto (fun n ↦ ∫ x, (Real.exp (gn n x) - 1) ∂Λ) atTop
        (𝓝 (∫ x, (Real.exp (g x) - 1) ∂Λ)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ ‖Real.exp (g x) - 1‖)
        (fun n ↦ (hgn_exp_int n).aestronglyMeasurable) hexp.norm
        (fun n ↦ Filter.Eventually.of_forall (hgn_exp_bd n))
        (Filter.Eventually.of_forall fun x ↦ by
          obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hgn_ev x)
          exact tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ by rw [hN₀ n hn])
    exact Tendsto.congr (fun _ ↦ rfl)
      ((ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp htend_lam)
  have hmono_int : Monotone fun n ↦ ∫⁻ ω, Mfn (gn n) ω ∂P := fun j k hjk ↦
    lintegral_mono_ae (hae_M_eq.mono fun ω hω ↦ hω.2.2.1 hjk)
  have hiSup_eq : (⨆ n, ∫⁻ ω, Mfn (gn n) ω ∂P) =
      ENNReal.ofReal (Real.exp (∫ x, (Real.exp (g x) - 1) ∂Λ)) :=
    tendsto_nhds_unique (tendsto_atTop_iSup hmono_int) (by simpa only [hlint_n] using htend_rhs)
  have hlint_g : ∫⁻ ω, ENNReal.ofReal (Real.exp (∫ x, g x ∂N ω)) ∂P =
      ENNReal.ofReal (Real.exp (∫ x, (Real.exp (g x) - 1) ∂Λ)) :=
    (lintegral_congr_ae (hae_M_eq.mono fun _ hω ↦ hω.1.symm)).trans
      ((lintegral_congr_ae (hae_M_eq.mono fun _ hω ↦ hω.2.2.2)).trans
        ((lintegral_iSup_ae (fun n ↦ hMfn_meas (hgn_meas n))
          (fun n ↦ hae_M_eq.mono fun _ hω ↦ hω.2.2.1 (Nat.le_succ n))).trans hiSup_eq))
  have haesm_exp : AEStronglyMeasurable (fun ω ↦ Real.exp (∫ x, g x ∂N ω)) P :=
    (hRfn_meas hg).aestronglyMeasurable.congr (hae_g.mono fun ω hωg ↦ by
      dsimp only [Rfn]; rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hωg])
  have hint_exp : Integrable (fun ω ↦ Real.exp (∫ x, g x ∂N ω)) P := ⟨haesm_exp, by
    rw [hasFiniteIntegral_iff_eNorm, show (fun ω ↦ ‖Real.exp (∫ x, g x ∂N ω)‖ₑ) =
      fun ω ↦ ENNReal.ofReal (Real.exp (∫ x, g x ∂N ω)) from
      funext fun _ ↦ Real.eNorm_of_nonneg (Real.exp_pos _).le, hlint_g]
    exact ENNReal.ofReal_lt_top⟩
  refine ⟨hint_exp, ?_⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint_exp
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  rw [hlint_g] at hofReal; have h1 := congrArg ENNReal.toReal hofReal
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1

private lemma exp_configPair_configPoissonMeasure_of_integrable {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {g : PhaseSpace d → ℝ} (hg : Measurable g)
    (hexp : Integrable (fun p ↦ Real.exp (g p) - 1) (intensityMeasure lam m)) :
    Integrable (fun γ ↦ Real.exp (configPair g γ)) (configPoissonMeasure lam m) ∧
      ∫ γ, Real.exp (configPair g γ) ∂configPoissonMeasure lam m =
        Real.exp (∫ p, (Real.exp (g p) - 1) ∂intensityMeasure lam m) := by
  have hP := isPoissonRandomMeasure_toMeasure_configPoissonMeasure lam m
  obtain ⟨hint, heq⟩ := exp_integral_isPoissonRandomMeasure hP hg hexp
  have hae : (fun γ : ConfigSpace d ↦ Real.exp (∫ p, g p ∂γ.toMeasure)) =ᵐ[
      configPoissonMeasure lam m] fun γ ↦ Real.exp (configPair g γ) := by
    filter_upwards [hP.ae_integrable_of_integrable_min hg
      (integrable_min_abs_one_of_exp_sub_one hg hexp)] with γ hγ
    rw [γ.integral_toMeasure hg hγ, configPair_def]
  exact ⟨hint.congr hae, (integral_congr_ae hae.symm).trans heq⟩
private lemma integrable_exp_sub_one_of_cc {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] (ψ : C_c(PhaseSpace d, ℝ)) :
    Integrable (fun p : PhaseSpace d ↦ Real.exp (ψ p) - 1) (intensityMeasure lam m) :=
  ((Real.continuous_exp.comp ψ.continuous).sub continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun _ hp ↦
      subset_tsupport ψ (fun h0 ↦ hp (by simp [h0])))

/-- Exponential integrability of `⟨ψ, ·⟩` under `configPoissonMeasure lam m` for
`ψ ∈ C_c(ℝ^d_0 × ℝ^d)`. -/
theorem integrable_exp_configPair_configPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (ψ : C_c(PhaseSpace d, ℝ)) :
    Integrable (fun γ ↦ Real.exp (configPair ψ γ)) (configPoissonMeasure lam m) :=
  (exp_configPair_configPoissonMeasure_of_integrable lam m ψ.continuous.measurable
    (integrable_exp_sub_one_of_cc lam m ψ)).1
/-- **Two-sided Laplace transform of `π_σ`** on `C_c(ℝ^d_0 × ℝ^d)`:
`∫_Γ exp(⟨ψ, γ⟩) π_σ(dγ) = exp(∫_{ℝ^d_0 × ℝ^d} (exp(ψ(v, x)) - 1) λ(dv) m(dx))`. -/
theorem integral_exp_configPair_configPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (ψ : C_c(PhaseSpace d, ℝ)) :
    ∫ γ, Real.exp (configPair ψ γ) ∂configPoissonMeasure lam m =
      Real.exp (∫ p, (Real.exp (ψ p) - 1) ∂intensityMeasure lam m) :=
  (exp_configPair_configPoissonMeasure_of_integrable lam m ψ.continuous.measurable
    (integrable_exp_sub_one_of_cc lam m ψ)).2

end IntensityAndLebesguePoisson

/-! ### 3. Concentration on Plato space (Lemma 2.1) and reflected Poisson measure `μ_λ` on `𝕂` -/

section PlatoAndConePoisson

/-- When `m` is atomless, `configPoissonMeasure lam m` is concentrated on pinpointed
configurations `Γ_p(ℝ^d_0 × ℝ^d)`. -/
theorem configPoissonMeasure_isPinpointed_eq_one {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m] :
    configPoissonMeasure lam m {γ : ConfigSpace d | IsPinpointed γ} = 1 := by
  let ν := intensityMeasure lam m
  let D : Set (Fin 2 → PhaseSpace d) := {u | (u 0).2 = (u 1).2}
  have hDm : MeasurableSet D := (isClosed_eq (continuous_snd.comp (continuous_apply 0))
    (continuous_snd.comp (continuous_apply 1))).measurableSet
  let F : (Fin 2 → PhaseSpace d) × ConfigSpace d → ℝ≥0∞ := fun q ↦ D.indicator 1 q.1
  have hF : Measurable F := (measurable_one.indicator hDm).comp measurable_fst
  have hsm := lintegral_tsum_distinctTuples_unreduced_poissonConfigMeasure 1 ν 2 hF
  rw [← configPoissonMeasure_def, ENNReal.coe_one, one_pow, one_mul] at hsm
  have hrhs0 : (∫⁻ x : Fin 2 → PhaseSpace d, ∫⁻ ω, F (x, ω.union
      ⟨range x, IsLocallyFiniteSet.of_finite (Set.finite_range x)⟩)
      ∂configPoissonMeasure lam m ∂Measure.pi (fun _ ↦ ν)) = 0 := by
    have hDsub : D ⊆ {u : Fin 2 → PhaseSpace d | ¬ Injective (fun i ↦ (u i).2)} :=
      fun _ hu hinj ↦ absurd (hinj hu) (by decide)
    have hDnull : (Measure.pi fun _ : Fin 2 ↦ ν) D = 0 :=
      measure_mono_null hDsub (measure_pi_not_injective_snd_eq_zero lam m 2)
    have hle : (∫⁻ x : Fin 2 → PhaseSpace d, ∫⁻ ω, F (x, ω.union
        ⟨range x, IsLocallyFiniteSet.of_finite (Set.finite_range x)⟩)
        ∂configPoissonMeasure lam m ∂Measure.pi (fun _ ↦ ν)) ≤
        ∫⁻ x : Fin 2 → PhaseSpace d, D.indicator 1 x ∂Measure.pi (fun _ ↦ ν) :=
      lintegral_mono fun x ↦ by dsimp only [F]; rw [lintegral_const, measure_univ, mul_one]
    exact nonpos_iff_eq_zero.mp (hle.trans_eq ((lintegral_indicator_one hDm).trans hDnull))
  rw [hrhs0] at hsm
  have hcompl_le : configPoissonMeasure lam m ({γ : ConfigSpace d | IsPinpointed γ}ᶜ) ≤
      ∫⁻ γ, (∑' u : distinctTuples 2 γ.pts, F (u.1, γ)) ∂configPoissonMeasure lam m := by
    rw [← lintegral_indicator_one (measurableSet_isPinpointed d).compl]
    refine lintegral_mono fun γ ↦ ?_
    by_cases hpin : IsPinpointed γ
    · simp [hpin]
    · simp only [mem_compl_iff, mem_ofPred_eq, hpin, not_false_eq_true, indicator_of_mem,
        Pi.one_apply]
      rw [isPinpointed_iff] at hpin; push Not at hpin
      rcases hpin with ⟨p₁, hp₁, p₂, hp₂, hx, hv⟩
      have hp_ne : p₁ ≠ p₂ := fun h ↦ hv (congrArg Prod.fst h)
      let u₀ : Fin 2 → PhaseSpace d := ![p₁, p₂]
      have hu₀_mem : u₀ ∈ distinctTuples 2 γ.pts := by
        rw [mem_distinctTuples_iff]; refine ⟨fun i j hij ↦ ?_, ?_⟩
        · fin_cases i <;> fin_cases j
          · rfl
          · exact False.elim (hp_ne hij)
          · exact False.elim (hp_ne hij.symm)
          · rfl
        · rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
      have hFu₀ : F (u₀, γ) = 1 := by simp [F, D, u₀, hx]
      exact hFu₀ ▸ le_tsum (fun u : distinctTuples 2 γ.pts ↦ F (u.1, γ)) ⟨u₀, hu₀_mem⟩
  exact (prob_compl_eq_zero_iff (measurableSet_isPinpointed d)).mp
    (nonpos_iff_eq_zero.mp (hcompl_le.trans_eq hsm))

/-- Expectation of the local velocity functional `V_Λ` under `configPoissonMeasure lam m`. -/
theorem lintegral_localVelFunctional_configPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : MeasurableSet Λ) :
    ∫⁻ γ, localVelFunctional Λ γ ∂configPoissonMeasure lam m =
      (∫⁻ v : PuncturedEuclidean d, (‖v.val‖₊ : ℝ≥0∞) ∂lam) * m Λ := by
  have hP := isPoissonRandomMeasure_toMeasure_configPoissonMeasure lam m
  have hm_v : Measurable fun v : PuncturedEuclidean d ↦ (‖v.val‖₊ : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp
      (continuous_nnNorm.comp PuncturedEuclidean.continuous_val).measurable
  have hf_meas : Measurable fun p : PhaseSpace d ↦
      (‖p.1.val‖₊ : ℝ≥0∞) * (Λ.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) p.2) :=
    (hm_v.comp measurable_fst).mul ((measurable_one.indicator hΛ).comp measurable_snd)
  have heq : ∀ γ : ConfigSpace d, localVelFunctional Λ γ =
      ∫⁻ p : PhaseSpace d, (‖p.1.val‖₊ : ℝ≥0∞) * Λ.indicator 1 p.2 ∂γ.toMeasure := fun γ ↦ by
    rw [localVelFunctional_eq_lintegral hΛ γ]
    refine lintegral_congr fun ⟨v, x⟩ ↦ ?_; by_cases hx : x ∈ Λ <;> simp [hx]
  simp_rw [heq]
  rw [hP.lintegral_lintegral_eq hf_meas, intensityMeasure_def,
    lintegral_prod_mul hm_v.aemeasurable (measurable_one.indicator hΛ).aemeasurable,
    lintegral_indicator_one hΛ]

/-- When `m` is atomless and `∫_{ℝ^d_0} |v| λ(dv) < ∞`, `π_{λ ⊗ m}` is concentrated on the Plato
space `Π(ℝ^d_0 × ℝ^d)`: `π_{λ ⊗ m}(Π(ℝ^d_0 × ℝ^d)) = 1`. -/
theorem configPoissonMeasure_isPlatoConfig_eq_one {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam) :
    configPoissonMeasure lam m {γ : ConfigSpace d | IsPlatoConfig γ} = 1 := by
  have hpin_ae : ∀ᵐ γ ∂configPoissonMeasure lam m, IsPinpointed γ := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff (measurableSet_isPinpointed d)).mpr
      (configPoissonMeasure_isPinpointed_eq_one lam m)
  have hvel_lt : (∫⁻ v : PuncturedEuclidean d, (‖v.val‖₊ : ℝ≥0∞) ∂lam) < ⊤ := by
    simpa [hasFiniteIntegral_iff_eNorm, eNorm_norm, eNorm_eq_nnNorm] using hvel.hasFiniteIntegral
  have hball_ae : ∀ k : ℕ, ∀ᵐ γ ∂configPoissonMeasure lam m,
      localVelFunctional (Metric.closedBall 0 k) γ < ⊤ := fun k ↦ by
    have hlt : ∫⁻ γ, localVelFunctional (Metric.closedBall 0 k) γ
        ∂configPoissonMeasure lam m < ⊤ := by
      rw [lintegral_localVelFunctional_configPoissonMeasure lam m measurableSet_closedBall]
      exact ENNReal.mul_lt_top hvel_lt (isCompact_closedBall 0 k).measure_lt_top
    exact ae_lt_top (measurable_localVelFunctional measurableSet_closedBall) hlt.ne
  have hae : ∀ᵐ γ ∂configPoissonMeasure lam m, IsPlatoConfig γ := by
    filter_upwards [hpin_ae, ae_all_iff.mpr hball_ae] with γ hpin hV
    exact isPlatoConfig_iff_closedBall.mpr ⟨hpin, hV⟩
  exact (prob_compl_eq_zero_iff (measurableSet_isPlatoConfig d)).mp (ae_iff.mp hae)

/-- The canonical inclusion `PlatoSpace.toConfig : Π → Γ` is a measurable embedding. -/
theorem PlatoSpace.measurableEmbedding_toConfig (d : ℕ) :
    MeasurableEmbedding (PlatoSpace.toConfig (d := d)) := by
  refine ⟨PlatoSpace.toConfig_injective, PlatoSpace.measurable_toConfig, fun s hs ↦ ?_⟩
  rw [PlatoSpace.borel_eq_comap_toConfig] at hs; rcases hs with ⟨t, ht, rfl⟩
  have hrange : range (PlatoSpace.toConfig (d := d)) = {γ : ConfigSpace d | IsPlatoConfig γ} := by
    ext γ; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.isPlato, fun h ↦ ⟨⟨γ, h⟩, rfl⟩⟩
  rw [image_preimage_eq_inter_range, hrange]; exact ht.inter (measurableSet_isPlatoConfig d)

/-- The **Poisson measure** `π_σ` restricted to the Plato space `Π(ℝ^d_0 × ℝ^d)`. -/
def platoPoissonMeasure {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite lam] [SigmaFinite m] :
    Measure (PlatoSpace d) := (configPoissonMeasure lam m).comap PlatoSpace.toConfig
/-- Defining equation for `platoPoissonMeasure`. -/
theorem platoPoissonMeasure_def {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite lam] [SigmaFinite m] :
    platoPoissonMeasure lam m = (configPoissonMeasure lam m).comap PlatoSpace.toConfig := (rfl)
/-- Windowed Poisson measure `π_σ^Λ` on `PlatoSpace d`. -/
def platoWindowPoissonMeasure {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite lam] [SigmaFinite m]
    (Λ : Set (PhaseSpace d)) : Measure (PlatoSpace d) :=
  (platoPoissonMeasure lam m).map (PlatoSpace.window Λ)
/-- Defining equation for `platoWindowPoissonMeasure`. -/
theorem platoWindowPoissonMeasure_def {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite lam] [SigmaFinite m]
    (Λ : Set (PhaseSpace d)) :
    platoWindowPoissonMeasure lam m Λ = (platoPoissonMeasure lam m).map (PlatoSpace.window Λ) :=
  (rfl)

/-- Pushing `platoPoissonMeasure lam m` forward along `toConfig` recovers `configPoissonMeasure`. -/
theorem map_toConfig_platoPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam) :
    (platoPoissonMeasure lam m).map PlatoSpace.toConfig = configPoissonMeasure lam m := by
  rw [platoPoissonMeasure_def, (PlatoSpace.measurableEmbedding_toConfig d).map_comap]
  have hae : ∀ᵐ γ ∂configPoissonMeasure lam m, γ ∈ range (PlatoSpace.toConfig (d := d)) := by
    have hrange : range (PlatoSpace.toConfig (d := d)) =
        {γ : ConfigSpace d | IsPlatoConfig γ} := by
      ext γ; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.isPlato, fun h ↦ ⟨⟨γ, h⟩, rfl⟩⟩
    rw [hrange, ae_iff]; exact (prob_compl_eq_zero_iff (measurableSet_isPlatoConfig d)).mpr
      (configPoissonMeasure_isPlatoConfig_eq_one lam m hvel)
  exact Measure.restrict_eq_self_of_ae_mem hae
/-- Under `∫ |v| λ(dv) < ∞`, `platoPoissonMeasure lam m` is a probability measure on `Π`. -/
theorem isProbabilityMeasure_platoPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam) :
    IsProbabilityMeasure (platoPoissonMeasure lam m) := by
  have hmap := congrArg (fun μ : Measure (ConfigSpace d) ↦ μ univ)
    (map_toConfig_platoPoissonMeasure lam m hvel)
  rw [Measure.map_apply PlatoSpace.measurable_toConfig MeasurableSet.univ, preimage_univ] at hmap
  exact ⟨hmap.trans measure_univ⟩
/-- Pushing `platoWindowPoissonMeasure lam m Λ` forward along `PlatoSpace.toConfig` recovers
`configWindowPoissonMeasure lam m Λ` for every Borel set `Λ`. -/
theorem map_toConfig_platoWindowPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    {Λ : Set (PhaseSpace d)} (hΛ : MeasurableSet Λ) :
    (platoWindowPoissonMeasure lam m Λ).map PlatoSpace.toConfig =
      configWindowPoissonMeasure lam m Λ := by
  rw [platoWindowPoissonMeasure_def,
    Measure.map_map PlatoSpace.measurable_toConfig (PlatoSpace.measurable_window hΛ),
    show PlatoSpace.toConfig ∘ PlatoSpace.window Λ = PointConfig.window Λ ∘ PlatoSpace.toConfig
      from funext fun γ ↦ PlatoSpace.toConfig_window Λ γ,
    ← Measure.map_map (measurable_window_of_measurableSet hΛ) PlatoSpace.measurable_toConfig,
    map_toConfig_platoPoissonMeasure lam m hvel, configWindowPoissonMeasure_def,
    windowPoissonConfigMeasure_of_measurableSet 1 (intensityMeasure lam m) hΛ,
    configPoissonMeasure_def]

/-- The **reflected Poisson measure** `μ_λ = π_σ ∘ ℛ⁻¹` on the cone `𝕂(ℝ^d)`. -/
def conePoissonMeasure {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite lam] [SigmaFinite m] :
    Measure (DiscreteRadonCone d) := (platoPoissonMeasure lam m).map reflectToCone
/-- Defining equation for `conePoissonMeasure`. -/
theorem conePoissonMeasure_def {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite lam] [SigmaFinite m] :
    conePoissonMeasure lam m = (platoPoissonMeasure lam m).map reflectToCone := (rfl)
/-- Under `∫ |v| λ(dv) < ∞`, `conePoissonMeasure lam m` is a probability measure on `𝕂(ℝ^d)`. -/
theorem isProbabilityMeasure_conePoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam) :
    IsProbabilityMeasure (conePoissonMeasure lam m) := by
  have := isProbabilityMeasure_platoPoissonMeasure lam m hvel; refine ⟨?_⟩
  rw [conePoissonMeasure_def, Measure.map_apply measurable_reflectToCone MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- Velocity Laplace factor `Φ_λ^h(r) = exp(∫_{ℝ^d_0} (exp(r ⟨h, v⟩) - 1) λ(dv))`. -/
def velocityLaplaceFactor {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (h : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  Real.exp (∫ v, (Real.exp (r * inner ℝ h v.val) - 1) ∂lam)
/-- Defining equation for `velocityLaplaceFactor`. -/
theorem velocityLaplaceFactor_def {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (h : EuclideanSpace ℝ (Fin d)) (r : ℝ) : velocityLaplaceFactor lam h r =
    Real.exp (∫ v, (Real.exp (r * inner ℝ h v.val) - 1) ∂lam) := (rfl)
/-- `velocityLaplaceFactor lam h 0 = 1`. -/
@[simp] theorem velocityLaplaceFactor_zero {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (h : EuclideanSpace ℝ (Fin d)) : velocityLaplaceFactor lam h 0 = 1 := by
  simp [velocityLaplaceFactor_def]
/-- `velocityLaplaceFactor lam h r` is strictly positive for all `r ∈ ℝ`. -/
theorem velocityLaplaceFactor_pos {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (h : EuclideanSpace ℝ (Fin d)) (r : ℝ) : 0 < velocityLaplaceFactor lam h r := Real.exp_pos _
/-- `Real.log (velocityLaplaceFactor lam h r)` recovers `∫_{ℝ^d_0} (exp(r ⟨h, v⟩) - 1) λ(dv)`. -/
@[simp] theorem log_velocityLaplaceFactor {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (h : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Real.log (velocityLaplaceFactor lam h r) =
    ∫ v, (Real.exp (r * inner ℝ h v.val) - 1) ∂lam := Real.log_exp _

private lemma pairTest_reflectToCone_eq_configPair {d : ℕ} (γ : PlatoSpace d)
    (h : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    (reflectToCone γ).pairTest h φ =
      configPair (fun p : PhaseSpace d ↦ φ p.2 * inner ℝ h p.1.val) γ.toConfig := by
  rw [DiscreteRadonCone.pairTest_reflectToCone, configPair_def]
  exact (Equiv.subtypeEquivRight fun _ ↦ by rw [γ.pts_def]).tsum_eq
    (fun p : γ.toConfig.pts ↦ φ p.1.2 * inner ℝ h p.1.1.val)
private lemma exp_pairTest_conePoissonMeasure_aux {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (h : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ))
    (hexp : Integrable (fun p : PhaseSpace d ↦ Real.exp (φ p.2 * inner ℝ h p.1.val) - 1)
      (intensityMeasure lam m)) :
    Integrable (fun η : DiscreteRadonCone d ↦ Real.exp (η.pairTest h φ))
        (conePoissonMeasure lam m) ∧
      ∫ η, Real.exp (η.pairTest h φ) ∂conePoissonMeasure lam m =
        Real.exp (∫ p, (Real.exp (φ p.2 * inner ℝ h p.1.val) - 1) ∂intensityMeasure lam m) := by
  let g : PhaseSpace d → ℝ := fun p ↦ φ p.2 * inner ℝ h p.1.val
  have hg : Measurable g := ((φ.continuous.comp continuous_snd).mul
    (continuous_const.inner (PuncturedEuclidean.continuous_val.comp continuous_fst))).measurable
  obtain ⟨hcfg_int, hcfg_eq⟩ := exp_configPair_configPoissonMeasure_of_integrable lam m hg hexp
  have hm_cone : Measurable fun η : DiscreteRadonCone d ↦ Real.exp (η.pairTest h φ) :=
    Real.continuous_exp.measurable.comp (DiscreteRadonCone.measurable_pairTest h φ)
  have hm_cfg : AEStronglyMeasurable (fun γ : ConfigSpace d ↦ Real.exp (configPair g γ))
      ((platoPoissonMeasure lam m).map PlatoSpace.toConfig) := by
    rw [map_toConfig_platoPoissonMeasure lam m hvel]; exact hcfg_int.aestronglyMeasurable
  have heq : (fun γ : PlatoSpace d ↦ Real.exp ((reflectToCone γ).pairTest h φ)) =
      fun γ ↦ Real.exp (configPair g γ.toConfig) :=
    funext fun γ ↦ by rw [pairTest_reflectToCone_eq_configPair]
  refine ⟨?_, ?_⟩
  · rw [← map_toConfig_platoPoissonMeasure lam m hvel] at hcfg_int
    have hplato_int := ((integrable_map_measure hm_cfg
      PlatoSpace.measurable_toConfig.aemeasurable).mp hcfg_int).congr
      (Filter.Eventually.of_forall fun γ ↦ (congrFun heq γ).symm)
    rw [conePoissonMeasure_def]
    exact (integrable_map_measure hm_cone.aestronglyMeasurable
      measurable_reflectToCone.aemeasurable).mpr hplato_int
  · rw [conePoissonMeasure_def,
      integral_map measurable_reflectToCone.aemeasurable hm_cone.aestronglyMeasurable,
      heq, ← integral_map PlatoSpace.measurable_toConfig.aemeasurable hm_cfg,
      map_toConfig_platoPoissonMeasure lam m hvel, hcfg_eq]

/-- Exponential integrability of `L_{h, φ}(η) = ⟨h ⊗ φ, η⟩` under `conePoissonMeasure lam m`. -/
theorem integrable_exp_pairTest_conePoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (h : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ))
    (hexp : Integrable (fun p : PhaseSpace d ↦ Real.exp (φ p.2 * inner ℝ h p.1.val) - 1)
      (intensityMeasure lam m)) :
    Integrable (fun η : DiscreteRadonCone d ↦ Real.exp (η.pairTest h φ))
      (conePoissonMeasure lam m) :=
  (exp_pairTest_conePoissonMeasure_aux lam m hvel h φ hexp).1
/-- **Laplace transform of `μ_λ` on `𝕂(ℝ^d)`** (phase-space integral form):
`∫_𝕂 exp(⟨h ⊗ φ, η⟩) μ_λ(dη) = exp(∫_{ℝ^d_0 × ℝ^d} (exp(φ(x) ⟨h, v⟩) - 1) λ(dv) m(dx))`. -/
theorem integral_exp_pairTest_conePoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (h : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ))
    (hexp : Integrable (fun p : PhaseSpace d ↦ Real.exp (φ p.2 * inner ℝ h p.1.val) - 1)
      (intensityMeasure lam m)) :
    ∫ η, Real.exp (η.pairTest h φ) ∂conePoissonMeasure lam m =
      Real.exp (∫ p, (Real.exp (φ p.2 * inner ℝ h p.1.val) - 1) ∂intensityMeasure lam m) :=
  (exp_pairTest_conePoissonMeasure_aux lam m hvel h φ hexp).2
/-- **Laplace transform of `μ_λ` on `𝕂(ℝ^d)`** (`Φ_λ^h` representation):
`∫_𝕂 exp(⟨h ⊗ φ, η⟩) μ_λ(dη) = exp(∫_{ℝ^d} log(Φ_λ^h(φ(x))) m(dx))`. -/
theorem integral_exp_pairTest_conePoissonMeasure_eq_velocityLaplaceFactor {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (h : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ))
    (hexp : Integrable (fun p : PhaseSpace d ↦ Real.exp (φ p.2 * inner ℝ h p.1.val) - 1)
      (intensityMeasure lam m)) :
    ∫ η, Real.exp (η.pairTest h φ) ∂conePoissonMeasure lam m =
      Real.exp (∫ x, Real.log (velocityLaplaceFactor lam h (φ x)) ∂m) := by
  rw [integral_exp_pairTest_conePoissonMeasure lam m hvel h φ hexp, intensityMeasure_def,
    integral_prod_symm _ hexp]
  simp_rw [log_velocityLaplaceFactor]
/-- Unconditional specialization of the Laplace transform of `μ_{λ_{α, β}}` to `λ_{α, β}`
(`α < d + 1`, `β > 1`, including the singular Maxwellian `α = d, β = 2`). -/
theorem integral_exp_pairTest_conePoissonMeasure_singularVelocityMeasure {d : ℕ} (hd : 0 < d)
    {α β : ℝ} (hα : α < d + 1) (hβ : 1 < β) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (h : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∫ η, Real.exp (η.pairTest h φ) ∂conePoissonMeasure (singularVelocityMeasure d α β) m =
      Real.exp
        (∫ x, Real.log (velocityLaplaceFactor (singularVelocityMeasure d α β) h (φ x)) ∂m) :=
  integral_exp_pairTest_conePoissonMeasure_eq_velocityLaplaceFactor
    (singularVelocityMeasure d α β) m
    (integrable_norm_singularVelocityMeasure hd hα (zero_lt_one.trans hβ)) h φ
    (integrable_exp_inner_sub_one_singularVelocityMeasure hd hα hβ m h φ)

end PlatoAndConePoisson

end Papers.arxiv_2212_11902
