module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oriane Blondel, "A note on the antisymmetry
   in the speed of a random walk in reversible dynamic random environment", arXiv:2210.10427,
   https://arxiv.org/abs/2210.10427, DOI: https://doi.org/10.1214/23-ecp514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.ArrivalTimeChange
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2210_10427.ContinuousAntisymmetry
public import Papers.arxiv_2210_10427.PoissonRefreshEnv
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2210_10427.DiscreteWitness
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Continuous-Time Witness Weak LLN via Exponential Covariance Decay

This module establishes the weak law of large numbers `X^{0,c}_t / t → c` (for `c ∈ [-1/2, 1/2]`)
for the continuous-time `c`-random walk in the Poisson-refreshed `Bernoulli(3/4)` dynamic
environment, proving exponential covariance decay between jump steps via conditioning on the clock
processes and Chebyshev's inequality.

## Main declarations

- `Papers.«arxiv-2210.10427».isPoissonRandomMeasure_nnrealExp_pi`,
  `Papers.«arxiv-2210.10427».hasLaw_nnrealExp_coord`: canonical unit-rate exponential infinite
  product clock law and Poisson point process verification.
- `Papers.«arxiv-2210.10427».tendstoInMeasure_contWalk_witness`: weak LLN with asymptotic speed `c`
  for the Poisson-refreshed `Bernoulli(3/4)` continuous walk.

## Source correspondence

- `antisymmetry.tex`:
  - Theorem 1 continuous setting (L90–L102): weak LLN input used for joint non-vacuity
    (`tendstoInMeasure_contWalk_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2210_10427

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped Topology ENNReal NNReal

section ContinuousWitnessSpeed

private lemma measurable_renewalCountNat_occTime (k : ℕ) :
    Measurable fun w : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦
      renewalCountNat (fun j v ↦ v j)
        (poissonOccTime (fun v ↦ renewalArrivalMeasure (fun j v' ↦ v' j) v) k w.2) w.1 := by
  let M₀ : (ℕ → ℝ≥0) → Measure ℝ≥0 := renewalArrivalMeasure fun j v ↦ v j
  let T : (ℕ → ℝ≥0) → ℝ≥0 := fun w₂ ↦ poissonOccTime M₀ k w₂
  have hM₀ : Measurable M₀ := measurable_renewalArrivalMeasure fun j ↦ measurable_pi_apply j
  have hT : Measurable T := measurable_poissonOccTime hM₀ k
  let NonExpl : Set (ℕ → ℝ≥0) :=
    {w₁ | Tendsto (fun n ↦ arrival (fun j v ↦ v j) n w₁) atTop atTop}
  have hNonExpl : MeasurableSet NonExpl :=
    measurableSet_tendsto atTop (measurable_arrival fun j ↦ measurable_pi_apply j)
  refine measurable_to_countable' fun n ↦ ?_
  have harr : ∀ m : ℕ, Measurable fun w : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦
      arrival (fun j v ↦ v j) m w.1 := fun m ↦
    (measurable_arrival (fun j ↦ measurable_pi_apply j) m).comp measurable_fst
  have hT_w : Measurable fun w : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦ T w.2 := hT.comp measurable_snd
  have hbetween : MeasurableSet {w : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) |
      arrival (fun j v ↦ v j) n w.1 ≤ T w.2 ∧
      T w.2 < arrival (fun j v ↦ v j) (n + 1) w.1} :=
    (measurableSet_le (harr n) hT_w).inter (measurableSet_lt hT_w (harr (n + 1)))
  cases n with
  | zero =>
    have hpre : (fun w : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦
          renewalCountNat (fun j v ↦ v j) (T w.2) w.1) ⁻¹' {0} =
        ((NonExplᶜ : Set (ℕ → ℝ≥0)) ×ˢ Set.univ) ∪
          ((NonExpl ×ˢ Set.univ) ∩ {w | arrival (fun j v ↦ v j) 0 w.1 ≤ T w.2 ∧
            T w.2 < arrival (fun j v ↦ v j) 1 w.1}) := by
      ext ⟨w₁, w₂⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_prod,
        Set.mem_compl_iff, Set.mem_univ, and_true, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases h : w₁ ∈ NonExpl
      · simp [h, renewalCountNat_eq_iff h]
      · simp [h, renewalCountNat_eq_zero_of_not_tendsto _ h]
    rw [hpre]
    exact (hNonExpl.compl.prod MeasurableSet.univ).union
      ((hNonExpl.prod MeasurableSet.univ).inter hbetween)
  | succ m =>
    have hpre : (fun w : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦
          renewalCountNat (fun j v ↦ v j) (T w.2) w.1) ⁻¹' {m + 1} =
        (NonExpl ×ˢ Set.univ) ∩ {w | arrival (fun j v ↦ v j) (m + 1) w.1 ≤ T w.2 ∧
          T w.2 < arrival (fun j v ↦ v j) (m + 2) w.1} := by
      ext ⟨w₁, w₂⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_univ, and_true, Set.mem_ofPred_eq]
      by_cases h : w₁ ∈ NonExpl
      · simp [h, renewalCountNat_eq_iff h]
      · simp [h, renewalCountNat_eq_zero_of_not_tendsto _ h]
    rw [hpre]
    exact (hNonExpl.prod MeasurableSet.univ).inter hbetween

/-- The canonical renewal point process built from i.i.d. `nnrealExpMeasure 1` interarrivals is a
unit-rate Poisson random measure on `ℝ≥0`. -/
theorem isPoissonRandomMeasure_nnrealExp_pi :
    let Q_w : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
    IsPoissonRandomMeasure Q_w (renewalArrivalMeasure fun j (v : ℕ → ℝ≥0) ↦ v j) nnvolume := by
  intro Q_w
  have : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hP1 : IsPoissonRandomMeasure Q_w (renewalArrivalMeasure fun j (v : ℕ → ℝ≥0) ↦ v j)
      (ENNReal.ofReal 1 • nnvolume) := by
    refine isPoissonRandomMeasure_renewalArrivalMeasure zero_lt_one
      (fun j ↦ measurable_pi_apply j) (iIndepFun_eval_infinitePi _) fun j ↦ ?_
    refine ⟨measurable_coe_nnreal_real.comp_aemeasurable (measurable_pi_apply j).aemeasurable, ?_⟩
    have hcomp : (fun w : ℕ → ℝ≥0 ↦ (w j : ℝ)) = NNReal.toReal ∘ fun w : ℕ → ℝ≥0 ↦ w j := rfl
    rw [hcomp, ← Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply j),
      Measure.infinitePi_map_eval, nnrealExpMeasure_def,
      Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_pos_expMeasure (1 : ℝ)] with x hx
    exact Real.coe_toNNReal x hx.le
  simpa using hP1

/-- Each coordinate `(w : ℕ → ℝ≥0) ↦ (w k : ℝ)` under `infinitePi (nnrealExpMeasure 1)` has the
exponential law `expMeasure 1`. -/
theorem hasLaw_nnrealExp_coord (k : ℕ) :
    let Q_w : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
    HasLaw (fun w : ℕ → ℝ≥0 ↦ (w k : ℝ)) (expMeasure (1 : ℝ)) Q_w := by
  intro Q_w
  have : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  refine ⟨(measurable_coe_nnreal_real.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
  have hcomp : (fun w : ℕ → ℝ≥0 ↦ (w k : ℝ)) = NNReal.toReal ∘ fun w : ℕ → ℝ≥0 ↦ w k := rfl
  rw [hcomp, ← Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply k),
    Measure.infinitePi_map_eval, nnrealExpMeasure_def,
    Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_pos_expMeasure (1 : ℝ)] with x hx
  exact Real.coe_toNNReal x hx.le

private lemma integral_exp_neg_Ico_nnrealExp {i j : ℕ} (hij : i < j) :
    ∫ w₂ : ℕ → ℝ≥0,
      Real.exp (-∑ k ∈ Finset.Ico (i + 1) (j + 1), (w₂ k : ℝ))
      ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1) =
    (1 / 2 : ℝ) ^ (j - i) := by
  let Q_w : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  have : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have : IsProbabilityMeasure Q_w := inferInstance
  let f_k (k : Finset.Ico (i + 1) (j + 1)) (w₂ : ℕ → ℝ≥0) : ℝ := Real.exp (-(w₂ k.1 : ℝ))
  have hprod_eq : (fun w₂ : ℕ → ℝ≥0 ↦
      Real.exp (-∑ k ∈ Finset.Ico (i + 1) (j + 1), (w₂ k : ℝ))) =
      fun w₂ ↦ ∏ k : Finset.Ico (i + 1) (j + 1), f_k k w₂ := by
    ext w₂
    simp only [f_k, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact (Finset.prod_coe_sort (Finset.Ico (i + 1) (j + 1))
      fun k ↦ Real.exp (-(w₂ k : ℝ))).symm
  have hind_exp : iIndepFun f_k Q_w := by
    let base : Finset.Ico (i + 1) (j + 1) → (ℕ → ℝ≥0) → ℝ≥0 := fun k w₂ ↦ w₂ k.1
    have hbase : iIndepFun base Q_w :=
      (iIndepFun_eval_infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1).precomp Subtype.val_injective
    have hcomp_fk : f_k = fun k w₂ ↦ (fun x : ℝ≥0 ↦ Real.exp (-(x : ℝ))) (base k w₂) := rfl
    rw [hcomp_fk]
    exact hbase.comp (fun _ (x : ℝ≥0) ↦ Real.exp (-(x : ℝ)))
      (fun _ ↦ by fun_prop)
  have hm_fk : ∀ k : Finset.Ico (i + 1) (j + 1), AEStronglyMeasurable (f_k k) Q_w := fun k ↦
    (measurable_coe_nnreal_real.comp (measurable_pi_apply k.1)).neg.exp.aestronglyMeasurable
  rw [hprod_eq, hind_exp.integral_fun_prod_eq_prod_integral hm_fk]
  have hterm_exp (k : Finset.Ico (i + 1) (j + 1)) :
      ∫ w₂, f_k k w₂ ∂Q_w = (1 / 2 : ℝ) := by
    have hlaw_k := hasLaw_nnrealExp_coord k.1
    dsimp only at hlaw_k
    have hmgf := mgf_id_expMeasure (r := 1) zero_lt_one (t := -1) (by norm_num)
    have h1 : mgf id (expMeasure 1) (-1) = 1 / 2 := by rw [hmgf]; norm_num
    rw [mgf] at h1
    have h_int : ∫ x : ℝ, Real.exp ((-1 : ℝ) * x) ∂expMeasure 1 =
        ∫ w₂ : ℕ → ℝ≥0, Real.exp ((-1 : ℝ) * (w₂ k.1 : ℝ)) ∂Q_w := by
      rw [← hlaw_k.map_eq, integral_map hlaw_k.aemeasurable (by fun_prop)]
    have hf_eq : f_k k = fun w₂ ↦ Real.exp ((-1 : ℝ) * (w₂ k.1 : ℝ)) := by
      ext w₂; simp [f_k]
    rw [hf_eq, ← h_int]
    simpa only [id_eq] using h1
  simp only [hterm_exp, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Nat.card_Ico,
    show j + 1 - (i + 1) = j - i by omega]

private lemma slice_prob_renewalCountNat_occTime_eq {i j : ℕ} (hij : i < j) (w₂ : ℕ → ℝ≥0) :
    (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1)
      {w₁ : ℕ → ℝ≥0 |
        renewalCountNat (fun k v ↦ v k)
            (poissonOccTime (renewalArrivalMeasure fun k v ↦ v k) i w₂) w₁ =
          renewalCountNat (fun k v ↦ v k)
            (poissonOccTime (renewalArrivalMeasure fun k v ↦ v k) j w₂) w₁} =
    ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.Ico (i + 1) (j + 1), (w₂ k : ℝ))) := by
  let Q_w : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  let M₀ : (ℕ → ℝ≥0) → Measure ℝ≥0 := renewalArrivalMeasure fun k v ↦ v k
  have : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have : IsProbabilityMeasure Q_w := inferInstance
  have hM_prm_Q : IsPoissonRandomMeasure Q_w M₀ nnvolume := isPoissonRandomMeasure_nnrealExp_pi
  have hae_w1 : ∀ᵐ w₁ ∂Q_w, ∀ t : ℝ≥0,
      M₀ w₁ (Set.Ioc 0 t) = (renewalCountNat (fun l v ↦ v l) t w₁ : ℝ≥0∞) :=
    ae_renewalArrivalMeasure_Ioc_eq_of_expMeasure (r := (1 : ℝ≥0))
      (iIndepFun_eval_infinitePi _)
      (fun k ↦ by simpa [NNReal.coe_one] using hasLaw_nnrealExp_coord k)
  let t₁ : ℝ≥0 := poissonOccTime M₀ i w₂
  let t₂ : ℝ≥0 := poissonOccTime M₀ j w₂
  have ht₁_eq : t₁ = arrival (fun k v ↦ v k) (i + 1) w₂ := by
    simp [t₁, poissonOccTime_def, M₀]
  have ht₂_eq : t₂ = arrival (fun k v ↦ v k) (j + 1) w₂ := by
    simp [t₂, poissonOccTime_def, M₀]
  have ht_le : t₁ ≤ t₂ := by
    rw [ht₁_eq, ht₂_eq]
    exact monotone_arrival (fun k v ↦ v k) w₂ (Nat.succ_le_succ hij.le)
  have hdiff_eq : (t₂ : ℝ) - (t₁ : ℝ) = ∑ k ∈ Finset.Ico (i + 1) (j + 1), (w₂ k : ℝ) := by
    rw [ht₁_eq, ht₂_eq]
    simp only [arrival_def]
    push_cast
    have hsub : Finset.range (i + 1) ⊆ Finset.range (j + 1) :=
      Finset.range_mono (Nat.succ_le_succ hij.le)
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    congr 1
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
    omega
  have hae_w1_eq :
      {w₁ : ℕ → ℝ≥0 |
        renewalCountNat (fun k v ↦ v k) t₁ w₁ = renewalCountNat (fun k v ↦ v k) t₂ w₁} =ᵐ[Q_w]
      {w₁ | M₀ w₁ (Set.Ioc t₁ t₂) = 0} := by
    filter_upwards [hae_w1] with w₁ hw₁
    have hi_eq : (renewalCountNat (fun k v ↦ v k) t₁ w₁ : ℝ≥0∞) = M₀ w₁ (Set.Ioc 0 t₁) :=
      (hw₁ t₁).symm
    have hj_eq : (renewalCountNat (fun k v ↦ v k) t₂ w₁ : ℝ≥0∞) = M₀ w₁ (Set.Ioc 0 t₂) :=
      (hw₁ t₂).symm
    have hfin1 : M₀ w₁ (Set.Ioc 0 t₁) ≠ ∞ := by rw [← hi_eq]; exact ENNReal.natCast_ne_top _
    have hunion : Set.Ioc 0 t₁ ∪ Set.Ioc t₁ t₂ = Set.Ioc 0 t₂ :=
      Set.Ioc_union_Ioc_eq_Ioc bot_le ht_le
    have hdisj : Disjoint (Set.Ioc 0 t₁) (Set.Ioc t₁ t₂) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h2.1 h1.2
    have hadd : M₀ w₁ (Set.Ioc 0 t₂) = M₀ w₁ (Set.Ioc 0 t₁) + M₀ w₁ (Set.Ioc t₁ t₂) := by
      rw [← hunion, measure_union hdisj measurableSet_Ioc]
    refine ⟨fun h ↦ ?_, fun h0 ↦ ?_⟩
    · have h' : M₀ w₁ (Set.Ioc 0 t₁) + 0 = M₀ w₁ (Set.Ioc 0 t₁) + M₀ w₁ (Set.Ioc t₁ t₂) := by
        rw [add_zero, ← hadd, ← hi_eq, ← hj_eq, h]
      exact (ENNReal.add_right_inj hfin1).mp h'.symm
    · have h' : M₀ w₁ (Set.Ioc 0 t₁) = M₀ w₁ (Set.Ioc 0 t₂) := by rw [hadd, h0, add_zero]
      rw [← hi_eq, ← hj_eq] at h'
      exact Nat.cast_injective h'
  change Q_w {w₁ : ℕ → ℝ≥0 |
      renewalCountNat (fun k v ↦ v k) t₁ w₁ = renewalCountNat (fun k v ↦ v k) t₂ w₁} = _
  rw [measure_congr hae_w1_eq]
  have hhas := hM_prm_Q.hasLaw (A := Set.Ioc t₁ t₂) measurableSet_Ioc
    (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
  have hm_ioc : Measurable (fun w₁ : ℕ → ℝ≥0 ↦ M₀ w₁ (Set.Ioc t₁ t₂)) :=
    (Measure.measurable_coe measurableSet_Ioc).comp
      (measurable_renewalArrivalMeasure fun k ↦ measurable_pi_apply k)
  have h0 : Q_w {w₁ | M₀ w₁ (Set.Ioc t₁ t₂) = 0} =
      poissonMeasure (nnvolume (Set.Ioc t₁ t₂)).toNNReal {0} := by
    have hpre : {w₁ | M₀ w₁ (Set.Ioc t₁ t₂) = 0} =
        (fun w₁ ↦ M₀ w₁ (Set.Ioc t₁ t₂)) ⁻¹' {0} := rfl
    rw [hpre, ← Measure.map_apply hm_ioc (measurableSet_singleton 0), hhas.map_eq,
      Measure.map_apply (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞))
        (measurableSet_singleton 0)]
    congr 1; ext n; simp
  rw [h0, nnvolume_Ioc, ENNReal.toNNReal_coe, poissonMeasure_singleton, pow_zero, mul_one,
    Nat.factorial_zero, Nat.cast_one, div_one, NNReal.coe_sub ht_le, hdiff_eq]

private lemma prob_renewalCountNat_occTime_eq {i j : ℕ} (hij : i < j) :
    let Q_w : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
    let P_c : Measure ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) := Q_w.prod Q_w
    let M₀ : (ℕ → ℝ≥0) → Measure ℝ≥0 := renewalArrivalMeasure fun k v ↦ v k
    P_c.real {w : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) |
        renewalCountNat (fun k v ↦ v k) (poissonOccTime M₀ i w.2) w.1 =
          renewalCountNat (fun k v ↦ v k) (poissonOccTime M₀ j w.2) w.1} ≤
      (1 / 2 : ℝ) ^ (j - i) := by
  intro Q_w P_c M₀
  have : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have : IsProbabilityMeasure Q_w := inferInstance
  have : IsProbabilityMeasure P_c := inferInstance
  let mIdx : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) → ℕ → ℕ := fun w k ↦
    renewalCountNat (fun l v ↦ v l) (poissonOccTime M₀ k w.2) w.1
  have hmIdx_meas : ∀ k, Measurable (fun w ↦ mIdx w k) := measurable_renewalCountNat_occTime
  let E : Set ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) := {w | mIdx w i = mIdx w j}
  have hE : MeasurableSet E := measurableSet_eq_fun (hmIdx_meas i) (hmIdx_meas j)
  have hpc_eq : P_c E =
      ∫⁻ w₂ : ℕ → ℝ≥0,
        ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.Ico (i + 1) (j + 1), (w₂ k : ℝ))) ∂Q_w := by
    rw [Measure.prod_apply_symm hE]
    refine lintegral_congr fun w₂ ↦ ?_
    exact slice_prob_renewalCountNat_occTime_eq hij w₂
  have hreal_prob : P_c.real E =
      ∫ w₂ : ℕ → ℝ≥0,
        Real.exp (-∑ k ∈ Finset.Ico (i + 1) (j + 1), (w₂ k : ℝ)) ∂Q_w := by
    rw [measureReal_def, hpc_eq, ← integral_eq_lintegral_of_nonneg_ae]
    · exact Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
    · refine (Finset.measurable_sum _ fun k _ ↦
        measurable_coe_nnreal_real.comp (measurable_pi_apply k)).neg.exp.aestronglyMeasurable
  change P_c.real E ≤ _
  rw [hreal_prob]
  exact (integral_exp_neg_Ico_nnrealExp hij).le

/-- Weak law of large numbers `X^{0,c}_t / t → c` for `c ∈ [-1/2, 1/2]` on the Poisson-refreshed
`Bernoulli(3/4)` continuous-time environment. -/
theorem tendstoInMeasure_contWalk_witness (c : ℝ) (hc1 : -1 / 2 ≤ c) (hc2 : c ≤ 1 / 2) :
    let p34 : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let μ : Measure (ℤ → Bool) := (bernoulliMeasure true false p34).map (fun b (_ : ℤ) ↦ b)
    let Ω_c := (ℕ → ℝ≥0) × (ℕ → ℝ≥0)
    let Ω_z := (ℕ → ℤ → Bool) × (ℕ → unitInterval)
    let Q_w : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
    let Q_u : Measure (ℕ → unitInterval) :=
      Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)
    let P_c : Measure Ω_c := Q_w.prod Q_w
    let P_z : Measure Ω_z := (Measure.infinitePi fun _ : ℕ ↦ μ).prod Q_u
    let P : Measure (Ω_c × Ω_z) := P_c.prod P_z
    let η : ℝ≥0 → (Ω_c × Ω_z) → ℤ → Bool := fun t ω ↦ poissonRefreshEnv t (ω.1.1, ω.2.1)
    let M : (Ω_c × Ω_z) → Measure ℝ≥0 := fun ω ↦ renewalArrivalMeasure (fun k w ↦ w k) ω.1.2
    let U : ℕ → (Ω_c × Ω_z) → ℝ := fun n ω ↦ (ω.2.2 n : ℝ)
    TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ (contWalk c η U M 0 t ω : ℝ) / (t : ℝ))
      atTop (fun _ ↦ c) := by
  intro p34 μ Ω_c Ω_z Q_w Q_u P_c P_z P η M U
  let constSpin : Bool → (ℤ → Bool) := fun b _ ↦ b
  have hconstSpin_meas : Measurable constSpin := measurable_pi_iff.mpr fun _ ↦ measurable_id
  have : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have : IsProbabilityMeasure μ := ⟨by
    change (bernoulliMeasure true false p34).map constSpin Set.univ = 1
    rw [Measure.map_apply hconstSpin_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure Q_w := inferInstance
  have : IsProbabilityMeasure Q_u := inferInstance
  have : IsProbabilityMeasure P_c := inferInstance
  have : IsProbabilityMeasure P_z := inferInstance
  have : IsProbabilityMeasure P := inferInstance
  let M₀ : (ℕ → ℝ≥0) → Measure ℝ≥0 := renewalArrivalMeasure fun j v ↦ v j
  have hM₀ : Measurable M₀ := measurable_renewalArrivalMeasure fun j ↦ measurable_pi_apply j
  have hM_prm_Q : IsPoissonRandomMeasure Q_w M₀ nnvolume := isPoissonRandomMeasure_nnrealExp_pi
  have hM_meas : Measurable M := hM₀.comp (measurable_snd.comp measurable_fst)
  have hM_prm : IsPoissonRandomMeasure P M nnvolume := by
    have hid : IdentDistrib M₀ M Q_w P := ⟨hM₀.aemeasurable, hM_meas.aemeasurable, by
      have hcomp : M = M₀ ∘ (Prod.snd ∘ Prod.fst) := rfl
      have hmp : MeasurePreserving (Prod.snd ∘ Prod.fst : Ω_c × Ω_z → ℕ → ℝ≥0) P Q_w :=
        measurePreserving_snd.comp measurePreserving_fst
      rw [hcomp, ← Measure.map_map hM₀ (measurable_snd.comp measurable_fst), hmp.map_eq]⟩
    exact hM_prm_Q.of_identDistrib hM_meas hid
  rw [tendstoInMeasure_contWalk_iff_contJumpWalk c η U hM_prm 0 c]
  have hae_jump : ∀ n : ℕ,
      (fun ω ↦ (contWalkAtJump c η U M 0 n ω : ℝ) / n) =ᵐ[P]
        fun ω ↦ (contJumpWalk c η U M 0 n ω : ℝ) / n := fun n ↦ by
    filter_upwards [ae_contWalk_path_properties c η U hM_prm 0] with ω
      ⟨_, _, _, _, _, hjump, _, _, _⟩
    rw [hjump n]
  let mIdx : Ω_c → ℕ → ℕ := fun w k ↦
    renewalCountNat (fun j v ↦ v j) (poissonOccTime M₀ k w.2) w.1
  have hmIdx_meas : ∀ k, Measurable (fun w : Ω_c ↦ mIdx w k) := measurable_renewalCountNat_occTime
  let Y' : ℕ → (Ω_c × Ω_z) → ℝ := fun k ω ↦
    (discreteDir c (ω.2.1 (mIdx ω.1 k) 0) (ω.2.2 k : ℝ) : ℝ)
  have hY'_meas : ∀ k, Measurable (Y' k) := fun k ↦ by
    have hB : Measurable fun ω : Ω_c × Ω_z ↦ ω.2.1 (mIdx ω.1 k) 0 := by
      intro A hA
      have hpre : (fun ω : Ω_c × Ω_z ↦ ω.2.1 (mIdx ω.1 k) 0) ⁻¹' A =
          ⋃ m : ℕ, ((fun ω : Ω_c × Ω_z ↦ mIdx ω.1 k) ⁻¹' {m}) ∩
            ((fun ω : Ω_c × Ω_z ↦ ω.2.1 m 0) ⁻¹' A) := by
        ext ω; simp [Set.mem_iUnion]
      rw [hpre]
      exact MeasurableSet.iUnion fun m ↦
        (((hmIdx_meas k).comp measurable_fst) (measurableSet_singleton m)).inter
          (((measurable_pi_apply 0).comp ((measurable_pi_apply m).comp
            (measurable_fst.comp measurable_snd))) hA)
    have hUk : Measurable fun ω : Ω_c × Ω_z ↦ (ω.2.2 k : ℝ) :=
      measurable_subtype_coe.comp
        ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
    exact (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      ((measurable_discreteDir_uncurry c).comp (hB.prodMk hUk))
  have hY'_bd : ∀ k ω, Y' k ω ∈ Set.Icc (-1 : ℝ) 1 := fun k ω ↦ by
    rcases discreteDir_mem_pair c (ω.2.1 (mIdx ω.1 k) 0) (ω.2.2 k : ℝ) with h | h <;>
      simp [Y', h, Set.mem_Icc]
  have hY'_mem : ∀ k, MemLp (Y' k) 2 P := fun k ↦
    memLp_of_bounded (Eventually.of_forall (hY'_bd k)) (hY'_meas k).aestronglyMeasurable 2
  have hset_const : MeasurableSet {ζ : ℤ → Bool | ∀ x : ℤ, ζ x = ζ 0} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x ↦
      measurableSet_eq_fun (measurable_pi_apply x) (measurable_pi_apply 0)
  have hconst_spin : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ x : ℤ, ω.2.1 m x = ω.2.1 m 0 := by
    rw [ae_all_iff]
    intro m
    have hm1 : μ {ζ : ℤ → Bool | ∀ x : ℤ, ζ x = ζ 0} = 1 := by
      have hpre : constSpin ⁻¹' {ζ : ℤ → Bool | ∀ x : ℤ, ζ x = ζ 0} = Set.univ := by
        ext b; simp [constSpin]
      change (bernoulliMeasure true false p34).map constSpin {ζ : ℤ → Bool | ∀ x : ℤ, ζ x = ζ 0} = 1
      rw [Measure.map_apply hconstSpin_meas hset_const, hpre, measure_univ]
    have hm_set : MeasurableSet {ω : Ω_c × Ω_z | ∀ x : ℤ, ω.2.1 m x = ω.2.1 m 0} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun x ↦ measurableSet_eq_fun
        ((measurable_pi_apply x).comp ((measurable_pi_apply m).comp
          (measurable_fst.comp measurable_snd)))
        ((measurable_pi_apply 0).comp ((measurable_pi_apply m).comp
          (measurable_fst.comp measurable_snd)))
    rw [ae_iff, show {ω : Ω_c × Ω_z | ¬ ∀ x : ℤ, ω.2.1 m x = ω.2.1 m 0} =
        {ω | ∀ x : ℤ, ω.2.1 m x = ω.2.1 m 0}ᶜ by rfl,
      measure_compl hm_set (measure_ne_top _ _), measure_univ]
    have hcomp : {ω : Ω_c × Ω_z | ∀ x : ℤ, ω.2.1 m x = ω.2.1 m 0} =
        ((fun ζ : ℕ → ℤ → Bool ↦ ζ m) ∘ (Prod.fst ∘ Prod.snd)) ⁻¹'
          {ζ : ℤ → Bool | ∀ x : ℤ, ζ x = ζ 0} := rfl
    have hmp : MeasurePreserving (Prod.fst ∘ Prod.snd : Ω_c × Ω_z → ℕ → ℤ → Bool) P
        (Measure.infinitePi fun _ : ℕ ↦ μ) :=
      measurePreserving_fst.comp measurePreserving_snd
    rw [hcomp, Set.preimage_comp, ← Measure.map_apply (measurable_fst.comp measurable_snd)
        ((measurable_pi_apply m) hset_const), hmp.map_eq,
      ← Measure.map_apply (measurable_pi_apply m) hset_const, Measure.infinitePi_map_eval,
      hm1, tsub_self]
  have hae_sum : ∀ n : ℕ,
      (fun ω ↦ (∑ k ∈ Finset.range n, Y' k ω) / n) =ᵐ[P]
        fun ω ↦ (contWalkAtJump c η U M 0 n ω : ℝ) / n := by
    intro n
    filter_upwards [hconst_spin] with ω hspin
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [contWalkAtJump_succ, Int.cast_add, Y']
      congr 2
      have hcnt_eq : renewalCountNat (fun k w ↦ w.1 k) (poissonOccTime M n ω) (ω.1.1, ω.2.1) =
          mIdx ω.1 n := by
        simp only [mIdx, M, poissonOccTime_def, M₀]
        exact renewalCountNat_comp (fun j (v : ℕ → ℝ≥0) ↦ v j) Prod.fst _ (ω.1.1, ω.2.1)
      have hpos : contWalkAtJump c η U M 0 n ω =
          contWalkAtJump c (fun t ω ↦ ω.2.1 (renewalCountNat (fun k w ↦ w.1 k) t (ω.1.1, ω.2.1)))
            U M 0 n ω := rfl
      have hspin_eq : ω.2.1 (mIdx ω.1 n) (contWalkAtJump c η U M 0 n ω) = ω.2.1 (mIdx ω.1 n) 0 :=
        hspin (mIdx ω.1 n) (contWalkAtJump c η U M 0 n ω)
      simp only [η, poissonRefreshEnv_def, hcnt_eq]
      rw [← hpos, hspin_eq]
  refine TendstoInMeasure.congr_left (fun n ↦ (hae_sum n).trans (hae_jump n)) ?_
  have hz_law (m k : ℕ) :
      HasLaw (fun z : Ω_z ↦ z.1 m 0) (bernoulliMeasure true false p34) P_z ∧
      pdf.IsUniform (fun z : Ω_z ↦ (z.2 k : ℝ)) (Set.Icc (0 : ℝ) 1) P_z ∧
      IndepFun (fun z : Ω_z ↦ z.1 m 0) (fun z : Ω_z ↦ (z.2 k : ℝ)) P_z := by
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨((measurable_pi_apply 0).comp ((measurable_pi_apply m).comp
          measurable_fst)).aemeasurable, ?_⟩
      change P_z.map ((fun ζ : ℤ → Bool ↦ ζ 0) ∘ (fun z : ℕ → ℤ → Bool ↦ z m) ∘ Prod.fst) = _
      rw [← Measure.map_map (measurable_pi_apply 0)
            ((measurable_pi_apply m).comp measurable_fst),
        ← Measure.map_map (measurable_pi_apply m) measurable_fst, measurePreserving_fst.map_eq,
        Measure.infinitePi_map_eval]
      change ((bernoulliMeasure true false p34).map constSpin).map (fun ζ : ℤ → Bool ↦ ζ 0) = _
      rw [Measure.map_map (measurable_pi_apply 0) hconstSpin_meas]
      have hid : (fun ζ : ℤ → Bool ↦ ζ 0) ∘ constSpin = id := rfl
      rw [hid, Measure.map_id]
    · refine ⟨(measurable_subtype_coe.comp ((measurable_pi_apply k).comp
          measurable_snd)).aemeasurable, ?_⟩
      have hcomp : (fun z : Ω_z ↦ (z.2 k : ℝ)) =
          ((↑) : unitInterval → ℝ) ∘ (fun u : ℕ → unitInterval ↦ u k) ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map measurable_subtype_coe
          ((measurable_pi_apply k).comp measurable_snd),
        ← Measure.map_map (measurable_pi_apply k) measurable_snd, measurePreserving_snd.map_eq]
      have hcomp2 : (fun u : ℕ → unitInterval ↦ (u k : ℝ)) =
          ((↑) : unitInterval → ℝ) ∘ fun u : ℕ → unitInterval ↦ u k := rfl
      have hmp := (isUniform_unitInterval_infinitePi (ι := ℕ) k).map_eq
      rw [hcomp2, ← Measure.map_map measurable_subtype_coe (measurable_pi_apply k)] at hmp
      exact hmp
    · exact indepFun_prod
        ((measurable_pi_apply (X := fun _ : ℤ ↦ Bool) 0).comp
          (measurable_pi_apply (X := fun _ : ℕ ↦ ℤ → Bool) m))
        (measurable_subtype_coe.comp
          (measurable_pi_apply (X := fun _ : ℕ ↦ unitInterval) k))
  have hslice_int (m k : ℕ) :
      ∫ z : Ω_z, (discreteDir c (z.1 m 0) (z.2 k : ℝ) : ℝ) ∂P_z = c := by
    obtain ⟨hB, hU, hBU⟩ := hz_law m k
    have hint := integral_discreteDir_eq
      ((measurable_pi_apply 0).comp ((measurable_pi_apply m).comp measurable_fst))
      (measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_snd))
      hB hU hBU hc1 hc2
    have hp_coe : (p34 : ℝ) = 3 / 4 := rfl
    rw [hp_coe] at hint
    have hint' : ∫ z : Ω_z, (discreteDir c (z.1 m 0) (z.2 k : ℝ) : ℝ) ∂P_z =
        (4 * (3 / 4) - 2) * c := hint
    rw [hint']
    ring
  have hY'_int (k : ℕ) : ∫ ω, Y' k ω ∂P = c := by
    change ∫ ω : Ω_c × Ω_z, Y' k ω ∂(P_c.prod P_z) = c
    rw [integral_prod _ ((hY'_mem k).integrable one_le_two)]
    have hinner : ∀ w : Ω_c, ∫ z : Ω_z, Y' k (w, z) ∂P_z = c := fun w ↦ hslice_int (mIdx w k) k
    rw [integral_congr_ae (Eventually.of_forall hinner), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have hcov_bound {i j : ℕ} (hij : i < j) :
      |cov[Y' i, Y' j; P]| ≤ 4 * (1 / 2 : ℝ) ^ (j - i) := by
    rw [covariance_eq_sub (hY'_mem i) (hY'_mem j), hY'_int i, hY'_int j]
    let f : Ω_c × Ω_z → ℝ := fun ω ↦ (Y' i ω - c) * (Y' j ω - c)
    have hf_int : Integrable f P :=
      ((hY'_mem i).sub (memLp_const c)).integrable_mul ((hY'_mem j).sub (memLp_const c))
    have hcov_eq : cov[Y' i, Y' j; P] = ∫ ω, f ω ∂P := by
      have hm1 := (hY'_mem i).integrable one_le_two
      have hm2 := (hY'_mem j).integrable one_le_two
      have hsub1 : (∫ ω, f ω ∂P) = ∫ ω, (Y' i ω * Y' j ω - c * Y' j ω - Y' i ω * c + c * c) ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by simp only [f]; ring)
      have hi12 := (hY'_mem i).integrable_mul (hY'_mem j)
      have hi_c2 : Integrable (fun ω ↦ c * Y' j ω) P := hm2.const_mul c
      have hi_1c : Integrable (fun ω ↦ Y' i ω * c) P := hm1.mul_const c
      rw [hsub1,
        integral_add (f := fun ω ↦ Y' i ω * Y' j ω - c * Y' j ω - Y' i ω * c)
          (g := fun _ ↦ c * c) ((hi12.sub hi_c2).sub hi_1c) (integrable_const _),
        integral_sub (f := fun ω ↦ Y' i ω * Y' j ω - c * Y' j ω)
          (g := fun ω ↦ Y' i ω * c) (hi12.sub hi_c2) hi_1c,
        integral_sub (f := fun ω ↦ Y' i ω * Y' j ω) (g := fun ω ↦ c * Y' j ω) hi12 hi_c2,
        integral_const_mul, integral_mul_const, integral_const, probReal_univ, smul_eq_mul,
        one_mul, hY'_int i, hY'_int j,
        covariance_eq_sub (hY'_mem i) (hY'_mem j), hY'_int i, hY'_int j]
      simp only [Pi.mul_apply]
      ring
    have hfub : ∫ ω, f ω ∂P = ∫ w : Ω_c, (∫ z : Ω_z, f (w, z) ∂P_z) ∂P_c :=
      integral_prod f hf_int
    have hinner_bd : ∀ w : Ω_c,
        |∫ z : Ω_z, f (w, z) ∂P_z| ≤ if mIdx w i = mIdx w j then 4 else 0 := by
      intro w
      by_cases hm_eq : mIdx w i = mIdx w j
      · simp only [hm_eq, ↓reduceIte]
        have hbd : ∀ z : Ω_z, ‖f (w, z)‖ ≤ 4 := fun z ↦ by
          have hi := hY'_bd i (w, z)
          have hj := hY'_bd j (w, z)
          have hc_bd : |c| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          have h1 : |Y' i (w, z) - c| ≤ 2 := by
            have := abs_sub (Y' i (w, z)) c
            have ha1 : |Y' i (w, z)| ≤ 1 := abs_le.mpr hi
            linarith
          have h2 : |Y' j (w, z) - c| ≤ 2 := by
            have := abs_sub (Y' j (w, z)) c
            have ha2 : |Y' j (w, z)| ≤ 1 := abs_le.mpr hj
            linarith
          rw [Real.norm_eq_abs, abs_mul]
          calc |Y' i (w, z) - c| * |Y' j (w, z) - c| ≤ 2 * 2 :=
                mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
            _ = 4 := by norm_num
        have hnorm := norm_integral_le_of_norm_le_const (μ := P_z) (C := 4)
          (Eventually.of_forall hbd)
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hnorm
      · simp only [hm_eq, ↓reduceIte]
        have hind_z : IndepFun
            (fun z : Ω_z ↦ (discreteDir c (z.1 (mIdx w i) 0) (z.2 i : ℝ) : ℝ) - c)
            (fun z : Ω_z ↦ (discreteDir c (z.1 (mIdx w j) 0) (z.2 j : ℝ) : ℝ) - c) P_z := by
          have hind_pair : IndepFun (fun z : Ω_z ↦ (z.1 (mIdx w i) 0, (z.2 i : ℝ)))
              (fun z : Ω_z ↦ (z.1 (mIdx w j) 0, (z.2 j : ℝ))) P_z := by
            let f₁ : (ℕ → ℤ → Bool) → Bool := fun ζ ↦ ζ (mIdx w i) 0
            let g₁ : (ℕ → ℤ → Bool) → Bool := fun ζ ↦ ζ (mIdx w j) 0
            let f₂ : (ℕ → unitInterval) → ℝ := fun u ↦ (u i : ℝ)
            let g₂ : (ℕ → unitInterval) → ℝ := fun u ↦ (u j : ℝ)
            have hf₁ : Measurable f₁ := (measurable_pi_apply 0).comp (measurable_pi_apply _)
            have hg₁ : Measurable g₁ := (measurable_pi_apply 0).comp (measurable_pi_apply _)
            have hf₂ : Measurable f₂ := measurable_subtype_coe.comp (measurable_pi_apply i)
            have hg₂ : Measurable g₂ := measurable_subtype_coe.comp (measurable_pi_apply j)
            have h1 : IndepFun f₁ g₁ (Measure.infinitePi fun _ : ℕ ↦ μ) :=
              ((iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)).indepFun hm_eq).comp
                (measurable_pi_apply 0) (measurable_pi_apply 0)
            have h2 : IndepFun f₂ g₂ Q_u :=
              (iIndepFun_infinitePi (X := fun (_ : ℕ) (x : unitInterval) ↦ (x : ℝ))
                (fun _ ↦ measurable_subtype_coe)).indepFun hij.ne
            exact indepFun_prod_pair hf₁ hg₁ hf₂ hg₂ h1 h2
          let dFun : Bool × ℝ → ℝ := fun p ↦ (discreteDir c p.1 p.2 : ℝ) - c
          have hdFun : Measurable dFun :=
            ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
              (measurable_discreteDir_uncurry c)).sub measurable_const
          exact hind_pair.comp hdFun hdFun
        have hpair1 : Measurable fun z : Ω_z ↦ (z.1 (mIdx w i) 0, (z.2 i : ℝ)) :=
          ((measurable_pi_apply 0).comp ((measurable_pi_apply _).comp measurable_fst)).prodMk
            (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd))
        have hpair2 : Measurable fun z : Ω_z ↦ (z.1 (mIdx w j) 0, (z.2 j : ℝ)) :=
          ((measurable_pi_apply 0).comp ((measurable_pi_apply _).comp measurable_fst)).prodMk
            (measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd))
        have hm1_base : Measurable fun z : Ω_z ↦
            (discreteDir c (z.1 (mIdx w i) 0) (z.2 i : ℝ) : ℝ) :=
          (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
            ((measurable_discreteDir_uncurry c).comp hpair1)
        have hm2_base : Measurable fun z : Ω_z ↦
            (discreteDir c (z.1 (mIdx w j) 0) (z.2 j : ℝ) : ℝ) :=
          (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
            ((measurable_discreteDir_uncurry c).comp hpair2)
        have hm1 : Measurable fun z : Ω_z ↦
            (discreteDir c (z.1 (mIdx w i) 0) (z.2 i : ℝ) : ℝ) - c :=
          hm1_base.sub measurable_const
        have hm2 : Measurable fun z : Ω_z ↦
            (discreteDir c (z.1 (mIdx w j) 0) (z.2 j : ℝ) : ℝ) - c :=
          hm2_base.sub measurable_const
        have hint1 : ∫ z : Ω_z,
            ((discreteDir c (z.1 (mIdx w i) 0) (z.2 i : ℝ) : ℝ) - c) ∂P_z = 0 := by
          rw [integral_sub (f := fun z : Ω_z ↦ (discreteDir c (z.1 (mIdx w i) 0) (z.2 i : ℝ) : ℝ))
                (g := fun _ ↦ c) _ (integrable_const c),
              integral_const, probReal_univ, smul_eq_mul, one_mul, hslice_int (mIdx w i) i,
              sub_self]
          exact (integrable_const (1 : ℝ)).mono' hm1_base.aestronglyMeasurable
            (Eventually.of_forall fun z ↦ by
              rcases discreteDir_mem_pair c (z.1 (mIdx w i) 0) (z.2 i : ℝ) with h | h <;>
                simp [h])
        have hzero : ∫ z : Ω_z, f (w, z) ∂P_z = 0 := by
          change ∫ z : Ω_z,
              ((discreteDir c (z.1 (mIdx w i) 0) (z.2 i : ℝ) : ℝ) - c) *
                ((discreteDir c (z.1 (mIdx w j) 0) (z.2 j : ℝ) : ℝ) - c) ∂P_z = 0
          rw [hind_z.integral_fun_mul_eq_mul_integral
              hm1.aestronglyMeasurable hm2.aestronglyMeasurable, hint1, zero_mul]
        simp [hzero]
    have hmeas_c : Measurable fun w : Ω_c ↦ (if mIdx w i = mIdx w j then (4 : ℝ) else 0) :=
      Measurable.ite (measurableSet_eq_fun (hmIdx_meas i) (hmIdx_meas j)) measurable_const
        measurable_const
    have hint_c : Integrable (fun w : Ω_c ↦ (if mIdx w i = mIdx w j then (4 : ℝ) else 0)) P_c :=
      (integrable_const (4 : ℝ)).mono' hmeas_c.aestronglyMeasurable
        (Eventually.of_forall fun w ↦ by split_ifs <;> norm_num)
    have hprob_eq : P_c.real {w : Ω_c | mIdx w i = mIdx w j} ≤ (1 / 2 : ℝ) ^ (j - i) :=
      prob_renewalCountNat_occTime_eq hij
    have habs_le : |cov[Y' i, Y' j; P]| ≤ ∫ w : Ω_c,
        (if mIdx w i = mIdx w j then (4 : ℝ) else 0) ∂P_c := by
      rw [hcov_eq, hfub]
      refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg ?_ hint_c ?_)
      · exact Eventually.of_forall fun _ ↦ abs_nonneg _
      · exact Eventually.of_forall hinner_bd
    have hint_ind :
        ∫ w : Ω_c, (if mIdx w i = mIdx w j then (4 : ℝ) else 0) ∂P_c =
          4 * P_c.real {w : Ω_c | mIdx w i = mIdx w j} := by
      have heq : (fun w : Ω_c ↦ if mIdx w i = mIdx w j then (4 : ℝ) else 0) =
          ({w : Ω_c | mIdx w i = mIdx w j}).indicator (fun _ ↦ (4 : ℝ)) := by
        ext w; simp [Set.indicator]
      rw [heq, integral_indicator_const _ (measurableSet_eq_fun (hmIdx_meas i) (hmIdx_meas j)),
        smul_eq_mul, mul_comm]
    rw [hint_ind, covariance_eq_sub (hY'_mem i) (hY'_mem j), hY'_int i, hY'_int j] at habs_le
    exact habs_le.trans (mul_le_mul_of_nonneg_left hprob_eq (by norm_num))
  refine tendstoInMeasure_of_variance_bound (C := 12) (fun n _ ↦ ?_)
    (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · have hmem : MemLp (∑ k ∈ Finset.range n, Y' k) 2 P :=
      memLp_finsetSum' _ fun k _ ↦ hY'_mem k
    have heq2 : (fun ω ↦ (∑ k ∈ Finset.range n, Y' k ω) / n) =
        fun ω ↦ (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, Y' k) ω := by
      ext ω
      simp [div_eq_mul_inv, mul_comm]
    rw [heq2]
    exact hmem.const_mul ((n : ℝ)⁻¹)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [integral_div, integral_finsetSum _ fun k _ ↦ (hY'_mem k).integrable one_le_two]
    simp_rw [hY'_int, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hn_pos.ne'
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hvar_sum : Var[fun ω ↦ ∑ k ∈ Finset.range n, Y' k ω; P] ≤ 12 * (n : ℝ) := by
      rw [variance_fun_sum' fun k _ ↦ hY'_mem k]
      have hterm (k : ℕ) :
          ∑ l ∈ Finset.range n, cov[Y' k, Y' l; P] ≤ 12 := by
        calc
          ∑ l ∈ Finset.range n, cov[Y' k, Y' l; P]
              ≤ ∑ l ∈ Finset.range n, (4 * (1 / 2 : ℝ) ^ (max k l - min k l)) := by
                refine Finset.sum_le_sum fun l _ ↦ ?_
                rcases lt_trichotomy k l with hlt | rfl | hgt
                · have hmax : max k l - min k l = l - k := by omega
                  rw [hmax]
                  exact (le_abs_self _).trans (hcov_bound hlt)
                · simp only [max_self, min_self, tsub_self, pow_zero, mul_one,
                    covariance_self (hY'_mem k).aemeasurable]
                  have hbd := variance_le_sq_of_bounded (μ := P) (Eventually.of_forall (hY'_bd k))
                    (hY'_meas k).aemeasurable
                  linarith
                · have hmax : max k l - min k l = k - l := by omega
                  rw [hmax, covariance_comm]
                  exact (le_abs_self _).trans (hcov_bound hgt)
          _ = 4 * ∑ l ∈ Finset.range n, (1 / 2 : ℝ) ^ (max k l - min k l) := by
                rw [Finset.mul_sum]
          _ ≤ 4 * 3 := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                have hsplit : ∑ l ∈ Finset.range n, (1 / 2 : ℝ) ^ (max k l - min k l) ≤
                    (1 : ℝ) + ∑ l ∈ (Finset.range n).filter (· < k), (1 / 2 : ℝ) ^ (k - l) +
                      ∑ l ∈ (Finset.range n).filter (k < ·), (1 / 2 : ℝ) ^ (l - k) := by
                  have hsub1 : Finset.range n ⊆
                      insert k ((Finset.range n).filter (· < k) ∪
                        (Finset.range n).filter (k < ·)) := by
                    intro l hl
                    rcases lt_trichotomy l k with h1 | rfl | h2
                    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                        (Finset.mem_filter.mpr ⟨hl, h1⟩))
                    · exact Finset.mem_insert_self _ _
                    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                        (Finset.mem_filter.mpr ⟨hl, h2⟩))
                  have hnot : k ∉ (Finset.range n).filter (· < k) ∪
                      (Finset.range n).filter (k < ·) := by
                    simp
                  calc
                    ∑ l ∈ Finset.range n, (1 / 2 : ℝ) ^ (max k l - min k l)
                        ≤ ∑ l ∈ insert k ((Finset.range n).filter (· < k) ∪
                            (Finset.range n).filter (k < ·)),
                            (1 / 2 : ℝ) ^ (max k l - min k l) :=
                          Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ by positivity
                    _ = (1 / 2 : ℝ) ^ (max k k - min k k) +
                          (∑ l ∈ (Finset.range n).filter (· < k),
                              (1 / 2 : ℝ) ^ (max k l - min k l) +
                            ∑ l ∈ (Finset.range n).filter (k < ·),
                              (1 / 2 : ℝ) ^ (max k l - min k l)) := by
                          rw [Finset.sum_insert hnot, Finset.sum_union
                            (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
                    _ = (1 : ℝ) + ∑ l ∈ (Finset.range n).filter (· < k), (1 / 2 : ℝ) ^ (k - l) +
                          ∑ l ∈ (Finset.range n).filter (k < ·), (1 / 2 : ℝ) ^ (l - k) := by
                          rw [show (1 / 2 : ℝ) ^ (max k k - min k k) = 1 by simp, ← add_assoc]
                          congr 1
                          · congr 1
                            refine Finset.sum_congr rfl fun l hl ↦ ?_
                            have hlk : l < k := (Finset.mem_filter.mp hl).2
                            rw [show max k l - min k l = k - l by omega]
                          · refine Finset.sum_congr rfl fun l hl ↦ ?_
                            have hkl : k < l := (Finset.mem_filter.mp hl).2
                            rw [show max k l - min k l = l - k by omega]
                have hgeom (m : ℕ) : ∑ d ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ d ≤ 1 := by
                  have hrec : ∀ r : ℕ, 1 ≤ r →
                      ∑ d ∈ Finset.Icc 1 r, (1 / 2 : ℝ) ^ d + (1 / 2 : ℝ) ^ r = 1 := by
                    intro r hr
                    induction r, hr using Nat.le_induction with
                    | base => simp; norm_num
                    | succ r _ ih =>
                      have hsplit_r : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
                        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                      have hnot_r : r + 1 ∉ Finset.Icc 1 r := by simp
                      rw [hsplit_r, Finset.sum_insert hnot_r]
                      have hpow : (1 / 2 : ℝ) ^ (r + 1) + (1 / 2 : ℝ) ^ (r + 1) =
                          (1 / 2 : ℝ) ^ r := by ring
                      linarith
                  rcases eq_or_ne m 0 with rfl | hm0
                  · simp
                  · have h1 := hrec m (Nat.one_le_iff_ne_zero.mpr hm0)
                    have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
                    linarith
                have hleft : ∑ l ∈ (Finset.range n).filter (· < k), (1 / 2 : ℝ) ^ (k - l) ≤ 1 := by
                  have hinj : ∀ l ∈ (Finset.range n).filter (· < k), k - l ∈ Finset.Icc 1 k := by
                    intro l hl
                    have hlk : l < k := (Finset.mem_filter.mp hl).2
                    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                  have hsum_inj : ∑ l ∈ (Finset.range n).filter (· < k), (1 / 2 : ℝ) ^ (k - l) ≤
                      ∑ d ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ d := by
                    refine Finset.sum_le_sum_of_injOn (fun l ↦ k - l)
                      (fun a ha b hb hab ↦ ?_) (Finset.image_subset_iff.mpr hinj)
                      (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
                    have ha' : a < k := (Finset.mem_filter.mp ha).2
                    have hb' : b < k := (Finset.mem_filter.mp hb).2
                    dsimp at hab
                    omega
                  exact hsum_inj.trans (hgeom k)
                have hright : ∑ l ∈ (Finset.range n).filter (k < ·), (1 / 2 : ℝ) ^ (l - k) ≤ 1 := by
                  have hinj : ∀ l ∈ (Finset.range n).filter (k < ·), l - k ∈ Finset.Icc 1 n := by
                    intro l hl
                    obtain ⟨hl1, hl2⟩ := Finset.mem_filter.mp hl
                    rw [Finset.mem_range] at hl1
                    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                  have hsum_inj : ∑ l ∈ (Finset.range n).filter (k < ·), (1 / 2 : ℝ) ^ (l - k) ≤
                      ∑ d ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ d := by
                    refine Finset.sum_le_sum_of_injOn (fun l ↦ l - k)
                      (fun a ha b hb hab ↦ ?_) (Finset.image_subset_iff.mpr hinj)
                      (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
                    have ha' : k < a := (Finset.mem_filter.mp ha).2
                    have hb' : k < b := (Finset.mem_filter.mp hb).2
                    dsimp at hab
                    omega
                  exact hsum_inj.trans (hgeom n)
                linarith
          _ = 12 := by norm_num
      calc
        ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, cov[Y' k, Y' l; P]
            ≤ ∑ _k ∈ Finset.range n, (12 : ℝ) := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = 12 * (n : ℝ) := by simp [mul_comm]
    have heq2 : (fun ω ↦ (∑ k ∈ Finset.range n, Y' k ω) / n) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Y' k ω := by
      ext ω; rw [div_eq_mul_inv, mul_comm]
    rw [heq2, variance_const_mul]
    calc
      ((n : ℝ)⁻¹) ^ 2 * Var[fun ω ↦ ∑ k ∈ Finset.range n, Y' k ω; P]
          ≤ ((n : ℝ)⁻¹) ^ 2 * (12 * (n : ℝ)) := mul_le_mul_of_nonneg_left hvar_sum (sq_nonneg _)
      _ = 12 / (n : ℝ) := by field_simp [hn_pos.ne']

end ContinuousWitnessSpeed

end Papers.arxiv_2210_10427
