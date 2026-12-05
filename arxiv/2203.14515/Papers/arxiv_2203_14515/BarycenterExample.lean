module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Benedetto Piccoli, "A
   measure model for the spread of viral infections with mutations", arXiv:2203.14515,
   https://arxiv.org/abs/2203.14515. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14515.Defs
public import Papers.arxiv_2203_14515.LatticeApprox
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Cdf

/-!
# Example 2.8 and Proposition 2.9: Barycenter Splitting PVF

Formalization of Example 2.8 (`ex:1`) and Proposition 2.9 (`prop:Ex1`) of Xiaoqian Gong and
Benedetto Piccoli, *A measure model for the spread of viral infections with mutations*
(`arXiv:2203.14515`), including a counterexample to the literal formula with the stray
`1 / μ₀({B(μ₀)})` factor, the repaired LAS convergence theorem, and Dirac mass splitting.
-/

namespace Papers.arxiv_2203_14515

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

public section

noncomputable section

/-! ### 4. Example 2.8 & Proposition 2.9: Barycenter Splitting PVF -/

/-- Isometric linear equivalence `ℝ^1 ≃ₗᵢ[ℝ] ℝ`. -/
def euc1ToReal : Euc 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 fun _ ↦ r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' x := by change ‖x 0‖ = ‖x‖; rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

@[simp] theorem euc1ToReal_apply (x : Euc 1) : euc1ToReal x = x 0 := by rfl
@[simp] theorem euc1ToReal_symm_apply (r : ℝ) (i : Fin 1) : euc1ToReal.symm r i = r := by rfl

private theorem support_map_euc1 (μ : Measure (Euc 1)) :
    (μ.map euc1ToReal).support = euc1ToReal '' μ.support :=
  Measure.support_map_homeomorph μ euc1ToReal.toHomeomorph

private theorem support_map_euc1_symm (μ : Measure ℝ) :
    (μ.map euc1ToReal.symm).support = euc1ToReal.symm '' μ.support :=
  Measure.support_map_homeomorph μ euc1ToReal.symm.toHomeomorph

private theorem ae_mem_support {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) : ∀ᵐ x ∂μ, x ∈ μ.support :=
  ae_iff.mpr μ.measure_compl_support

private theorem support_finset_sum_dirac_subset {ι X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (s : Finset ι) (w : ι → ℝ≥0∞) (p : ι → X)
    {A : Set X} (hA : ∀ i ∈ s, w i ≠ 0 → p i ∈ A) :
    (∑ i ∈ s, w i • Measure.dirac (p i)).support ⊆ A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.support_add]
    refine union_subset ?_ (ih fun i hi hw ↦ hA i (Finset.mem_insert_of_mem hi) hw)
    by_cases hw : w a = 0
    · simp [hw]
    · rw [Measure.support_smul_measure _ _ hw]; intro y hy
      have hy' : y = p a := by
        by_contra hne
        exact ((Measure.mem_support_iff_forall y).mp hy _
          (isClosed_singleton.isOpen_compl.mem_nhds hne)).ne'
          (by rw [Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]; simp)
      exact hy' ▸ hA a (Finset.mem_insert_self a s) hw

/-- Lift a 1D PVF `V : Measure ℝ → Measure (ℝ × ℝ)` to `Euc 1`. -/
def liftPVF1D (V : Measure ℝ → Measure (ℝ × ℝ)) : Measure (Euc 1) → Measure (TangentEuc 1) :=
  fun μ ↦ (V (μ.map euc1ToReal)).map (Prod.map euc1ToReal.symm euc1ToReal.symm)

theorem liftPVF1D_def (V : Measure ℝ → Measure (ℝ × ℝ)) (μ : Measure (Euc 1)) :
    liftPVF1D V μ = (V (μ.map euc1ToReal)).map (Prod.map euc1ToReal.symm euc1ToReal.symm) := by rfl

/-- Continuous-time 1D LAS curve `μ^N(t)` on `ℝ` obtained from `lasInterp` on `Euc 1`. -/
def lasCurve1D (N : ℕ) (V : Measure ℝ → Measure (ℝ × ℝ)) (μ₀ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  let ℓ := Nat.floor (t * (N : ℝ))
  (lasInterp N (liftPVF1D V) (μ₀.map euc1ToReal.symm) ℓ (t - (ℓ : ℝ) * timeStep N)).map euc1ToReal

theorem lasCurve1D_def (N : ℕ) (V : Measure ℝ → Measure (ℝ × ℝ)) (μ₀ : Measure ℝ) (t : ℝ) :
    lasCurve1D N V μ₀ t =
      (lasInterp N (liftPVF1D V) (μ₀.map euc1ToReal.symm) (Nat.floor (t * (N : ℝ)))
        (t - (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N)).map euc1ToReal := by rfl

/-- Median / barycenter `B(μ) = sup {x : μ((-∞, x]) ≤ 1/2}` of Example 2.8 (`ex:1`). -/
def barycenter (μ : Measure ℝ) : ℝ := sSup {x : ℝ | μ.real (Iic x) ≤ 1 / 2}

theorem barycenter_def (μ : Measure ℝ) :
    barycenter μ = sSup {x : ℝ | μ.real (Iic x) ≤ 1 / 2} := by rfl

private theorem barycenter_bddAbove {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    BddAbove {x : ℝ | μ.real (Iic x) ≤ 1 / 2} := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp <|
    (tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  exact ⟨M, fun x hx ↦ by
    by_contra hlt; have h1 := hM x (le_of_not_ge hlt); rw [cdf_eq_real] at h1
    exact absurd hx (not_le_of_gt h1)⟩

private theorem barycenter_nonempty {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    {x : ℝ | μ.real (Iic x) ≤ 1 / 2}.Nonempty := by
  obtain ⟨M, hM⟩ := eventually_atBot.mp <|
    (tendsto_cdf_atBot μ).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  exact ⟨M, by rw [mem_ofPred_eq, ← cdf_eq_real]; exact (hM M le_rfl).le⟩

theorem measureReal_Iio_barycenter_le {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    μ.real (Iio (barycenter μ)) ≤ 1 / 2 := by
  rw [Measure.measureReal_Iio_le_iff_forall_cdf_le]; intro y hy
  obtain ⟨z, hz, hyz⟩ := exists_lt_of_lt_csSup barycenter_nonempty hy
  rw [cdf_eq_real]; exact (measureReal_mono (Iic_subset_Iic.mpr hyz.le)).trans hz

theorem half_le_measureReal_Iic_barycenter {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    1 / 2 ≤ μ.real (Iic (barycenter μ)) := by
  rw [← cdf_eq_real]
  refine ge_of_tendsto
    (((cdf μ).right_continuous (barycenter μ)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)) ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : barycenter μ < x)
  have hnot : x ∉ {y : ℝ | μ.real (Iic y) ≤ 1 / 2} :=
    fun hmem ↦ (not_le_of_gt hx) (le_csSup barycenter_bddAbove hmem)
  rw [mem_ofPred_eq, not_le, ← cdf_eq_real] at hnot; exact hnot.le

/-- Barycenter PVF `V[μ]` of Example 2.8 (`eq:PVF-Bar`), normalized by total mass. -/
def barycenterPVF (μ : Measure ℝ) : Measure (ℝ × ℝ) :=
  if μ univ = 0 then 0 else
    let ν := (μ univ)⁻¹ • μ; let b := barycenter ν
    μ univ • ((ν.restrict (Iio b)).map (fun x ↦ (x, (-1 : ℝ))) +
      (ν.restrict (Ioi b)).map (fun x ↦ (x, (1 : ℝ))) +
      ENNReal.ofReal (ν.real (Iic b) - 1 / 2) • Measure.dirac (b, (1 : ℝ)) +
      ENNReal.ofReal (1 / 2 - ν.real (Iio b)) • Measure.dirac (b, (-1 : ℝ)))

theorem barycenterPVF_def (μ : Measure ℝ) :
    barycenterPVF μ = if μ univ = 0 then 0 else
      let ν := (μ univ)⁻¹ • μ; let b := barycenter ν
      μ univ • ((ν.restrict (Iio b)).map (fun x ↦ (x, (-1 : ℝ))) +
        (ν.restrict (Ioi b)).map (fun x ↦ (x, (1 : ℝ))) +
        ENNReal.ofReal (ν.real (Iic b) - 1 / 2) • Measure.dirac (b, (1 : ℝ)) +
        ENNReal.ofReal (1 / 2 - ν.real (Iio b)) • Measure.dirac (b, (-1 : ℝ))) := by rfl

theorem barycenterPVF_of_prob {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    barycenterPVF μ =
      (μ.restrict (Iio (barycenter μ))).map (fun x ↦ (x, (-1 : ℝ))) +
      (μ.restrict (Ioi (barycenter μ))).map (fun x ↦ (x, (1 : ℝ))) +
      ENNReal.ofReal (μ.real (Iic (barycenter μ)) - 1 / 2) • Measure.dirac (barycenter μ, 1) +
      ENNReal.ofReal (1 / 2 - μ.real (Iio (barycenter μ))) • Measure.dirac (barycenter μ, -1) := by
  rw [barycenterPVF_def]; simp

/-- Repaired limit measure `μ(t)` of Proposition 2.9 (`prop:Ex1`). -/
def barycenterLimitMeasure (μ₀ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  (μ₀.restrict (Iio (barycenter μ₀))).map (· - t) +
  (μ₀.restrict (Ioi (barycenter μ₀))).map (· + t) +
  ENNReal.ofReal (μ₀.real (Iic (barycenter μ₀)) - 1 / 2) • Measure.dirac (barycenter μ₀ + t) +
  ENNReal.ofReal (1 / 2 - μ₀.real (Iio (barycenter μ₀))) • Measure.dirac (barycenter μ₀ - t)

theorem barycenterLimitMeasure_def (μ₀ : Measure ℝ) (t : ℝ) :
    barycenterLimitMeasure μ₀ t =
      (μ₀.restrict (Iio (barycenter μ₀))).map (· - t) +
      (μ₀.restrict (Ioi (barycenter μ₀))).map (· + t) +
      ENNReal.ofReal (μ₀.real (Iic (barycenter μ₀)) - 1 / 2) • Measure.dirac (barycenter μ₀ + t) +
      ENNReal.ofReal (1 / 2 - μ₀.real (Iio (barycenter μ₀))) • Measure.dirac (barycenter μ₀ - t) :=
  by rfl

/-- Literal printed formula in Proposition 2.9 (`prop:Ex1`), retaining `1 / μ₀({B(μ₀)})`. -/
def barycenterLimitMeasureLiteral (μ₀ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  (μ₀.restrict (Iio (barycenter μ₀))).map (· - t) +
  (μ₀.restrict (Ioi (barycenter μ₀))).map (· + t) +
  (μ₀ {barycenter μ₀})⁻¹ •
    (ENNReal.ofReal (μ₀.real (Iic (barycenter μ₀)) - 1 / 2) • Measure.dirac (barycenter μ₀ + t) +
     ENNReal.ofReal (1 / 2 - μ₀.real (Iio (barycenter μ₀))) • Measure.dirac (barycenter μ₀ - t))

theorem barycenterLimitMeasureLiteral_def (μ₀ : Measure ℝ) (t : ℝ) :
    barycenterLimitMeasureLiteral μ₀ t =
      (μ₀.restrict (Iio (barycenter μ₀))).map (· - t) +
      (μ₀.restrict (Ioi (barycenter μ₀))).map (· + t) +
      (μ₀ {barycenter μ₀})⁻¹ •
        (ENNReal.ofReal (μ₀.real (Iic (barycenter μ₀)) - 1 / 2) •
          Measure.dirac (barycenter μ₀ + t) +
         ENNReal.ofReal (1 / 2 - μ₀.real (Iio (barycenter μ₀))) •
          Measure.dirac (barycenter μ₀ - t)) := by rfl

/-- Counterexample to the literal formula of Proposition 2.9 (`prop:Ex1`). -/
theorem prop_2_9_literal_counterexample (t : ℝ) :
    let μ₀ : Measure ℝ :=
      (1 / 3 : ℝ≥0∞) • (Measure.dirac (-1 : ℝ) + Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ))
    IsProbabilityMeasure μ₀ ∧ IsCompact μ₀.support ∧ barycenter μ₀ = 0 ∧
      barycenterLimitMeasureLiteral μ₀ t univ = 5 / 3 ∧
      (∀ ν : Measure ℝ, IsProbabilityMeasure ν →
        (2 / 3 : ℝ) ≤ gWassDist ν (barycenterLimitMeasureLiteral μ₀ t)) := by
  intro μ₀
  have hprob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, smul_apply, add_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply]
    rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num, one_div,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hcomp : IsCompact μ₀.support :=
    (isCompactFiniteMeasure_smul (isCompactFiniteMeasure_add
      (isCompactFiniteMeasure_add (isCompactFiniteMeasure_dirac _) (isCompactFiniteMeasure_dirac _))
      (isCompactFiniteMeasure_dirac _)) (by norm_num)).isCompact_support
  have hIic : ∀ x : ℝ, μ₀.real (Iic x) =
      (if (-1 : ℝ) ≤ x then 1 / 3 else 0) + (if (0 : ℝ) ≤ x then 1 / 3 else 0) +
      (if (1 : ℝ) ≤ x then 1 / 3 else 0) := fun x ↦ by
    simp only [μ₀, Measure.real, smul_apply, add_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, mem_Iic, Pi.one_apply]
    split_ifs <;> norm_num
  have hbar : barycenter μ₀ = 0 := by
    rw [barycenter_def, show {x : ℝ | μ₀.real (Iic x) ≤ 1 / 2} = Iio 0 by
      ext x; simp only [mem_ofPred_eq, mem_Iio, hIic]; split_ifs <;> constructor <;>
        intro h <;> linarith, csSup_Iio]
  have hIio0 : μ₀ (Iio (0 : ℝ)) = 1 / 3 := by simp [μ₀, Measure.dirac_apply' _ measurableSet_Iio]
  have hIoi0 : μ₀ (Ioi (0 : ℝ)) = 1 / 3 := by simp [μ₀, Measure.dirac_apply' _ measurableSet_Ioi]
  have hsing0 : μ₀ {(0 : ℝ)} = 1 / 3 := by
    simp [μ₀, Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hmass : barycenterLimitMeasureLiteral μ₀ t univ = 5 / 3 := by
    rw [barycenterLimitMeasureLiteral_def, hbar]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, hsing0,
      show μ₀.real (Iic (0 : ℝ)) = 2 / 3 by simp [hIic]; norm_num,
      show μ₀.real (Iio (0 : ℝ)) = 1 / 3 by rw [Measure.real, hIio0]; norm_num]
    rw [Measure.map_apply (measurable_sub_const t) MeasurableSet.univ,
      Measure.map_apply (measurable_add_const t) MeasurableSet.univ]
    simp only [preimage_univ, Measure.restrict_apply_univ, hIio0, hIoi0]; norm_num
    rw [show (1 / 6 : ℝ) = ((1 / 6 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal,
      show (3⁻¹ : ℝ≥0∞) + 3⁻¹ + 3 * (((1 / 6 : ℝ≥0) : ℝ≥0∞) + ((1 / 6 : ℝ≥0) : ℝ≥0∞)) =
        ((3⁻¹ + 3⁻¹ + 3 * (1 / 6 + 1 / 6) : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
      show (5 / 3 : ℝ≥0∞) = ((5 / 3 : ℝ≥0) : ℝ≥0∞) by push_cast; rfl]
    norm_cast; norm_num
  refine ⟨hprob, hcomp, hbar, hmass, fun ν hν ↦ ?_⟩
  have : IsFiniteMeasure (barycenterLimitMeasureLiteral μ₀ t) :=
    ⟨by rw [hmass]; exact ENNReal.div_lt_top (by norm_num) (by norm_num)⟩
  have hdist := abs_measureReal_sub_le_gWassDist ν (barycenterLimitMeasureLiteral μ₀ t)
  rw [show ν.real univ = 1 by simp [Measure.real],
    show (barycenterLimitMeasureLiteral μ₀ t).real univ = 5 / 3 by
      rw [Measure.real, hmass]; norm_num] at hdist
  norm_num at hdist; exact hdist

private theorem vol_quantile_Iic_inter_Ioo {μ : Measure ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (x : ℝ) :
    volume (μ.quantile ⁻¹' Iic x ∩ Ioo a b) = ENNReal.ofReal (min b (cdf μ x) - a) := by
  by_cases h1 : cdf μ x ≤ a
  · rw [show μ.quantile ⁻¹' Iic x ∩ Ioo a b = ∅ by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_empty_iff_false,
        iff_false, not_and]
      intro hq hu0 hu1; have := (Measure.quantile_le_iff μ (by linarith) (by linarith)).mp hq
      linarith, measure_empty, min_eq_right (h1.trans hab), ENNReal.ofReal_of_nonpos (by linarith)]
  · push Not at h1; by_cases h2 : cdf μ x < b
    · rw [show μ.quantile ⁻¹' Iic x ∩ Ioo a b = Ioc a (cdf μ x) by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ioc]
        exact ⟨fun ⟨hq, hu0, hu1⟩ ↦ ⟨hu0, (Measure.quantile_le_iff μ (by linarith)
          (by linarith)).mp hq⟩, fun ⟨hu0, huc⟩ ↦ ⟨(Measure.quantile_le_iff μ (by linarith)
          (by linarith)).mpr huc, hu0, by linarith⟩⟩, Real.volume_Ioc, min_eq_right h2.le]
    · push Not at h2
      rw [show μ.quantile ⁻¹' Iic x ∩ Ioo a b = Ioo a b by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo]
        exact ⟨fun ⟨_, hu⟩ ↦ hu, fun ⟨hu0, hu1⟩ ↦ ⟨(Measure.quantile_le_iff μ (by linarith)
          (by linarith)).mpr (by linarith), hu0, hu1⟩⟩, Real.volume_Ioo, min_eq_left h2]

private theorem map_quantile_Ioo_half {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    (volume.restrict (Ioo (0 : ℝ) (1 / 2))).map μ.quantile =
      μ.restrict (Iio (barycenter μ)) +
        ENNReal.ofReal (1 / 2 - μ.real (Iio (barycenter μ))) • Measure.dirac (barycenter μ) ∧
    (volume.restrict (Ioo (1 / 2 : ℝ) 1)).map μ.quantile =
      μ.restrict (Ioi (barycenter μ)) +
        ENNReal.ofReal (μ.real (Iic (barycenter μ)) - 1 / 2) • Measure.dirac (barycenter μ) := by
  let b := barycenter μ
  have hIio_le : μ.real (Iio b) ≤ 1 / 2 := measureReal_Iio_barycenter_le
  have hIic_ge : 1 / 2 ≤ μ.real (Iic b) := half_le_measureReal_Iic_barycenter
  have hfin_dir : ∀ c : ℝ, IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac b) := fun c ↦
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hfin_q : ∀ s : Set ℝ, volume s ≠ ∞ → IsFiniteMeasure ((volume.restrict s).map μ.quantile) :=
    fun s hs ↦ ⟨by rw [Measure.map_apply (Measure.measurable_quantile μ) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]; exact hs.lt_top⟩
  refine ⟨?_, ?_⟩
  · have := hfin_q (Ioo 0 (1 / 2)) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have := hfin_dir (1 / 2 - μ.real (Iio b))
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [Measure.map_apply (Measure.measurable_quantile μ) measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.preimage (Measure.measurable_quantile μ)),
      add_apply, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Iic,
      vol_quantile_Iic_inter_Ioo le_rfl (by norm_num) (by norm_num) x, sub_zero]
    by_cases hxb : x < b
    · have hcdf : cdf μ x ≤ 1 / 2 := by
        rw [cdf_eq_real]; exact (measureReal_mono (Iic_subset_Iio.mpr hxb)).trans hIio_le
      rw [min_eq_right hcdf, Set.indicator_of_notMem (not_le_of_gt hxb), mul_zero, add_zero,
        inter_eq_left.mpr (Iic_subset_Iio.mpr hxb), cdf_eq_real, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top μ _)]
    · push Not at hxb
      have hcdf : 1 / 2 ≤ cdf μ x := by
        rw [cdf_eq_real]; exact hIic_ge.trans (measureReal_mono (Iic_subset_Iic.mpr hxb))
      rw [min_eq_left hcdf, Set.indicator_of_mem hxb, Pi.one_apply, mul_one,
        inter_eq_right.mpr (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr hxb)),
        ← ENNReal.ofReal_toReal (measure_ne_top μ (Iio b)), ← Measure.real,
        ← ENNReal.ofReal_add measureReal_nonneg (by linarith)]; dsimp [b]; ring_nf
  · have := hfin_q (Ioo (1 / 2) 1) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have := hfin_dir (μ.real (Iic b) - 1 / 2)
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [Measure.map_apply (Measure.measurable_quantile μ) measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.preimage (Measure.measurable_quantile μ)),
      add_apply, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Iic,
      vol_quantile_Iic_inter_Ioo (by norm_num) (by norm_num) le_rfl x,
      min_eq_right (cdf_le_one μ x)]
    by_cases hxb : x < b
    · have hcdf : cdf μ x ≤ 1 / 2 := by
        rw [cdf_eq_real]; exact (measureReal_mono (Iic_subset_Iio.mpr hxb)).trans hIio_le
      rw [ENNReal.ofReal_of_nonpos (by linarith), Set.indicator_of_notMem (not_le_of_gt hxb),
        mul_zero, add_zero,
        show Iic x ∩ Ioi b = ∅ by
          ext y; exact ⟨fun ⟨(h1 : y ≤ x), (h2 : b < y)⟩ ↦ by linarith, False.elim⟩,
        measure_empty]
    · push Not at hxb
      rw [Set.indicator_of_mem hxb, Pi.one_apply, mul_one,
        show Iic x ∩ Ioi b = Ioc b x by ext y; simp [and_comm],
        ← ENNReal.ofReal_toReal (measure_ne_top μ (Ioc b x)), ← Measure.real,
        Measure.measureReal_Ioc_eq_cdf_sub μ hxb, ← cdf_eq_real,
        ← ENNReal.ofReal_add (sub_nonneg.mpr ((cdf μ).mono hxb)) (by rw [cdf_eq_real]; linarith)]
      dsimp [b]; ring_nf

theorem barycenterLimitMeasure_eq_map_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ] (t : ℝ) :
    barycenterLimitMeasure μ t =
      (volume.restrict (Ioo (0 : ℝ) 1)).map
        (fun u ↦ μ.quantile u + if u < 1 / 2 then -t else t) := by
  have hm : Measurable fun u : ℝ ↦ μ.quantile u + if u < 1 / 2 then -t else t :=
    (Measure.measurable_quantile μ).add
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  rw [show volume.restrict (Ioo (0 : ℝ) 1) =
      volume.restrict (Ioo (0 : ℝ) (1 / 2)) + volume.restrict (Ioo (1 / 2 : ℝ) 1) by
    rw [Measure.restrict_congr_set (s := Ioo (1 / 2 : ℝ) 1) (t := Ico (1 / 2 : ℝ) 1) Ioo_ae_eq_Ico,
      ← Measure.restrict_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
        measurableSet_Ico, Set.Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)],
    Measure.map_add _ _ hm,
    show (volume.restrict (Ioo (0 : ℝ) (1 / 2))).map
        (fun u ↦ μ.quantile u + if u < 1 / 2 then -t else t) =
        ((volume.restrict (Ioo (0 : ℝ) (1 / 2))).map μ.quantile).map (· - t) by
      rw [Measure.map_map (measurable_sub_const t) (Measure.measurable_quantile μ)]
      exact Measure.map_congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        change μ.quantile u + (if u < 1 / 2 then -t else t) = μ.quantile u - t
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hu.2 h, sub_eq_add_neg]),
    show (volume.restrict (Ioo (1 / 2 : ℝ) 1)).map
        (fun u ↦ μ.quantile u + if u < 1 / 2 then -t else t) =
        ((volume.restrict (Ioo (1 / 2 : ℝ) 1)).map μ.quantile).map (· + t) by
      rw [Measure.map_map (measurable_add_const t) (Measure.measurable_quantile μ)]
      exact Measure.map_congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        change μ.quantile u + (if u < 1 / 2 then -t else t) = μ.quantile u + t
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hu.1)]),
    map_quantile_Ioo_half.1, map_quantile_Ioo_half.2, Measure.map_add _ _ (measurable_sub_const t),
    Measure.map_add _ _ (measurable_add_const t),
    Measure.map_smul _ (measurable_sub_const t).aemeasurable,
    Measure.map_smul _ (measurable_add_const t).aemeasurable,
    Measure.map_dirac' (measurable_sub_const t), Measure.map_dirac' (measurable_add_const t),
    barycenterLimitMeasure_def]; abel

theorem wassersteinEDist_barycenterLimitMeasure_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    TauCeti.wassersteinEDist 1 (barycenterLimitMeasure ν t) (barycenterLimitMeasure μ t) ≤
      TauCeti.wassersteinEDist 1 ν μ := by
  let f : ℝ → ℝ := fun u ↦ ν.quantile u + if u < 1 / 2 then -t else t
  let g : ℝ → ℝ := fun u ↦ μ.quantile u + if u < 1 / 2 then -t else t
  have hf : Measurable f := (Measure.measurable_quantile ν).add
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hg : Measurable g := (Measure.measurable_quantile μ).add
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hcoup : TauCeti.IsCoupling
      ((volume.restrict (Ioo (0 : ℝ) 1)).map fun u ↦ (f u, g u))
      (barycenterLimitMeasure ν t) (barycenterLimitMeasure μ t) := by
    rw [barycenterLimitMeasure_eq_map_quantile t, barycenterLimitMeasure_eq_map_quantile t]
    exact TauCeti.isCoupling_map_prodMk_of_aemeasurable hf.aemeasurable hg.aemeasurable rfl rfl
  refine (TauCeti.wassersteinEDist_le hcoup 1).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm continuous_edist.measurable.aestronglyMeasurable,
    lintegral_map continuous_edist.measurable.eNorm (hf.prodMk hg),
    TauCeti.wassersteinEDist_eq_lintegral_rpow_enorm_quantile_sub le_rfl ENNReal.one_ne_top ν μ]
  simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, eNorm_eq_self, eDist_eq_eNorm_sub,
    f, g, add_sub_add_right_eq_sub, le_refl]

private theorem barycenterPVF_of_split {L R : Measure ℝ} {a c : ℝ} (hac : a < c)
    (hL_mass : L univ = ENNReal.ofReal (1 / 2)) (hR_mass : R univ = ENNReal.ofReal (1 / 2))
    (hL_supp : L (Iic a)ᶜ = 0) (hR_supp : R (Ici c)ᶜ = 0) :
    barycenterPVF (L + R) = L.map (fun x ↦ (x, (-1 : ℝ))) + R.map (fun x ↦ (x, (1 : ℝ))) := by
  have : IsFiniteMeasure L := ⟨by rw [hL_mass]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure R := ⟨by rw [hR_mass]; exact ENNReal.ofReal_lt_top⟩
  have : IsProbabilityMeasure (L + R) := ⟨by
    rw [add_apply, hL_mass, hR_mass, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  let b := barycenter (L + R)
  have hcb : c ≤ b := le_of_forall_lt_imp_le_of_dense fun x hxc ↦ le_csSup barycenter_bddAbove <| by
    have hRx : R (Iic x) = 0 :=
      measure_mono_null (t := (Ici c)ᶜ) (fun _ (hy : _ ≤ x) (hcy : c ≤ _) ↦ by linarith) hR_supp
    rw [mem_ofPred_eq, Measure.real, add_apply, hRx, add_zero, ← Measure.real]
    exact (measureReal_mono (subset_univ _)).trans
      (by rw [Measure.real, hL_mass, ENNReal.toReal_ofReal (by norm_num)])
  have hab : a < b := lt_of_lt_of_le hac hcb
  have hL_Iio_c : L (Iio b)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (Iic_subset_Iio.mpr hab)) hL_supp
  have hL_Iio : L (Iio b) = ENNReal.ofReal (1 / 2) := by
    have h := measure_add_measure_compl (s := Iio b) measurableSet_Iio (μ := L)
    rw [hL_Iio_c, add_zero, hL_mass] at h; exact h
  have hR_Iio : R (Iio b) = 0 := by
    have h1 : (L + R).real (Iio b) ≤ 1 / 2 := measureReal_Iio_barycenter_le
    rw [Measure.real, add_apply, ENNReal.toReal_add (measure_ne_top L _) (measure_ne_top R _),
      hL_Iio, ENNReal.toReal_ofReal (by norm_num)] at h1
    exact ((ENNReal.toReal_eq_zero_iff (R (Iio b))).mp
      (le_antisymm (by linarith) ENNReal.toReal_nonneg)).resolve_right (measure_ne_top R _)
  have hμ_Iio : (L + R).real (Iio b) = 1 / 2 := by
    rw [Measure.real, add_apply, hL_Iio, hR_Iio, add_zero, ENNReal.toReal_ofReal (by norm_num)]
  have hμ_Iic : (L + R).real (Iic b) = 1 / 2 + R.real {b} := by
    have hL_Iic : L (Iic b) = ENNReal.ofReal (1 / 2) := by
      have h := measure_add_measure_compl (s := Iic b) measurableSet_Iic (μ := L)
      rw [measure_mono_null (Set.compl_subset_compl.mpr (Iic_subset_Iic.mpr hab.le)) hL_supp,
        add_zero, hL_mass] at h; exact h
    have hR_Iic : R (Iic b) = R {b} := by
      rw [← Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl b))
        (measurableSet_singleton b), hR_Iio, zero_add]
    rw [Measure.real, add_apply, hL_Iic, hR_Iic, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (measure_ne_top R _), ENNReal.toReal_ofReal (by norm_num), Measure.real]
  have hR_split : R.restrict (Ioi b) + R {b} • Measure.dirac b = R := by
    have hsing : R {b} • Measure.dirac b = R.restrict {b} := by
      ext s hs; rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Measure.restrict_apply hs]
      by_cases hb : b ∈ s <;> simp [hb]
    rw [hsing, ← Measure.restrict_union (Set.disjoint_singleton_right.mpr (lt_irrefl b))
      (measurableSet_singleton b),
      show Ioi b ∪ {b} = Ici b by ext x; simp [le_iff_lt_or_eq, or_comm]]
    exact Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr (by rw [show {x : ℝ | ¬x ∈ Ici b} = Iio b by ext x; simp]; exact hR_Iio))
  have hpm : Measurable fun x : ℝ ↦ (x, (1 : ℝ)) := by fun_prop
  rw [barycenterPVF_of_prob]
  change ((L + R).restrict (Iio b)).map _ + ((L + R).restrict (Ioi b)).map _ +
    ENNReal.ofReal ((L + R).real (Iic b) - 1 / 2) • Measure.dirac (b, (1 : ℝ)) +
    ENNReal.ofReal (1 / 2 - (L + R).real (Iio b)) • Measure.dirac (b, (-1 : ℝ)) = _
  rw [show (L + R).restrict (Iio b) = L by
      rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr hR_Iio, add_zero,
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hL_Iio_c)],
    show (L + R).restrict (Ioi b) = R.restrict (Ioi b) by
      rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr (measure_mono_null (s := Ioi b)
        (t := (Iio b)ᶜ) (fun _ (hx : b < _) (hlt : _ < b) ↦ by linarith) hL_Iio_c), zero_add],
    hμ_Iio, hμ_Iic, sub_self, ENNReal.ofReal_zero, zero_smul, add_zero, add_sub_cancel_left,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top R _), add_assoc,
    ← Measure.map_dirac' hpm b, ← Measure.map_smul _ hpm.aemeasurable, ← Measure.map_add _ _ hpm,
    hR_split]

/-- Repaired Proposition 2.9 (`prop:Ex1`): for every compactly supported probability measure `μ₀`
on `ℝ` and `t ≥ 0`, the 1D LAS for `barycenterPVF` converges to `barycenterLimitMeasure μ₀ t` in
both `gWassDist` and `W_1`. -/
theorem prop_2_9_repaired {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hcomp : IsCompact μ₀.support)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N ↦ gWassDist (lasCurve1D N barycenterPVF μ₀ t) (barycenterLimitMeasure μ₀ t))
      atTop (𝓝 0) ∧
    Tendsto (fun N ↦ TauCeti.wassersteinEDist 1
        (lasCurve1D N barycenterPVF μ₀ t) (barycenterLimitMeasure μ₀ t))
      atTop (𝓝 0) := by
  obtain ⟨R, _, hR⟩ :=
    (isCompactFiniteMeasure_iff.mpr ⟨inferInstance, hcomp⟩).exists_support_subset_ball
  let N₀ : ℕ := Nat.ceil (R + t + 3) + 2; let μ₀E := μ₀.map euc1ToReal.symm
  have hμ₀E_supp : μ₀E.support ⊆ Metric.ball 0 R := by
    rw [support_map_euc1_symm]; rintro _ ⟨x, hx, rfl⟩
    simpa [Metric.mem_ball, dist_zero_right] using hR hx
  have hμ₀E_prob : IsProbabilityMeasure μ₀E := ⟨by
    rw [Measure.map_apply euc1ToReal.symm.continuous.measurable MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have hNbig_of : ∀ N ≥ N₀, R + t + 3 ≤ (N : ℝ) := fun N hN ↦
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (R + t + 3) ≤ N))
  have hν_prob : ∀ N ≥ N₀,
      IsProbabilityMeasure ((spaceApprox N μ₀E).map euc1ToReal) := fun N hN ↦
    ⟨by rw [Measure.map_apply euc1ToReal.continuous.measurable MeasurableSet.univ, preimage_univ,
      spaceApprox_univ_eq_of_support_subset (by omega)
        (hμ₀E_supp.trans (Metric.ball_subset_ball (by linarith [hNbig_of N hN]))), measure_univ]⟩
  have hev_eq : ∀ N ≥ N₀,
      lasCurve1D N barycenterPVF μ₀ t =
        barycenterLimitMeasure ((spaceApprox N μ₀E).map euc1ToReal) t := by
    intro N hN
    have hN1 : 1 ≤ N := by omega
    have hNbig := hNbig_of N hN
    let ν₀ := (spaceApprox N μ₀E).map euc1ToReal; have := hν_prob N hN; let b₀ := barycenter ν₀
    let L₀ := ν₀.restrict (Iio b₀) + ENNReal.ofReal (1 / 2 - ν₀.real (Iio b₀)) • Measure.dirac b₀
    let R₀ := ν₀.restrict (Ioi b₀) + ENNReal.ofReal (ν₀.real (Iic b₀) - 1 / 2) • Measure.dirac b₀
    have hL₀_m : L₀ univ = ENNReal.ofReal (1 / 2) := by
      rw [show L₀ = (volume.restrict (Ioo (0 : ℝ) (1 / 2))).map ν₀.quantile from
        map_quantile_Ioo_half.1.symm, Measure.map_apply (Measure.measurable_quantile ν₀)
        MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    have hR₀_m : R₀ univ = ENNReal.ofReal (1 / 2) := by
      rw [show R₀ = (volume.restrict (Ioo (1 / 2 : ℝ) 1)).map ν₀.quantile from
        map_quantile_Ioo_half.2.symm, Measure.map_apply (Measure.measurable_quantile ν₀)
        MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num
    have hsum0 : L₀ + R₀ = ν₀ := by
      have h0 := barycenterLimitMeasure_eq_map_quantile (μ := ν₀) 0
      rw [barycenterLimitMeasure_def] at h0
      simp only [sub_zero, add_zero, neg_zero, ite_self, Measure.map_id',
        Measure.map_quantile_volume_Ioo] at h0
      rw [← h0]; dsimp [L₀, R₀, b₀]; abel
    have hν₀_grid : ν₀.support ⊆
        {x : ℝ | |x| < R + 1 ∧ ∃ k : ℤ, x = (k : ℝ) / ((N : ℝ) ^ 2)} := by
      rw [support_map_euc1]; rintro _ ⟨y, hy, rfl⟩
      have hy_b := spaceApprox_support_subset_ball hN1 hμ₀E_supp hy
      have hst : Real.sqrt (1 : ℕ) * spaceStep N ≤ 1 := by
        rw [Nat.cast_one, Real.sqrt_one, one_mul, spaceStep_def, div_le_one (by positivity)]
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        nlinarith
      obtain ⟨i, _, rfl⟩ : y ∈ spaceGridPoint N '' (spaceGridIndices 1 N : Set (Fin 1 → ℤ)) :=
        support_finset_sum_dirac_subset
          (A := spaceGridPoint N '' (spaceGridIndices 1 N : Set (Fin 1 → ℤ)))
          _ _ _ (fun i hi _ ↦ ⟨i, hi, rfl⟩) (by rwa [← spaceApprox_def])
      refine ⟨?_, i 0, by rw [euc1ToReal_apply, spaceGridPoint_apply]⟩
      simp only [Metric.mem_ball, dist_zero_right] at hy_b
      rw [← Real.norm_eq_abs, euc1ToReal.norm_map]; linarith
    have hL₀_Iic : L₀ (Iic b₀)ᶜ = 0 := by
      rw [add_apply, Measure.restrict_apply measurableSet_Iic.compl,
        show (Iic b₀)ᶜ ∩ Iio b₀ = ∅ by ext x; exact ⟨fun ⟨h1, h2⟩ ↦ h1 (le_of_lt h2), False.elim⟩,
        measure_empty, zero_add, smul_apply, Measure.dirac_apply' _ measurableSet_Iic.compl]; simp
    have hR₀_Ici : R₀ (Ici b₀)ᶜ = 0 := by
      rw [add_apply, Measure.restrict_apply measurableSet_Ici.compl,
        show (Ici b₀)ᶜ ∩ Ioi b₀ = ∅ by ext x; exact ⟨fun ⟨h1, h2⟩ ↦ h1 (le_of_lt h2), False.elim⟩,
        measure_empty, zero_add, smul_apply, Measure.dirac_apply' _ measurableSet_Ici.compl]; simp
    have hstep_interp : ∀ (k : ℕ) (τ : ℝ), (k : ℝ) * timeStep N ≤ t →
        (lasStep N (liftPVF1D barycenterPVF) μ₀E k).map euc1ToReal =
          L₀.map (· - (k : ℝ) * timeStep N) + R₀.map (· + (k : ℝ) * timeStep N) →
        (lasInterp N (liftPVF1D barycenterPVF) μ₀E k τ).map euc1ToReal =
          L₀.map (· - ((k : ℝ) * timeStep N + τ)) + R₀.map (· + ((k : ℝ) * timeStep N + τ)) := by
      intro k τ hk hμk
      let μk := lasStep N (liftPVF1D barycenterPVF) μ₀E k
      let Lk := L₀.map (· - (k : ℝ) * timeStep N); let Rk := R₀.map (· + (k : ℝ) * timeStep N)
      have hm1 : Measurable fun x : ℝ ↦ (x, (-1 : ℝ)) := by fun_prop
      have hp1 : Measurable fun x : ℝ ↦ (x, (1 : ℝ)) := by fun_prop
      have hPVFk : barycenterPVF (μk.map euc1ToReal) = Lk.map (·, -1) + Rk.map (·, 1) := by
        rw [hμk]; rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · change barycenterPVF (Lk + Rk) = _
          rw [show Lk = L₀ by simp [Lk], show Rk = R₀ by simp [Rk], hsum0, barycenterPVF_of_prob]
          simp only [L₀, R₀, b₀, Measure.map_add _ _ hm1, Measure.map_add _ _ hp1,
            Measure.map_smul _ hm1.aemeasurable, Measure.map_smul _ hp1.aemeasurable,
            Measure.map_dirac' hm1, Measure.map_dirac' hp1]; abel
        · have hdt : 0 < (k : ℝ) * timeStep N := by rw [timeStep_def]; positivity
          refine barycenterPVF_of_split (a := b₀ - (k : ℝ) * timeStep N)
            (c := b₀ + (k : ℝ) * timeStep N) (by linarith)
            (by rw [Measure.map_apply (measurable_sub_const _) MeasurableSet.univ,
              preimage_univ, hL₀_m])
            (by rw [Measure.map_apply (measurable_add_const _) MeasurableSet.univ,
              preimage_univ, hR₀_m])
            (by rw [Measure.map_apply (measurable_sub_const _) measurableSet_Iic.compl]
                exact measure_mono_null (t := (Iic b₀)ᶜ) (fun x hx (hle : x ≤ b₀) ↦
                  hx (show x - (k : ℝ) * timeStep N ≤ b₀ - (k : ℝ) * timeStep N by linarith))
                  hL₀_Iic)
            (by rw [Measure.map_apply (measurable_add_const _) measurableSet_Ici.compl]
                exact measure_mono_null (t := (Ici b₀)ᶜ) (fun x hx (hge : b₀ ≤ x) ↦
                  hx (show b₀ + (k : ℝ) * timeStep N ≤ x + (k : ℝ) * timeStep N by linarith))
                  hR₀_Ici)
      have hgrid_shift : ∀ (m : ℤ) (s : ℝ), s = (m : ℝ) / (N : ℝ) → |s| ≤ t → ∀ x ∈ ν₀.support,
          euc1ToReal.symm (x + s) ∈ spaceGridPoint N '' (spaceGridIndices 1 N : Set (Fin 1 → ℤ)) :=
        fun m s hs hst x hx ↦ by
          obtain ⟨hxR, i0, rfl⟩ := hν₀_grid hx
          refine ⟨fun _ ↦ i0 + m * (N : ℤ), mem_spaceGridIndices_iff.mpr fun _ ↦ ?_, by
            ext r; fin_cases r; rw [euc1ToReal_symm_apply, spaceGridPoint_apply, hs]
            push_cast; field_simp⟩
          have habs : |(i0 : ℝ) / ((N : ℝ) ^ 2) + s| < (N : ℝ) :=
            lt_of_le_of_lt (abs_add_le _ _) (by linarith)
          rw [show (i0 : ℝ) / ((N : ℝ) ^ 2) + s = ((i0 + m * (N : ℤ) : ℤ) : ℝ) / ((N : ℝ) ^ 2) by
            rw [hs]; push_cast; field_simp, abs_div,
            abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ 2),
            div_lt_iff₀ (by positivity)] at habs
          have hZ : |i0 + m * (N : ℤ)| < (N : ℤ) ^ 3 := by
            exact_mod_cast (show |((i0 + m * (N : ℤ) : ℤ) : ℝ)| < ((N : ℤ) ^ 3 : ℝ) by
              have hN3 : (N : ℝ) * (N : ℝ) ^ 2 = ((N : ℤ) ^ 3 : ℝ) := by push_cast; ring
              linarith)
          exact ⟨by linarith [neg_le_of_abs_le hZ.le], le_of_abs_le hZ.le⟩
      have hVμk_fst : (liftPVF1D barycenterPVF μk).fst.support ⊆
          spaceGridPoint N '' (spaceGridIndices 1 N : Set (Fin 1 → ℤ)) := by
        have hback : (Lk + Rk).map euc1ToReal.symm = μk := by
          dsimp only [Lk, Rk, μk]; rw [← hμk, Measure.map_map euc1ToReal.symm.continuous.measurable
            euc1ToReal.continuous.measurable]; simp
        have hfst : (liftPVF1D barycenterPVF μk).fst = μk := by
          rw [liftPVF1D_def, Measure.fst, Measure.map_map measurable_fst
            (euc1ToReal.symm.continuous.measurable.prodMap euc1ToReal.symm.continuous.measurable),
            show Prod.fst ∘ Prod.map (⇑euc1ToReal.symm) (⇑euc1ToReal.symm) =
              (⇑euc1ToReal.symm) ∘ Prod.fst by rfl,
            ← Measure.map_map euc1ToReal.symm.continuous.measurable measurable_fst, ← Measure.fst,
            hPVFk, Measure.fst, Measure.map_add _ _ measurable_fst,
            Measure.map_map measurable_fst hm1, Measure.map_map measurable_fst hp1]
          simp only [Function.comp_def, Measure.map_id']; exact hback
        rw [hfst, ← hback, support_map_euc1_symm, Measure.support_add]
        rintro _ ⟨x, hx | hx, rfl⟩
        · change x ∈ (L₀.map (Homeomorph.subRight ((k : ℝ) * timeStep N))).support at hx
          rw [Measure.support_map_homeomorph] at hx; obtain ⟨y, hy, rfl⟩ := hx
          simpa [Homeomorph.subRight, sub_eq_add_neg] using hgrid_shift (-(k : ℤ))
            (-((k : ℝ) * timeStep N)) (by rw [timeStep_def]; push_cast; ring)
            (by rw [abs_neg, abs_of_nonneg (by rw [timeStep_def]; positivity)]; exact hk) y
            (Measure.support_mono (hsum0 ▸ Measure.le_add_right le_rfl) hy)
        · change x ∈ (R₀.map (Homeomorph.addRight ((k : ℝ) * timeStep N))).support at hx
          rw [Measure.support_map_homeomorph] at hx; obtain ⟨y, hy, rfl⟩ := hx
          exact hgrid_shift (k : ℤ) ((k : ℝ) * timeStep N) (by rw [timeStep_def]; push_cast; ring)
            (by rw [abs_of_nonneg (by rw [timeStep_def]; positivity)]; exact hk) y
            (Measure.support_mono (hsum0 ▸ Measure.le_add_left le_rfl) hy)
      have hvel_exact : ∀ p ∈ (liftPVF1D barycenterPVF μk).support,
          p.2 = euc1ToReal.symm (-1) ∨ p.2 = euc1ToReal.symm 1 := by
        intro p hp
        let e : (ℝ × ℝ) ≃ₜ TangentEuc 1 :=
          euc1ToReal.symm.toHomeomorph.prodCongr euc1ToReal.symm.toHomeomorph
        rw [liftPVF1D_def, hPVFk, show Prod.map (⇑euc1ToReal.symm) (⇑euc1ToReal.symm) = ⇑e by rfl,
          Measure.support_map_homeomorph _ e, Measure.support_add] at hp
        have hconst : ∀ (M : Measure ℝ) (c : ℝ) (q : ℝ × ℝ),
            q ∈ (M.map fun y ↦ (y, c)).support → q.2 = c := fun M c q hq ↦ by
          by_contra hne
          have ho : IsOpen {z : ℝ × ℝ | z.2 ≠ c} := isClosed_singleton.isOpen_compl.preimage
            continuous_snd
          exact ((Measure.mem_support_iff_forall q).mp hq _ (ho.mem_nhds hne)).ne'
            (by rw [Measure.map_apply (by fun_prop) ho.measurableSet]; simp)
        obtain ⟨q, hq | hq, rfl⟩ := hp
        · exact Or.inl (by simp [e, hconst Lk (-1) q hq])
        · exact Or.inr (by simp [e, hconst Rk 1 q hq])
      have hvelA : velApprox N (liftPVF1D barycenterPVF μk) = liftPVF1D barycenterPVF μk := by
        rw [velApprox_eq_map_velQuantizer hN1 hVμk_fst fun p hp ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          rcases hvel_exact p hp with h | h <;> rw [h, euc1ToReal.symm.norm_map] <;>
            simp [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1]]
        refine (Measure.map_congr ?_).trans Measure.map_id
        filter_upwards [ae_mem_support (liftPVF1D barycenterPVF μk)] with p hp
        have hqpm : ∀ s : ℤ, velQuantizer N (euc1ToReal.symm (s : ℝ)) = euc1ToReal.symm (s : ℝ) :=
          fun s ↦ by
            rw [velQuantizer_def]; ext r; fin_cases r
            rw [velGridPoint_apply, euc1ToReal_symm_apply]
            change (⌊(s : ℝ) * (N : ℝ)⌋ : ℝ) / (N : ℝ) = (s : ℝ)
            rw [show (s : ℝ) * (N : ℝ) = ((s * (N : ℤ) : ℤ) : ℝ) by push_cast; rfl,
              Int.floor_intCast]; push_cast; field_simp
        rcases hvel_exact p hp with h | h
        · exact Prod.ext rfl (by simpa [h] using hqpm (-1))
        · exact Prod.ext rfl (by simpa [h] using hqpm 1)
      have hstep_m : Measurable fun p : TangentEuc 1 ↦ p.1 + τ • p.2 := by fun_prop
      rw [lasInterp_eq_map_velApprox, hvelA, liftPVF1D_def, hPVFk,
        Measure.map_map euc1ToReal.continuous.measurable hstep_m,
        Measure.map_map (euc1ToReal.continuous.measurable.comp hstep_m)
          (euc1ToReal.symm.continuous.measurable.prodMap euc1ToReal.symm.continuous.measurable),
        Measure.map_add _ _ (by fun_prop), Measure.map_map (by fun_prop) hm1,
        Measure.map_map (by fun_prop) hp1, Measure.map_map (by fun_prop) (measurable_sub_const _),
        Measure.map_map (by fun_prop) (measurable_add_const _)]
      congr 1 <;> [refine Measure.map_congr (Eventually.of_forall fun x ↦ ?_);
        refine Measure.map_congr (Eventually.of_forall fun x ↦ ?_)] <;>
        (simp [Function.comp_def]; ring)
    have hind : ∀ k : ℕ, (k : ℝ) * timeStep N ≤ t →
        (lasStep N (liftPVF1D barycenterPVF) μ₀E k).map euc1ToReal =
          L₀.map (· - (k : ℝ) * timeStep N) + R₀.map (· + (k : ℝ) * timeStep N) := fun k ↦ by
      induction k with
      | zero => intro _; rw [lasStep_zero]; simpa [ν₀] using hsum0.symm
      | succ k ih =>
        intro hk1; have hst : 0 ≤ timeStep N := by rw [timeStep_def]; positivity
        have hk : (k : ℝ) * timeStep N ≤ t := by push_cast at hk1; linarith
        rw [show lasStep N (liftPVF1D barycenterPVF) μ₀E (k + 1) =
          lasInterp N (liftPVF1D barycenterPVF) μ₀E k (timeStep N) by
            rw [lasStep_succ, lasInterp_def], hstep_interp k (timeStep N) hk (ih hk)]
        push_cast; congr 1 <;> [refine Measure.map_congr (Eventually.of_forall fun x ↦ ?_);
          refine Measure.map_congr (Eventually.of_forall fun x ↦ ?_)] <;> ring
    let ℓ := Nat.floor (t * (N : ℝ)); let τ := t - (ℓ : ℝ) * timeStep N
    have hℓt : (ℓ : ℝ) * timeStep N ≤ t := by
      rw [timeStep_def, mul_one_div, div_le_iff₀ (by positivity)]
      exact Nat.floor_le (by positivity)
    rw [lasCurve1D_def]
    change (lasInterp N (liftPVF1D barycenterPVF) μ₀E ℓ τ).map euc1ToReal = _
    rw [hstep_interp ℓ τ hℓt (hind ℓ hℓt), show (ℓ : ℝ) * timeStep N + τ = t by dsimp [τ]; ring,
      barycenterLimitMeasure_def]
    change (L₀.map (· - t)) + (R₀.map (· + t)) = _
    rw [Measure.map_add _ _ (measurable_sub_const t), Measure.map_add _ _ (measurable_add_const t),
      Measure.map_smul _ (measurable_sub_const t).aemeasurable,
      Measure.map_smul _ (measurable_add_const t).aemeasurable,
      Measure.map_dirac' (measurable_sub_const t), Measure.map_dirac' (measurable_add_const t)]
    abel
  have hW_bound : ∀ᶠ N : ℕ in atTop,
      TauCeti.wassersteinEDist 1 (lasCurve1D N barycenterPVF μ₀ t) (barycenterLimitMeasure μ₀ t) ≤
        ENNReal.ofReal (spaceStep N) := by
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := by omega
    have hNbig := hNbig_of N hN
    have := hν_prob N hN
    rw [hev_eq N hN]
    refine (wassersteinEDist_barycenterLimitMeasure_le t).trans ?_
    have : IsProbabilityMeasure (spaceApprox N μ₀E) := ⟨by
      rw [spaceApprox_univ_eq_of_support_subset hN1
        (hμ₀E_supp.trans (Metric.ball_subset_ball (by linarith))), measure_univ]⟩
    have hback : μ₀ = μ₀E.map euc1ToReal := by
      rw [Measure.map_map euc1ToReal.continuous.measurable euc1ToReal.symm.continuous.measurable]
      simp
    calc TauCeti.wassersteinEDist 1 ((spaceApprox N μ₀E).map euc1ToReal) μ₀
        = TauCeti.wassersteinEDist 1 ((spaceApprox N μ₀E).map euc1ToReal) (μ₀E.map euc1ToReal) := by
          rw [← hback]
      _ ≤ (1 : ℝ≥0) * TauCeti.wassersteinEDist 1 (spaceApprox N μ₀E) μ₀E :=
          TauCeti.wassersteinEDist_map_le_mul continuous_edist.measurable
            euc1ToReal.continuous.measurable euc1ToReal.isometry.lipschitzWith _ _
      _ ≤ ENNReal.ofReal (Real.sqrt (1 : ℕ) * spaceStep N) * μ₀E univ := by
          simpa using wassersteinEDist_spaceApprox_le hN1
            (hμ₀E_supp.trans (Metric.ball_subset_ball (by linarith)))
      _ = ENNReal.ofReal (spaceStep N) := by simp
  have htend_step : Tendsto (fun N : ℕ ↦ spaceStep N) atTop (𝓝 0) := by
    simpa [spaceStep_def, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_step
    (Eventually.of_forall fun _ ↦ gWassDist_nonneg _ _) ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp htend_step)
      (Eventually.of_forall fun _ ↦ bot_le) hW_bound⟩
  have hmass_bl : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      (barycenterLimitMeasure ν t) univ = 1 := fun ν _ ↦ by
    have hm : Measurable fun u : ℝ ↦ ν.quantile u + if u < 1 / 2 then -t else t :=
      (Measure.measurable_quantile ν).add
        (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    rw [barycenterLimitMeasure_eq_map_quantile t, Measure.map_apply hm MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]; simp
  filter_upwards [hW_bound, eventually_ge_atTop N₀] with N hWN hN
  have := hν_prob N hN
  have hml : (barycenterLimitMeasure μ₀ t) univ = 1 := hmass_bl μ₀
  have hma : (lasCurve1D N barycenterPVF μ₀ t) univ = 1 := by rw [hev_eq N hN]; exact hmass_bl _
  have : IsFiniteMeasure (barycenterLimitMeasure μ₀ t) := ⟨by rw [hml]; simp⟩
  have : IsFiniteMeasure (lasCurve1D N barycenterPVF μ₀ t) := ⟨by rw [hma]; simp⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by rw [spaceStep_def]; positivity), ofReal_gWassDist]
  exact (genWassersteinEDist_le_mul_wassersteinEDist 1 1 1 (hma.trans hml.symm)).trans
    (by simpa using hWN)

theorem prop_2_9_dirac_splitting (x₀ t : ℝ) :
    barycenterLimitMeasure (Measure.dirac x₀) t =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (x₀ + t) + (1 / 2 : ℝ≥0∞) • Measure.dirac (x₀ - t) := by
  have hIic : ∀ x : ℝ, (Measure.dirac x₀).real (Iic x) = if x₀ ≤ x then 1 else 0 := fun x ↦ by
    rw [Measure.real, Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply]
    simp only [mem_Iic, Pi.one_apply]; split_ifs <;> simp
  have hbar : barycenter (Measure.dirac x₀) = x₀ := by
    rw [barycenter_def, show {x : ℝ | (Measure.dirac x₀).real (Iic x) ≤ 1 / 2} = Iio x₀ by
      ext x; simp only [mem_ofPred_eq, mem_Iio, hIic]; split_ifs <;> constructor <;>
        intro h <;> linarith, csSup_Iio]
  rw [barycenterLimitMeasure_def, hbar,
    show (Measure.dirac x₀).restrict (Iio x₀) = 0 by
      rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ measurableSet_Iio]; simp,
    show (Measure.dirac x₀).restrict (Ioi x₀) = 0 by
      rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ measurableSet_Ioi]; simp,
    show (Measure.dirac x₀).real (Iic x₀) = 1 by simp [hIic],
    show (Measure.dirac x₀).real (Iio x₀) = 0 by
      rw [Measure.real, Measure.dirac_apply' _ measurableSet_Iio]; simp]
  simp only [Measure.map_zero, zero_add, sub_zero]; norm_num
  rw [show (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]; simp


end

end

end Papers.arxiv_2203_14515
