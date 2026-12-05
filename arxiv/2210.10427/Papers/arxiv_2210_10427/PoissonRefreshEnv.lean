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
public import Papers.arxiv_2210_10427.Environments

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.IdentDistribIndep
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Poisson-Refreshed Dynamic Continuous-Time Spin Environments

This module defines the Poisson-refreshed i.i.d. continuous-time spin environment
`poissonRefreshEnv` on `(ℕ → ℝ≥0) × (ℕ → ℤ → Bool)` driven by a unit-rate Poisson clock and
an i.i.d. sequence of spatial spin configurations with marginal `μ : Measure (ℤ → Bool)`. It
proves measurability, everywhere right-continuity, space-time stationarity (whenever `μ` is
invariant under spatial shifts), and time-reversibility.

## Main declarations

- `Papers.«arxiv-2210.10427».poissonRefreshEnv`,
  `Papers.«arxiv-2210.10427».poissonRefreshMeasure`: Poisson-refreshed continuous-time environment
  and its canonical probability measure.
- `Papers.«arxiv-2210.10427».isRightContinuous_poissonRefreshEnv`,
  `Papers.«arxiv-2210.10427».isPoissonRandomMeasure_poissonRefreshEnv`: everywhere right-continuity
  and Poisson random-measure law of the refresh clock.
- `Papers.«arxiv-2210.10427».isStationaryContEnv_poissonRefreshEnv`,
  `Papers.«arxiv-2210.10427».isReversibleContEnv_poissonRefreshEnv`: space-time stationarity and
  time-reversibility of `poissonRefreshEnv`.

## Source correspondence

- `antisymmetry.tex`, Section 2.1 and Section 1 (L86, L128–L137): construction of
  right-continuous, space-time stationary, time-reversible dynamic continuous-time environments
  used by the witnesses in `NonMirrorEnv.lean` and `ContinuousWitness.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2210_10427

open MeasureTheory ProbabilityTheory Filter Function TauCeti TauCeti.Probability
open scoped Topology ENNReal NNReal

section PoissonRefreshEnv

/-- Continuous-time Poisson-refreshed environment built from exponential interarrivals `ω.1` and
an i.i.d. sequence of spatial configurations `ω.2`: `poissonRefreshEnv t ω = ω.2 (N_t(ω.1))`. -/
noncomputable def poissonRefreshEnv (t : ℝ≥0) (ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool)) : ℤ → Bool :=
  ω.2 (renewalCountNat (fun k w ↦ w.1 k) t ω)

/-- Definitional expansion of `poissonRefreshEnv`. -/
theorem poissonRefreshEnv_def (t : ℝ≥0) (ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool)) :
    poissonRefreshEnv t ω = ω.2 (renewalCountNat (fun k w ↦ w.1 k) t ω) := rfl

private lemma measurable_eval_nat_env {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {k : Ω → ℕ} {g : ℕ → Ω → α} (hk : Measurable k) (hg : ∀ n, Measurable (g n)) :
    Measurable fun ω ↦ g (k ω) ω := by
  intro s hs
  have hpre : (fun ω ↦ g (k ω) ω) ⁻¹' s = ⋃ n : ℕ, k ⁻¹' {n} ∩ g n ⁻¹' s := by
    ext ω
    simp [Set.mem_iUnion]
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hk (measurableSet_singleton n)).inter (hg n hs)

private lemma measurable_eval_fin_env {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {N : ℕ} {k : Ω → Fin N} {g : Fin N → Ω → α} (hk : Measurable k)
    (hg : ∀ n, Measurable (g n)) :
    Measurable fun ω ↦ g (k ω) ω := by
  intro s hs
  have hpre : (fun ω ↦ g (k ω) ω) ⁻¹' s = ⋃ n : Fin N, k ⁻¹' {n} ∩ g n ⁻¹' s := by
    ext ω
    simp [Set.mem_iUnion]
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hk (measurableSet_singleton n)).inter (hg n hs)

private lemma measurable_measure_restrict {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) : Measurable (fun μ : Measure α ↦ μ.restrict s) :=
  Measure.measurable_of_measurable_coe _ fun A hA ↦ by
    simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hs)

/-- `poissonRefreshEnv t` is measurable for every `t : ℝ≥0`. -/
@[fun_prop]
theorem measurable_poissonRefreshEnv (t : ℝ≥0) : Measurable (poissonRefreshEnv t) :=
  measurable_eval_nat_env
    (measurable_renewalCountNat (fun k ↦ (measurable_pi_apply k).comp measurable_fst) t)
    fun n ↦ (measurable_pi_apply n).comp measurable_snd

/-- Every path `t ↦ poissonRefreshEnv t ω` is everywhere right-continuous. -/
theorem isRightContinuous_poissonRefreshEnv (ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool)) :
    IsRightContinuous (fun t ↦ poissonRefreshEnv t ω) := by
  intro t
  refine tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ s in 𝓝[>] t,
      renewalCountNat (fun k w ↦ w.1 k) s ω = renewalCountNat (fun k w ↦ w.1 k) t ω :=
    (eventually_renewalCountNat_eq_nhdsGE _ t ω).filter_mono
      (nhdsWithin_mono t Set.Ioi_subset_Ici_self)
  filter_upwards [hev] with s hs
  simp only [poissonRefreshEnv_def, hs]

/-- Canonical product measure on `(ℕ → ℝ≥0) × (ℕ → ℤ → Bool)` with unit-rate exponential
interarrivals and i.i.d. `μ`-distributed configurations. -/
noncomputable def poissonRefreshMeasure (μ : Measure (ℤ → Bool)) :
    Measure ((ℕ → ℝ≥0) × (ℕ → ℤ → Bool)) :=
  (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1).prod (Measure.infinitePi fun _ : ℕ ↦ μ)

/-- Definitional expansion of `poissonRefreshMeasure`. -/
theorem poissonRefreshMeasure_def (μ : Measure (ℤ → Bool)) :
    poissonRefreshMeasure μ =
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1).prod (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  rfl

instance instIsProbabilityMeasurePoissonRefreshMeasure (μ : Measure (ℤ → Bool))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (poissonRefreshMeasure μ) := by
  have : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  dsimp only [poissonRefreshMeasure]
  infer_instance

private lemma renewalArrivalMeasure_fst_eq :
    (fun ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) ↦ renewalArrivalMeasure (fun k w ↦ w.1 k) ω) =
      (renewalArrivalMeasure fun k (w : ℕ → ℝ≥0) ↦ w k) ∘ Prod.fst :=
  funext fun ω ↦ renewalArrivalMeasure_comp (fun k (w : ℕ → ℝ≥0) ↦ w k) Prod.fst ω

/-- The clock point process `renewalArrivalMeasure (fun k w ↦ w.1 k)` is a unit-rate Poisson
random measure on `ℝ≥0` under `poissonRefreshMeasure μ`. -/
theorem isPoissonRandomMeasure_poissonRefreshEnv (μ : Measure (ℤ → Bool))
    [IsProbabilityMeasure μ] :
    IsPoissonRandomMeasure (poissonRefreshMeasure μ)
      (fun ω ↦ renewalArrivalMeasure (fun k w ↦ w.1 k) ω) nnvolume := by
  let Q₁ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  have : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hQ₁ : IsProbabilityMeasure Q₁ := inferInstance
  have hP₁ : IsPoissonRandomMeasure Q₁ (renewalArrivalMeasure fun k (w : ℕ → ℝ≥0) ↦ w k)
      (ENNReal.ofReal 1 • nnvolume) := by
    refine isPoissonRandomMeasure_renewalArrivalMeasure zero_lt_one
      (fun k ↦ measurable_pi_apply k) (iIndepFun_eval_infinitePi _) fun k ↦ ?_
    refine ⟨measurable_coe_nnreal_real.comp_aemeasurable (measurable_pi_apply k).aemeasurable, ?_⟩
    have hcomp : (fun w : ℕ → ℝ≥0 ↦ (w k : ℝ)) = NNReal.toReal ∘ fun w : ℕ → ℝ≥0 ↦ w k := rfl
    rw [hcomp, ← Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply k),
      Measure.infinitePi_map_eval, nnrealExpMeasure_def,
      Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_pos_expMeasure (1 : ℝ)] with x hx
    exact Real.coe_toNNReal x hx.le
  have hP₁' : IsPoissonRandomMeasure Q₁ (renewalArrivalMeasure fun k (w : ℕ → ℝ≥0) ↦ w k)
      nnvolume := by simpa using hP₁
  have hm₁ : Measurable (renewalArrivalMeasure fun k (w : ℕ → ℝ≥0) ↦ w k) :=
    measurable_renewalArrivalMeasure fun k ↦ measurable_pi_apply k
  have hm₂ : Measurable fun ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) ↦
      renewalArrivalMeasure (fun k w ↦ w.1 k) ω := by
    rw [renewalArrivalMeasure_fst_eq]
    exact hm₁.comp measurable_fst
  have hid : IdentDistrib (renewalArrivalMeasure fun k (w : ℕ → ℝ≥0) ↦ w k)
      (fun ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) ↦ renewalArrivalMeasure (fun k w ↦ w.1 k) ω)
      Q₁ (poissonRefreshMeasure μ) := by
    refine ⟨hm₁.aemeasurable, hm₂.aemeasurable, ?_⟩
    have hfst : (poissonRefreshMeasure μ).map Prod.fst = Q₁ := by
      dsimp only [poissonRefreshMeasure, Q₁]
      exact measurePreserving_fst.map_eq
    rw [renewalArrivalMeasure_fst_eq, ← Measure.map_map hm₁ measurable_fst, hfst]
  exact hP₁'.of_identDistrib hm₂ hid

private lemma ae_poissonRefreshEnv_bridge (μ : Measure (ℤ → Bool)) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(poissonRefreshMeasure μ),
      ∀ s : ℝ≥0,
        ⌊((renewalArrivalMeasure (fun k w ↦ w.1 k) ω) (Set.Ioc 0 s)).toNNReal⌋₊ =
          renewalCountNat (fun k w ↦ w.1 k) s ω := by
  let Q₁ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  have : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hQ₁ : IsProbabilityMeasure Q₁ := inferInstance
  have hind : iIndepFun (fun k (w : ℕ → ℝ≥0) ↦ w k) Q₁ := iIndepFun_eval_infinitePi _
  have hlaw : ∀ k, HasLaw (fun w : ℕ → ℝ≥0 ↦ (w k : ℝ)) (expMeasure (1 : ℝ≥0)) Q₁ := fun k ↦ by
    refine ⟨(measurable_coe_nnreal_real.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
    have hcomp : (fun w : ℕ → ℝ≥0 ↦ (w k : ℝ)) = NNReal.toReal ∘ fun w : ℕ → ℝ≥0 ↦ w k := rfl
    rw [hcomp, ← Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply k),
      Measure.infinitePi_map_eval, nnrealExpMeasure_def,
      Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    simp only [NNReal.coe_one]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_pos_expMeasure (1 : ℝ)] with x hx
    exact Real.coe_toNNReal x hx.le
  have hioc : ∀ᵐ w ∂Q₁, ∀ s : ℝ≥0,
      renewalArrivalMeasure (fun k (w' : ℕ → ℝ≥0) ↦ w' k) w (Set.Ioc 0 s) =
        (renewalCountNat (fun k (w' : ℕ → ℝ≥0) ↦ w' k) s w : ℝ≥0∞) :=
    ae_renewalArrivalMeasure_Ioc_eq_of_expMeasure hind hlaw
  have hiocP : ∀ᵐ ω ∂(poissonRefreshMeasure μ), ∀ s : ℝ≥0,
      renewalArrivalMeasure (fun k (w' : ℕ → ℝ≥0) ↦ w' k) ω.1 (Set.Ioc 0 s) =
        (renewalCountNat (fun k (w' : ℕ → ℝ≥0) ↦ w' k) s ω.1 : ℝ≥0∞) :=
    measurePreserving_fst.quasiMeasurePreserving.ae hioc
  filter_upwards [hiocP] with ω hω s
  have hcnt : renewalCountNat (fun k w ↦ w.1 k) s ω =
      renewalCountNat (fun k (w' : ℕ → ℝ≥0) ↦ w' k) s ω.1 :=
    renewalCountNat_comp (fun k (w' : ℕ → ℝ≥0) ↦ w' k) Prod.fst s ω
  rw [renewalArrivalMeasure_comp (fun k (w' : ℕ → ℝ≥0) ↦ w' k) Prod.fst ω, hω s, hcnt]
  simp

private lemma identDistrib_of_finite_cylinders {Ω ι α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ι → α}
    (hX : Measurable X) (hY : Measurable Y)
    (hfin : ∀ F : Finset ι,
      IdentDistrib (fun ω (i : F) ↦ X ω i.1) (fun ω (i : F) ↦ Y ω i.1) P P) :
    IdentDistrib X Y P P := by
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨hX.aemeasurable, hY.aemeasurable, ?_⟩
  ext S hS
  refine MeasurableSpace.induction_on_inter generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (by simp) (fun T hT ↦ ?_)
    (fun T hT h ↦ ?_) (fun f hdf hfm h ↦ ?_) S hS
  · rw [mem_measurableCylinders] at hT
    obtain ⟨F, B, hB, rfl⟩ := hT
    rw [Measure.map_apply hX hB.cylinder, Measure.map_apply hY hB.cylinder]
    have h1 : X ⁻¹' cylinder F B = (fun ω (i : F) ↦ X ω i.1) ⁻¹' B := rfl
    have h2 : Y ⁻¹' cylinder F B = (fun ω (i : F) ↦ Y ω i.1) ⁻¹' B := rfl
    rw [h1, h2]
    exact (hfin F).measure_mem_eq hB
  · rw [measure_compl hT (measure_ne_top _ _), measure_compl hT (measure_ne_top _ _),
      measure_univ, measure_univ, h]
  · simp_rw [measure_iUnion hdf hfm, h]

private lemma nnvolume_shift_map (r : ℝ≥0) :
    (nnvolume.restrict (Set.Ioi r)).map (fun u ↦ u - r) = nnvolume := by
  have hsub : Measurable (fun u : ℝ≥0 ↦ u - r) := measurable_id.sub measurable_const
  refine Measure.ext_of_Iic' _ _ (fun a ↦ ?_) (fun a ↦ ?_)
  · rw [Measure.map_apply hsub measurableSet_Iic, Measure.restrict_apply (hsub measurableSet_Iic)]
    have hset : (fun u : ℝ≥0 ↦ u - r) ⁻¹' Set.Iic a ∩ Set.Ioi r = Set.Ioc r (r + a) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc,
        tsub_le_iff_right, add_comm a r]
      exact and_comm
    rw [hset, nnvolume_Ioc]
    exact ENNReal.coe_ne_top
  · rw [Measure.map_apply hsub measurableSet_Iic, Measure.restrict_apply (hsub measurableSet_Iic)]
    have hset : (fun u : ℝ≥0 ↦ u - r) ⁻¹' Set.Iic a ∩ Set.Ioi r = Set.Ioc r (r + a) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc,
        tsub_le_iff_right, add_comm a r]
      exact and_comm
    rw [hset, nnvolume_Ioc, nnvolume_Iic]
    simp

private lemma nnvolume_Ioo_rev_map (T : ℝ≥0) :
    (nnvolume.restrict (Set.Ioo 0 T)).map (fun u ↦ T - u) = nnvolume.restrict (Set.Ioo 0 T) := by
  have hsub : Measurable (fun u : ℝ≥0 ↦ T - u) := measurable_const.sub measurable_id
  refine Measure.ext_of_Iic' _ _ (fun a ↦ ?_) (fun a ↦ ?_)
  · rw [Measure.map_apply hsub measurableSet_Iic, Measure.restrict_apply (hsub measurableSet_Iic)]
    exact measure_ne_top_of_subset Set.inter_subset_right
      (by rw [nnvolume_Ioo]; exact ENNReal.coe_ne_top)
  · rw [Measure.map_apply hsub measurableSet_Iic, Measure.restrict_apply (hsub measurableSet_Iic),
      Measure.restrict_apply measurableSet_Iic]
    rcases le_or_gt T a with hTa | haT
    · have h1 : (fun u : ℝ≥0 ↦ T - u) ⁻¹' Set.Iic a ∩ Set.Ioo 0 T = Set.Ioo 0 T := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
          and_iff_right_iff_imp]
        intro _; exact le_trans tsub_le_self hTa
      have h2 : Set.Iic a ∩ Set.Ioo 0 T = Set.Ioo 0 T := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, and_iff_right_iff_imp]
        intro hu; exact le_trans hu.2.le hTa
      rw [h1, h2]
    · have h1 : (fun u : ℝ≥0 ↦ T - u) ⁻¹' Set.Iic a ∩ Set.Ioo 0 T = Set.Ico (T - a) T := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ico]
        constructor
        · rintro ⟨hu1, _, hu3⟩
          exact ⟨tsub_le_iff_right.mpr ((tsub_le_iff_right.mp hu1).trans_eq (add_comm a u)), hu3⟩
        · rintro ⟨hu1, hu2⟩
          exact ⟨tsub_le_iff_right.mpr ((tsub_le_iff_right.mp hu1).trans_eq (add_comm u a)),
            lt_of_lt_of_le (tsub_pos_of_lt haT) hu1, hu2⟩
      have h2 : Set.Iic a ∩ Set.Ioo 0 T = Set.Ioc 0 a := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt haT⟩⟩
      rw [h1, h2, nnvolume_Ico, nnvolume_Ioc, tsub_zero, tsub_tsub_cancel_of_le haT.le]

private lemma indepFun_prod_fst_snd_lift {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSpace β]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f : Ω₁ → α} {g : Ω₁ → β} (hf : Measurable f) (hg : Measurable g)
    (hfg : IndepFun f g P₁) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ f p.1) (fun p : Ω₁ × Ω₂ ↦ (g p.1, p.2)) (P₁.prod P₂) := by
  have hmap : (P₁.prod P₂).map (fun p : Ω₁ × Ω₂ ↦ (f p.1, (g p.1, p.2))) =
      ((P₁.prod P₂).map (fun p : Ω₁ × Ω₂ ↦ f p.1)).prod
        ((P₁.prod P₂).map (fun p : Ω₁ × Ω₂ ↦ (g p.1, p.2))) := by
    have h1 : (fun p : Ω₁ × Ω₂ ↦ f p.1) = f ∘ Prod.fst := rfl
    have h2 : (fun p : Ω₁ × Ω₂ ↦ (g p.1, p.2)) = Prod.map g id := rfl
    have h3 : (fun p : Ω₁ × Ω₂ ↦ (f p.1, (g p.1, p.2))) =
        MeasurableEquiv.prodAssoc ∘ Prod.map (fun w ↦ (f w, g w)) id := rfl
    rw [h1, h2, h3, ← Measure.map_map hf measurable_fst, measurePreserving_fst.map_eq,
      ← Measure.map_prod_map _ _ hg measurable_id, Measure.map_id,
      ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
        ((hf.prodMk hg).prodMap measurable_id),
      ← Measure.map_prod_map _ _ (hf.prodMk hg) measurable_id, Measure.map_id,
      hfg.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable, Measure.prodAssoc_prod]
  exact (indepFun_iff_map_prod_eq_prod_map_map (hf.comp measurable_fst).aemeasurable
    ((hg.comp measurable_fst).prodMk measurable_snd).aemeasurable).mpr hmap

/-- **Space-time stationarity of `poissonRefreshEnv`**: whenever `μ` is invariant under
`shiftConfig x` for every `x : ℤ`, `poissonRefreshEnv` is space-time stationary under
`poissonRefreshMeasure μ`. -/
theorem isStationaryContEnv_poissonRefreshEnv (μ : Measure (ℤ → Bool))
    [IsProbabilityMeasure μ] (hμ_shift : ∀ x : ℤ, μ.map (shiftConfig x) = μ) :
    IsStationaryContEnv (poissonRefreshMeasure μ) poissonRefreshEnv := by
  let P := poissonRefreshMeasure μ
  let Q₁ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  let Q₂ : Measure (ℕ → ℤ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ
  have : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hQ₁ : IsProbabilityMeasure Q₁ := inferInstance
  have hQ₂ : IsProbabilityMeasure Q₂ := inferInstance
  let M : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) → Measure ℝ≥0 :=
    fun ω ↦ renewalArrivalMeasure (fun k w ↦ w.1 k) ω
  let M₀ : (ℕ → ℝ≥0) → Measure ℝ≥0 := renewalArrivalMeasure fun k (w : ℕ → ℝ≥0) ↦ w k
  have hM₀ : Measurable M₀ := measurable_renewalArrivalMeasure fun k ↦ measurable_pi_apply k
  have hM := isPoissonRandomMeasure_poissonRefreshEnv μ
  have hfst : P.map Prod.fst = Q₁ := by
    dsimp only [P, poissonRefreshMeasure, Q₁]; exact measurePreserving_fst.map_eq
  have hsnd : P.map Prod.snd = Q₂ := by
    dsimp only [P, poissonRefreshMeasure, Q₂]; exact measurePreserving_snd.map_eq
  have hM₁ : IsPoissonRandomMeasure Q₁ M₀ nnvolume := by
    refine hM.of_identDistrib hM₀ ⟨hM.measurable.aemeasurable, hM₀.aemeasurable, ?_⟩
    change P.map M = Q₁.map M₀
    rw [show M = M₀ ∘ Prod.fst from renewalArrivalMeasure_fst_eq,
      ← Measure.map_map hM₀ measurable_fst, hfst]
  have hbridge := ae_poissonRefreshEnv_bridge μ
  intro r x
  have hsub_r : Measurable (fun u : ℝ≥0 ↦ u - r) := measurable_id.sub measurable_const
  have hmeasL : Measurable fun ω ↦ contEnvShift r x (fun s ↦ poissonRefreshEnv s ω) :=
    (measurable_contEnvShift r x).comp (measurable_pi_iff.mpr measurable_poissonRefreshEnv)
  have hmeasR : Measurable fun ω s ↦ poissonRefreshEnv s ω :=
    measurable_pi_iff.mpr measurable_poissonRefreshEnv
  refine identDistrib_of_finite_cylinders hmeasL hmeasR fun F ↦ ?_
  let M_past : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) → Measure ℝ≥0 :=
    fun ω ↦ (M ω).restrict (Set.Iic r)
  let M_fut : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) → Measure ℝ≥0 :=
    fun ω ↦ ((M ω).restrict (Set.Ioi r)).map (fun u ↦ u - r)
  have hMp_meas : Measurable M_past :=
    (measurable_measure_restrict measurableSet_Iic).comp hM.measurable
  have hMf_meas : Measurable M_fut :=
    (Measure.measurable_map _ hsub_r).comp
      ((measurable_measure_restrict measurableSet_Ioi).comp hM.measurable)
  have hMp_fut_indep : IndepFun M_past (fun ω ↦ (M_fut ω, ω.2)) P := by
    have hdisj : Disjoint (Set.Iic r) (Set.Ioi r) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h2 h1
    have hind₁ := (hM₁.indepFun_restrict measurableSet_Iic measurableSet_Ioi hdisj).comp
      measurable_id (Measure.measurable_map _ hsub_r)
    have hl := indepFun_prod_fst_snd_lift ((measurable_measure_restrict measurableSet_Iic).comp hM₀)
      ((Measure.measurable_map _ hsub_r).comp
        ((measurable_measure_restrict measurableSet_Ioi).comp hM₀))
      hind₁ (P₂ := Q₂)
    have hM_eq : M = M₀ ∘ Prod.fst := renewalArrivalMeasure_fst_eq
    dsimp only [P, poissonRefreshMeasure]
    simpa only [M_past, M_fut, hM_eq, Function.comp_apply] using hl
  have hMf_prm : IsPoissonRandomMeasure P M_fut nnvolume := by
    have h1 := (hM.restrict (s := Set.Ioi r) measurableSet_Ioi).map hsub_r
    rwa [nnvolume_shift_map r] at h1
  have hMf_id : IdentDistrib M_fut M P P := hMf_prm.identDistrib hM
  let K : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) → ℕ := fun ω ↦ ⌊(M_past ω (Set.Ioc 0 r)).toNNReal⌋₊
  have hK_meas : Measurable K :=
    ((Measure.measurable_coe measurableSet_Ioc).comp hMp_meas).ennreal_toNNReal.nat_floor
  have hK_indep : IndepFun K (fun ω ↦ (M_fut ω, ω.2)) P :=
    hMp_fut_indep.comp ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor)
      measurable_id
  have hshift_law (k : ℕ) :
      IdentDistrib (fun ω ↦ (M_fut ω, fun m ↦ shiftConfig x (ω.2 (k + m))))
        (fun ω ↦ (M ω, ω.2)) P P := by
    have hMω₂ : IndepFun M (fun ω ↦ ω.2) P := by
      have hEq : M = M₀ ∘ Prod.fst := renewalArrivalMeasure_fst_eq
      dsimp only [P, poissonRefreshMeasure]
      rw [hEq]
      exact (indepFun_prod measurable_id measurable_id).comp hM₀ measurable_id
    have hMf_ω₂ : IndepFun M_fut (fun ω m ↦ shiftConfig x (ω.2 (k + m))) P := by
      let f₁ : (ℕ → ℝ≥0) → Measure ℝ≥0 := fun w ↦ ((M₀ w).restrict (Set.Ioi r)).map (fun u ↦ u - r)
      let f₂ : (ℕ → ℤ → Bool) → (ℕ → ℤ → Bool) := fun ζ m ↦ shiftConfig x (ζ (k + m))
      have hf₁ : Measurable f₁ := (Measure.measurable_map _ hsub_r).comp
        ((measurable_measure_restrict measurableSet_Ioi).comp hM₀)
      have hf₂ : Measurable f₂ :=
        measurable_pi_iff.mpr fun m ↦ (measurable_shiftConfig x).comp (measurable_pi_apply (k + m))
      have heq1 : M_fut = f₁ ∘ Prod.fst := by
        funext ω
        dsimp only [M_fut, f₁, Function.comp_apply]
        rw [show M ω = M₀ ω.1 from congrFun renewalArrivalMeasure_fst_eq ω]
      dsimp only [P, poissonRefreshMeasure]
      rw [heq1]
      exact (indepFun_prod measurable_id measurable_id).comp hf₁ hf₂
    have hω₂_id :
        IdentDistrib (fun ω m ↦ shiftConfig x (ω.2 (k + m))) (fun ω ↦ ω.2) P P := by
      have hid_pi :
          IdentDistrib (fun ζ : ℕ → ℤ → Bool ↦ fun m ↦ shiftConfig x (ζ (k + m))) id Q₂ Q₂ := by
        refine ⟨(measurable_pi_iff.mpr fun m ↦ (measurable_shiftConfig x).comp
          (measurable_pi_apply (k + m))).aemeasurable, measurable_id.aemeasurable, ?_⟩
        rw [Measure.map_id]
        have hm₁ : Measurable (fun (ζ : ℕ → ℤ → Bool) m ↦ shiftConfig x (ζ m)) :=
          measurable_pi_iff.mpr fun m ↦ (measurable_shiftConfig x).comp (measurable_pi_apply m)
        have hm₂ : Measurable (fun (ζ : ℕ → ℤ → Bool) m ↦ ζ (k + m)) :=
          measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (k + m)
        rw [show (fun (ζ : ℕ → ℤ → Bool) m ↦ shiftConfig x (ζ (k + m))) =
              (fun (ζ : ℕ → ℤ → Bool) m ↦ shiftConfig x (ζ m)) ∘ (fun ζ m ↦ ζ (k + m)) from rfl,
          ← Measure.map_map hm₁ hm₂,
          Measure.map_infinitePi_infinitePi_of_inj (add_right_injective k)]
        have hi := (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)).comp
          (fun _ ↦ shiftConfig x) (fun _ ↦ measurable_shiftConfig x)
        have hm_shift := hi.map_fun_eq_infinitePi_map
          (fun m ↦ (measurable_shiftConfig x).comp (measurable_pi_apply m))
        dsimp only [Q₂]
        rw [show (fun (ζ : ℕ → ℤ → Bool) m ↦ shiftConfig x (ζ m)) =
              fun ζ m ↦ (shiftConfig x ∘ fun w : ℕ → ℤ → Bool ↦ w m) ζ from rfl, hm_shift]
        congr 1; funext m
        rw [← Measure.map_map (measurable_shiftConfig x) (measurable_pi_apply m),
          Measure.infinitePi_map_eval, hμ_shift x]
      have hm_snd : Measurable fun (ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool)) m ↦
          shiftConfig x (ω.2 (k + m)) :=
        measurable_pi_iff.mpr fun m ↦
          (measurable_shiftConfig x).comp ((measurable_pi_apply (k + m)).comp measurable_snd)
      have hm_shift_k : Measurable fun (ζ : ℕ → ℤ → Bool) m ↦ shiftConfig x (ζ (k + m)) :=
        measurable_pi_iff.mpr fun m ↦ (measurable_shiftConfig x).comp (measurable_pi_apply (k + m))
      refine ⟨hm_snd.aemeasurable, measurable_snd.aemeasurable, ?_⟩
      change P.map ((fun (ζ : ℕ → ℤ → Bool) m ↦ shiftConfig x (ζ (k + m))) ∘ Prod.snd) =
        P.map Prod.snd
      rw [← Measure.map_map hm_shift_k measurable_snd, hsnd, hid_pi.map_eq, Measure.map_id]
    exact hMf_id.prodMk hω₂_id hMf_ω₂ hMω₂
  have hae_K : ∀ᵐ ω ∂P, ∀ i : F,
      K ω = ⌊(M ω (Set.Ioc 0 r)).toNNReal⌋₊ ∧
      renewalCountNat (fun k w ↦ w.1 k) (r + i.1) ω =
        K ω + ⌊(M_fut ω (Set.Ioc 0 i.1)).toNNReal⌋₊ ∧
      renewalCountNat (fun k w ↦ w.1 k) i.1 ω = ⌊(M ω (Set.Ioc 0 i.1)).toNNReal⌋₊ := by
    have hfin_r := hM.ae_exists_eq_natCast (A := Set.Ioc 0 r) measurableSet_Ioc
      (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
    have hfin_F : ∀ᵐ ω ∂P, ∀ i : F, ∃ n : ℕ, M_fut ω (Set.Ioc 0 i.1) = n := by
      rw [ae_all_iff]
      exact fun i ↦ hMf_prm.ae_exists_eq_natCast (A := Set.Ioc 0 i.1) measurableSet_Ioc
        (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
    filter_upwards [hbridge, hfin_r, hfin_F] with ω hbr ⟨n_r, hn_r⟩ hfin i
    obtain ⟨n_f, hn_f⟩ := hfin i
    have hKIoc : M_past ω (Set.Ioc 0 r) = M ω (Set.Ioc 0 r) := by
      simp only [M_past, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr Set.Ioc_subset_Iic_self]
    have hKeq : K ω = ⌊(M ω (Set.Ioc 0 r)).toNNReal⌋₊ := by simp only [K, hKIoc]
    have hMf_eq : M_fut ω (Set.Ioc 0 i.1) = M ω (Set.Ioc r (r + i.1)) := by
      dsimp only [M_fut]
      rw [Measure.map_apply hsub_r measurableSet_Ioc,
        Measure.restrict_apply (hsub_r measurableSet_Ioc)]
      congr 1; ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ioi,
        tsub_pos_iff_lt, tsub_le_iff_right, add_comm i.1 r]
      exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h1⟩⟩
    have hadd : M ω (Set.Ioc 0 (r + i.1)) = M ω (Set.Ioc 0 r) + M_fut ω (Set.Ioc 0 i.1) := by
      rw [hMf_eq, ← measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        Set.Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ r from bot_le) le_self_add]
    refine ⟨hKeq, ?_, (hbr i.1).symm⟩
    rw [← hbr (r + i.1)]
    change ⌊(M ω (Set.Ioc 0 (r + i.1))).toNNReal⌋₊ = _
    rw [hadd, hKeq, hn_r, hn_f]
    simp only [← Nat.cast_add, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  have hLHS_meas :
      Measurable fun ω (i : F) ↦ contEnvShift r x (fun s ↦ poissonRefreshEnv s ω) i.1 :=
    measurable_pi_iff.mpr fun i ↦ (measurable_shiftConfig x).comp (measurable_poissonRefreshEnv _)
  have hRHS_meas : Measurable fun ω (i : F) ↦ poissonRefreshEnv i.1 ω :=
    measurable_pi_iff.mpr fun i ↦ measurable_poissonRefreshEnv i.1
  refine ⟨hLHS_meas.aemeasurable, hRHS_meas.aemeasurable, ?_⟩
  ext B hB
  rw [Measure.map_apply hLHS_meas hB, Measure.map_apply hRHS_meas hB]
  let evalF : Measure ℝ≥0 × (ℕ → ℤ → Bool) → (F → ℤ → Bool) :=
    fun p i ↦ p.2 ⌊(p.1 (Set.Ioc 0 i.1)).toNNReal⌋₊
  have hevalF : Measurable evalF := measurable_pi_iff.mpr fun i ↦
    measurable_eval_nat_env
      (((Measure.measurable_coe measurableSet_Ioc).comp measurable_fst).ennreal_toNNReal.nat_floor)
      fun n ↦ (measurable_pi_apply n).comp measurable_snd
  have hsetL : (fun ω (i : F) ↦ contEnvShift r x (fun s ↦ poissonRefreshEnv s ω) i.1) ⁻¹' B =ᵐ[P]
      {ω | evalF (M_fut ω, fun m ↦ shiftConfig x (ω.2 (K ω + m))) ∈ B} := by
    filter_upwards [hae_K] with ω hω
    have hfun : (fun i : F ↦ contEnvShift r x (fun s ↦ poissonRefreshEnv s ω) i.1) =
        evalF (M_fut ω, fun m ↦ shiftConfig x (ω.2 (K ω + m))) := by
      ext i z
      simp only [contEnvShift_apply, poissonRefreshEnv_def, evalF, (hω i).2.1]
    simp only [Set.mem_preimage, hfun]
  have hsetR :
      (fun ω (i : F) ↦ poissonRefreshEnv i.1 ω) ⁻¹' B =ᵐ[P] {ω | evalF (M ω, ω.2) ∈ B} := by
    filter_upwards [hae_K] with ω hω
    have hfun : (fun i : F ↦ poissonRefreshEnv i.1 ω) = evalF (M ω, ω.2) := by
      ext i z
      simp only [poissonRefreshEnv_def, evalF, (hω i).2.2]
    simp only [Set.mem_preimage, hfun]
  rw [measure_congr hsetL, measure_congr hsetR]
  have hpart : {ω | evalF (M_fut ω, fun m ↦ shiftConfig x (ω.2 (K ω + m))) ∈ B} =
      ⋃ k : ℕ, {ω | K ω = k} ∩ {ω | evalF (M_fut ω, fun m ↦ shiftConfig x (ω.2 (k + m))) ∈ B} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨K ω, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
  have hdisj : Pairwise (Disjoint on fun k : ℕ ↦
      {ω | K ω = k} ∩ {ω | evalF (M_fut ω, fun m ↦ shiftConfig x (ω.2 (k + m))) ∈ B}) :=
    fun a b hab ↦ Set.disjoint_left.mpr fun _ ⟨ha, _⟩ ⟨hb, _⟩ ↦ hab (ha.symm.trans hb)
  have hm_term (k : ℕ) : MeasurableSet
      ({ω | K ω = k} ∩ {ω | evalF (M_fut ω, fun m ↦ shiftConfig x (ω.2 (k + m))) ∈ B}) := by
    have hm_snd : Measurable fun (ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool)) m ↦
        shiftConfig x (ω.2 (k + m)) :=
      measurable_pi_iff.mpr fun m ↦
        (measurable_shiftConfig x).comp ((measurable_pi_apply (k + m)).comp measurable_snd)
    exact (hK_meas (measurableSet_singleton k)).inter ((hevalF.comp (hMf_meas.prodMk hm_snd)) hB)
  rw [hpart, measure_iUnion hdisj hm_term]
  have hterm (k : ℕ) :
      P ({ω | K ω = k} ∩ {ω | evalF (M_fut ω, fun m ↦ shiftConfig x (ω.2 (k + m))) ∈ B}) =
        P {ω | K ω = k} * P {ω | evalF (M ω, ω.2) ∈ B} := by
    let g_k : Measure ℝ≥0 × (ℕ → ℤ → Bool) → (F → ℤ → Bool) :=
      fun p ↦ evalF (p.1, fun m ↦ shiftConfig x (p.2 (k + m)))
    have hg_k : Measurable g_k := hevalF.comp (measurable_fst.prodMk
      (measurable_pi_iff.mpr fun m ↦
        (measurable_shiftConfig x).comp ((measurable_pi_apply (k + m)).comp measurable_snd)))
    have hinter := (hK_indep.comp measurable_id hg_k).measure_inter_preimage_eq_mul
      {k} B (measurableSet_singleton k) hB
    have hmap_k : P {ω | evalF (M_fut ω, fun m ↦ shiftConfig x (ω.2 (k + m))) ∈ B} =
        P {ω | evalF (M ω, ω.2) ∈ B} := ((hshift_law k).comp hevalF).measure_mem_eq hB
    have hpre1 : {ω | K ω = k} = (id ∘ K) ⁻¹' {k} := rfl
    have hpre2 : {ω | evalF (M_fut ω, fun m ↦ shiftConfig x (ω.2 (k + m))) ∈ B} =
        (g_k ∘ fun ω ↦ (M_fut ω, ω.2)) ⁻¹' B := rfl
    rw [hpre1, hpre2, hinter, ← hpre1, ← hpre2, hmap_k]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right]
  have hK_sum : (∑' k : ℕ, P {ω | K ω = k}) = 1 := by
    have hdisjK : Pairwise (Disjoint on fun k : ℕ ↦ {ω | K ω = k}) :=
      fun a b hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.symm.trans hb)
    have hsum :=
      (measure_iUnion (μ := P) hdisjK (fun k ↦ hK_meas (measurableSet_singleton k))).symm
    have huniv : (⋃ k : ℕ, {ω | K ω = k}) = Set.univ := by ext ω; simp
    rw [huniv, measure_univ] at hsum
    exact hsum
  rw [hK_sum, one_mul]

/-- **Time-reversibility of `poissonRefreshEnv`**: for any probability measure `μ` on `ℤ → Bool`,
`poissonRefreshEnv` is time-reversible under `poissonRefreshMeasure μ`. -/
theorem isReversibleContEnv_poissonRefreshEnv (μ : Measure (ℤ → Bool))
    [IsProbabilityMeasure μ] :
    IsReversibleContEnv (poissonRefreshMeasure μ) poissonRefreshEnv := by
  let P := poissonRefreshMeasure μ
  have : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hsnd : P.map Prod.snd = Measure.infinitePi fun _ : ℕ ↦ μ := by
    dsimp only [P, poissonRefreshMeasure]; exact measurePreserving_snd.map_eq
  let M : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) → Measure ℝ≥0 :=
    fun ω ↦ renewalArrivalMeasure (fun k w ↦ w.1 k) ω
  let M₀ : (ℕ → ℝ≥0) → Measure ℝ≥0 := renewalArrivalMeasure fun k (w : ℕ → ℝ≥0) ↦ w k
  have hM₀ : Measurable M₀ := measurable_renewalArrivalMeasure fun k ↦ measurable_pi_apply k
  have hM := isPoissonRandomMeasure_poissonRefreshEnv μ
  have hbridge := ae_poissonRefreshEnv_bridge μ
  intro T hT
  have hsub_T : Measurable (fun u : ℝ≥0 ↦ T - u) := measurable_const.sub measurable_id
  have hmeasL : Measurable fun ω ↦ contEnvRev T (fun s ↦ poissonRefreshEnv s ω) :=
    (measurable_contEnvRev T).comp (measurable_pi_iff.mpr measurable_poissonRefreshEnv)
  have hmeasR : Measurable fun ω ↦ contEnvRestrict T (fun s ↦ poissonRefreshEnv s ω) :=
    (measurable_contEnvRestrict T).comp (measurable_pi_iff.mpr measurable_poissonRefreshEnv)
  refine identDistrib_of_finite_cylinders hmeasL hmeasR fun F ↦ ?_
  let M_T : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) → Measure ℝ≥0 := fun ω ↦ (M ω).restrict (Set.Ioo 0 T)
  let M_rev : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) → Measure ℝ≥0 := fun ω ↦ (M_T ω).map (fun u ↦ T - u)
  have hMT_meas : Measurable M_T :=
    (measurable_measure_restrict measurableSet_Ioo).comp hM.measurable
  have hMrev_meas : Measurable M_rev := (Measure.measurable_map _ hsub_T).comp hMT_meas
  have hMT_prm : IsPoissonRandomMeasure P M_T (nnvolume.restrict (Set.Ioo 0 T)) :=
    hM.restrict measurableSet_Ioo
  have hMrev_prm : IsPoissonRandomMeasure P M_rev (nnvolume.restrict (Set.Ioo 0 T)) := by
    have h1 := hMT_prm.map hsub_T
    rwa [nnvolume_Ioo_rev_map] at h1
  have hM_eq_rev : IdentDistrib M_rev M_T P P := hMrev_prm.identDistrib hMT_prm
  have hae_sing (s : ℝ≥0) : ∀ᵐ ω ∂P, M ω {s} = 0 := by
    have hhas := hM.hasLaw (A := {s}) (measurableSet_singleton s) (by simp)
    have h0 : P ((fun ω ↦ M ω {s}) ⁻¹' {0}) = 1 := by
      change poissonRefreshMeasure μ {ω | (renewalArrivalMeasure (fun k w ↦ w.1 k) ω) {s} = 0} = 1
      rw [hhas.measure_eq (measurableSet_singleton (0 : ℝ≥0∞))]
      have hnn : nnvolume {s} = 0 := measure_singleton s
      simp [hnn, poissonMeasure_zero]
    rw [ae_iff]
    have hm_s : Measurable fun ω ↦ M ω {s} :=
      (Measure.measurable_coe (measurableSet_singleton s)).comp hM.measurable
    change P ((fun ω ↦ M ω {s}) ⁻¹' {0})ᶜ = 0
    rw [measure_compl (hm_s (measurableSet_singleton 0)) (measure_ne_top _ _),
      measure_univ, h0, tsub_self]
  have hae_all : ∀ᵐ ω ∂P,
      (∀ s : ℝ≥0, ⌊(M ω (Set.Ioc 0 s)).toNNReal⌋₊ = renewalCountNat (fun k w ↦ w.1 k) s ω) ∧
      M ω {0} = 0 ∧ M ω {T} = 0 ∧ (∃ k : ℕ, M_T ω (Set.Ioo 0 T) = k) ∧
      (∀ t : F, M ω {t.1.1} = 0 ∧ M ω {T - t.1.1} = 0 ∧
        (∃ m : ℕ, M ω (Set.Ioc 0 (T - t.1.1)) = m) ∧
        (∃ n : ℕ, M_rev ω (Set.Ioc 0 t.1.1) = n)) := by
    have hF : ∀ᵐ ω ∂P, ∀ t : F, M ω {t.1.1} = 0 ∧ M ω {T - t.1.1} = 0 ∧
        (∃ m : ℕ, M ω (Set.Ioc 0 (T - t.1.1)) = m) ∧
        (∃ n : ℕ, M_rev ω (Set.Ioc 0 t.1.1) = n) := by
      rw [ae_all_iff]
      intro t
      exact (hae_sing t.1.1).and ((hae_sing (T - t.1.1)).and
        ((hM.ae_exists_eq_natCast (A := Set.Ioc 0 (T - t.1.1)) measurableSet_Ioc
          (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)).and
          (hMrev_prm.ae_exists_eq_natCast (A := Set.Ioc 0 t.1.1) measurableSet_Ioc
            ((Measure.restrict_apply_le _ _).trans_lt
              (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)))))
    have hKT := hMT_prm.ae_exists_eq_natCast (A := Set.Ioo 0 T) measurableSet_Ioo
      ((Measure.restrict_apply_le _ _).trans_lt (by rw [nnvolume_Ioo]; exact ENNReal.coe_lt_top))
    filter_upwards [hbridge, hae_sing 0, hae_sing T, hKT, hF] with ω hbr h0 hT0 hKT hFt
    exact ⟨hbr, h0, hT0, hKT, hFt⟩
  let K_of : Measure ℝ≥0 → ℕ := fun μ ↦ ⌊(μ (Set.Ioo 0 T)).toNNReal⌋₊
  have hK_of : Measurable K_of :=
    (Measure.measurable_coe measurableSet_Ioo).ennreal_toNNReal.nat_floor
  have hK_eq (ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool)) : K_of (M_rev ω) = K_of (M_T ω) := by
    have hm : M_rev ω (Set.Ioo 0 T) = M_T ω (Set.Ioo 0 T) := by
      dsimp only [M_rev, M_T]
      rw [Measure.map_apply hsub_T measurableSet_Ioo,
        Measure.restrict_apply (hsub_T measurableSet_Ioo),
        Measure.restrict_apply measurableSet_Ioo, Set.inter_self]
      congr 1; ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
      exact ⟨fun ⟨_, h3, h4⟩ ↦ ⟨h3, h4⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨tsub_pos_of_lt h2, tsub_lt_self hT h1⟩, h1, h2⟩⟩
    simp only [K_of, hm]
  have hae_ident : ∀ᵐ ω ∂P, ∀ t : F,
      renewalCountNat (fun k w ↦ w.1 k) t.1.1 ω = ⌊(M_T ω (Set.Ioc 0 t.1.1)).toNNReal⌋₊ ∧
      renewalCountNat (fun k w ↦ w.1 k) (T - t.1.1) ω =
        K_of (M_rev ω) - ⌊(M_rev ω (Set.Ioc 0 t.1.1)).toNNReal⌋₊ ∧
      ⌊(M_T ω (Set.Ioc 0 t.1.1)).toNNReal⌋₊ ≤ K_of (M_T ω) ∧
      ⌊(M_rev ω (Set.Ioc 0 t.1.1)).toNNReal⌋₊ ≤ K_of (M_rev ω) := by
    filter_upwards [hae_all] with ω ⟨hbr, _, hT0, ⟨k, hk⟩, hFt⟩ t
    have ht_le : t.1.1 ≤ T := t.1.2.2
    have hMT_ioc : M_T ω (Set.Ioc 0 t.1.1) = M ω (Set.Ioc 0 t.1.1) := by
      rw [Measure.restrict_apply measurableSet_Ioc]
      have hsub : Set.Ioc 0 t.1.1 ⊆ (Set.Ioc 0 t.1.1 ∩ Set.Ioo 0 T) ∪ {T} := by
        intro u hu
        rcases lt_or_eq_of_le (hu.2.trans ht_le) with huT | rfl
        · exact Or.inl ⟨hu, hu.1, huT⟩
        · exact Or.inr rfl
      refine le_antisymm (measure_mono Set.inter_subset_left) ?_
      calc M ω (Set.Ioc 0 t.1.1) ≤ M ω ((Set.Ioc 0 t.1.1 ∩ Set.Ioo 0 T) ∪ {T}) := measure_mono hsub
        _ ≤ M ω (Set.Ioc 0 t.1.1 ∩ Set.Ioo 0 T) + M ω {T} := measure_union_le _ _
        _ = M ω (Set.Ioc 0 t.1.1 ∩ Set.Ioo 0 T) := by rw [hT0, add_zero]
    have hM_sub : M ω (Set.Ioc 0 (T - t.1.1)) = M ω (Set.Ioo 0 (T - t.1.1)) := by
      have hsub : Set.Ioc 0 (T - t.1.1) ⊆ Set.Ioo 0 (T - t.1.1) ∪ {T - t.1.1} := by
        intro u hu
        rcases lt_or_eq_of_le hu.2 with h | rfl
        · exact Or.inl ⟨hu.1, h⟩
        · exact Or.inr rfl
      refine le_antisymm ?_ (measure_mono Set.Ioo_subset_Ioc_self)
      calc M ω (Set.Ioc 0 (T - t.1.1))
            ≤ M ω (Set.Ioo 0 (T - t.1.1) ∪ {T - t.1.1}) := measure_mono hsub
        _ ≤ M ω (Set.Ioo 0 (T - t.1.1)) + M ω {T - t.1.1} := measure_union_le _ _
        _ = M ω (Set.Ioo 0 (T - t.1.1)) := by rw [(hFt t).2.1, add_zero]
    have hMrev_ioc : M_rev ω (Set.Ioc 0 t.1.1) = M ω (Set.Ico (T - t.1.1) T ∩ Set.Ioo 0 T) := by
      dsimp only [M_rev, M_T]
      rw [Measure.map_apply hsub_T measurableSet_Ioc,
        Measure.restrict_apply (hsub_T measurableSet_Ioc)]
      congr 1; ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ioo, Set.mem_Ico]
      constructor
      · rintro ⟨⟨_, h2⟩, h3, h4⟩
        exact ⟨⟨tsub_le_iff_right.mpr ((tsub_le_iff_right.mp h2).trans_eq (add_comm t.1.1 u)), h4⟩,
          h3, h4⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨tsub_pos_of_lt h4,
          tsub_le_iff_right.mpr ((tsub_le_iff_right.mp h1).trans_eq (add_comm u t.1.1))⟩, h3, h4⟩
    have hsplit :
        M ω (Set.Ioc 0 (T - t.1.1)) + M_rev ω (Set.Ioc 0 t.1.1) = M_T ω (Set.Ioo 0 T) := by
      rw [hM_sub, hMrev_ioc, ← measure_union _ (measurableSet_Ico.inter measurableSet_Ioo)]
      · rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_self]
        congr 1; ext u; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨⟨_, _⟩, h3, h4⟩)
          · exact ⟨h1, lt_of_lt_of_le h2 tsub_le_self⟩
          · exact ⟨h3, h4⟩
        · rintro ⟨h1, h2⟩
          rcases lt_or_ge u (T - t.1.1) with hlt | hge
          · exact Or.inl ⟨h1, hlt⟩
          · exact Or.inr ⟨⟨hge, h2⟩, h1, h2⟩
      · rw [Set.disjoint_left]; rintro u ⟨_, h2⟩ ⟨⟨h3, _⟩, _⟩; exact not_le.mpr h2 h3
    obtain ⟨m, hm⟩ := (hFt t).2.2.1
    obtain ⟨n, hn⟩ := (hFt t).2.2.2
    have hmnk : m + n = k :=
      Nat.cast_injective (R := ℝ≥0∞) (by rw [Nat.cast_add, ← hm, ← hn, ← hk]; exact hsplit)
    have hKT_eq : K_of (M_T ω) = k := by simp [K_of, hk]
    have hKrev_eq : K_of (M_rev ω) = k := by rw [hK_eq ω, hKT_eq]
    have hle_fwd : ⌊(M_T ω (Set.Ioc 0 t.1.1)).toNNReal⌋₊ ≤ K_of (M_T ω) := by
      have hsub : M_T ω (Set.Ioc 0 t.1.1) ≤ M_T ω (Set.Ioo 0 T) := by
        rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioo,
          Set.inter_self]
        exact measure_mono Set.inter_subset_right
      exact Nat.floor_mono (ENNReal.toNNReal_mono (by rw [hk]; exact ENNReal.natCast_ne_top k) hsub)
    refine ⟨?_, ?_, hle_fwd, ?_⟩
    · rw [← hbr t.1.1, hMT_ioc]
    · rw [← hbr (T - t.1.1), hm, hn, hKrev_eq]
      simp only [ENNReal.toNNReal_natCast, Nat.floor_natCast]; omega
    · rw [hn, hKrev_eq]; simp only [ENNReal.toNNReal_natCast, Nat.floor_natCast]; omega
  have hLHS_meas :
      Measurable fun ω (t : F) ↦ contEnvRev T (fun s ↦ poissonRefreshEnv s ω) t.1 :=
    measurable_pi_iff.mpr fun t ↦ measurable_poissonRefreshEnv (T - t.1.1)
  have hRHS_meas :
      Measurable fun ω (t : F) ↦ contEnvRestrict T (fun s ↦ poissonRefreshEnv s ω) t.1 :=
    measurable_pi_iff.mpr fun t ↦ measurable_poissonRefreshEnv t.1.1
  refine ⟨hLHS_meas.aemeasurable, hRHS_meas.aemeasurable, ?_⟩
  ext B hB
  rw [Measure.map_apply hLHS_meas hB, Measure.map_apply hRHS_meas hB]
  let pickK (k : ℕ) (p : Measure ℝ≥0 × (Fin (k + 1) → ℤ → Bool)) (t : F) : ℤ → Bool :=
    p.2 ⟨min ⌊(p.1 (Set.Ioc 0 t.1.1)).toNNReal⌋₊ k, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hpickK (k : ℕ) : Measurable (pickK k) := by
    refine measurable_pi_iff.mpr fun t ↦ ?_
    have hm_coe : Measurable fun p : Measure ℝ≥0 × (Fin (k + 1) → ℤ → Bool) ↦
        p.1 (Set.Ioc 0 t.1.1) :=
      (Measure.measurable_coe measurableSet_Ioc).comp measurable_fst
    have hidx : Measurable fun p : Measure ℝ≥0 × (Fin (k + 1) → ℤ → Bool) ↦
        (⟨min ⌊(p.1 (Set.Ioc 0 t.1.1)).toNNReal⌋₊ k,
          Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (k + 1)) :=
      (Measurable.of_discrete (f := fun m : ℕ ↦
        (⟨min m k, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (k + 1)))).comp
        hm_coe.ennreal_toNNReal.nat_floor
    exact measurable_eval_fin_env hidx fun j ↦ (measurable_pi_apply j).comp measurable_snd
  let idxSet (k : ℕ) : Set (Measure ℝ≥0 × (Fin (k + 1) → ℤ → Bool)) :=
    {p | K_of p.1 = k ∧ pickK k p ∈ B}
  have hidxSet (k : ℕ) : MeasurableSet (idxSet k) :=
    ((hK_of.comp measurable_fst) (measurableSet_singleton k)).inter ((hpickK k) hB)
  have hlaw_pair (k : ℕ) :
      IdentDistrib
        (fun ω ↦ (M_rev ω, fun j : Fin (k + 1) ↦ ω.2 (k - j.1)))
        (fun ω ↦ (M_T ω, fun j : Fin (k + 1) ↦ ω.2 j.1)) P P := by
    have hindL : IndepFun M_rev (fun ω (j : Fin (k + 1)) ↦ ω.2 (k - j.1)) P := by
      let f₁ : (ℕ → ℝ≥0) → Measure ℝ≥0 :=
        fun w ↦ ((M₀ w).restrict (Set.Ioo 0 T)).map (fun u ↦ T - u)
      let f₂ : (ℕ → ℤ → Bool) → Fin (k + 1) → ℤ → Bool := fun ζ j ↦ ζ (k - j.1)
      have hf₁ : Measurable f₁ := (Measure.measurable_map _ hsub_T).comp
        ((measurable_measure_restrict measurableSet_Ioo).comp hM₀)
      have hf₂ : Measurable f₂ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (k - j.1)
      have heq1 : M_rev = f₁ ∘ Prod.fst := by
        funext ω
        dsimp only [M_rev, M_T, f₁, Function.comp_apply]
        rw [show M ω = M₀ ω.1 from congrFun renewalArrivalMeasure_fst_eq ω]
      dsimp only [P, poissonRefreshMeasure]
      rw [heq1]
      exact (indepFun_prod measurable_id measurable_id).comp hf₁ hf₂
    have hindR : IndepFun M_T (fun ω (j : Fin (k + 1)) ↦ ω.2 j.1) P := by
      let f₁ : (ℕ → ℝ≥0) → Measure ℝ≥0 := fun w ↦ (M₀ w).restrict (Set.Ioo 0 T)
      let f₂ : (ℕ → ℤ → Bool) → Fin (k + 1) → ℤ → Bool := fun ζ j ↦ ζ j.1
      have hf₁ : Measurable f₁ := (measurable_measure_restrict measurableSet_Ioo).comp hM₀
      have hf₂ : Measurable f₂ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
      have heq1 : M_T = f₁ ∘ Prod.fst := by
        funext ω
        dsimp only [M_T, f₁, Function.comp_apply]
        rw [show M ω = M₀ ω.1 from congrFun renewalArrivalMeasure_fst_eq ω]
      dsimp only [P, poissonRefreshMeasure]
      rw [heq1]
      exact (indepFun_prod measurable_id measurable_id).comp hf₁ hf₂
    have hfin_id : IdentDistrib (fun ω (j : Fin (k + 1)) ↦ ω.2 (k - j.1))
        (fun ω (j : Fin (k + 1)) ↦ ω.2 j.1) P P := by
      let e : Fin (k + 1) → ℕ := fun j ↦ k - j.1
      have he : Function.Injective e := fun a b h ↦ Fin.ext (by
        have ha : a.1 ≤ k := Nat.lt_succ_iff.mp a.isLt
        have hb : b.1 ≤ k := Nat.lt_succ_iff.mp b.isLt
        dsimp only [e] at h; omega)
      have hm1 :
          Measurable fun ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) ↦ fun j : Fin (k + 1) ↦ ω.2 (e j) :=
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j)).comp measurable_snd
      have hm2 :
          Measurable fun ω : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) ↦ fun j : Fin (k + 1) ↦ ω.2 j.1 :=
        (measurable_pi_iff.mpr fun (j : Fin (k + 1)) ↦ measurable_pi_apply j.1).comp measurable_snd
      refine ⟨hm1.aemeasurable, hm2.aemeasurable, ?_⟩
      change P.map ((fun ζ : ℕ → ℤ → Bool ↦ fun j : Fin (k + 1) ↦ ζ (e j)) ∘ Prod.snd) =
        P.map ((fun ζ : ℕ → ℤ → Bool ↦ fun j : Fin (k + 1) ↦ ζ j.1) ∘ Prod.snd)
      rw [← Measure.map_map
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j)) measurable_snd,
        ← Measure.map_map
          (measurable_pi_iff.mpr fun (j : Fin (k + 1)) ↦ measurable_pi_apply j.1) measurable_snd,
        hsnd, Measure.map_infinitePi_infinitePi_of_inj he,
        Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective]
    exact hM_eq_rev.prodMk hfin_id hindL hindR
  have hL_ae :
      (fun ω (t : F) ↦ contEnvRev T (fun s ↦ poissonRefreshEnv s ω) t.1) ⁻¹' B =ᵐ[P]
        ⋃ k : ℕ, {ω | K_of (M_rev ω) = k ∧
          pickK k (M_rev ω, fun j : Fin (k + 1) ↦ ω.2 (k - j.1)) ∈ B} := by
    filter_upwards [hae_ident] with ω hω
    have hfun : (fun t : F ↦ contEnvRev T (fun s ↦ poissonRefreshEnv s ω) t.1) =
        pickK (K_of (M_rev ω))
          (M_rev ω, fun j : Fin (K_of (M_rev ω) + 1) ↦ ω.2 (K_of (M_rev ω) - j.1)) := by
      ext t z; simp only [pickK, contEnvRev_apply, poissonRefreshEnv_def, (hω t).2.1,
        Nat.min_eq_left (hω t).2.2.2]
    refine ⟨fun hmem ↦ Set.mem_iUnion.mpr ⟨K_of (M_rev ω), rfl, ?_⟩, fun hmem ↦ ?_⟩
    · rw [← hfun]
      exact hmem
    · obtain ⟨k, hk, hB'⟩ := Set.mem_iUnion.mp hmem
      subst hk
      change (fun t : F ↦ contEnvRev T (fun s ↦ poissonRefreshEnv s ω) t.1) ∈ B
      rw [hfun]
      exact hB'
  have hR_ae :
      (fun ω (t : F) ↦ contEnvRestrict T (fun s ↦ poissonRefreshEnv s ω) t.1) ⁻¹' B =ᵐ[P]
        ⋃ k : ℕ, {ω | K_of (M_T ω) = k ∧
          pickK k (M_T ω, fun j : Fin (k + 1) ↦ ω.2 j.1) ∈ B} := by
    filter_upwards [hae_ident] with ω hω
    have hfun : (fun t : F ↦ contEnvRestrict T (fun s ↦ poissonRefreshEnv s ω) t.1) =
        pickK (K_of (M_T ω)) (M_T ω, fun j : Fin (K_of (M_T ω) + 1) ↦ ω.2 j.1) := by
      ext t z; simp only [pickK, contEnvRestrict_apply, poissonRefreshEnv_def, (hω t).1,
        Nat.min_eq_left (hω t).2.2.1]
    refine ⟨fun hmem ↦ Set.mem_iUnion.mpr ⟨K_of (M_T ω), rfl, ?_⟩, fun hmem ↦ ?_⟩
    · rw [← hfun]
      exact hmem
    · obtain ⟨k, hk, hB'⟩ := Set.mem_iUnion.mp hmem
      subst hk
      change (fun t : F ↦ contEnvRestrict T (fun s ↦ poissonRefreshEnv s ω) t.1) ∈ B
      rw [hfun]
      exact hB'
  have hdisjL : Pairwise (Disjoint on fun k : ℕ ↦
      {ω | K_of (M_rev ω) = k ∧ pickK k (M_rev ω, fun j : Fin (k + 1) ↦ ω.2 (k - j.1)) ∈ B}) :=
    fun a b hab ↦ Set.disjoint_left.mpr fun _ ⟨ha, _⟩ ⟨hb, _⟩ ↦ hab (ha.symm.trans hb)
  have hdisjR : Pairwise (Disjoint on fun k : ℕ ↦
      {ω | K_of (M_T ω) = k ∧ pickK k (M_T ω, fun j : Fin (k + 1) ↦ ω.2 j.1) ∈ B}) :=
    fun a b hab ↦ Set.disjoint_left.mpr fun _ ⟨ha, _⟩ ⟨hb, _⟩ ↦ hab (ha.symm.trans hb)
  have hmL (k : ℕ) : MeasurableSet
      {ω | K_of (M_rev ω) = k ∧ pickK k (M_rev ω, fun j : Fin (k + 1) ↦ ω.2 (k - j.1)) ∈ B} :=
    (hMrev_meas.prodMk (measurable_pi_iff.mpr fun (j : Fin (k + 1)) ↦
      (measurable_pi_apply (k - j.1)).comp measurable_snd)) (hidxSet k)
  have hmR (k : ℕ) : MeasurableSet
      {ω | K_of (M_T ω) = k ∧ pickK k (M_T ω, fun j : Fin (k + 1) ↦ ω.2 j.1) ∈ B} :=
    (hMT_meas.prodMk (measurable_pi_iff.mpr fun (j : Fin (k + 1)) ↦
      (measurable_pi_apply j.1).comp measurable_snd)) (hidxSet k)
  rw [measure_congr hL_ae, measure_congr hR_ae, measure_iUnion hdisjL hmL,
    measure_iUnion hdisjR hmR]
  exact tsum_congr fun k ↦ (hlaw_pair k).measure_mem_eq (hidxSet k)

end PoissonRefreshEnv

end Papers.arxiv_2210_10427
