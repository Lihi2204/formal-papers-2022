module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.BranchingExpectations

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Branching Process Predictability, Sample Paths, and Uniform $L^1$ Convergence

Formalizes predictability, sample-path regularity, uniform-on-compacts $L^1(\mathbb{P})$
convergence, and intensity integrability for the branching process `(X, ℓ)` of Hillairet and
Réveillac, *On the chaotic expansion for counting processes* (`arXiv:2209.01972`) under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2209.01972».isStronglyPredictable_branchingIntensity_natFiltration`,
  `Papers.«arxiv-2209.01972».branchingPredictableIntensity`,
  `Papers.«arxiv-2209.01972».isStronglyPredictable_branchingPredictableIntensity`,
  `Papers.«arxiv-2209.01972».ae_branchingSum_natValued_monotone_piecewiseConstant`,
  `Papers.«arxiv-2209.01972».ae_branchingPredictableIntensity_eq`,
  `Papers.«arxiv-2209.01972».tendsto_integral_iSup_abs_branchingSum_sub_sum`,
  `Papers.«arxiv-2209.01972».lintegral_branchingIntensityENN_le`,
  `Papers.«arxiv-2209.01972».integrable_branchingIntensity`,
  `Papers.«arxiv-2209.01972».branchingIntensity_eq_stieltjes_ae`.

## Source correspondence

- `main.tex`: `\label{defintion:definitinHawkes}`,
  `\label{eq:X}`, `\label{eq:lambda}`, `\label{th:almostHawkes}`, `\label{lemma:calcullambda}`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Predictability of `branchingIntensity` and `branchingPredictableIntensity` -/

private lemma measurable_shifted_window_predictable {δ : ℝ≥0} (hδ : 0 < δ) :
    Measurable[natFiltration.predictable]
      (fun p : ℝ≥0 × ConfigX ↦ p.2.window (Icc 0 (p.1 - δ) ×ˢ (Set.univ : Set ℝ≥0))) := by
  let Ψ : ℝ≥0 × ConfigX → ConfigX :=
    fun p ↦ p.2.window (Icc 0 (p.1 - δ) ×ˢ (Set.univ : Set ℝ≥0))
  have hΨ_joint : Measurable Ψ := by
    rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
    let g : ℝ≥0 × SpaceX → ℝ≥0∞ := {q : ℝ≥0 × SpaceX | q.2.1 ≤ q.1 - δ}.indicator 1
    have hg : Measurable g := measurable_const.indicator
      (measurableSet_le (measurable_fst.comp measurable_snd)
        (measurable_fst.sub measurable_const))
    convert (Nat.measurable_floor.comp ENNReal.measurable_toReal).comp
      (measurable_tsum_window_prod hΛb hΛm hg) using 1
    ext ⟨t, ω⟩
    let B : Set SpaceX := Icc 0 (t - δ) ×ˢ Set.univ
    have hBm : MeasurableSet (Λ ∩ B) := hΛm.inter (measurableSet_Icc.prod MeasurableSet.univ)
    have hfin : (ω.pts ∩ (Λ ∩ B)).Finite := ω.finite_inter (hΛb.subset inter_subset_left)
    have htsum : (∑' y : ↑(ω.pts ∩ Λ), g (t, y.1)) =
        (((ω.pts ∩ (Λ ∩ B)).ncard : ℕ) : ℝ≥0∞) := by
      have hgt : Measurable fun y : SpaceX ↦ g (t, y) :=
        hg.comp (measurable_const.prodMk measurable_id)
      have heq_s : (∑' y : ↑(ω.pts ∩ Λ), g (t, y.1)) =
          ∑' y : (ω.window Λ).pts, g (t, y.1) :=
        (Equiv.subtypeEquivRight (p := (· ∈ ω.pts ∩ Λ)) (q := (· ∈ (ω.window Λ).pts))
          fun y ↦ by rw [PointConfig.pts_window]).tsum_eq fun y ↦ g (t, y.1)
      rw [heq_s, ← (ω.window Λ).lintegral_toMeasure hgt, ω.toMeasure_window hΛm,
        show (fun y : SpaceX ↦ g (t, y)) = B.indicator 1 from funext fun y ↦ by
          by_cases hy : y.1 ≤ t - δ <;> simp [g, B, hy],
        lintegral_indicator_one (measurableSet_Icc.prod MeasurableSet.univ),
        Measure.restrict_apply (measurableSet_Icc.prod MeasurableSet.univ),
        inter_comm B Λ, ω.toMeasure_apply hBm, hfin.encard_eq_coe]; rfl
    have hpts : (Ψ (t, ω)).pts ∩ Λ = ω.pts ∩ (Λ ∩ B) := by
      ext y; simp only [Ψ, B, PointConfig.pts_window, mem_inter_iff]; tauto
    simp [Function.comp_apply, hpts, htsum]
  intro S hS
  let E0 : Set (ℝ≥0 × ConfigX) := ({0} : Set ℝ≥0) ×ˢ Set.univ
  let E_slab : ℕ → Set (ℝ≥0 × ConfigX) :=
    fun j ↦ Ioc ((j : ℝ≥0) * δ) (((j + 1 : ℕ) : ℝ≥0) * δ) ×ˢ Set.univ
  have hcov : (Set.univ : Set (ℝ≥0 × ConfigX)) = E0 ∪ ⋃ j : ℕ, E_slab j := by
    ext ⟨t, ω⟩; constructor
    · intro _; by_cases ht0 : t = 0
      · exact Or.inl ⟨ht0, trivial⟩
      · refine Or.inr (mem_iUnion.mpr ?_)
        let j : ℕ := Nat.floor ((t : ℝ) / (δ : ℝ))
        have hδr : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
        by_cases hdiv : (t : ℝ) / (δ : ℝ) = (j : ℝ)
        · have hjpos : 0 < j := by
            by_contra hj0
            rw [Nat.eq_zero_of_not_pos hj0, Nat.cast_zero, div_eq_zero_iff] at hdiv
            exact ht0 (NNReal.coe_eq_zero.mp (hdiv.resolve_right hδr.ne'))
          refine ⟨j - 1, ⟨?_, ?_⟩, trivial⟩
          · rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_natCast]
            have h1 : ((j - 1 : ℕ) : ℝ) < (j : ℝ) := by
              exact_mod_cast Nat.sub_lt hjpos zero_lt_one
            have ht_eq : (t : ℝ) = (j : ℝ) * (δ : ℝ) := (div_eq_iff hδr.ne').mp hdiv
            nlinarith
          · rw [← NNReal.coe_le_coe, show j - 1 + 1 = j by omega, NNReal.coe_mul,
              NNReal.coe_natCast]
            linarith [(div_eq_iff hδr.ne').mp hdiv]
        · refine ⟨j, ⟨?_, ?_⟩, trivial⟩
          · rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_natCast]
            exact (lt_div_iff₀ hδr).mp (lt_of_le_of_ne
              (Nat.floor_le (div_nonneg t.coe_nonneg δ.coe_nonneg)) (Ne.symm hdiv))
          · rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add,
              Nat.cast_one]
            exact le_of_lt ((div_lt_iff₀ hδr).mp (Nat.lt_floor_add_one _))
    · intro _; trivial
  rw [show Ψ ⁻¹' S = (Ψ ⁻¹' S ∩ E0) ∪ ⋃ j : ℕ, (Ψ ⁻¹' S ∩ E_slab j) by
    rw [← inter_iUnion, ← Set.inter_union_distrib_left, ← hcov, inter_univ]]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun j ↦ ?_)
  · rw [show Ψ ⁻¹' S ∩ E0 =
        ({0} : Set ℝ≥0) ×ˢ (PointConfig.window (Set.Icc 0 0 ×ˢ Set.univ) ⁻¹' S) by
      ext ⟨t, ω⟩; by_cases ht : t = 0 <;> [subst ht; skip] <;> simp [E0, Ψ, *]]
    exact measurableSet_predictable_singleton_bot_prod (measurable_window_natFiltration 0 hS)
  · let s₁ : ℝ≥0 := (j : ℝ≥0) * δ
    let s₂ : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) * δ
    let g_j : ℝ≥0 × ConfigX → ConfigX := fun p ↦
      if s₁ < p.1 then p.2.window (Set.Icc 0 s₁ ×ˢ Set.univ) else PointConfig.empty
    have hg_pred : @Measurable (ℝ≥0 × ConfigX) ConfigX natFiltration.predictable inferInstance
        g_j := fun B hB ↦ by
      let W1 := Ioi s₁ ×ˢ (PointConfig.window (Set.Icc 0 s₁ ×ˢ Set.univ) ⁻¹' B)
      have hB1 : MeasurableSet[natFiltration.predictable] W1 :=
        measurableSet_predictable_Ioi_prod (measurable_window_natFiltration s₁ hB)
      have hB2 : MeasurableSet[natFiltration.predictable] (Iic s₁ ×ˢ (Set.univ : Set ConfigX)) := by
        rw [show Iic s₁ ×ˢ (Set.univ : Set ConfigX) = (Ioi s₁ ×ˢ Set.univ)ᶜ by ext ⟨t, _⟩; simp]
        exact (measurableSet_predictable_Ioi_prod MeasurableSet.univ).compl
      by_cases hemp : PointConfig.empty ∈ B
      · rw [show g_j ⁻¹' B = W1 ∪ (Iic s₁ ×ˢ Set.univ) by
          ext ⟨t, ω⟩; by_cases ht : s₁ < t <;> simp [W1, g_j, ht, hemp, not_lt.mp]]
        exact hB1.union hB2
      · rw [show g_j ⁻¹' B = W1 by
          ext ⟨t, ω⟩; by_cases ht : s₁ < t <;> simp [W1, g_j, ht, hemp]]
        exact hB1
    have hφ_pred : @Measurable (ℝ≥0 × ConfigX) (ℝ≥0 × ConfigX)
        natFiltration.predictable inferInstance (fun p ↦ (p.1, g_j p)) :=
      (Filtration.measurable_fst_predictable natFiltration).prodMk hg_pred
    rw [show Ψ ⁻¹' S ∩ E_slab j = ((Ψ ∘ fun p ↦ (p.1, g_j p)) ⁻¹' S) ∩ E_slab j by
      ext ⟨t, ω⟩; simp only [mem_inter_iff, mem_preimage, Function.comp_apply]
      refine and_congr_left fun hmem ↦ ?_
      have ht2 : t - δ ≤ s₁ := tsub_le_iff_right.mpr
        ((show s₂ = s₁ + δ by simp [s₁, s₂, add_mul]) ▸ hmem.1.2)
      have hg_eq : g_j (t, ω) = ω.window (Set.Icc 0 s₁ ×ˢ Set.univ) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hmem.1.1 h
      dsimp only [Ψ]; rw [hg_eq, PointConfig.window_window,
        inter_eq_right.mpr (prod_mono_left (Icc_subset_Icc_right ht2))]]
    exact (hφ_pred (hΨ_joint hS)).inter
      (measurableSet_predictable_Ioc_prod s₁ s₂ MeasurableSet.univ)

private def branchingIntensityTruncENN (μ : ℝ) (Φ : ℝ → ℝ) (δ : ℝ≥0) (t : ℝ≥0)
    (ω : ConfigX) : ℝ≥0∞ :=
  ENNReal.ofReal μ + ∑' m : ℕ, ∑' x : distinctTuples (m + 1) ω.pts,
    if (x.1 (Fin.last m)).1 ≤ t - δ ∧ (x.1 (Fin.last m)).1 < t then
      ENNReal.ofReal (Φ ((t : ℝ) - ((x.1 (Fin.last m)).1 : ℝ))) *
        branchingChainKernel μ Φ (m + 1) x.1
    else 0

private lemma measurable_branchingIntensityTruncENN_uncurry (μ : ℝ) {Φ : ℝ → ℝ}
    (hΦ : Measurable Φ) (δ : ℝ≥0) :
    Measurable fun p : ℝ≥0 × ConfigX ↦ branchingIntensityTruncENN μ Φ δ p.1 p.2 := by
  have hm_coe : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  have hts : Measurable fun p : ℝ≥0 × ConfigX ↦
      ∑' m : ℕ, ∑' x : distinctTuples (m + 1) p.2.pts,
        if (x.1 (Fin.last m)).1 ≤ p.1 - δ ∧ (x.1 (Fin.last m)).1 < p.1 then
          ENNReal.ofReal (Φ ((p.1 : ℝ) - ((x.1 (Fin.last m)).1 : ℝ))) *
            branchingChainKernel μ Φ (m + 1) x.1
        else 0 := by
    refine Measurable.tsum fun m ↦ measurable_tsum_distinctTuples_param (α := ℝ≥0) (m + 1)
      (F := fun q ↦ if (q.2 (Fin.last m)).1 ≤ q.1 - δ ∧ (q.2 (Fin.last m)).1 < q.1 then
        ENNReal.ofReal (Φ ((q.1 : ℝ) - ((q.2 (Fin.last m)).1 : ℝ))) *
          branchingChainKernel μ Φ (m + 1) q.2
      else 0) ?_
    have hlast : Measurable fun q : ℝ≥0 × (Fin (m + 1) → SpaceX) ↦ (q.2 (Fin.last m)).1 :=
      measurable_fst.comp ((measurable_pi_apply (Fin.last m)).comp measurable_snd)
    have hm_set : MeasurableSet {q : ℝ≥0 × (Fin (m + 1) → SpaceX) |
        (q.2 (Fin.last m)).1 ≤ q.1 - δ ∧ (q.2 (Fin.last m)).1 < q.1} :=
      (measurableSet_le hlast (measurable_fst.sub measurable_const)).inter
        (measurableSet_lt hlast measurable_fst)
    have hm_val : Measurable fun q : ℝ≥0 × (Fin (m + 1) → SpaceX) ↦
        ENNReal.ofReal (Φ ((q.1 : ℝ) - ((q.2 (Fin.last m)).1 : ℝ))) *
          branchingChainKernel μ Φ (m + 1) q.2 :=
      (ENNReal.measurable_ofReal.comp (hΦ.comp ((hm_coe.comp measurable_fst).sub
        (hm_coe.comp hlast)))).mul
        ((measurable_branchingChainKernel μ hΦ (m + 1)).comp measurable_snd)
    exact Measurable.ite hm_set hm_val measurable_const
  exact measurable_const.add hts

private lemma iSup_tsum_ennreal {ι : Type*} {f : ℕ → ι → ℝ≥0∞}
    (hf : ∀ x : ι, Monotone fun k : ℕ ↦ f k x) :
    (⨆ k : ℕ, ∑' x : ι, f k x) = ∑' x : ι, ⨆ k : ℕ, f k x := by
  refine le_antisymm (iSup_le fun k ↦ tsum_le_tsum fun x ↦ le_iSup (fun j ↦ f j x) k) ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hfin : ∀ t : Finset ι, (∑ x ∈ t, ⨆ k : ℕ, f k x) = ⨆ k : ℕ, ∑ x ∈ t, f k x := by
    intro t; classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, ih,
        ENNReal.iSup_add_iSup fun i j ↦ ⟨max i j, add_le_add (hf a (le_max_left i j))
          (Finset.sum_le_sum fun x _ ↦ hf x (le_max_right i j))⟩]
      exact iSup_congr fun k ↦ (Finset.sum_insert hat).symm
  rw [hfin s]; exact iSup_mono fun k ↦ sum_le_tsum s

/-- `branchingIntensity μ Φ` is strongly predictable with respect to `natFiltration`. -/
theorem isStronglyPredictable_branchingIntensity_natFiltration (μ : ℝ) {Φ : ℝ → ℝ}
    (hΦ : Measurable Φ) : IsStronglyPredictable natFiltration (branchingIntensity μ Φ) := by
  let δ : ℕ → ℝ≥0 := fun k ↦ 1 / ((k + 1 : ℕ) : ℝ≥0)
  have hδ_pos (k : ℕ) : 0 < δ k := by positivity
  have hδ_anti : Antitone δ := fun a b hab ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  have hpred_k (k : ℕ) : Measurable[natFiltration.predictable]
      (fun p : ℝ≥0 × ConfigX ↦ branchingIntensityTruncENN μ Φ (δ k) p.1 p.2) := by
    have heq : (fun p : ℝ≥0 × ConfigX ↦ branchingIntensityTruncENN μ Φ (δ k) p.1 p.2) =
        (fun p : ℝ≥0 × ConfigX ↦ branchingIntensityTruncENN μ Φ (δ k) p.1 p.2) ∘
          fun p : ℝ≥0 × ConfigX ↦ (p.1, p.2.window (Set.Icc 0 (p.1 - δ k) ×ˢ Set.univ)) := by
      funext ⟨t, ω⟩; dsimp only [Function.comp_apply, branchingIntensityTruncENN]; congr 1
      refine tsum_congr fun m ↦ (tsum_distinctTuples_window_eq (m + 1)
        (Set.Icc 0 (t - δ k) ×ˢ Set.univ) ω
        (fun x ↦ if (x (Fin.last m)).1 ≤ t - δ k ∧ (x (Fin.last m)).1 < t then
          ENNReal.ofReal (Φ ((t : ℝ) - ((x (Fin.last m)).1 : ℝ))) *
            branchingChainKernel μ Φ (m + 1) x
        else 0) fun x hx ↦ ?_).symm
      split_ifs at hx with hcond
      · obtain ⟨_, hmono⟩ := monotone_fst_of_branchingChainKernel_ne_zero (right_ne_zero_of_mul hx)
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨zero_le, (hmono (Fin.le_last i)).trans hcond.1⟩, trivial⟩
      · exact absurd rfl hx
    rw [heq]
    exact @Measurable.comp (ℝ≥0 × ConfigX) (ℝ≥0 × ConfigX) ℝ≥0∞
      natFiltration.predictable inferInstance inferInstance _ _
      (measurable_branchingIntensityTruncENN_uncurry μ hΦ (δ k))
      ((Filtration.measurable_fst_predictable natFiltration).prodMk
        (measurable_shifted_window_predictable (hδ_pos k)))
  have hsup : (fun p : ℝ≥0 × ConfigX ↦ branchingIntensityENN μ Φ p.1 p.2) =
      fun p ↦ ⨆ k : ℕ, branchingIntensityTruncENN μ Φ (δ k) p.1 p.2 := funext fun ⟨t, ω⟩ ↦ by
    rw [branchingIntensityENN_def]; dsimp only [branchingIntensityTruncENN]
    rw [← ENNReal.add_iSup]; congr 1
    have hmono_x (m : ℕ) (x : distinctTuples (m + 1) ω.pts) : Monotone fun k : ℕ ↦
        if (x.1 (Fin.last m)).1 ≤ t - δ k ∧ (x.1 (Fin.last m)).1 < t then
          ENNReal.ofReal (Φ ((t : ℝ) - ((x.1 (Fin.last m)).1 : ℝ))) *
            branchingChainKernel μ Φ (m + 1) x.1
        else 0 := fun a b hab ↦ by
      dsimp only; have hsub : t - δ a ≤ t - δ b := tsub_le_tsub_left (hδ_anti hab) t
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.1.trans hsub, h1.2⟩ h2
      · exact bot_le
      · exact le_rfl
    have hmono_m (m : ℕ) : Monotone fun k : ℕ ↦ ∑' x : distinctTuples (m + 1) ω.pts,
        if (x.1 (Fin.last m)).1 ≤ t - δ k ∧ (x.1 (Fin.last m)).1 < t then
          ENNReal.ofReal (Φ ((t : ℝ) - ((x.1 (Fin.last m)).1 : ℝ))) *
            branchingChainKernel μ Φ (m + 1) x.1
        else 0 := fun a b hab ↦ tsum_le_tsum fun x ↦ hmono_x m x hab
    rw [iSup_tsum_ennreal hmono_m]; refine tsum_congr fun m ↦ ?_
    rw [iSup_tsum_ennreal (hmono_x m)]; refine tsum_congr fun x ↦ ?_
    by_cases hlt : (x.1 (Fin.last m)).1 < t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      refine le_antisymm ?_ (iSup_le fun k ↦ by split_ifs <;> [exact le_rfl; exact bot_le])
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ((t : ℝ) - ((x.1 (Fin.last m)).1 : ℝ)))
      have hdiff_pos : 0 < (t : ℝ) - ((x.1 (Fin.last m)).1 : ℝ) :=
        sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
      have hδ_le : δ k₀ ≤ t - (x.1 (Fin.last m)).1 := by
        rw [← NNReal.coe_le_coe, NNReal.coe_sub hlt.le]
        have hk1 : 1 / ((t : ℝ) - ((x.1 (Fin.last m)).1 : ℝ)) < ((k₀ + 1 : ℕ) : ℝ) :=
          hk₀.trans (by exact_mod_cast Nat.lt_succ_self k₀)
        have hpos_k : (0 : ℝ) < ((k₀ + 1 : ℕ) : ℝ) := by positivity
        have hk2 : 1 / ((k₀ + 1 : ℕ) : ℝ) < (t : ℝ) - ((x.1 (Fin.last m)).1 : ℝ) :=
          (div_lt_iff₀ hpos_k).mpr (by have h1 := (div_lt_iff₀ hdiff_pos).mp hk1; linarith)
        simpa [δ] using hk2.le
      have hle_t : (x.1 (Fin.last m)).1 ≤ t - δ k₀ :=
        le_tsub_of_add_le_right (add_le_of_le_tsub_left_of_le hlt.le hδ_le)
      exact le_iSup_of_le k₀ (by rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hle_t, hlt⟩ h])
    · simp [hlt]
  refine Measurable.stronglyMeasurable ?_
  have huncurry : Function.uncurry (branchingIntensity μ Φ) =
      ENNReal.toReal ∘ fun p : ℝ≥0 × ConfigX ↦ branchingIntensityENN μ Φ p.1 p.2 :=
    funext fun ⟨t, ω⟩ ↦ branchingIntensity_def μ Φ t ω
  rw [huncurry, hsup]
  exact @Measurable.comp (ℝ≥0 × ConfigX) ℝ≥0∞ ℝ natFiltration.predictable inferInstance
    inferInstance _ _ ENNReal.measurable_toReal (Measurable.iSup hpred_k)

theorem adapted_branchingIntensity_natFiltration (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    Adapted natFiltration (branchingIntensity μ Φ) :=
  (isStronglyPredictable_branchingIntensity_natFiltration μ hΦ).stronglyAdapted.adapted

private def branchingLevelTimeENN (μ : ℝ) (Φ : ℝ → ℝ) (m : ℕ) (t : ℝ≥0) (ω : ConfigX) : ℝ≥0∞ :=
  ⨅ q : ℚ,
    if (0 : ℚ) ≤ q ∧ Real.toNNReal (q : ℝ) < t ∧
        (m : ℝ) ≤ branchingSum μ Φ (Real.toNNReal (q : ℝ)) ω
    then ((Real.toNNReal (q : ℝ)) : ℝ≥0∞) else ⊤

/-- Pathwise $\mathbb{F}^X$-predictable version of the self-exciting intensity
$\mu + \int_{(0, t)} \Phi(t - r)\,dX_r(\omega)$, reconstructed solely from the trajectories of
`branchingSum μ Φ`. -/
def branchingPredictableIntensity (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) : ℝ :=
  (ENNReal.ofReal μ + ∑' k : ℕ,
    if branchingLevelTimeENN μ Φ (k + 1) t ω < (t : ℝ≥0∞) then
      ENNReal.ofReal (Φ ((t : ℝ) - (branchingLevelTimeENN μ Φ (k + 1) t ω).toReal))
    else 0).toReal

private lemma measurable_levelSum_of {α : Type*} [MeasurableSpace α] (μ : ℝ) {Φ : ℝ → ℝ}
    (hΦ : Measurable Φ) {t : α → ℝ≥0} (ht : Measurable t) {τ : ℕ → α → ℝ≥0∞}
    (hτ : ∀ k, Measurable (τ k)) :
    Measurable fun a : α ↦ (ENNReal.ofReal μ + ∑' k : ℕ,
      if τ k a < (t a : ℝ≥0∞) then ENNReal.ofReal (Φ ((t a : ℝ) - (τ k a).toReal))
      else 0).toReal := by
  have hm_coe : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  have hm_enn : Measurable ((↑) : ℝ≥0 → ℝ≥0∞) := ENNReal.continuous_coe.measurable
  have hts : Measurable fun a : α ↦ ∑' k : ℕ,
      if τ k a < (t a : ℝ≥0∞) then ENNReal.ofReal (Φ ((t a : ℝ) - (τ k a).toReal)) else 0 := by
    refine Measurable.tsum fun k ↦ ?_
    exact Measurable.ite (measurableSet_lt (hτ k) (hm_enn.comp ht))
      (ENNReal.measurable_ofReal.comp (hΦ.comp ((hm_coe.comp ht).sub
        (ENNReal.measurable_toReal.comp (hτ k))))) measurable_const
  exact ENNReal.measurable_toReal.comp (measurable_const.add hts)

/-- `branchingPredictableIntensity μ Φ` is genuinely strongly predictable with respect to
`branchingFiltration μ Φ`. -/
theorem isStronglyPredictable_branchingPredictableIntensity (μ : ℝ) {Φ : ℝ → ℝ}
    (hΦ : Measurable Φ) :
    IsStronglyPredictable (branchingFiltration μ Φ) (branchingPredictableIntensity μ Φ) := by
  have hτ_pred (m : ℕ) : Measurable[(branchingFiltration μ Φ).predictable]
      (fun p : ℝ≥0 × ConfigX ↦ branchingLevelTimeENN μ Φ m p.1 p.2) := by
    refine Measurable.iInf fun q ↦ ?_
    by_cases hq0 : (0 : ℚ) ≤ q
    · let sq : ℝ≥0 := Real.toNNReal (q : ℝ)
      have hprod : MeasurableSet[(branchingFiltration μ Φ).predictable]
          (Ioi sq ×ˢ {ω : ConfigX | (m : ℝ) ≤ branchingSum μ Φ sq ω}) :=
        measurableSet_predictable_Ioi_prod
          (measurable_branchingSum_branchingFiltration μ hΦ sq measurableSet_Ici)
      intro B _; by_cases h1 : ((sq : ℝ≥0∞) ∈ B) <;> by_cases h2 : ((⊤ : ℝ≥0∞) ∈ B) <;>
        [convert MeasurableSet.univ using 1; convert hprod using 1;
         convert hprod.compl using 1; convert MeasurableSet.empty using 1] <;>
        · ext ⟨t, ω⟩; by_cases hc : sq < t ∧ (m : ℝ) ≤ branchingSum μ Φ sq ω <;>
            simp [hq0, sq, hc, h1, h2]
    · convert @measurable_const ℝ≥0∞ (ℝ≥0 × ConfigX) _ (branchingFiltration μ Φ).predictable ⊤
        using 1
      funext ⟨t, ω⟩; simp [hq0]
  refine Measurable.stronglyMeasurable ?_
  exact @measurable_levelSum_of (ℝ≥0 × ConfigX) (branchingFiltration μ Φ).predictable μ Φ hΦ _
    (Filtration.measurable_fst_predictable (branchingFiltration μ Φ)) _
    (fun k ↦ hτ_pred (k + 1))

theorem adapted_branchingPredictableIntensity (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    Adapted (branchingFiltration μ Φ) (branchingPredictableIntensity μ Φ) :=
  (isStronglyPredictable_branchingPredictableIntensity μ hΦ).stronglyAdapted.adapted

/-! ### 2. Sample Paths, Indistinguishability, and Uniform $L^1$ Convergence -/

private abbrev ChainIdx (ω : ConfigX) : Type := (m : ℕ) × distinctTuples (m + 1) ω.pts

private def activeChainSet (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0) (ω : ConfigX) : Set (ChainIdx ω) :=
  {p | (p.2.1 (Fin.last p.1)).1 ≤ T ∧ branchingChainKernel μ Φ (p.1 + 1) p.2.1 = 1}

private lemma activeChainSet_finite_of_lt_top {μ : ℝ} {Φ : ℝ → ℝ} {T : ℝ≥0} {ω : ConfigX}
    (hfin : branchingSumENN μ Φ T ω < ⊤) : (activeChainSet μ Φ T ω).Finite := by
  let a : ChainIdx ω → ℝ≥0∞ := fun p ↦
    if (p.2.1 (Fin.last p.1)).1 ≤ T then branchingChainKernel μ Φ (p.1 + 1) p.2.1 else 0
  have hts : ∑' p : ChainIdx ω, a p = branchingSumENN μ Φ T ω := by
    rw [branchingSumENN_def]; simp_rw [branchingGenENN_succ]; exact tsum_sigma' a
  by_contra hinf
  have hSinf : (activeChainSet μ Φ T ω).Infinite := hinf
  let K : ℕ := Nat.floor (branchingSumENN μ Φ T ω).toReal + 1
  obtain ⟨F, hFsub, hFcard⟩ := hSinf.exists_subset_card_eq K
  have ha1 : ∀ p ∈ F, a p = 1 := fun p hp ↦ by
    obtain ⟨h1, h2⟩ := hFsub hp; simp [a, h1, h2]
  have hle : ((K : ℕ) : ℝ≥0∞) ≤ branchingSumENN μ Φ T ω := by
    calc ((K : ℕ) : ℝ≥0∞) = ∑ _p ∈ F, (1 : ℝ≥0∞) := by simp [hFcard]
      _ = ∑ p ∈ F, a p := (Finset.sum_congr rfl fun p hp ↦ (ha1 p hp).symm)
      _ ≤ ∑' p : ChainIdx ω, a p := sum_le_tsum F
      _ = branchingSumENN μ Φ T ω := hts
  have hle_r : (K : ℝ) ≤ (branchingSumENN μ Φ T ω).toReal := by
    simpa [ENNReal.toReal_natCast] using ENNReal.toReal_mono hfin.ne hle
  have hlt_K : (branchingSumENN μ Φ T ω).toReal < (K : ℝ) := by
    simpa [K, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (branchingSumENN μ Φ T ω).toReal
  exact not_lt_of_ge hle_r hlt_K

private lemma branchingSumENN_eq_card_of_lt_top {μ : ℝ} {Φ : ℝ → ℝ} {T : ℝ≥0} {ω : ConfigX}
    (hfin : branchingSumENN μ Φ T ω < ⊤) {t : ℝ≥0} (ht : t ≤ T) :
    branchingSumENN μ Φ t ω =
      ((((activeChainSet_finite_of_lt_top hfin).toFinset.filter
        fun p ↦ (p.2.1 (Fin.last p.1)).1 ≤ t).card : ℕ) : ℝ≥0∞) := by
  classical
  let hS := activeChainSet_finite_of_lt_top hfin
  let b : ChainIdx ω → ℝ≥0∞ := fun p ↦
    if (p.2.1 (Fin.last p.1)).1 ≤ t then branchingChainKernel μ Φ (p.1 + 1) p.2.1 else 0
  simp_rw [branchingSumENN_def, branchingGenENN_succ]
  rw [← tsum_sigma' b, tsum_eq_sum (s := hS.toFinset) fun p hp ↦ by
    rw [Set.Finite.mem_toFinset] at hp
    by_cases hle : (p.2.1 (Fin.last p.1)).1 ≤ t
    · rcases branchingChainKernel_eq_zero_or_one μ Φ (p.1 + 1) p.2.1 with h0 | h1
      · simp [b, hle, h0]
      · exact False.elim (hp ⟨hle.trans ht, h1⟩)
    · simp [b, hle]]
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h1 : branchingChainKernel μ Φ (p.1 + 1) p.2.1 = 1 := ((Set.Finite.mem_toFinset hS).mp hp).2
  by_cases hle : (p.2.1 (Fin.last p.1)).1 ≤ t <;> simp [b, hle, h1]

/-- Almost surely under `poissonP`, `t ↦ branchingSum μ Φ t ω` is monotone, $\mathbb{N}$-valued,
and piecewise constant with finitely many jump times on every compact `[0, T]`. -/
theorem ae_branchingSum_natValued_monotone_piecewiseConstant (μ : ℝ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) :
    ∀ᵐ ω ∂poissonP,
      Monotone (fun t : ℝ≥0 ↦ branchingSum μ Φ t ω) ∧
      (∀ t : ℝ≥0, ∃ k : ℕ, branchingSum μ Φ t ω = k) ∧
      (∀ T : ℝ≥0, ∃ J : Finset ℝ≥0, ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
        (∀ u ∈ J, ¬ (s < u ∧ u ≤ t)) → branchingSum μ Φ s ω = branchingSum μ Φ t ω) := by
  classical
  filter_upwards [ae_forall_branchingSumENN_lt_top μ hΦ] with ω hfin
  refine ⟨fun s t hst ↦ ?_, fun t ↦ ?_, fun T ↦ ?_⟩
  · dsimp only; rw [branchingSum_def, branchingSum_def]
    exact ENNReal.toReal_mono (hfin t).ne (branchingSumENN_mono μ Φ ω hst)
  · refine ⟨((activeChainSet_finite_of_lt_top (hfin t)).toFinset.filter
        fun p ↦ (p.2.1 (Fin.last p.1)).1 ≤ t).card, ?_⟩
    rw [branchingSum_def, branchingSumENN_eq_card_of_lt_top (hfin t) le_rfl]; simp
  · let F := (activeChainSet_finite_of_lt_top (hfin T)).toFinset
    refine ⟨F.image (fun p ↦ (p.2.1 (Fin.last p.1)).1), fun s t hst htT hno ↦ ?_⟩
    rw [branchingSum_def, branchingSum_def,
      branchingSumENN_eq_card_of_lt_top (hfin T) (hst.trans htT),
      branchingSumENN_eq_card_of_lt_top (hfin T) htT]
    congr 3; ext p; simp only [Finset.mem_filter]
    refine and_congr_right fun hp ↦ ⟨fun hps ↦ hps.trans hst, fun hpt ↦ ?_⟩
    by_contra hns
    exact hno ((p.2.1 (Fin.last p.1)).1) (Finset.mem_image_of_mem _ hp) ⟨not_le.mp hns, hpt⟩

/-- The $\mathbb{F}^X$-predictable intensity `branchingPredictableIntensity μ Φ` is
`poissonP`-indistinguishable from `branchingIntensity μ Φ`. -/
theorem ae_branchingPredictableIntensity_eq (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) :
    ∀ᵐ ω ∂poissonP, ∀ t : ℝ≥0,
      branchingPredictableIntensity μ Φ t ω = branchingIntensity μ Φ t ω := by
  classical
  filter_upwards [ae_forall_branchingSumENN_lt_top μ hΦ] with ω hfin t
  let hS := activeChainSet_finite_of_lt_top (hfin t)
  let F := hS.toFinset
  let Flt := F.filter fun p ↦ (p.2.1 (Fin.last p.1)).1 < t
  let N : ℕ := Flt.card
  let e : Fin N ≃ Flt := (Fintype.equivFinOfCardEq (Fintype.card_coe Flt)).symm
  let raw : Fin N → ℝ≥0 := fun i ↦ ((e i).1.2.1 (Fin.last (e i).1.1)).1
  let σ : Equiv.Perm (Fin N) := Tuple.sort raw
  let τ : Fin N → ℝ≥0 := raw ∘ σ
  have hτ_mono : Monotone τ := Tuple.monotone_sort raw
  have hτ_lt (i : Fin N) : τ i < t := (Finset.mem_filter.mp (e (σ i)).2).2
  have hsum_lt {s : ℝ≥0} (hs : s < t) :
      branchingSum μ Φ s ω = ((Finset.univ.filter fun i : Fin N ↦ τ i ≤ s).card : ℝ) := by
    rw [branchingSum_def, branchingSumENN_eq_card_of_lt_top (hfin t) hs.le]
    have hfilt : (F.filter fun p ↦ (p.2.1 (Fin.last p.1)).1 ≤ s) =
        Flt.filter fun p ↦ (p.2.1 (Fin.last p.1)).1 ≤ s := by
      ext p; simp only [Flt, Finset.mem_filter]
      exact ⟨fun ⟨hp, hle⟩ ↦ ⟨⟨hp, hle.trans_lt hs⟩, hle⟩, fun ⟨⟨hp, _⟩, hle⟩ ↦ ⟨hp, hle⟩⟩
    have hcard : (Flt.filter fun p ↦ (p.2.1 (Fin.last p.1)).1 ≤ s).card =
        (Finset.univ.filter fun i : Fin N ↦ τ i ≤ s).card := by
      refine Finset.card_bij (fun p hp ↦ σ.symm (e.symm ⟨p, (Finset.mem_filter.mp hp).1⟩))
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun i hi ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [τ, raw, Function.comp_apply]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact (Finset.mem_filter.mp hp).2
      · have h' := e.symm.injective (σ.symm.injective h)
        exact congrArg Subtype.val h'
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨(e (σ i)).1, Finset.mem_filter.mpr ⟨(e (σ i)).2, hi⟩, by simp⟩
    rw [hfilt, hcard]; simp
  have hlevel_ge {k : ℕ} (hk : N ≤ k) :
      branchingLevelTimeENN μ Φ (k + 1) t ω = ⊤ := by
    dsimp only [branchingLevelTimeENN]
    refine iInf_eq_top.mpr fun q ↦ ite_eq_right_iff.mpr ?_
    rintro ⟨_, hqt, hle⟩
    rw [hsum_lt hqt] at hle
    have hcard_le : (Finset.univ.filter fun i : Fin N ↦ τ i ≤ Real.toNNReal q).card ≤ N := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin N ↦ τ i ≤ Real.toNNReal q)
    have hcard_r : ((Finset.univ.filter fun i : Fin N ↦ τ i ≤ Real.toNNReal q).card : ℝ) ≤
        (N : ℝ) := Nat.cast_le.mpr hcard_le
    have hnat : k + 1 ≤ N := Nat.cast_le.mp (hle.trans hcard_r)
    omega
  have hlevel_lt {k : ℕ} (hk : k < N) :
      branchingLevelTimeENN μ Φ (k + 1) t ω = ((τ ⟨k, hk⟩) : ℝ≥0∞) := by
    let idx : Fin N := ⟨k, hk⟩
    dsimp only [branchingLevelTimeENN]
    refine le_antisymm ?_ (le_iInf fun q ↦ ?_)
    · let infQ : ℝ≥0∞ := ⨅ q : ℚ, if 0 ≤ q ∧ Real.toNNReal (q : ℝ) < t ∧
          ((k + 1 : ℕ) : ℝ) ≤ branchingSum μ Φ (Real.toNNReal (q : ℝ)) ω
        then ((Real.toNNReal (q : ℝ)) : ℝ≥0∞) else ⊤
      change infQ ≤ ((τ idx) : ℝ≥0∞)
      by_contra hnot
      have hlt : ((τ idx) : ℝ≥0∞) < infQ := not_le.mp hnot
      let c : ℝ≥0∞ := min (t : ℝ≥0∞) infQ
      have hτ_lt_c : ((τ idx) : ℝ≥0∞) < c := lt_min (ENNReal.coe_lt_coe.mpr (hτ_lt idx)) hlt
      have hc_le_t : c ≤ (t : ℝ≥0∞) := min_le_left _ _
      have hc_ne_top : c ≠ ⊤ := (hc_le_t.trans_lt ENNReal.coe_lt_top).ne
      have hτ_lt_cr : ((τ idx : ℝ≥0) : ℝ) < c.toReal := by
        simpa using ENNReal.toReal_strict_mono hc_ne_top hτ_lt_c
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hτ_lt_cr
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast ((τ idx).coe_nonneg.trans hq1.le)
      have hcr_le_t : c.toReal ≤ (t : ℝ) := by
        simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hc_le_t
      have hsq_lt : Real.toNNReal (q : ℝ) < t := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by exact_mod_cast hq0)]
        exact hq2.trans_le hcr_le_t
      have hτ_le : τ idx ≤ Real.toNNReal (q : ℝ) := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by exact_mod_cast hq0)]; exact hq1.le
      have hsub : Finset.univ.filter (fun j : Fin N ↦ j ≤ idx) ⊆
          Finset.univ.filter (fun j : Fin N ↦ τ j ≤ Real.toNNReal (q : ℝ)) :=
        fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          (hτ_mono (Finset.mem_filter.mp hj).2).trans hτ_le⟩
      have hcard_idx : (Finset.univ.filter fun j : Fin N ↦ j ≤ idx).card = k + 1 := by
        rw [show Finset.univ.filter (fun j : Fin N ↦ j ≤ idx) = Finset.Iic idx from by ext; simp,
          Fin.card_Iic]
      have hX_ge : ((k + 1 : ℕ) : ℝ) ≤ branchingSum μ Φ (Real.toNNReal (q : ℝ)) ω := by
        rw [hsum_lt hsq_lt]; exact Nat.cast_le.mpr (hcard_idx ▸ Finset.card_le_card hsub)
      have hsq_lt_c : ((Real.toNNReal (q : ℝ)) : ℝ≥0∞) < c := by
        rw [← ENNReal.ofReal_toReal hc_ne_top, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (τ idx).coe_nonneg hτ_lt_cr)).mpr
          (by rwa [Real.coe_toNNReal _ (by exact_mod_cast hq0)])
      have hle_c : infQ < c := (iInf_le _ q).trans_lt
        (by rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hq0, hsq_lt, hX_ge⟩ h]; exact hsq_lt_c)
      exact (not_lt_of_ge (min_le_right _ _)) hle_c
    · split_ifs with hc
      · rw [ENNReal.coe_le_coe]
        by_contra hlt_sq
        have hsq_lt_τ : Real.toNNReal (q : ℝ) < τ idx := not_le.mp hlt_sq
        have hsub : Finset.univ.filter (fun j : Fin N ↦ τ j ≤ Real.toNNReal (q : ℝ)) ⊆
            Finset.univ.filter (fun j : Fin N ↦ j < idx) := fun j hj ↦ by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
          by_contra hge
          exact (not_lt_of_ge ((hτ_mono (not_lt.mp hge)).trans (Finset.mem_filter.mp hj).2))
            hsq_lt_τ
        have hcard_lt : (Finset.univ.filter fun j : Fin N ↦ j < idx).card = k := by
          rw [show Finset.univ.filter (fun j : Fin N ↦ j < idx) = Finset.Iio idx from by ext; simp,
            Fin.card_Iio]
        have hle := hc.2.2; rw [hsum_lt hc.2.1] at hle
        have hnat : k + 1 ≤ k := Nat.cast_le.mp (hle.trans (Nat.cast_le.mpr
          (hcard_lt ▸ Finset.card_le_card hsub)))
        omega
      · exact le_top
  rw [branchingIntensity_def]; dsimp only [branchingPredictableIntensity]
  congr 1; rw [branchingIntensityENN_def]; congr 1
  have hlhs : (∑' k : ℕ,
      if branchingLevelTimeENN μ Φ (k + 1) t ω < (t : ℝ≥0∞) then
        ENNReal.ofReal (Φ ((t : ℝ) - (branchingLevelTimeENN μ Φ (k + 1) t ω).toReal))
      else 0) = ∑ i : Fin N, ENNReal.ofReal (Φ ((t : ℝ) - (τ i : ℝ))) := by
    rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; simp [hlevel_ge hk]]
    refine Finset.sum_bij (fun k hk ↦ ⟨k, Finset.mem_range.mp hk⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.mk.inj h)
      (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩) fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [hlevel_lt hk', ite_eq_left_iff.mpr fun h ↦
      absurd (ENNReal.coe_lt_coe.mpr (hτ_lt ⟨k, hk'⟩)) h, ENNReal.coe_toReal]
  let g : ChainIdx ω → ℝ≥0∞ := fun p ↦
    if (p.2.1 (Fin.last p.1)).1 < t then
      ENNReal.ofReal (Φ ((t : ℝ) - ((p.2.1 (Fin.last p.1)).1 : ℝ))) *
        branchingChainKernel μ Φ (p.1 + 1) p.2.1
    else 0
  have hrhs : (∑' m : ℕ, ∑' x : distinctTuples (m + 1) ω.pts, g ⟨m, x⟩) =
      ∑ i : Fin N, ENNReal.ofReal (Φ ((t : ℝ) - (τ i : ℝ))) := by
    rw [← tsum_sigma' g, tsum_eq_sum (s := Flt) fun p hp ↦ by
      by_cases hlt : (p.2.1 (Fin.last p.1)).1 < t
      · rcases branchingChainKernel_eq_zero_or_one μ Φ (p.1 + 1) p.2.1 with h0 | h1
        · simp [g, hlt, h0]
        · exact False.elim (hp (Finset.mem_filter.mpr
            ⟨(Set.Finite.mem_toFinset hS).mpr ⟨hlt.le, h1⟩, hlt⟩))
      · simp [g, hlt]]
    have hbij : ∑ p ∈ Flt, g p =
        ∑ q : Flt, ENNReal.ofReal (Φ ((t : ℝ) - ((q.1.2.1 (Fin.last q.1.1)).1 : ℝ))) := by
      rw [← Finset.sum_coe_sort Flt]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hmem := Finset.mem_filter.mp q.2
      have h1 : branchingChainKernel μ Φ (q.1.1 + 1) q.1.2.1 = 1 :=
        ((Set.Finite.mem_toFinset hS).mp hmem.1).2
      simp [g, hmem.2, h1]
    rw [hbij, ← (σ.trans e).sum_comp]; rfl
  exact hlhs.trans hrhs.symm

/-- **Uniform-on-compacts $L^1(\mathbb{P})$ convergence** of the generation partial sums
$\sum_{n=1}^p X_t^{(n)}$ to $X_t$. -/
theorem tendsto_integral_iSup_abs_branchingSum_sub_sum {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (T : ℝ≥0) :
    Tendsto (fun p : ℕ ↦
      ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T,
        |branchingSum μ Φ t.1 ω - ∑ n ∈ Finset.Icc 1 p, branchingGen μ Φ n t.1 ω|) ∂poissonP)
      atTop (nhds 0) := by
  have hIcc_sum (p : ℕ) (f : ℕ → ℝ) : ∑ n ∈ Finset.Icc 1 p, f n =
      ∑ m ∈ Finset.range p, f (m + 1) := by
    induction p with
    | zero => simp
    | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
  have h_ae (p : ℕ) : (fun ω : ConfigX ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T,
      |branchingSum μ Φ t.1 ω - ∑ n ∈ Finset.Icc 1 p, branchingGen μ Φ n t.1 ω|) =ᵐ[poissonP]
      fun ω ↦ (∑' k : ℕ, branchingGenENN μ Φ (k + p + 1) T ω).toReal := by
    filter_upwards [ae_branchingSumENN_lt_top μ hΦ T] with ω hfin
    have hrem (s : ℝ≥0) (hs : s ≤ T) :
        branchingSum μ Φ s ω - ∑ n ∈ Finset.Icc 1 p, branchingGen μ Φ n s ω =
          (∑' k : ℕ, branchingGenENN μ Φ (k + p + 1) s ω).toReal := by
      have hfin_s : branchingSumENN μ Φ s ω < ⊤ :=
        lt_of_le_of_lt (branchingSumENN_mono μ Φ ω hs) hfin
      have hfin_s' : (∑' m : ℕ, branchingGenENN μ Φ (m + 1) s ω) ≠ ⊤ := by
        rw [← branchingSumENN_def μ Φ s ω]; exact hfin_s.ne
      have hsum_r := Summable.sum_add_tsum_nat_add p (ENNReal.summable_toReal hfin_s')
      rw [branchingSum_def, branchingSumENN_def,
        ENNReal.tsum_toReal_eq fun m ↦ ne_top_of_le_ne_top hfin_s' (le_tsum _ m),
        ← hsum_r, hIcc_sum p (fun n ↦ branchingGen μ Φ n s ω)]
      simp only [branchingGen_def, add_tsub_cancel_left]
      have htail_fin : (∑' k : ℕ, branchingGenENN μ Φ (k + p + 1) s ω) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin_s' (Summable.tsum_le_tsum_of_inj (· + p)
          (add_left_injective p) (fun _ _ ↦ zero_le) (fun _ ↦ le_rfl)
          CompleteLattice.summable CompleteLattice.summable)
      rw [ENNReal.tsum_toReal_eq fun k ↦ ne_top_of_le_ne_top htail_fin (le_tsum _ k)]
    have hpt (t : Set.Icc (0 : ℝ≥0) T) :
        |branchingSum μ Φ t.1 ω - ∑ n ∈ Finset.Icc 1 p, branchingGen μ Φ n t.1 ω| =
          (∑' k : ℕ, branchingGenENN μ Φ (k + p + 1) t.1 ω).toReal := by
      rw [hrem t.1 t.2.2, abs_of_nonneg ENNReal.toReal_nonneg]
    have hfin' : (∑' m : ℕ, branchingGenENN μ Φ (m + 1) T ω) ≠ ⊤ := by
      rw [← branchingSumENN_def μ Φ T ω]; exact hfin.ne
    have htail_T_fin : (∑' k : ℕ, branchingGenENN μ Φ (k + p + 1) T ω) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin' (Summable.tsum_le_tsum_of_inj (· + p) (add_left_injective p)
        (fun _ _ ↦ zero_le) (fun _ ↦ le_rfl) CompleteLattice.summable CompleteLattice.summable)
    have hmono_t (t : Set.Icc (0 : ℝ≥0) T) :
        (∑' k : ℕ, branchingGenENN μ Φ (k + p + 1) t.1 ω).toReal ≤
          (∑' k : ℕ, branchingGenENN μ Φ (k + p + 1) T ω).toReal :=
      ENNReal.toReal_mono htail_T_fin (tsum_le_tsum fun k ↦
        branchingGenENN_mono μ Φ (k + p + 1) ω t.2.2)
    have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦
        |branchingSum μ Φ t.1 ω - ∑ n ∈ Finset.Icc 1 p, branchingGen μ Φ n t.1 ω|) :=
      ⟨(∑' k : ℕ, branchingGenENN μ Φ (k + p + 1) T ω).toReal, by
        rintro _ ⟨t, rfl⟩; dsimp only; rw [hpt t]; exact hmono_t t⟩
    have : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨T, zero_le, le_rfl⟩⟩
    refine le_antisymm (ciSup_le fun t ↦ (hpt t).trans_le (hmono_t t)) ?_
    simpa [hpt ⟨T, zero_le, le_rfl⟩] using le_ciSup hbdd ⟨T, zero_le, le_rfl⟩
  let C : ℝ := μ * (T : ℝ) / (1 - l1Norm Φ)
  refine squeeze_zero (fun p ↦ ?_) (fun p ↦ ?_)
    (by
      have hlim := (tendsto_const_nhds (x := C)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hΦ.l1Norm_nonneg hΦ.l1Norm_lt_one)
      simpa only [mul_zero] using hlim)
  · rw [integral_congr_ae (h_ae p)]; exact integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  · rw [integral_congr_ae (h_ae p)]
    have hm_tail : Measurable fun ω : ConfigX ↦
        ∑' k : ℕ, branchingGenENN μ Φ (k + p + 1) T ω :=
      Measurable.tsum fun k ↦ measurable_branchingGenENN μ hΦ.measurable (k + p + 1) T
    have hlt_tail : ∫⁻ ω, (∑' k : ℕ, branchingGenENN μ Φ (k + p + 1) T ω) ∂poissonP < ⊤ :=
      lt_of_le_of_lt (lintegral_mono fun ω ↦ by
        rw [branchingSumENN_def]
        exact Summable.tsum_le_tsum_of_inj (· + p) (add_left_injective p)
          (fun _ _ ↦ zero_le) (fun _ ↦ le_rfl)
          CompleteLattice.summable CompleteLattice.summable)
        (lintegral_branchingSumENN_lt_top μ hΦ T)
    rw [integral_toReal hm_tail.aemeasurable (ae_lt_top hm_tail hlt_tail.ne),
      lintegral_tsum fun k ↦
        (measurable_branchingGenENN μ hΦ.measurable (k + p + 1) T).aemeasurable]
    have hle_lint : (∑' k : ℕ, ∫⁻ ω, branchingGenENN μ Φ (k + p + 1) T ω ∂poissonP) ≤
        ENNReal.ofReal (C * (l1Norm Φ) ^ p) := by
      calc ∑' k : ℕ, ∫⁻ ω, branchingGenENN μ Φ (k + p + 1) T ω ∂poissonP
        _ ≤ ∑' k : ℕ, ENNReal.ofReal μ * (T : ℝ≥0∞) *
              (ENNReal.ofReal (l1Norm Φ)) ^ (k + p) := by
            refine tsum_le_tsum fun k ↦ ?_
            simpa [Nat.add_sub_cancel, lintegral_ofReal_hawkes hΦ] using
              lintegral_branchingGenENN_le μ hΦ.measurable (n := k + p + 1) (by omega) T
        _ = ENNReal.ofReal μ * (T : ℝ≥0∞) * (ENNReal.ofReal (l1Norm Φ)) ^ p *
              (1 - ENNReal.ofReal (l1Norm Φ))⁻¹ := by
            have h_pow (k : ℕ) : ENNReal.ofReal μ * (T : ℝ≥0∞) *
                (ENNReal.ofReal (l1Norm Φ)) ^ (k + p) =
                (ENNReal.ofReal μ * (T : ℝ≥0∞) * (ENNReal.ofReal (l1Norm Φ)) ^ p) *
                  (ENNReal.ofReal (l1Norm Φ)) ^ k := by rw [pow_add]; ring
            simp_rw [h_pow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        _ = ENNReal.ofReal (C * (l1Norm Φ) ^ p) := by
            have hl1 := hΦ.l1Norm_nonneg
            have h1pos : 0 < 1 - l1Norm Φ := sub_pos.mpr hΦ.l1Norm_lt_one
            rw [← ENNReal.ofReal_pow hl1, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_mul hμ, ← ENNReal.ofReal_mul (mul_nonneg hμ T.coe_nonneg),
              ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hl1,
              ← ENNReal.ofReal_inv_of_pos h1pos, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [C]; ring
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_lint).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (mul_nonneg hμ T.coe_nonneg)
        (sub_nonneg.mpr hΦ.l1Norm_lt_one.le)) (pow_nonneg hΦ.l1Norm_nonneg p)))

/-! ### 3. Intensity Integrability and Almost-Sure Stieltjes Series Representation -/

/-- Almost surely under `poissonP`, no Poisson point lies at a fixed deterministic time `t`. -/
theorem ae_pts_fst_ne (t : ℝ≥0) : ∀ᵐ ω ∂poissonP, ∀ x ∈ ω.pts, x.1 ≠ t := by
  have hnull : poissonP {ω : ConfigX | ω.pts ∩ ({t} ×ˢ (Set.univ : Set ℝ≥0)) = ∅} = 1 := by
    rw [poissonP_def, poissonConfigMeasure_inter_eq_empty 1 lebesgueX
      ((measurableSet_singleton t).prod MeasurableSet.univ),
      lebesgueX_def, Measure.prod_prod, measure_singleton, zero_mul, mul_zero,
      ENNReal.expNeg_zero, ENNReal.coe_one]
  have hae : ∀ᵐ ω ∂poissonP, ω.pts ∩ ({t} ×ˢ (Set.univ : Set ℝ≥0)) = ∅ := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (measurableSet_pts_inter_eq_empty
      ((measurableSet_singleton t).prod MeasurableSet.univ))).mpr hnull
  filter_upwards [hae] with ω hω x hx hxt
  have hmem : x ∈ ω.pts ∩ ({t} ×ˢ (Set.univ : Set ℝ≥0)) := ⟨hx, hxt, trivial⟩
  rw [hω] at hmem; exact hmem

/-- Almost surely under `poissonP`, `branchingIntensityENN μ Φ t` agrees with the closed-past
Stieltjes series `ENNReal.ofReal μ + ∑' n, branchingStieltjesGenENN μ Φ (n + 1) t`. -/
theorem branchingIntensityENN_eq_stieltjes_ae (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) :
    ∀ᵐ ω ∂poissonP, branchingIntensityENN μ Φ t ω =
      ENNReal.ofReal μ + ∑' n : ℕ, branchingStieltjesGenENN μ Φ (n + 1) t ω := by
  filter_upwards [ae_pts_fst_ne t] with ω hω
  rw [branchingIntensityENN_def]; congr 1
  refine tsum_congr fun m ↦ ?_
  rw [branchingStieltjesGenENN_succ]; refine tsum_congr fun x ↦ ?_
  have hne : (x.1 (Fin.last m)).1 ≠ t :=
    hω (x.1 (Fin.last m)) ((mem_distinctTuples_iff.mp x.2).2 ⟨Fin.last m, rfl⟩)
  have hiff : (x.1 (Fin.last m)).1 < t ↔ (x.1 (Fin.last m)).1 ≤ t :=
    lt_iff_le_and_ne.trans ⟨And.left, fun hle ↦ ⟨hle, hne⟩⟩
  by_cases h : (x.1 (Fin.last m)).1 ≤ t
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

/-- Subcritical $L^1$ bound $\mathbb{E}[\ell_t] \le \mu / (1 - \|\Phi\|_1)$ in `ℝ≥0∞`. -/
theorem lintegral_branchingIntensityENN_le (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    (t : ℝ≥0) :
    ∫⁻ ω, branchingIntensityENN μ Φ t ω ∂poissonP ≤ ENNReal.ofReal (μ / (1 - l1Norm Φ)) := by
  rw [lintegral_congr_ae (branchingIntensityENN_eq_stieltjes_ae μ Φ t),
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun n ↦
      (measurable_branchingStieltjesGenENN μ hΦ.measurable (n + 1) t).aemeasurable]
  calc ENNReal.ofReal μ + ∑' n : ℕ, ∫⁻ ω, branchingStieltjesGenENN μ Φ (n + 1) t ω ∂poissonP
    _ ≤ ENNReal.ofReal μ + ∑' n : ℕ,
          (ENNReal.ofReal μ * ENNReal.ofReal (l1Norm Φ)) * (ENNReal.ofReal (l1Norm Φ)) ^ n := by
        refine add_le_add le_rfl (tsum_le_tsum fun n ↦ ?_)
        rw [mul_assoc, ← pow_succ']
        simpa [lintegral_ofReal_hawkes hΦ] using
          lintegral_branchingStieltjesGenENN_le μ hΦ.measurable (by omega) t
    _ = ENNReal.ofReal μ +
          ENNReal.ofReal μ * ENNReal.ofReal (l1Norm Φ) * (1 - ENNReal.ofReal (l1Norm Φ))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (μ / (1 - l1Norm Φ)) := by
        have h1pos : 0 < 1 - l1Norm Φ := sub_pos.mpr hΦ.l1Norm_lt_one
        have hl1 := hΦ.l1Norm_nonneg
        by_cases hμ : 0 ≤ μ
        · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hl1,
            ← ENNReal.ofReal_inv_of_pos h1pos, ← ENNReal.ofReal_mul hμ,
            ← ENNReal.ofReal_mul (mul_nonneg hμ hl1), ← ENNReal.ofReal_add hμ (by positivity)]
          congr 1; field_simp [h1pos.ne']; ring
        · have hle0 : μ ≤ 0 := le_of_not_ge hμ
          rw [ENNReal.ofReal_of_nonpos hle0, zero_mul, zero_mul, zero_add,
            ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hle0 h1pos.le)]

/-- `branchingIntensity μ Φ t` is integrable under `poissonP` for every `t : ℝ≥0`. -/
theorem integrable_branchingIntensity (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    (t : ℝ≥0) : Integrable (branchingIntensity μ Φ t) poissonP := by
  refine ⟨(measurable_branchingIntensity μ hΦ.measurable t).aestronglyMeasurable, ?_⟩
  dsimp only [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_)
    ((lintegral_branchingIntensityENN_le μ hΦ t).trans_lt ENNReal.ofReal_lt_top)
  rw [Real.eNorm_eq_ofReal (branchingIntensity_nonneg μ Φ t ω), branchingIntensity_def]
  exact ENNReal.ofReal_toReal_le

/-- Almost surely under `poissonP`, `branchingIntensity μ Φ t ω` agrees with
`μ + ∑' n, branchingStieltjesGen μ Φ (n + 1) t ω` outside the null event of an atom at `t`. -/
theorem branchingIntensity_eq_stieltjes_ae {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (t : ℝ≥0) :
    ∀ᵐ ω ∂poissonP, branchingIntensity μ Φ t ω =
      μ + ∑' n : ℕ, branchingStieltjesGen μ Φ (n + 1) t ω := by
  have hm_sum : Measurable fun ω : ConfigX ↦
      ∑' n : ℕ, branchingStieltjesGenENN μ Φ (n + 1) t ω :=
    Measurable.tsum fun n ↦ measurable_branchingStieltjesGenENN μ hΦ.measurable (n + 1) t
  have hlt_sum : ∫⁻ ω, (∑' n : ℕ, branchingStieltjesGenENN μ Φ (n + 1) t ω) ∂poissonP < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_ae ((branchingIntensityENN_eq_stieltjes_ae μ Φ t).mono
      fun _ h ↦ h ▸ le_add_self))
      ((lintegral_branchingIntensityENN_le μ hΦ t).trans_lt ENNReal.ofReal_lt_top)
  filter_upwards [branchingIntensityENN_eq_stieltjes_ae μ Φ t,
    ae_lt_top hm_sum hlt_sum.ne] with ω heq hfin
  rw [branchingIntensity_def, heq, ENNReal.toReal_add ENNReal.ofReal_ne_top hfin.ne,
    ENNReal.toReal_ofReal hμ,
    ENNReal.tsum_toReal_eq fun n ↦ ne_top_of_le_ne_top hfin.ne (le_tsum _ n)]
  simp_rw [branchingStieltjesGen_def]

end Papers.arxiv_2209_01972
