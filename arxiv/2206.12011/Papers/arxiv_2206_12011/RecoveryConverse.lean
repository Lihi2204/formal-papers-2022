module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeynep K, Bobak Nazer, "Detecting
   Correlated Gaussian Databases", arXiv:2206.12011 (v1), https://arxiv.org/abs/2206.12011v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2206_12011.Model
public import Papers.arxiv_2206_12011.SwapBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic
import Papers.arxiv_2206_12011.Achievability
import Papers.arxiv_2206_12011.SwapOverlap

/-!
# Permutation Recovery Converse and Detection-vs-Recovery Separation

This module completes the formalization of the minimax permutation recovery converse
(`thm:recoveryconverse`, `3-Results.tex`, lines 40–45) via the all-pairs transposition
second-moment method, together with the decoder-to-detector reduction (`decoderStatistic`,
`decoderDetectionTest`) and the separation `detection_easier_than_recovery` showing parameter
regimes with vanishing correlation where detection succeeds (`R^* → 0`) while permutation
recovery fails (`P^*_err → 1`), in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_12011.all_pairs_swap_union_ge`: all-pairs second-moment lower bound on
  the union of pairwise transposition events `swapEvent ρ i j` for `i < j`.
* `Papers.arxiv_2206_12011.recoveryConverseFactor` and
  `Papers.arxiv_2206_12011.recoveryConverseEps`: subexponential prefactor
  `(1 / 16) * exp (-4 * |ρ| * √d)` and excess-exponent sequence `ε(ρ, d)` satisfying
  `ε(ρ, d) → 0` as `d → ∞` for fixed `0 < |ρ| < 1`.
* `Papers.arxiv_2206_12011.recovery_converse_nonasymptotic`,
  `Papers.arxiv_2206_12011.recovery_converse`,
  `Papers.arxiv_2206_12011.recovery_converse_exists_eps`, and
  `Papers.arxiv_2206_12011.recovery_converse_tendsto`: non-asymptotic and asymptotic minimax
  recovery converse bounds (`thm:recoveryconverse`).
* `Papers.arxiv_2206_12011.decoderStatistic` and
  `Papers.arxiv_2206_12011.decoderDetectionTest`: threshold detection statistic and test
  induced by an arbitrary permutation decoder (`3-Results.tex`, lines 47–48).
* `Papers.arxiv_2206_12011.detection_easier_than_recovery`: existence of parameter sequences
  with `ρ → 0` where `minimaxDetectionRisk → 0` while `minimaxRecoveryError → 1`.

## Source correspondence

* `3-Results.tex`:
  - `thm:recoveryconverse` (`\cite[Theorem 2]{dai2019database}`): `all_pairs_swap_union_ge`,
    `recoveryConverseFactor`, `recoveryConverseEps`, `recovery_converse_nonasymptotic`,
    `recovery_converse`, `recovery_converse_exists_eps`, `recovery_converse_tendsto`.
  - Lines 47–48 (comparison of detection and recovery): `decoderStatistic`,
    `decoderDetectionTest`, `missedDetectionProb_decoderDetectionTest_le`,
    `detection_easier_than_recovery`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2206_12011

open scoped Papers.arxiv_2206_12011

/-! ### 1. All-Pairs Second-Moment Bound for Transposition Events -/

section AllPairsSecondMoment

private lemma card_orderedPairs_fin (n : ℕ) :
    (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)).card * 2 = n * (n - 1) := by
  classical
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun e => e.1 < e.2)
  let Q : Finset (Fin n × Fin n) := Finset.univ.filter (fun e => e.2 < e.1)
  let D : Finset (Fin n × Fin n) := Finset.univ.filter (fun e => e.1 = e.2)
  have hQ_eq : Q = P.image Prod.swap := by
    ext e
    simp only [Q, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
    exact ⟨fun h => ⟨e.2, e.1, h, rfl⟩, fun ⟨a, b, hab, he⟩ => by subst he; exact hab⟩
  have hQ_card : Q.card = P.card := by
    rw [hQ_eq, Finset.card_image_of_injective _ Prod.swap_injective]
  have hD_eq : D = Finset.univ.image (fun i : Fin n => (i, i)) := by
    ext e
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨e.1, Prod.ext rfl h⟩, fun ⟨i, hi⟩ => by subst hi; rfl⟩
  have hD_card : D.card = n := by
    rw [hD_eq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.ext_iff.mp h).1),
      Finset.card_univ, Fintype.card_fin]
  have hPQ : Disjoint P Q := Finset.disjoint_left.mpr fun e h1 h2 => by
    simp only [P, Q, Finset.mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
  have hPD : Disjoint P D := Finset.disjoint_left.mpr fun e h1 h2 => by
    simp only [P, D, Finset.mem_filter] at h1 h2; exact h1.2.ne h2.2
  have hQD : Disjoint Q D := Finset.disjoint_left.mpr fun e h1 h2 => by
    simp only [Q, D, Finset.mem_filter] at h1 h2; exact h1.2.ne h2.2.symm
  have hunion : P ∪ Q ∪ D = Finset.univ := by
    ext e
    simp only [Finset.mem_union, P, Q, D, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy e.1 e.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hcard : P.card + Q.card + D.card = n * n := by
    have hdisj12 : Disjoint (P ∪ Q) D := Finset.disjoint_union_left.mpr ⟨hPD, hQD⟩
    rw [← Finset.card_union_of_disjoint hPQ, ← Finset.card_union_of_disjoint hdisj12, hunion,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [hQ_card, hD_card] at hcard
  change P.card * 2 = n * (n - 1)
  cases n with
  | zero => simp_all
  | succ k =>
    rw [Nat.add_sub_cancel]
    have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    omega

private lemma union_orderedPairs_swapEvent_eq (d n : ℕ) (ρ : ℝ) :
    (⋃ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2),
        swapEvent (d := d) ρ e.1 e.2) =
      ⋃ i : Fin n, ⋃ j : {j : Fin n // i < j}, swapEvent (d := d) ρ i j.1 := by
  ext p
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop,
    Prod.exists, Subtype.exists]

private lemma card_overlapFilter_le (n : ℕ) {e : Fin n × Fin n} (he : e.1 < e.2) :
    ((Finset.univ.filter (fun f : Fin n × Fin n => f.1 < f.2)).filter
      (fun f => f ≠ e ∧ ¬ Disjoint ({e.1, e.2} : Finset (Fin n)) {f.1, f.2})).card ≤
      2 * (n - 2) := by
  classical
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun f => f.1 < f.2)
  let ov : Finset (Fin n × Fin n) :=
    P.filter (fun f => f ≠ e ∧ ¬ Disjoint ({e.1, e.2} : Finset (Fin n)) {f.1, f.2})
  let others : Finset (Fin n) := (Finset.univ.erase e.1).erase e.2
  have hsub : ov ⊆
      others.image (fun k => if e.1 < k then (e.1, k) else (k, e.1)) ∪
        others.image (fun k => if e.2 < k then (e.2, k) else (k, e.2)) := by
    intro f hf
    simp only [ov, P, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rcases hf with ⟨hf_lt, hf_ne, hnd⟩
    obtain ⟨v, hv⟩ := Finset.not_disjoint_iff.mp hnd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [Finset.mem_union, Finset.mem_image, others, Finset.mem_erase, Finset.mem_univ,
      and_true]
    rcases hv with ⟨rfl | rfl, h1 | h2⟩
    · refine Or.inl ⟨f.2, ⟨fun h => hf_ne (Prod.ext h1.symm h), (h1 ▸ hf_lt).ne'⟩, ?_⟩
      simp only [h1 ▸ hf_lt, ↓reduceIte]
      exact Prod.ext h1 rfl
    · refine Or.inl ⟨f.1, ⟨(lt_trans (h2 ▸ hf_lt) he).ne, (h2 ▸ hf_lt).ne⟩, ?_⟩
      simp only [not_lt_of_gt (h2 ▸ hf_lt), ↓reduceIte]
      exact Prod.ext rfl h2
    · refine Or.inr ⟨f.2, ⟨(h1 ▸ hf_lt).ne', (lt_trans he (h1 ▸ hf_lt)).ne'⟩, ?_⟩
      simp only [h1 ▸ hf_lt, ↓reduceIte]
      exact Prod.ext h1 rfl
    · refine Or.inr ⟨f.1, ⟨(h2 ▸ hf_lt).ne, fun h => hf_ne (Prod.ext h h2.symm)⟩, ?_⟩
      simp only [not_lt_of_gt (h2 ▸ hf_lt), ↓reduceIte]
      exact Prod.ext rfl h2
  have he_mem1 : e.1 ∈ Finset.univ := Finset.mem_univ e.1
  have he_mem2 : e.2 ∈ Finset.univ.erase e.1 := Finset.mem_erase.mpr ⟨he.ne', Finset.mem_univ e.2⟩
  have hothers_card : others.card = n - 2 := by
    dsimp [others]
    rw [Finset.card_erase_of_mem he_mem2, Finset.card_erase_of_mem he_mem1, Finset.card_univ,
      Fintype.card_fin]
    omega
  calc ov.card
      ≤ (others.image (fun k => if e.1 < k then (e.1, k) else (k, e.1)) ∪
          others.image (fun k => if e.2 < k then (e.2, k) else (k, e.2))).card :=
        Finset.card_le_card hsub
    _ ≤ (others.image (fun k => if e.1 < k then (e.1, k) else (k, e.1))).card +
          (others.image (fun k => if e.2 < k then (e.2, k) else (k, e.2))).card :=
        Finset.card_union_le _ _
    _ ≤ others.card + others.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (n - 2) := by rw [hothers_card]; omega

private lemma overlap_pair_prob_le (d n : ℕ) {ρ : ℝ} (hρ_ne : ρ ≠ 0) (hρ : |ρ| < 1)
    {e f : Fin n × Fin n} (he : e.1 < e.2) (hf : f.1 < f.2) (hne : f ≠ e)
    (hnd : ¬ Disjoint ({e.1, e.2} : Finset (Fin n)) {f.1, f.2}) :
    (altMeasure d n ρ 1).real (swapEvent (d := d) ρ e.1 e.2 ∩ swapEvent ρ f.1 f.2) ≤
      (1 - ρ ^ 2) ^ (3 * (d : ℝ) / 4) := by
  obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp hnd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
  rcases hv1 with rfl | rfl <;> rcases hv2 with h1 | h2
  · have hfe : e.2 ≠ f.2 := fun h => hne (Prod.ext h1.symm h.symm)
    rw [← h1]
    exact overlap_swap_prob_le d n hρ_ne hρ he.ne (h1 ▸ hf.ne) hfe
  · rw [swapEvent_symm ρ f.1 f.2, ← h2]
    exact overlap_swap_prob_le d n hρ_ne hρ he.ne (h2 ▸ hf.ne') (lt_trans (h2 ▸ hf) he).ne'
  · rw [swapEvent_symm ρ e.1 e.2, ← h1]
    exact overlap_swap_prob_le d n hρ_ne hρ he.ne' (h1 ▸ hf.ne) (lt_trans he (h1 ▸ hf)).ne
  · have hfe : e.1 ≠ f.1 := fun h => hne (Prod.ext h.symm h2.symm)
    rw [swapEvent_symm ρ e.1 e.2, swapEvent_symm ρ f.1 f.2, ← h2]
    exact overlap_swap_prob_le d n hρ_ne hρ he.ne' (h2 ▸ hf.ne') hfe

/-- All-pairs second-moment lower bound on the union of pairwise transposition events under
`altMeasure d n ρ 1` (`thm:recoveryconverse`). -/
theorem all_pairs_swap_union_ge (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n) {ρ : ℝ}
    (hρ_ne : ρ ≠ 0) (hρ : |ρ| < 1) :
    let q : ℝ :=
      (altMeasure d 1 ρ 1).real {q : DatabasePair d 1 | Real.sign ρ * vecInner (q.1 0) (q.2 0) < 0}
    1 - (4 / ((n : ℝ) ^ 2 * q) +
        4 * (1 - ρ ^ 2) ^ (3 * (d : ℝ) / 4) / ((n : ℝ) * q ^ 2)) ≤
      (altMeasure d n ρ 1).real
        (⋃ i : Fin n, ⋃ j : {j : Fin n // i < j}, swapEvent ρ i j.1) := by
  classical
  intro q
  let μ : Measure (DatabasePair d n) := altMeasure d n ρ 1
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun e => e.1 < e.2)
  let A : Fin n × Fin n → Set (DatabasePair d n) := fun e => swapEvent (d := d) ρ e.1 e.2
  let ov : Fin n × Fin n → Finset (Fin n × Fin n) := fun e =>
    P.filter (fun f => f ≠ e ∧ ¬ Disjoint ({e.1, e.2} : Finset (Fin n)) {f.1, f.2})
  have hP_pos : 0 < P.card :=
    Finset.card_pos.mpr ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [P]⟩
  have hP_card_mul : (P.card : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    have hnat : P.card * 2 = n * (n - 1) := card_orderedPairs_fin n
    have hreal : ((P.card * 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hn1 : 1 ≤ n := by omega
    simpa [Nat.cast_mul, Nat.cast_sub hn1] using hreal
  have hP_pos_r : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP_pos
  have hA_meas : ∀ e : Fin n × Fin n, MeasurableSet (A e) :=
    fun e => measurableSet_swapEvent d n ρ e.1 e.2
  have hA_prob : ∀ e ∈ P, μ.real (A e) = q := fun e he => by
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
    exact measureReal_swapEvent_eq_single d n ρ hlt.ne
  have hq_pos : 0 < q := by
    have hle := single_swap_prob_ge d hd hρ_ne hρ
    have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
    have hpos : 0 < (1 - ρ ^ 2) ^ ((d : ℝ) / 2) *
        ((1 / 4 : ℝ) * Real.exp (-2 * |ρ| * Real.sqrt d)) := by positivity
    linarith
  have hA_indep : ∀ e ∈ P, ∀ f ∈ P,
      Disjoint ({e.1, e.2} : Finset (Fin n)) {f.1, f.2} → μ (A e ∩ A f) = μ (A e) * μ (A f) := by
    intro e _ f _ hdisj
    let rp : Fin n → DatabasePair d n → FeatureVec d × FeatureVec d := fun a p => (p.1 a, p.2 a)
    have hrp_meas : ∀ a : Fin n, Measurable (rp a) := fun a =>
      ((measurable_pi_apply a).comp measurable_fst).prodMk
        ((measurable_pi_apply a).comp measurable_snd)
    have hind_sub := (iIndepFun_rowPair d n ρ).indepFun_finset {e.1, e.2} {f.1, f.2}
      hdisj hrp_meas
    let f1 : (↥({e.1, e.2} : Finset (Fin n)) → FeatureVec d × FeatureVec d) →
        (FeatureVec d × FeatureVec d) × (FeatureVec d × FeatureVec d) :=
      fun g => (g ⟨e.1, by simp⟩, g ⟨e.2, by simp⟩)
    let f2 : (↥({f.1, f.2} : Finset (Fin n)) → FeatureVec d × FeatureVec d) →
        (FeatureVec d × FeatureVec d) × (FeatureVec d × FeatureVec d) :=
      fun g => (g ⟨f.1, by simp⟩, g ⟨f.2, by simp⟩)
    let blk (x : Fin n × Fin n) (p : DatabasePair d n) :
        (FeatureVec d × FeatureVec d) × (FeatureVec d × FeatureVec d) :=
      (rp x.1 p, rp x.2 p)
    have hind_ef : IndepFun (blk e) (blk f) μ :=
      hind_sub.comp (by fun_prop : Measurable f1) (by fun_prop : Measurable f2)
    let S2 : Set ((FeatureVec d × FeatureVec d) × (FeatureVec d × FeatureVec d)) :=
      {w | Real.sign ρ * vecInner (w.1.1 - w.2.1) (w.1.2 - w.2.2) < 0}
    have hS2_meas : MeasurableSet S2 := by
      have hmS : Measurable (fun w : (FeatureVec d × FeatureVec d) ×
          (FeatureVec d × FeatureVec d) =>
          Real.sign ρ * vecInner (w.1.1 - w.2.1) (w.1.2 - w.2.2)) := by
        simp only [vecInner_apply, Pi.sub_apply]; fun_prop
      exact measurableSet_lt hmS measurable_const
    have hpre : ∀ x : Fin n × Fin n, blk x ⁻¹' S2 = A x := fun x => by
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, mem_swapEvent_iff, blk, rp, S2]
    exact hind_ef.meas_inter ⟨S2, hS2_meas, hpre e⟩ ⟨S2, hS2_meas, hpre f⟩
  let N : DatabasePair d n → ℝ := fun p => ∑ e ∈ P, (A e).indicator (fun _ => (1 : ℝ)) p
  have hN_meas : Measurable N :=
    Finset.measurable_sum _ fun e _ => measurable_const.indicator (hA_meas e)
  have hN_int : Integrable N μ :=
    integrable_finsetSum _ fun e _ => (integrable_const (1 : ℝ)).indicator (hA_meas e)
  have hN_sq_int : Integrable (fun p => N p ^ 2) μ := by
    refine (integrable_const ((P.card : ℝ) ^ 2)).mono'
      (hN_meas.pow_const 2).aestronglyMeasurable (.of_forall fun p => ?_)
    have hN_nn : 0 ≤ N p :=
      Finset.sum_nonneg fun e _ => Set.indicator_nonneg (fun _ _ => zero_le_one) p
    have hN_le : N p ≤ P.card := by
      calc N p ≤ ∑ _ ∈ P, (1 : ℝ) :=
            Finset.sum_le_sum fun e _ => by by_cases hp : p ∈ A e <;> simp [hp]
        _ = P.card := by simp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  have hEN : ∫ p, N p ∂μ = (P.card : ℝ) * q := by
    rw [integral_finsetSum _ fun e _ => (integrable_const (1 : ℝ)).indicator (hA_meas e)]
    have hterm : ∀ e ∈ P, ∫ p, (A e).indicator (fun _ => (1 : ℝ)) p ∂μ = q := fun e he => by
      rw [integral_indicator (hA_meas e), setIntegral_const, smul_eq_mul, mul_one, hA_prob e he]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  let B : ℝ := (1 - ρ ^ 2) ^ (3 * (d : ℝ) / 4)
  have hEN2_eq : ∫ p, N p ^ 2 ∂μ = ∑ e ∈ P, ∑ f ∈ P, μ.real (A e ∩ A f) := by
    have hexp : (fun p => N p ^ 2) = fun p =>
        ∑ e ∈ P, ∑ f ∈ P,
          (A e).indicator (fun _ => (1 : ℝ)) p * (A f).indicator (fun _ => (1 : ℝ)) p := by
      ext p; simp only [N, sq, Finset.sum_mul_sum]
    have hint_pair : ∀ e f : Fin n × Fin n, Integrable (fun p =>
        (A e).indicator (fun _ => (1 : ℝ)) p * (A f).indicator (fun _ => (1 : ℝ)) p) μ :=
      fun e f => by
        have hm : Measurable (fun p =>
            (A e).indicator (fun _ => (1 : ℝ)) p * (A f).indicator (fun _ => (1 : ℝ)) p) :=
          (measurable_const.indicator (hA_meas e)).mul (measurable_const.indicator (hA_meas f))
        refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun p => ?_)
        by_cases h1 : p ∈ A e <;> by_cases h2 : p ∈ A f <;> simp [h1, h2]
    rw [hexp, integral_finsetSum _ fun e _ => integrable_finsetSum _ fun f _ => hint_pair e f]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_finsetSum _ fun f _ => hint_pair e f]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hind_inter : (fun p =>
        (A e).indicator (fun _ => (1 : ℝ)) p * (A f).indicator (fun _ => (1 : ℝ)) p) =
        (A e ∩ A f).indicator (fun _ => (1 : ℝ)) := by
      ext p; by_cases h1 : p ∈ A e <;> by_cases h2 : p ∈ A f <;> simp [h1, h2]
    rw [hind_inter, integral_indicator ((hA_meas e).inter (hA_meas f)), setIntegral_const,
      smul_eq_mul, mul_one]
  have hvar : ∫ p, (N p - (P.card : ℝ) * q) ^ 2 ∂μ ≤
      (P.card : ℝ) * (q + 2 * ((n - 2 : ℕ) : ℝ) * B) := by
    have heq_sq : (fun p => (N p - (P.card : ℝ) * q) ^ 2) =
        fun p => N p ^ 2 - 2 * ((P.card : ℝ) * q) * N p + ((P.card : ℝ) * q) ^ 2 := by
      ext p; ring
    have hint1 : Integrable (fun p => N p ^ 2 - 2 * ((P.card : ℝ) * q) * N p) μ :=
      hN_sq_int.sub (hN_int.const_mul _)
    rw [heq_sq, integral_add hint1 (integrable_const _),
      integral_sub hN_sq_int (hN_int.const_mul _), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul, hEN, hEN2_eq]
    have hvar_sum :
        (∑ e ∈ P, ∑ f ∈ P, μ.real (A e ∩ A f)) - 2 * ((P.card : ℝ) * q) * ((P.card : ℝ) * q) +
          ((P.card : ℝ) * q) ^ 2 =
        ∑ e ∈ P, ∑ f ∈ P, (μ.real (A e ∩ A f) - q ^ 2) := by
      have hconst : ∑ _ ∈ P, ∑ _ ∈ P, q ^ 2 = ((P.card : ℝ) * q) ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
      simp_rw [Finset.sum_sub_distrib, hconst]
      ring
    rw [hvar_sum]
    have hrow : ∀ e ∈ P,
        ∑ f ∈ P, (μ.real (A e ∩ A f) - q ^ 2) ≤ q + 2 * ((n - 2 : ℕ) : ℝ) * B := by
      intro e he
      have he_lt : e.1 < e.2 := (Finset.mem_filter.mp he).2
      have hpt : ∀ f ∈ P, μ.real (A e ∩ A f) - q ^ 2 ≤
          (if f = e then q else 0) + (if f ∈ ov e then B else 0) := by
        intro f hf
        have hf_lt : f.1 < f.2 := (Finset.mem_filter.mp hf).2
        by_cases hfe : f = e
        · have hnot : e ∉ ov e := by simp [ov]
          rw [hfe]
          simp only [↓reduceIte, hnot, add_zero, Set.inter_self, hA_prob e he]
          nlinarith [sq_nonneg q]
        · by_cases hdisj : Disjoint ({e.1, e.2} : Finset (Fin n)) {f.1, f.2}
          · have hnot : f ∉ ov e := by simp only [ov, Finset.mem_filter]; exact fun h => h.2.2 hdisj
            simp only [hfe, hnot, ↓reduceIte, zero_add]
            rw [Measure.real, hA_indep e he f hf hdisj, ENNReal.toReal_mul, ← Measure.real,
              ← Measure.real, hA_prob e he, hA_prob f hf]
            rw [sq, sub_self]
          · have hov : f ∈ ov e := Finset.mem_filter.mpr ⟨hf, hfe, hdisj⟩
            simp only [hfe, hov, ↓reduceIte, zero_add]
            have hle := overlap_pair_prob_le d n hρ_ne hρ he_lt hf_lt hfe hdisj
            have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
            dsimp [B]; linarith
      calc ∑ f ∈ P, (μ.real (A e ∩ A f) - q ^ 2)
          ≤ ∑ f ∈ P, ((if f = e then q else 0) + (if f ∈ ov e then B else 0)) :=
            Finset.sum_le_sum hpt
        _ = (∑ f ∈ P, if f = e then q else 0) + ∑ f ∈ P, if f ∈ ov e then B else 0 :=
            Finset.sum_add_distrib
        _ = q + ((ov e).card : ℝ) * B := by
            have h1 : (∑ f ∈ P, if f = e then q else 0) = q := by
              rw [Finset.sum_ite_eq']
              simp only [he, ↓reduceIte]
            have h2 : (∑ f ∈ P, if f ∈ ov e then B else 0) = ((ov e).card : ℝ) * B := by
              rw [← Finset.sum_filter]
              have hinter : P.filter (· ∈ ov e) = ov e := by
                ext f
                simp only [Finset.mem_filter, and_iff_right_iff_imp]
                intro hf
                exact (Finset.mem_filter.mp hf).1
              rw [hinter, Finset.sum_const, nsmul_eq_mul]
            rw [h1, h2]
        _ ≤ q + 2 * ((n - 2 : ℕ) : ℝ) * B := by
            have hcard : ((ov e).card : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by
              exact_mod_cast card_overlapFilter_le n he_lt
            have h1m2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
            have hB_nn : 0 ≤ B := Real.rpow_nonneg h1m2 _
            nlinarith
    calc ∑ e ∈ P, ∑ f ∈ P, (μ.real (A e ∩ A f) - q ^ 2)
        ≤ ∑ _ ∈ P, (q + 2 * ((n - 2 : ℕ) : ℝ) * B) := Finset.sum_le_sum hrow
      _ = (P.card : ℝ) * (q + 2 * ((n - 2 : ℕ) : ℝ) * B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  let U := ⋃ i : Fin n, ⋃ j : {j : Fin n // i < j}, swapEvent (d := d) ρ i j.1
  have hU_eq : U = ⋃ e ∈ P, A e := (union_orderedPairs_swapEvent_eq d n ρ).symm
  have hU_meas : MeasurableSet U := by
    rw [hU_eq]
    exact Finset.measurableSet_biUnion P fun e _ => hA_meas e
  have hzero_set : {p : DatabasePair d n | N p = 0} = Uᶜ := by
    rw [hU_eq]
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists, N]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun e _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) p]
    constructor
    · intro h e he
      exact by_contra fun hp => by
        have h1 := h e he
        simp [hp] at h1
    · intro h e he
      simp [h e he]
  have hcompl_le : μ.real Uᶜ ≤
      4 / ((n : ℝ) ^ 2 * q) + 4 * B / ((n : ℝ) * q ^ 2) := by
    have hset_sub : Uᶜ ⊆ {p : DatabasePair d n | ((P.card : ℝ) * q) ^ 2 ≤
        (N p - (P.card : ℝ) * q) ^ 2} := by
      intro p hp
      have hp0 : N p = 0 := by rw [← hzero_set] at hp; exact hp
      simp [hp0]
    have hint_diff : Integrable (fun p => (N p - (P.card : ℝ) * q) ^ 2) μ := by
      have heq_sq : (fun p => (N p - (P.card : ℝ) * q) ^ 2) =
          fun p => N p ^ 2 - 2 * ((P.card : ℝ) * q) * N p + ((P.card : ℝ) * q) ^ 2 := by
        ext p; ring
      rw [heq_sq]
      exact (hN_sq_int.sub (hN_int.const_mul _)).add (integrable_const _)
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (.of_forall fun _ => sq_nonneg _) hint_diff (((P.card : ℝ) * q) ^ 2)
    have hstep1 := mul_le_mul_of_nonneg_left
      (measureReal_mono (μ := μ) hset_sub (measure_ne_top _ _)) (sq_nonneg ((P.card : ℝ) * q))
    have hle_var := hstep1.trans (hmarkov.trans hvar)
    have hPq_pos : 0 < (P.card : ℝ) * q := mul_pos hP_pos_r hq_pos
    have hPq2_pos : 0 < ((P.card : ℝ) * q) ^ 2 := sq_pos_of_pos hPq_pos
    have hdiv1 : μ.real Uᶜ ≤
        ((P.card : ℝ) * (q + 2 * ((n - 2 : ℕ) : ℝ) * B)) / (((P.card : ℝ) * q) ^ 2) := by
      rwa [le_div_iff₀' hPq2_pos]
    have hsplit_div :
        ((P.card : ℝ) * (q + 2 * ((n - 2 : ℕ) : ℝ) * B)) / (((P.card : ℝ) * q) ^ 2) =
          1 / ((P.card : ℝ) * q) + 2 * ((n - 2 : ℕ) : ℝ) * B / ((P.card : ℝ) * q ^ 2) := by
      field_simp
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hterm1 : 1 / ((P.card : ℝ) * q) ≤ 4 / ((n : ℝ) ^ 2 * q) := by
      rw [div_le_div_iff₀ (mul_pos hP_pos_r hq_pos) (mul_pos (sq_pos_of_pos hn_pos) hq_pos)]
      have hn2_le : (n : ℝ) ^ 2 ≤ 4 * (P.card : ℝ) := by nlinarith
      calc 1 * ((n : ℝ) ^ 2 * q) = (n : ℝ) ^ 2 * q := one_mul _
        _ ≤ (4 * (P.card : ℝ)) * q := mul_le_mul_of_nonneg_right hn2_le hq_pos.le
        _ = 4 * ((P.card : ℝ) * q) := by ring
    have hterm2 : 2 * ((n - 2 : ℕ) : ℝ) * B / ((P.card : ℝ) * q ^ 2) ≤
        4 * B / ((n : ℝ) * q ^ 2) := by
      rw [div_le_div_iff₀ (mul_pos hP_pos_r (sq_pos_of_pos hq_pos))
        (mul_pos hn_pos (sq_pos_of_pos hq_pos))]
      have hm2_r : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn]; norm_num
      have h1m2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
      have hB_nn : 0 ≤ B := Real.rpow_nonneg h1m2 _
      have hmul_alg : 2 * ((n : ℝ) - 2) * (n : ℝ) ≤ 4 * (P.card : ℝ) := by nlinarith
      rw [hm2_r]
      calc 2 * ((n : ℝ) - 2) * B * ((n : ℝ) * q ^ 2)
          = (2 * ((n : ℝ) - 2) * (n : ℝ)) * (B * q ^ 2) := by ring
        _ ≤ (4 * (P.card : ℝ)) * (B * q ^ 2) :=
            mul_le_mul_of_nonneg_right hmul_alg (mul_nonneg hB_nn (sq_nonneg q))
        _ = 4 * B * ((P.card : ℝ) * q ^ 2) := by ring
    linarith
  rw [probReal_compl_eq_one_sub hU_meas] at hcompl_le
  linarith

end AllPairsSecondMoment

/-! ### 2. Explicit Prefactor, Nonasymptotic Converse, and Theorem 4 (`thm:recoveryconverse`) -/

section RecoveryConverseMain

/-- Subexponential prefactor `(1 / 16) * exp (-4 * |ρ| * √d)` arising from comparing
non-overlapping and overlapping transposition probabilities. -/
def recoveryConverseFactor (ρ : ℝ) (d : ℕ) : ℝ :=
  (1 / 16 : ℝ) * Real.exp (-4 * |ρ| * Real.sqrt d)

/-- Defining formula for `recoveryConverseFactor`. -/
theorem recoveryConverseFactor_def (ρ : ℝ) (d : ℕ) :
    recoveryConverseFactor ρ d = (1 / 16 : ℝ) * Real.exp (-4 * |ρ| * Real.sqrt d) := (rfl)

/-- Positivity of `recoveryConverseFactor ρ d`. -/
theorem recoveryConverseFactor_pos (ρ : ℝ) (d : ℕ) : 0 < recoveryConverseFactor ρ d := by
  rw [recoveryConverseFactor_def]; positivity

/-- Upper bound `recoveryConverseFactor ρ d ≤ 1`. -/
theorem recoveryConverseFactor_le_one (ρ : ℝ) (d : ℕ) : recoveryConverseFactor ρ d ≤ 1 := by
  rw [recoveryConverseFactor_def]
  have h1 : Real.exp (-4 * |ρ| * Real.sqrt d) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := abs_nonneg ρ; have := Real.sqrt_nonneg d; nlinarith)
  linarith

/-- Excess exponent `ε(ρ, d) = 4 (ln 16 + 4 |ρ| √d) / (d (-ln (1 - ρ²)))` expressing the
subexponential prefactor as `(1 - ρ²) ^ ((d / 4) * ε(ρ, d))` for `0 < |ρ| < 1` and `1 ≤ d`. -/
def recoveryConverseEps (ρ : ℝ) (d : ℕ) : ℝ :=
  4 * (Real.log 16 + 4 * |ρ| * Real.sqrt d) / ((d : ℝ) * (-Real.log (1 - ρ ^ 2)))

/-- Defining formula for `recoveryConverseEps`. -/
theorem recoveryConverseEps_def (ρ : ℝ) (d : ℕ) :
    recoveryConverseEps ρ d =
      4 * (Real.log 16 + 4 * |ρ| * Real.sqrt d) / ((d : ℝ) * (-Real.log (1 - ρ ^ 2))) := (rfl)

/-- Nonnegativity of `recoveryConverseEps ρ d` when `|ρ| < 1`. -/
theorem recoveryConverseEps_nonneg {ρ : ℝ} (hρ : |ρ| < 1) (d : ℕ) :
    0 ≤ recoveryConverseEps ρ d := by
  rw [recoveryConverseEps_def]
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have hle1 : 1 - ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
  have hneg_log : 0 ≤ -Real.log (1 - ρ ^ 2) := neg_nonneg.mpr (Real.log_nonpos h1m2.le hle1)
  have hlog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  positivity

/-- As `d → ∞`, `recoveryConverseEps ρ d → 0` for every fixed `0 < |ρ| < 1`. -/
theorem recoveryConverseEps_tendsto {ρ : ℝ} (hρ_ne : ρ ≠ 0) (hρ : |ρ| < 1) :
    Filter.Tendsto (recoveryConverseEps ρ) Filter.atTop (nhds 0) := by
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have hlt1 : 1 - ρ ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero hρ_ne]
  have hL_pos : 0 < -Real.log (1 - ρ ^ 2) := neg_pos.mpr (Real.log_neg h1m2 hlt1)
  have heq : ∀ᶠ d : ℕ in Filter.atTop,
      recoveryConverseEps ρ d =
        (4 * Real.log 16 / (-Real.log (1 - ρ ^ 2))) / (d : ℝ) +
          (16 * |ρ| / (-Real.log (1 - ρ ^ 2))) / Real.sqrt d := by
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
    rw [recoveryConverseEps_def]
    have hL_ne : -Real.log (1 - ρ ^ 2) ≠ 0 := hL_pos.ne'
    have hsq_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    have hsqrt_div : Real.sqrt d / (d : ℝ) = 1 / Real.sqrt d := by
      rw [div_eq_div_iff hd_pos.ne' hsq_ne, one_mul, hsq]
    calc 4 * (Real.log 16 + 4 * |ρ| * Real.sqrt d) / ((d : ℝ) * (-Real.log (1 - ρ ^ 2)))
        = (4 * Real.log 16 / (-Real.log (1 - ρ ^ 2))) / (d : ℝ) +
            (16 * |ρ| / (-Real.log (1 - ρ ^ 2))) * (Real.sqrt d / (d : ℝ)) := by
          have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
          field_simp; ring
      _ = (4 * Real.log 16 / (-Real.log (1 - ρ ^ 2))) / (d : ℝ) +
            (16 * |ρ| / (-Real.log (1 - ρ ^ 2))) / Real.sqrt d := by
          rw [hsqrt_div, mul_one_div]
  have ht1 : Filter.Tendsto
      (fun d : ℕ => (4 * Real.log 16 / (-Real.log (1 - ρ ^ 2))) / (d : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht2 : Filter.Tendsto
      (fun d : ℕ => (16 * |ρ| / (-Real.log (1 - ρ ^ 2))) / Real.sqrt d)
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hadd : Filter.Tendsto (fun d : ℕ =>
      (4 * Real.log 16 / (-Real.log (1 - ρ ^ 2))) / (d : ℝ) +
        (16 * |ρ| / (-Real.log (1 - ρ ^ 2))) / Real.sqrt d) Filter.atTop (nhds 0) := by
    simpa only [add_zero] using ht1.add ht2
  exact hadd.congr' (heq.mono fun _ h => h.symm)

private lemma rpow_one_add_recoveryConverseEps_eq {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ}
    (hρ_ne : ρ ≠ 0) (hρ : |ρ| < 1) :
    (1 - ρ ^ 2) ^ (((d : ℝ) / 4) * (1 + recoveryConverseEps ρ d)) =
      (1 - ρ ^ 2) ^ ((d : ℝ) / 4) * recoveryConverseFactor ρ d := by
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have hlt1 : 1 - ρ ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero hρ_ne]
  have hL_ne0 : Real.log (1 - ρ ^ 2) ≠ 0 := (Real.log_neg h1m2 hlt1).ne
  have hL_ne : -Real.log (1 - ρ ^ 2) ≠ 0 := neg_ne_zero.mpr hL_ne0
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [Real.rpow_def_of_pos h1m2, Real.rpow_def_of_pos h1m2, recoveryConverseFactor_def,
    recoveryConverseEps_def]
  have hexp_eq :
      Real.log (1 - ρ ^ 2) * (((d : ℝ) / 4) *
          (1 + 4 * (Real.log 16 + 4 * |ρ| * Real.sqrt d) /
            ((d : ℝ) * (-Real.log (1 - ρ ^ 2))))) =
        Real.log (1 - ρ ^ 2) * ((d : ℝ) / 4) + (-Real.log 16 + -4 * |ρ| * Real.sqrt d) := by
    field_simp
    ring
  rw [hexp_eq, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-- Non-asymptotic minimax permutation recovery converse valid for all `1 ≤ d`, `1 ≤ n`, and
`|ρ| < 1`: with `t = n * (1 - ρ²) ^ (d / 4) * recoveryConverseFactor ρ d`,
`1 - t⁻² - 4 t⁻¹ ≤ minimaxRecoveryError d n ρ`. -/
theorem recovery_converse_nonasymptotic {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : |ρ| < 1) :
    let t : ℝ := (n : ℝ) * (1 - ρ ^ 2) ^ ((d : ℝ) / 4) * recoveryConverseFactor ρ d
    1 - t ^ (-2 : ℤ) - 4 * t ^ (-1 : ℤ) ≤ minimaxRecoveryError d n ρ := by
  intro t
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have hfac_pos : 0 < recoveryConverseFactor ρ d := recoveryConverseFactor_pos ρ d
  have ht_pos : 0 < t := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow_pos : 0 < (1 - ρ ^ 2) ^ ((d : ℝ) / 4) := Real.rpow_pos_of_pos h1m2 _
    dsimp [t]; positivity
  by_cases hn1 : n = 1
  · subst hn1
    have ht_le_1 : t ≤ 1 := by
      dsimp [t]
      rw [Nat.cast_one, one_mul]
      have hpow_le : (1 - ρ ^ 2) ^ ((d : ℝ) / 4) ≤ 1 :=
        Real.rpow_le_one h1m2.le (by nlinarith [sq_nonneg ρ]) (by positivity)
      exact (mul_le_mul hpow_le (recoveryConverseFactor_le_one ρ d) hfac_pos.le
        zero_le_one).trans_eq (one_mul 1)
    have ht_inv_ge : 1 ≤ t ^ (-1 : ℤ) := by
      rw [zpow_neg, zpow_one, one_le_inv₀ ht_pos]; exact ht_le_1
    have hnn : 0 ≤ t ^ (-2 : ℤ) := zpow_nonneg ht_pos.le _
    have hmr := minimaxRecoveryError_nonneg d 1 ρ
    linarith
  · have hn2 : 2 ≤ n := by omega
    by_cases hρ0 : ρ = 0
    · subst hρ0
      have hzero := minimaxRecoveryError_zero_ge d n
      have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hfact_ge : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
      have hinv_fact : 1 / (n.factorial : ℝ) ≤ 1 / (n : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one (by linarith) hfact_ge
      have ht_le_n : t ≤ n := by
        dsimp [t]
        calc (n : ℝ) * (1 - (0 : ℝ) ^ 2) ^ ((d : ℝ) / 4) * recoveryConverseFactor 0 d
            = (n : ℝ) * recoveryConverseFactor 0 d := by simp
          _ ≤ (n : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (recoveryConverseFactor_le_one 0 d) (by linarith)
          _ = n := mul_one _
      have ht_inv : 1 / (n : ℝ) ≤ t ^ (-1 : ℤ) := by
        rw [zpow_neg, zpow_one, one_div]
        exact inv_anti₀ ht_pos ht_le_n
      have ht1_nn : 0 ≤ t ^ (-1 : ℤ) := zpow_nonneg ht_pos.le _
      have hsq_nn : 0 ≤ t ^ (-2 : ℤ) := zpow_nonneg ht_pos.le _
      linarith
    · have hge_union := minimaxRecoveryError_ge_swap_union d n hρ0 hρ
      have hge_swap := all_pairs_swap_union_ge d n hd hn2 hρ0 hρ
      have hq_lb := single_swap_prob_ge d hd hρ0 hρ
      set q : ℝ := (altMeasure d 1 ρ 1).real
        {p : DatabasePair d 1 | Real.sign ρ * vecInner (p.1 0) (p.2 0) < 0}
      set q0 : ℝ := (1 - ρ ^ 2) ^ ((d : ℝ) / 2) *
        ((1 / 4 : ℝ) * Real.exp (-2 * |ρ| * Real.sqrt d))
      set B : ℝ := (1 - ρ ^ 2) ^ (3 * (d : ℝ) / 4)
      have hq0_pos : 0 < q0 := by positivity
      have hB_pos : 0 < B := Real.rpow_pos_of_pos h1m2 _
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hterm1_mono : 4 / ((n : ℝ) ^ 2 * q) ≤ 4 / ((n : ℝ) ^ 2 * q0) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hq_lb (sq_nonneg _))
      have hterm1_t : 4 / ((n : ℝ) ^ 2 * q0) ≤ t ^ (-2 : ℤ) := by
        rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, ← one_div,
          div_le_div_iff₀ (mul_pos (sq_pos_of_pos hn_pos) hq0_pos) (sq_pos_of_pos ht_pos)]
        have ht2_eq : t ^ 2 = (n : ℝ) ^ 2 * (1 - ρ ^ 2) ^ ((d : ℝ) / 2) *
            ((1 / 256 : ℝ) * Real.exp (-8 * |ρ| * Real.sqrt d)) := by
          dsimp [t]; rw [recoveryConverseFactor_def, mul_pow, mul_pow, mul_pow]
          have hrpow2 : ((1 - ρ ^ 2) ^ ((d : ℝ) / 4)) ^ 2 = (1 - ρ ^ 2) ^ ((d : ℝ) / 2) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1m2.le]; congr 1; push_cast; ring
          have hexp2 : (Real.exp (-4 * |ρ| * Real.sqrt d)) ^ 2 =
              Real.exp (-8 * |ρ| * Real.sqrt d) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [hrpow2, hexp2]; ring
        have hexp_cmp : Real.exp (-8 * |ρ| * Real.sqrt d) ≤
            Real.exp (-2 * |ρ| * Real.sqrt d) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 := abs_nonneg ρ
          have h2 := Real.sqrt_nonneg d
          nlinarith
        rw [ht2_eq]; dsimp [q0]
        calc 4 * ((n : ℝ) ^ 2 * (1 - ρ ^ 2) ^ ((d : ℝ) / 2) *
              ((1 / 256 : ℝ) * Real.exp (-8 * |ρ| * Real.sqrt d)))
            = ((n : ℝ) ^ 2 * (1 - ρ ^ 2) ^ ((d : ℝ) / 2)) *
                ((1 / 64 : ℝ) * Real.exp (-8 * |ρ| * Real.sqrt d)) := by ring
          _ ≤ ((n : ℝ) ^ 2 * (1 - ρ ^ 2) ^ ((d : ℝ) / 2)) *
                ((1 / 4 : ℝ) * Real.exp (-2 * |ρ| * Real.sqrt d)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hexp_nn : 0 ≤ Real.exp (-8 * |ρ| * Real.sqrt d) := (Real.exp_pos _).le
              linarith
          _ = 1 * ((n : ℝ) ^ 2 * ((1 - ρ ^ 2) ^ ((d : ℝ) / 2) *
                ((1 / 4 : ℝ) * Real.exp (-2 * |ρ| * Real.sqrt d)))) := by ring
      have hterm2_mono : 4 * B / ((n : ℝ) * q ^ 2) ≤ 4 * B / ((n : ℝ) * q0 ^ 2) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left
          (sq_le_sq.mpr (by
            rw [abs_of_pos hq0_pos, abs_of_pos (lt_of_lt_of_le hq0_pos hq_lb)]
            exact hq_lb))
          hn_pos.le
      have hterm2_t : 4 * B / ((n : ℝ) * q0 ^ 2) = 4 * t ^ (-1 : ℤ) := by
        have hq02_eq : q0 ^ 2 = (1 - ρ ^ 2) ^ (d : ℝ) *
            ((1 / 16 : ℝ) * Real.exp (-4 * |ρ| * Real.sqrt d)) := by
          dsimp [q0]; rw [mul_pow, mul_pow]
          have hrpow2 : ((1 - ρ ^ 2) ^ ((d : ℝ) / 2)) ^ 2 = (1 - ρ ^ 2) ^ (d : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1m2.le]; congr 1; push_cast; ring
          have hexp2 : (Real.exp (-2 * |ρ| * Real.sqrt d)) ^ 2 =
              Real.exp (-4 * |ρ| * Real.sqrt d) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [hrpow2, hexp2]; ring
        have hrpow_split : (1 - ρ ^ 2) ^ (d : ℝ) =
            (1 - ρ ^ 2) ^ (3 * (d : ℝ) / 4) * (1 - ρ ^ 2) ^ ((d : ℝ) / 4) := by
          rw [← Real.rpow_add h1m2]; congr 1; ring
        have hmul_eq : (n : ℝ) * q0 ^ 2 = B * t := by
          rw [hq02_eq, hrpow_split]
          dsimp [B, t]
          rw [recoveryConverseFactor_def]
          ring
        rw [hmul_eq, zpow_neg, zpow_one]; field_simp
      linarith

/-- **Theorem 4 (`thm:recoveryconverse`, `3-Results.tex`, lines 40–44)**:
for `1 ≤ d`, `1 ≤ n`, and `0 < |ρ| < 1`,
`P^*_err ≥ 1 - (n (1 - ρ²)^{(d/4)(1 + ε(ρ, d))})⁻² - 4 (n (1 - ρ²)^{(d/4)(1 + ε(ρ, d))})⁻¹`,
where `recoveryConverseEps ρ d → 0` as `d → ∞` (`recoveryConverseEps_tendsto`). -/
theorem recovery_converse {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ρ : ℝ} (hρ_ne : ρ ≠ 0) (hρ : |ρ| < 1) :
    let t : ℝ := (n : ℝ) * (1 - ρ ^ 2) ^ (((d : ℝ) / 4) * (1 + recoveryConverseEps ρ d))
    1 - t ^ (-2 : ℤ) - 4 * t ^ (-1 : ℤ) ≤ minimaxRecoveryError d n ρ := by
  intro t
  have ht_eq : t = (n : ℝ) * (1 - ρ ^ 2) ^ ((d : ℝ) / 4) * recoveryConverseFactor ρ d := by
    dsimp [t]
    rw [rpow_one_add_recoveryConverseEps_eq hd hρ_ne hρ, mul_assoc]
  rw [ht_eq]
  exact recovery_converse_nonasymptotic hd hn hρ

/-- Existential form of Theorem 4 (`thm:recoveryconverse`) for a fixed nonzero correlation
`0 < |ρ| < 1`: there exists `ε : ℕ → ℝ` with `ε(d) → 0` as `d → ∞` satisfying the `d / 4`
recovery converse bound uniformly for all `1 ≤ d`, `1 ≤ n`. -/
theorem recovery_converse_exists_eps {ρ : ℝ} (hρ_ne : ρ ≠ 0) (hρ : |ρ| < 1) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
        let t : ℝ := (n : ℝ) * (1 - ρ ^ 2) ^ (((d : ℝ) / 4) * (1 + ε d))
        1 - t ^ (-2 : ℤ) - 4 * t ^ (-1 : ℤ) ≤ minimaxRecoveryError d n ρ :=
  ⟨recoveryConverseEps ρ, recoveryConverseEps_tendsto hρ_ne hρ,
    fun hd hn => recovery_converse hd hn hρ_ne hρ⟩

/-- Asymptotic minimax recovery failure when the nonasymptotic scale parameter
`n * (1 - ρ ^ 2) ^ (d / 4) * recoveryConverseFactor ρ d` tends to `∞`. -/
theorem recovery_converse_tendsto_of_scale {d n : ℕ → ℕ} {ρ : ℕ → ℝ}
    (hd : ∀ᶠ k in Filter.atTop, 1 ≤ d k)
    (hn : ∀ᶠ k in Filter.atTop, 1 ≤ n k)
    (hρ : ∀ᶠ k in Filter.atTop, |ρ k| < 1)
    (htend : Filter.Tendsto
      (fun k => (n k : ℝ) * (1 - ρ k ^ 2) ^ ((d k : ℝ) / 4) *
        recoveryConverseFactor (ρ k) (d k))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k => minimaxRecoveryError (d k) (n k) (ρ k))
      Filter.atTop (nhds 1) := by
  let t : ℕ → ℝ := fun k =>
    (n k : ℝ) * (1 - ρ k ^ 2) ^ ((d k : ℝ) / 4) * recoveryConverseFactor (ρ k) (d k)
  have ht1 : Filter.Tendsto (fun k => (t k) ^ (-1 : ℤ)) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun k => (t k)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp htend
    exact hinv.congr fun k => (zpow_neg_one (t k)).symm
  have ht2 : Filter.Tendsto (fun k => (t k) ^ (-2 : ℤ)) Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun k => ((t k) ^ (-1 : ℤ)) ^ 2) Filter.atTop (nhds 0) := by
      simpa using ht1.pow 2
    refine hsq.congr fun k => ?_
    rw [zpow_neg_one, inv_pow, ← zpow_natCast, ← zpow_neg]
    rfl
  have hlb_tend : Filter.Tendsto
      (fun k => 1 - (t k) ^ (-2 : ℤ) - 4 * (t k) ^ (-1 : ℤ)) Filter.atTop (nhds 1) := by
    have h4 := ht1.const_mul 4
    rw [mul_zero] at h4
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub ht2 |>.sub h4
    simpa only [sub_zero] using hsub
  have hle : ∀ᶠ k in Filter.atTop,
      1 - (t k) ^ (-2 : ℤ) - 4 * (t k) ^ (-1 : ℤ) ≤ minimaxRecoveryError (d k) (n k) (ρ k) := by
    filter_upwards [hd, hn, hρ] with k hdk hnk hρk
    exact recovery_converse_nonasymptotic hdk hnk hρk
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tend tendsto_const_nhds hle
    (.of_forall fun k => minimaxRecoveryError_le_one (d k) (n k) (ρ k))

/-- Asymptotic minimax recovery failure (`3-Results.tex`, line 45):
if `1 ≤ d k`, `1 ≤ n k`, `|ρ k| < 1`, and `n k ^ (4 / d k) * (1 - ρ k ^ 2) → ∞`
(i.e. `ρ ^ 2 = 1 - ω(n ^ (-4 / d))`), then `P^*_err → 1`. -/
theorem recovery_converse_tendsto {d n : ℕ → ℕ} {ρ : ℕ → ℝ}
    (hd : ∀ᶠ k in Filter.atTop, 1 ≤ d k)
    (hn : ∀ᶠ k in Filter.atTop, 1 ≤ n k)
    (hρ : ∀ᶠ k in Filter.atTop, |ρ k| < 1)
    (htend : Filter.Tendsto (fun k => (n k : ℝ) ^ (4 / (d k : ℝ)) * (1 - ρ k ^ 2))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k => minimaxRecoveryError (d k) (n k) (ρ k))
      Filter.atTop (nhds 1) := by
  let A : ℕ → ℝ := fun k => (n k : ℝ) ^ (4 / (d k : ℝ)) * (1 - ρ k ^ 2)
  let c : ℝ := (1 / 16 : ℝ) * Real.exp (-4)
  let B : ℕ → ℝ := fun k => (A k) ^ (1 / 4 : ℝ) * c
  have hB_tend : Filter.Tendsto B Filter.atTop Filter.atTop := by
    have hpow : Filter.Tendsto (fun k => (A k) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp htend
    exact hpow.atTop_mul_const (by dsimp [c]; positivity)
  have ht_ge : ∀ᶠ k in Filter.atTop, B k ≤
      (n k : ℝ) * (1 - ρ k ^ 2) ^ ((d k : ℝ) / 4) * recoveryConverseFactor (ρ k) (d k) := by
    filter_upwards [hd, hn, hρ, hB_tend.eventually_ge_atTop 1] with k hdk hnk hρk hBk1
    have h1m2 : 0 < 1 - ρ k ^ 2 := by nlinarith [abs_lt.1 hρk]
    have hd_pos : (0 : ℝ) < d k := Nat.cast_pos.mpr hdk
    have hn_nn : (0 : ℝ) ≤ n k := Nat.cast_nonneg _
    have hA_nn : 0 ≤ A k := by dsimp [A]; positivity
    have hpow_A : (n k : ℝ) * (1 - ρ k ^ 2) ^ ((d k : ℝ) / 4) =
        ((A k) ^ (1 / 4 : ℝ)) ^ (d k) := by
      dsimp [A]
      rw [← Real.rpow_natCast ((_ ^ (1 / 4 : ℝ))), ← Real.rpow_mul hA_nn,
        Real.mul_rpow (Real.rpow_nonneg hn_nn _) h1m2.le, ← Real.rpow_mul hn_nn]
      have h1 : (4 / (d k : ℝ)) * ((1 / 4 : ℝ) * (d k : ℝ)) = 1 := by
        have hd_ne : (d k : ℝ) ≠ 0 := hd_pos.ne'
        field_simp
      have h2 : (1 / 4 : ℝ) * (d k : ℝ) = (d k : ℝ) / 4 := by ring
      rw [h1, Real.rpow_one, h2]
    have hfac_ge : c ^ (d k) ≤ recoveryConverseFactor (ρ k) (d k) := by
      rw [recoveryConverseFactor_def]
      have h16 : (1 / 16 : ℝ) ^ (d k) ≤ (1 / 16 : ℝ) := by
        simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num) (by norm_num) hdk
      have hsqrt_le : Real.sqrt (d k) ≤ (d k : ℝ) := by
        conv_rhs => rw [← Real.sqrt_sq hd_pos.le]
        exact Real.sqrt_le_sqrt (by nlinarith [show (1 : ℝ) ≤ d k by exact_mod_cast hdk])
      have hexp : (Real.exp (-4)) ^ (d k) ≤ Real.exp (-4 * |ρ k| * Real.sqrt (d k)) := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        have h1 : |ρ k| ≤ 1 := hρk.le
        have h2 : 0 ≤ Real.sqrt (d k) := Real.sqrt_nonneg _
        nlinarith [abs_nonneg (ρ k)]
      calc c ^ (d k) = (1 / 16 : ℝ) ^ (d k) * (Real.exp (-4)) ^ (d k) := mul_pow _ _ _
        _ ≤ (1 / 16 : ℝ) * Real.exp (-4 * |ρ k| * Real.sqrt (d k)) :=
            mul_le_mul h16 hexp (pow_nonneg (Real.exp_pos _).le _) (by norm_num)
    have hB_pow : B k ≤ (B k) ^ (d k) := by
      simpa only [pow_one] using pow_right_mono₀ hBk1 hdk
    refine hB_pow.trans ?_
    dsimp [B]
    rw [mul_pow, ← hpow_A]
    exact mul_le_mul_of_nonneg_left hfac_ge (by positivity)
  exact recovery_converse_tendsto_of_scale hd hn hρ
    (tendsto_atTop_mono' Filter.atTop ht_ge hB_tend)

end RecoveryConverseMain

/-! ### 3. Decoder-to-Detector Reduction and Detection-vs-Recovery Separation -/

section DecoderToDetector

/-- Alignment statistic `sign(ρ) * ∑_i ⟪X_i, Y_{dec(X^n, Y^n)_i}⟫` induced by a permutation
decoder `dec` (`3-Results.tex`, line 47). -/
def decoderStatistic {d n : ℕ} (ρ : ℝ) (dec : PermDecoder d n) (p : DatabasePair d n) : ℝ :=
  Real.sign ρ * ∑ i : Fin n, vecInner (p.1 i) (p.2 (dec p i))

/-- Defining formula for `decoderStatistic`. -/
theorem decoderStatistic_def {d n : ℕ} (ρ : ℝ) (dec : PermDecoder d n) :
    decoderStatistic (d := d) (n := n) ρ dec =
      fun p => Real.sign ρ * ∑ i : Fin n, vecInner (p.1 i) (p.2 (dec p i)) := (rfl)

/-- Pointwise evaluation of `decoderStatistic`. -/
@[simp, grind =]
theorem decoderStatistic_apply {d n : ℕ} (ρ : ℝ) (dec : PermDecoder d n) (p : DatabasePair d n) :
    decoderStatistic ρ dec p = Real.sign ρ * ∑ i : Fin n, vecInner (p.1 i) (p.2 (dec p i)) :=
  (rfl)

/-- Measurability of `decoderStatistic ρ dec` for any measurable decoder `dec`. -/
theorem measurable_decoderStatistic {d n : ℕ} (ρ : ℝ) {dec : PermDecoder d n}
    (hdec : Measurable dec) : Measurable (decoderStatistic ρ dec) := by
  classical
  have heq : decoderStatistic ρ dec = fun p =>
      ∑ σ : Equiv.Perm (Fin n), ({q : DatabasePair d n | dec q = σ}).indicator
        (fun q => Real.sign ρ * ∑ i : Fin n, vecInner (q.1 i) (q.2 (σ i))) p := by
    ext p
    rw [Finset.sum_eq_single (dec p)]
    · simp [decoderStatistic_apply]
    · intro σ _ hne; exact Set.indicator_of_notMem (by simp [hne.symm]) _
    · intro h; exact absurd (Finset.mem_univ (dec p)) h
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun σ _ => Measurable.indicator ?_
    (hdec (MeasurableSet.singleton σ))
  simp only [vecInner_apply]; fun_prop

/-- Binary threshold detection test obtained by applying `dec` and thresholding
`decoderStatistic ρ dec` at `t` (`3-Results.tex`, line 47). -/
def decoderDetectionTest {d n : ℕ} (ρ t : ℝ) (dec : PermDecoder d n) : DetectionTest d n :=
  fun p => decide (t ≤ decoderStatistic ρ dec p)

/-- Defining formula for `decoderDetectionTest`. -/
theorem decoderDetectionTest_def {d n : ℕ} (ρ t : ℝ) (dec : PermDecoder d n) :
    decoderDetectionTest (d := d) (n := n) ρ t dec =
      fun p => decide (t ≤ decoderStatistic ρ dec p) := (rfl)

/-- Pointwise evaluation of `decoderDetectionTest`. -/
@[simp, grind =]
theorem decoderDetectionTest_apply {d n : ℕ} (ρ t : ℝ) (dec : PermDecoder d n)
    (p : DatabasePair d n) :
    decoderDetectionTest ρ t dec p = decide (t ≤ decoderStatistic ρ dec p) := (rfl)

/-- Measurability of `decoderDetectionTest ρ t dec` for any measurable decoder `dec`. -/
theorem measurable_decoderDetectionTest {d n : ℕ} (ρ t : ℝ) {dec : PermDecoder d n}
    (hdec : Measurable dec) : Measurable (decoderDetectionTest ρ t dec) := by
  have heq : decoderDetectionTest ρ t dec =
      fun p => if t ≤ decoderStatistic ρ dec p then true else false := by
    ext p
    by_cases hp : t ≤ decoderStatistic ρ dec p <;>
      simp only [decoderDetectionTest_apply, hp, decide_true, decide_false, ite_true, ite_false]
  rw [heq]
  exact Measurable.ite
    (measurableSet_le measurable_const (measurable_decoderStatistic ρ hdec))
    measurable_const measurable_const

/-- Minimax detection risk is upper bounded by the risk of any measurable decoder-induced
threshold test. -/
theorem minimaxDetectionRisk_le_decoderDetectionTest {d n : ℕ} (ρ t : ℝ)
    {dec : PermDecoder d n} (hdec : Measurable dec) :
    minimaxDetectionRisk d n ρ ≤ detectionRisk ρ (decoderDetectionTest ρ t dec) :=
  minimaxDetectionRisk_le ρ (measurable_decoderDetectionTest ρ t hdec)

/-- Missed-detection probability of `decoderDetectionTest ρ t dec` under `altMeasure d n ρ σ`
is at most the recovery error of `dec` plus the tail probability under `altMeasure d n ρ 1`
that the true-alignment inner product falls below `t`. -/
theorem missedDetectionProb_decoderDetectionTest_le {d n : ℕ} (ρ t : ℝ)
    (σ : Equiv.Perm (Fin n)) (dec : PermDecoder d n) :
    missedDetectionProb ρ σ (decoderDetectionTest ρ t dec) ≤
      recoveryError ρ dec +
        (altMeasure d n ρ 1).real
          {p | Real.sign ρ * ∑ i : Fin n, vecInner (p.1 i) (p.2 i) < t} := by
  let E : Set (DatabasePair d n) :=
    {p | Real.sign ρ * ∑ i : Fin n, vecInner (p.1 i) (p.2 (σ i)) < t}
  let E1 : Set (DatabasePair d n) :=
    {p | Real.sign ρ * ∑ i : Fin n, vecInner (p.1 i) (p.2 i) < t}
  have hE1_meas : MeasurableSet E1 := by
    have hm : Measurable (fun p : DatabasePair d n =>
        Real.sign ρ * ∑ i : Fin n, vecInner (p.1 i) (p.2 i)) := by
      simp only [vecInner_apply]; fun_prop
    exact measurableSet_lt hm measurable_const
  have hcov : {p : DatabasePair d n | decoderDetectionTest ρ t dec p = false} ⊆
      {p | dec p ≠ σ} ∪ E := by
    intro p hp
    by_cases hdec : dec p = σ
    · refine Or.inr ?_
      have hp' : decoderStatistic ρ dec p < t := by
        simpa [decoderDetectionTest_apply] using hp
      simpa [E, decoderStatistic_apply, hdec] using hp'
    · exact Or.inl hdec
  have hunion := (measureReal_mono (μ := altMeasure d n ρ σ) hcov (measure_ne_top _ _)).trans
    (measureReal_union_le {p | dec p ≠ σ} E)
  have herr_le : (altMeasure d n ρ σ).real {p | dec p ≠ σ} ≤ recoveryError ρ dec := by
    rw [recoveryError_def]
    exact le_ciSup (bddAbove_recoveryError ρ dec) σ
  have hE_eq : (altMeasure d n ρ σ).real E = (altMeasure d n ρ 1).real E1 := by
    rw [← map_permPairMap_altMeasure_one_right d n ρ σ, Measure.real, Measure.real,
      Measure.map_apply (measurable_permPairMap 1 σ) hE1_meas]
    congr 2
  rw [hE_eq] at hunion
  rw [missedDetectionProb_def]
  linarith

/-- **Detection is easier than recovery (`3-Results.tex`, lines 47–48)**:
there exist sequences `(d_k, n_k, ρ_k)` with `1 ≤ d_k`, `1 ≤ n_k`, `0 < |ρ_k| < 1`, and
`ρ_k → 0` such that detection succeeds (`minimaxDetectionRisk → 0`) while permutation recovery
fails (`minimaxRecoveryError → 1`). -/
theorem detection_easier_than_recovery :
    ∃ (d n : ℕ → ℕ) (ρ : ℕ → ℝ),
      (∀ k, 1 ≤ d k) ∧ (∀ k, 1 ≤ n k) ∧ (∀ k, 0 < |ρ k|) ∧ (∀ k, |ρ k| < 1) ∧
      Filter.Tendsto ρ Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k => minimaxDetectionRisk (d k) (n k) (ρ k)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k => minimaxRecoveryError (d k) (n k) (ρ k)) Filter.atTop (nhds 1) := by
  let d : ℕ → ℕ := fun k => 4 * (k + 2) ^ 2
  let n : ℕ → ℕ := fun k => 2 ^ ((k + 2) ^ 3)
  let ρ : ℕ → ℝ := fun k => 1 / Real.sqrt ((k + 2 : ℕ) : ℝ)
  have hd : ∀ k, 1 ≤ d k := fun k => by
    dsimp [d]
    have : 1 ≤ (k + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hn : ∀ k, 1 ≤ n k := fun k => Nat.one_le_pow _ _ (by norm_num)
  have hρ_pos_val : ∀ k, 0 < ρ k := fun k => by
    dsimp [ρ]; positivity
  have hρ_pos : ∀ k, 0 < |ρ k| := fun k => abs_pos.mpr (hρ_pos_val k).ne'
  have hρ_lt : ∀ k, |ρ k| < 1 := fun k => by
    rw [abs_of_pos (hρ_pos_val k)]
    dsimp [ρ]
    have hgt1 : (1 : ℝ) < Real.sqrt ((k + 2 : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 1 < k + 2))
    exact div_lt_one (by positivity) |>.mpr hgt1
  have hρ_tend : Filter.Tendsto ρ Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hnat)
  have hdet_tend : Filter.Tendsto (fun k => (d k : ℝ) * ρ k ^ 2) Filter.atTop Filter.atTop := by
    have heq : (fun k : ℕ => (d k : ℝ) * ρ k ^ 2) = fun k : ℕ => 4 * ((k : ℝ) + 2) := by
      ext k
      dsimp [d, ρ]
      have hk_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      rw [div_pow, one_pow, Real.sq_sqrt hk_pos.le]
      push_cast
      have hk_ne : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    rw [heq]
    exact Filter.Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrec_tend : Filter.Tendsto
      (fun k => (n k : ℝ) ^ (4 / (d k : ℝ)) * (1 - ρ k ^ 2)) Filter.atTop Filter.atTop := by
    have hge : ∀ k, (2 : ℝ) ^ (k + 1) ≤ (n k : ℝ) ^ (4 / (d k : ℝ)) * (1 - ρ k ^ 2) := fun k => by
      have hk_r : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      have hn_eq : (n k : ℝ) ^ (4 / (d k : ℝ)) = (2 : ℝ) ^ (k + 2) := by
        dsimp [n, d]
        push_cast
        have hpos2 : (0 : ℝ) < 2 := by norm_num
        rw [← Real.rpow_natCast (2 : ℝ) ((k + 2) ^ 3), ← Real.rpow_mul hpos2.le]
        have hexp : (((k + 2) ^ 3 : ℕ) : ℝ) * (4 / (4 * ((k : ℝ) + 2) ^ 2)) =
            ((k + 2 : ℕ) : ℝ) := by
          push_cast
          have hk_ne : (k : ℝ) + 2 ≠ 0 := by positivity
          field_simp
        rw [hexp, Real.rpow_natCast]
      have h1m2_ge : (1 / 2 : ℝ) ≤ 1 - ρ k ^ 2 := by
        dsimp [ρ]
        have hk_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
        rw [div_pow, one_pow, Real.sq_sqrt hk_pos.le]
        have hle : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) hk_r
        linarith
      rw [hn_eq]
      calc (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 2) * (1 / 2) := by rw [pow_succ]; ring
        _ ≤ (2 : ℝ) ^ (k + 2) * (1 - ρ k ^ 2) :=
            mul_le_mul_of_nonneg_left h1m2_ge (by positivity)
    have h2_tend : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1)) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_add_atTop_nat 1)
    exact tendsto_atTop_mono hge h2_tend
  exact ⟨d, n, ρ, hd, hn, hρ_pos, hρ_lt, hρ_tend,
    minimax_detection_achievability_vanish hn hd hρ_pos hρ_lt hdet_tend,
    recovery_converse_tendsto (.of_forall hd) (.of_forall hn) (.of_forall hρ_lt) hrec_tend⟩

end DecoderToDetector

end Papers.arxiv_2206_12011

end
