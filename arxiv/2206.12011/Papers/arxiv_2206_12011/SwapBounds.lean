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
public import Papers.arxiv_2206_12011.Recovery

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic
import Papers.arxiv_2206_12011.GaussianChaos
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Symmetry Reduction and Single-Pair Swap Bounds for Permutation Recovery

This module establishes the ML symmetry reduction and single-pair Gaussian swap probability lower
bound needed for the second-moment permutation recovery converse
(`Papers.arxiv_2206_12011.RecoveryConverse`):

* Reduction of the minimax permutation recovery error under `altMeasure d n ρ 1` to the union of
  pairwise transposition events `swapEvent ρ i j`.
* Independent row-pair decomposition of `altMeasure d n ρ 1` and single-pair swap probability
  `q = P_{1|1}(sign(ρ) * ⟪X_0, Y_0⟫ < 0)` with lower bound
  `q ≥ (1 - ρ ^ 2) ^ (d / 2) * (1 / 4) * exp (-2 * |ρ| * √d)`.

## Source correspondence

* `3-Results.tex`:
  - `thm:recoveryconverse` (`\cite[Theorem 2]{dai2019database}`): transposition lower-bound
    decomposition and single-pair swap probability lower bound.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2206_12011

open scoped Papers.arxiv_2206_12011

/-! ### 1. Symmetry and Maximum-Likelihood Reduction to Transpositions -/

section SymmetryReduction

/-- Event that transposition `(i j)` strictly improves the inner-product alignment over `1`. -/
def swapEvent {d n : ℕ} (ρ : ℝ) (i j : Fin n) : Set (DatabasePair d n) :=
  {p | Real.sign ρ * vecInner (p.1 i - p.1 j) (p.2 i - p.2 j) < 0}

/-- Membership characterization for `swapEvent`. -/
theorem mem_swapEvent_iff {d n : ℕ} (ρ : ℝ) (i j : Fin n) (p : DatabasePair d n) :
    p ∈ swapEvent (d := d) (n := n) ρ i j ↔
      Real.sign ρ * vecInner (p.1 i - p.1 j) (p.2 i - p.2 j) < 0 := Iff.rfl

/-- Measurability of `swapEvent ρ i j`. -/
theorem measurableSet_swapEvent (d n : ℕ) (ρ : ℝ) (i j : Fin n) :
    MeasurableSet (swapEvent (d := d) (n := n) ρ i j) := by
  have hmeas : Measurable (fun p : DatabasePair d n =>
      Real.sign ρ * vecInner (p.1 i - p.1 j) (p.2 i - p.2 j)) := by
    simp only [vecInner_apply, Pi.sub_apply]
    fun_prop
  exact measurableSet_lt hmeas measurable_const

/-- Symmetry of `swapEvent` in its row indices. -/
theorem swapEvent_symm {d n : ℕ} (ρ : ℝ) (i j : Fin n) :
    swapEvent (d := d) ρ i j = swapEvent ρ j i := by
  ext p
  simp only [mem_swapEvent_iff]
  have heq : vecInner (p.1 i - p.1 j) (p.2 i - p.2 j) =
      vecInner (p.1 j - p.1 i) (p.2 j - p.2 i) := by
    simp only [vecInner_apply, Pi.sub_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [heq]

private lemma sum_measureReal_decoder_eq_one {d n : ℕ} (μ : Measure (DatabasePair d n))
    [IsProbabilityMeasure μ] {dec : PermDecoder d n} (hdec : Measurable dec) :
    ∑ σ : Equiv.Perm (Fin n), μ.real {p | dec p = σ} = 1 := by
  have hdisj : Pairwise fun σ τ : Equiv.Perm (Fin n) =>
      Disjoint {p : DatabasePair d n | dec p = σ} {p | dec p = τ} := by
    intro σ τ hne
    exact Set.disjoint_left.mpr fun p h1 h2 => hne (h1.symm.trans h2)
  have hmeas : ∀ σ : Equiv.Perm (Fin n), MeasurableSet {p : DatabasePair d n | dec p = σ} :=
    fun σ => hdec (MeasurableSet.singleton σ)
  have hunion : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      {p : DatabasePair d n | dec p = σ}) = Set.univ := by
    ext p; simp
  rw [← MeasureTheory.measureReal_biUnion_finset (fun σ _ τ _ hne => hdisj hne)
    (fun σ _ => hmeas σ), hunion, probReal_univ]

/-- At zero correlation `ρ = 0`, no decoder beats uniform guessing: `P^*_err ≥ 1 - 1 / n!`. -/
theorem minimaxRecoveryError_zero_ge (d n : ℕ) :
    1 - 1 / (n.factorial : ℝ) ≤ minimaxRecoveryError d n 0 := by
  rw [minimaxRecoveryError_def]
  refine le_csInf ⟨recoveryError 0 (fun _ => 1), fun _ => 1, measurable_const, rfl⟩ ?_
  rintro _ ⟨dec, hdec, rfl⟩
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = n.factorial := by
    simp [Fintype.card_perm]
  have hpos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsum : ∑ σ : Equiv.Perm (Fin n), (1 - (nullMeasure d n).real {p | dec p = σ}) ≤
      ∑ _ : Equiv.Perm (Fin n), recoveryError 0 dec := by
    refine Finset.sum_le_sum fun σ _ => ?_
    have hmeas : MeasurableSet {p : DatabasePair d n | dec p = σ} :=
      hdec (MeasurableSet.singleton σ)
    have hcompl : {p : DatabasePair d n | dec p ≠ σ} = {p | dec p = σ}ᶜ := by ext p; simp
    have herr : 1 - (nullMeasure d n).real {p | dec p = σ} =
        (altMeasure d n 0 σ).real {p | dec p ≠ σ} := by
      rw [altMeasure_zero_eq_nullMeasure, hcompl, probReal_compl_eq_one_sub hmeas]
    rw [herr, recoveryError_def]
    exact le_ciSup (bddAbove_recoveryError 0 dec) σ
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sum_measureReal_decoder_eq_one (nullMeasure d n) hdec, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard] at hsum
  have h2 : (n.factorial : ℝ) * (1 - 1 / (n.factorial : ℝ)) = (n.factorial : ℝ) - 1 := by
    field_simp
  exact le_of_mul_le_mul_left (h2 ▸ hsum) hpos

private lemma sum_vecInner_swap_sub {d n : ℕ} (p : DatabasePair d n) {i j : Fin n} (hij : i ≠ j) :
    (∑ k : Fin n, vecInner (p.1 k) (p.2 (Equiv.swap i j k))) -
        (∑ k : Fin n, vecInner (p.1 k) (p.2 k)) =
      -vecInner (p.1 i - p.1 j) (p.2 i - p.2 j) := by
  classical
  have hrest : ∀ k ∈ (Finset.univ.erase i).erase j,
      vecInner (p.1 k) (p.2 (Equiv.swap i j k)) = vecInner (p.1 k) (p.2 k) := by
    intro k hk
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    rw [Equiv.swap_apply_of_ne_of_ne hk.2.1 hk.1]
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hsplit : ∀ f : Fin n → ℝ,
      ∑ k : Fin n, f k = f j + (f i + ∑ k ∈ (Finset.univ.erase j).erase i, f k) := fun f => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hi_mem]
  rw [hsplit, hsplit]
  have herase_eq : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j := by
    ext k; simp [and_comm]
  rw [herase_eq, Finset.sum_congr rfl hrest, Equiv.swap_apply_right, Equiv.swap_apply_left]
  simp only [vecInner_apply, Pi.sub_apply]
  have hdiff :
      (∑ k : Fin d, p.1 j k * p.2 i k + ∑ k : Fin d, p.1 i k * p.2 j k) -
      (∑ k : Fin d, p.1 j k * p.2 j k + ∑ k : Fin d, p.1 i k * p.2 i k) =
      ∑ k : Fin d, -((p.1 i k - p.1 j k) * (p.2 i k - p.2 j k)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [← Finset.sum_neg_distrib]
  linarith

private lemma likelihoodRatio_lt_swap_of_swapEvent {d n : ℕ} {ρ : ℝ} (hρ_ne : ρ ≠ 0)
    (hρ : |ρ| < 1) {i j : Fin n} (hij : i ≠ j) {p : DatabasePair d n}
    (hp : p ∈ swapEvent ρ i j) :
    likelihoodRatio d n ρ 1 p < likelihoodRatio d n ρ (Equiv.swap i j) p := by
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have hpref_pos : 0 < (1 - ρ ^ 2) ^ (-((d * n : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos h1m2 _
  rw [likelihoodRatio_eq_exp d n hρ 1 p, likelihoodRatio_eq_exp d n hρ (Equiv.swap i j) p]
  simp only [Equiv.Perm.coe_one, id_eq]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hpref_pos
  have hsign : ρ = |ρ| * Real.sign ρ := by
    rcases lt_trichotomy ρ 0 with hlt | rfl | hgt
    · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; ring
    · exact absurd rfl hρ_ne
    · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; ring
  have hinner_neg : ρ * vecInner (p.1 i - p.1 j) (p.2 i - p.2 j) < 0 := by
    rw [hsign, mul_assoc]
    exact mul_neg_of_pos_of_neg (abs_pos.mpr hρ_ne) hp
  have hdiff := sum_vecInner_swap_sub p hij
  have hprod_eq : ρ * ((∑ k : Fin n, vecInner (p.1 k) (p.2 (Equiv.swap i j k))) -
      ∑ k : Fin n, vecInner (p.1 k) (p.2 k)) =
      -(ρ * vecInner (p.1 i - p.1 j) (p.2 i - p.2 j)) := by
    rw [hdiff]; ring
  have hpos_diff : 0 < ρ * (∑ k : Fin n, vecInner (p.1 k) (p.2 (Equiv.swap i j k))) -
      ρ * ∑ k : Fin n, vecInner (p.1 k) (p.2 k) := by
    linarith
  have hden_pos : 0 < 2 * (1 - ρ ^ 2) := by positivity
  rw [neg_lt_neg_iff]
  exact div_lt_div_of_pos_right (by linarith) hden_pos

/-- Minimax permutation recovery error is at least the probability that at least one transposition
improves the likelihood under `altMeasure d n ρ 1`. -/
theorem minimaxRecoveryError_ge_swap_union (d n : ℕ) {ρ : ℝ} (hρ_ne : ρ ≠ 0)
    (hρ : |ρ| < 1) :
    (altMeasure d n ρ 1).real (⋃ i : Fin n, ⋃ j : {j : Fin n // i < j}, swapEvent ρ i j.1) ≤
      minimaxRecoveryError d n ρ := by
  let U := ⋃ i : Fin n, ⋃ j : {j : Fin n // i < j}, swapEvent (d := d) ρ i j.1
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      measurableSet_swapEvent d n ρ i j.1
  let M_set : Set (DatabasePair d n) :=
    {q | ∀ χ : Equiv.Perm (Fin n), likelihoodRatio d n ρ χ q ≤ likelihoodRatio d n ρ 1 q}
  have hM_meas : MeasurableSet M_set := by
    have heq : M_set = ⋂ χ : Equiv.Perm (Fin n),
        {q : DatabasePair d n | likelihoodRatio d n ρ χ q ≤ likelihoodRatio d n ρ 1 q} := by
      ext q; simp [M_set]
    rw [heq]
    exact MeasurableSet.iInter fun χ =>
      measurableSet_le (measurable_likelihoodRatio d n ρ χ) (measurable_likelihoodRatio d n ρ 1)
  have hM_sub_compl : M_set ⊆ Uᶜ := by
    intro q hq hu
    simp only [U, Set.mem_iUnion, Subtype.exists] at hu
    obtain ⟨i, j, hij, hswap⟩ := hu
    exact not_lt_of_ge (hq (Equiv.swap i j))
      (likelihoodRatio_lt_swap_of_swapEvent hρ_ne hρ hij.ne hswap)
  rw [minimaxRecoveryError_def]
  refine le_csInf ⟨recoveryError ρ (fun _ => 1), fun _ => 1, measurable_const, rfl⟩ ?_
  rintro _ ⟨dec, hdec, rfl⟩
  have hsum_dec_le_ml :
      ∑ σ : Equiv.Perm (Fin n), (altMeasure d n ρ σ).real {p | dec p = σ} ≤
        ∑ σ : Equiv.Perm (Fin n), (altMeasure d n ρ σ).real {p | mlDecoder d n ρ p = σ} := by
    have hterm : ∀ (f : PermDecoder d n) (hf : Measurable f) (σ : Equiv.Perm (Fin n)),
        (altMeasure d n ρ σ).real {p | f p = σ} =
          ∫ p, ({p | f p = σ} : Set (DatabasePair d n)).indicator
            (likelihoodRatio d n ρ σ) p ∂(nullMeasure d n) := by
      intro f hf σ
      have hs : MeasurableSet {p : DatabasePair d n | f p = σ} := hf (MeasurableSet.singleton σ)
      rw [← setIntegral_one_eq_measureReal, ← integral_indicator hs,
        integral_mul_likelihoodRatio_eq_altMeasure hρ σ]
      refine integral_congr_ae (.of_forall fun p => ?_)
      by_cases hp : f p = σ <;> simp [hp]
    simp_rw [hterm dec hdec, hterm (mlDecoder d n ρ) (measurable_mlDecoder d n ρ)]
    have hint : ∀ (f : PermDecoder d n) (hf : Measurable f) (σ : Equiv.Perm (Fin n)),
        Integrable (({p | f p = σ} : Set (DatabasePair d n)).indicator
          (likelihoodRatio d n ρ σ)) (nullMeasure d n) := fun f hf σ =>
      (integrable_likelihoodRatio_null d n hρ σ).indicator (hf (MeasurableSet.singleton σ))
    rw [← integral_finsetSum Finset.univ (fun σ _ => hint dec hdec σ),
      ← integral_finsetSum Finset.univ
        (fun σ _ => hint (mlDecoder d n ρ) (measurable_mlDecoder d n ρ) σ)]
    refine integral_mono
      (integrable_finsetSum Finset.univ fun σ _ => hint dec hdec σ)
      (integrable_finsetSum Finset.univ
        fun σ _ => hint (mlDecoder d n ρ) (measurable_mlDecoder d n ρ) σ) fun p => ?_
    have hpoint : ∀ f : PermDecoder d n,
        (∑ σ : Equiv.Perm (Fin n),
          ({q | f q = σ} : Set (DatabasePair d n)).indicator (likelihoodRatio d n ρ σ) p) =
          likelihoodRatio d n ρ (f p) p := fun f => by
      rw [Finset.sum_eq_single (f p)]
      · simp
      · intro σ _ hne; exact Set.indicator_of_notMem (by simp [hne.symm]) _
      · intro h; exact absurd (Finset.mem_univ (f p)) h
    rw [hpoint dec, hpoint (mlDecoder d n ρ)]
    exact likelihoodRatio_le_mlDecoder d n ρ (dec p) p
  have hml_term_le : ∀ σ : Equiv.Perm (Fin n),
      (altMeasure d n ρ σ).real {p | mlDecoder d n ρ p = σ} ≤ (altMeasure d n ρ 1).real M_set := by
    intro σ
    have hsub : {p : DatabasePair d n | mlDecoder d n ρ p = σ} ⊆
        {p | ∀ τ : Equiv.Perm (Fin n), likelihoodRatio d n ρ τ p ≤ likelihoodRatio d n ρ σ p} := by
      intro p hp τ
      have hp' : mlDecoder d n ρ p = σ := hp
      rw [← hp']
      exact likelihoodRatio_le_mlDecoder d n ρ τ p
    have hmeas_rhs : MeasurableSet
        {p : DatabasePair d n | ∀ τ : Equiv.Perm (Fin n),
          likelihoodRatio d n ρ τ p ≤ likelihoodRatio d n ρ σ p} := by
      have heq : {p : DatabasePair d n | ∀ τ : Equiv.Perm (Fin n),
          likelihoodRatio d n ρ τ p ≤ likelihoodRatio d n ρ σ p} =
          ⋂ τ : Equiv.Perm (Fin n),
            {p | likelihoodRatio d n ρ τ p ≤ likelihoodRatio d n ρ σ p} := by
        ext p; simp
      rw [heq]
      exact MeasurableSet.iInter fun τ =>
        measurableSet_le (measurable_likelihoodRatio d n ρ τ) (measurable_likelihoodRatio d n ρ σ)
    have halt : altMeasure d n ρ σ = (altMeasure d n ρ 1).map (permPairMap 1 σ⁻¹) := by
      rw [map_permPairMap_altMeasure]; simp
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    rw [halt, Measure.real, Measure.map_apply (measurable_permPairMap 1 σ⁻¹) hmeas_rhs]
    have hpre : permPairMap (d := d) 1 σ⁻¹ ⁻¹'
        {p | ∀ τ : Equiv.Perm (Fin n), likelihoodRatio d n ρ τ p ≤ likelihoodRatio d n ρ σ p} =
        M_set := by
      ext q
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, likelihoodRatio_permPair, inv_mul_cancel,
        M_set]
      exact ⟨fun h χ => by simpa using h (σ * χ), fun h τ => h (σ⁻¹ * τ)⟩
    rw [hpre, ← Measure.real]
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = n.factorial := by
    simp [Fintype.card_perm]
  have hpos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsum_err : ∑ σ : Equiv.Perm (Fin n),
      (1 - (altMeasure d n ρ σ).real {p | dec p = σ}) ≤
      (n.factorial : ℝ) * recoveryError ρ dec := by
    calc ∑ σ : Equiv.Perm (Fin n), (1 - (altMeasure d n ρ σ).real {p | dec p = σ})
        ≤ ∑ _ : Equiv.Perm (Fin n), recoveryError ρ dec := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hmeas : MeasurableSet {p : DatabasePair d n | dec p = σ} :=
            hdec (MeasurableSet.singleton σ)
          have hcompl : {p : DatabasePair d n | dec p ≠ σ} = {p | dec p = σ}ᶜ := by ext p; simp
          rw [← probReal_compl_eq_one_sub hmeas, ← hcompl, recoveryError_def]
          exact le_ciSup (bddAbove_recoveryError ρ dec) σ
      _ = (n.factorial : ℝ) * recoveryError ρ dec := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hsum_ml_le : ∑ σ : Equiv.Perm (Fin n),
      (altMeasure d n ρ σ).real {p | mlDecoder d n ρ p = σ} ≤
      (n.factorial : ℝ) * (altMeasure d n ρ 1).real M_set := by
    calc ∑ σ : Equiv.Perm (Fin n), (altMeasure d n ρ σ).real {p | mlDecoder d n ρ p = σ}
        ≤ ∑ _ : Equiv.Perm (Fin n), (altMeasure d n ρ 1).real M_set :=
          Finset.sum_le_sum fun σ _ => hml_term_le σ
      _ = (n.factorial : ℝ) * (altMeasure d n ρ 1).real M_set := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hcard] at hsum_err
  have hM_le : (altMeasure d n ρ 1).real M_set ≤ 1 - (altMeasure d n ρ 1).real U := by
    calc (altMeasure d n ρ 1).real M_set
        ≤ (altMeasure d n ρ 1).real Uᶜ := measureReal_mono hM_sub_compl (measure_ne_top _ _)
      _ = 1 - (altMeasure d n ρ 1).real U := probReal_compl_eq_one_sub hU_meas
  have hlin : (n.factorial : ℝ) * (altMeasure d n ρ 1).real U ≤
      (n.factorial : ℝ) * recoveryError ρ dec := by nlinarith
  exact le_of_mul_le_mul_left hlin hpos

end SymmetryReduction

/-! ### 2. Independent Row-Pairs and Single-Pair Swap Probability Lower Bound -/

section SwapLowerBound

/-- Joint law of a single correlated pair `(X_i, Y_i)` where `X_i ~ N(0, I_d)` and
`Y_i = ρ X_i + √(1 - ρ²) Z_i`. -/
def rowPairMeasure (d : ℕ) (ρ : ℝ) : Measure (FeatureVec d × FeatureVec d) :=
  ((stdGaussianRow d).prod (stdGaussianRow d)).map (fun q => (q.1, corrStep ρ q.1 q.2))

/-- `rowPairMeasure d ρ` is a probability measure. -/
instance instIsProbabilityMeasureRowPair (d : ℕ) (ρ : ℝ) :
    IsProbabilityMeasure (rowPairMeasure d ρ) := by
  rw [rowPairMeasure]
  have hmeas : Measurable (fun q : FeatureVec d × FeatureVec d => (q.1, corrStep ρ q.1 q.2)) :=
    measurable_fst.prodMk (measurable_corrStep d ρ)
  exact ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma altMeasure_one_eq_map_pi_rowPair (d n : ℕ) (ρ : ℝ) :
    (Measure.pi fun _ : Fin n => rowPairMeasure d ρ).map
        (MeasurableEquiv.arrowProdEquivProdArrow (FeatureVec d) (FeatureVec d) (Fin n)) =
      altMeasure d n ρ 1 := by
  let g : FeatureVec d × FeatureVec d → FeatureVec d × FeatureVec d :=
    fun q => (q.1, corrStep ρ q.1 q.2)
  have hg : Measurable g := measurable_fst.prodMk (measurable_corrStep d ρ)
  have hpi : (Measure.pi fun _ : Fin n => rowPairMeasure d ρ) =
      (Measure.pi fun _ : Fin n => (stdGaussianRow d).prod (stdGaussianRow d)).map
        (fun r i => g (r i)) := by
    symm
    exact Measure.pi_map_pi (μ := fun _ : Fin n => (stdGaussianRow d).prod (stdGaussianRow d))
      (f := fun _ => g) fun _ => hg.aemeasurable
  let e := MeasurableEquiv.arrowProdEquivProdArrow (FeatureVec d) (FeatureVec d) (Fin n)
  have hmp := MeasureTheory.measurePreserving_arrowProdEquivProdArrow
    (FeatureVec d) (FeatureVec d) (Fin n)
    (fun _ => stdGaussianRow d) (fun _ => stdGaussianRow d)
  rw [hpi, Measure.map_map e.measurable (by fun_prop), altMeasure_def, nullMeasure_def,
    stdDatabaseMeasure_def, ← hmp.map_eq, Measure.map_map (measurable_corrMap ρ 1) e.measurable]
  rfl

/-- The row pairs `i ↦ (X_i, Y_i)` are mutually independent under `altMeasure d n ρ 1`. -/
theorem iIndepFun_rowPair (d n : ℕ) (ρ : ℝ) :
    iIndepFun (fun (i : Fin n) (p : DatabasePair d n) => (p.1 i, p.2 i))
      (altMeasure d n ρ 1) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow (FeatureVec d) (FeatureVec d) (Fin n)
  have hind : iIndepFun (fun (i : Fin n) (r : Fin n → FeatureVec d × FeatureVec d) => r i)
      (Measure.pi fun _ : Fin n => rowPairMeasure d ρ) :=
    ProbabilityTheory.iIndepFun_pi fun _ => measurable_id.aemeasurable
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have he_map : (Measure.pi fun _ : Fin n => rowPairMeasure d ρ).map e = altMeasure d n ρ 1 :=
    altMeasure_one_eq_map_pi_rowPair d n ρ
  have hmeas_int : MeasurableSet (⋂ i ∈ S,
      (fun p : DatabasePair d n => (p.1 i, p.2 i)) ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi =>
      (hsets i hi).preimage ((measurable_pi_apply i).comp measurable_fst |>.prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hmeas_i : ∀ i ∈ S, MeasurableSet
      ((fun p : DatabasePair d n => (p.1 i, p.2 i)) ⁻¹' sets i) := fun i hi =>
    (hsets i hi).preimage ((measurable_pi_apply i).comp measurable_fst |>.prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  rw [← he_map, Measure.map_apply e.measurable hmeas_int]
  rw [Finset.prod_congr rfl fun i hi => Measure.map_apply e.measurable (hmeas_i i hi)]
  have hpre : ∀ i : Fin n, e ⁻¹' ((fun p : DatabasePair d n => (p.1 i, p.2 i)) ⁻¹' sets i) =
      (fun r : Fin n → FeatureVec d × FeatureVec d => r i) ⁻¹' sets i := fun i => by
    ext r; simp [e, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rw [Set.preimage_iInter₂]
  simp_rw [hpre]
  exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) S hsets

/-- Marginal law of a single row pair `(X_i, Y_i)` under `altMeasure d n ρ 1` is
`rowPairMeasure d ρ`. -/
theorem map_rowPair_altMeasure_one (d n : ℕ) (ρ : ℝ) (i : Fin n) :
    (altMeasure d n ρ 1).map (fun p : DatabasePair d n => (p.1 i, p.2 i)) =
      rowPairMeasure d ρ := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow (FeatureVec d) (FeatureVec d) (Fin n)
  have hm_proj : Measurable (fun p : DatabasePair d n => (p.1 i, p.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  rw [← altMeasure_one_eq_map_pi_rowPair d n ρ, Measure.map_map hm_proj e.measurable]
  have hcomp : ((fun p : DatabasePair d n => (p.1 i, p.2 i)) ∘ e) = Function.eval i := by
    ext r <;> simp [e, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rw [hcomp]
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n => rowPairMeasure d ρ) i).map_eq

private lemma map_sub_div_sqrt_two_gaussianReal :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ => (p.1 - p.2) / Real.sqrt 2) =
      gaussianReal 0 1 := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  let P := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hf_meas : Measurable (fun p : ℝ × ℝ => (p.1 - p.2) / Real.sqrt 2) := by fun_prop
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I, complexMGF_id_map hf_meas.aemeasurable]
  simp only [complexMGF, id_eq]
  have hexp_split : ∀ p : ℝ × ℝ,
      Complex.exp ((t * Complex.I) * ((p.1 - p.2) / Real.sqrt 2 : ℝ)) =
        Complex.exp (((t / Real.sqrt 2 : ℝ) * Complex.I) * p.1) *
          Complex.exp (((-t / Real.sqrt 2 : ℝ) * Complex.I) * p.2) := fun p => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hexp_split]
  have hint1 : Integrable (fun x : ℝ => Complex.exp (((t / Real.sqrt 2 : ℝ) * Complex.I) * x))
      (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono (by fun_prop) (.of_forall fun x => ?_)
    have hnorm : ‖Complex.exp (((t / Real.sqrt 2 : ℝ) * Complex.I) * (x : ℂ))‖ = 1 := by
      rw [show ((t / Real.sqrt 2 : ℝ) * Complex.I) * (x : ℂ) =
        (((t / Real.sqrt 2) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp only [norm_one, hnorm, le_refl]
  have hint2 : Integrable (fun y : ℝ => Complex.exp (((-t / Real.sqrt 2 : ℝ) * Complex.I) * y))
      (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono (by fun_prop) (.of_forall fun y => ?_)
    have hnorm : ‖Complex.exp (((-t / Real.sqrt 2 : ℝ) * Complex.I) * (y : ℂ))‖ = 1 := by
      rw [show ((-t / Real.sqrt 2 : ℝ) * Complex.I) * (y : ℂ) =
        (((-t / Real.sqrt 2) * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp only [norm_one, hnorm, le_refl]
  rw [integral_prod_mul (f := fun x : ℝ => Complex.exp (((t / Real.sqrt 2 : ℝ) * Complex.I) * x))
    (g := fun y : ℝ => Complex.exp (((-t / Real.sqrt 2 : ℝ) * Complex.I) * y))]
  have hc0 : (∫ x : ℝ, Complex.exp (((t : ℂ) * Complex.I) * x) ∂(gaussianReal 0 1)) =
      complexMGF id (gaussianReal 0 1) ((t : ℂ) * Complex.I) := rfl
  have hc1 : (∫ x : ℝ, Complex.exp (((t / Real.sqrt 2 : ℝ) * Complex.I) * x) ∂(gaussianReal 0 1)) =
      complexMGF id (gaussianReal 0 1) ((t / Real.sqrt 2 : ℝ) * Complex.I) := rfl
  have hc2 : (∫ y : ℝ, Complex.exp (((-t / Real.sqrt 2 : ℝ) * Complex.I) * y) ∂(gaussianReal 0 1)) =
      complexMGF id (gaussianReal 0 1) ((-t / Real.sqrt 2 : ℝ) * Complex.I) := rfl
  rw [hc0, hc1, hc2, complexMGF_id_gaussianReal, complexMGF_id_gaussianReal,
    complexMGF_id_gaussianReal, ← Complex.exp_add]
  congr 1
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt zero_le_two
  push_cast
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_cast; positivity
  field_simp
  rw [hsq]
  ring

private lemma map_sub_div_sqrt_two_stdGaussianRow (d : ℕ) :
    ((stdGaussianRow d).prod (stdGaussianRow d)).map
        (fun q : FeatureVec d × FeatureVec d => fun k => (q.1 k - q.2 k) / Real.sqrt 2) =
      stdGaussianRow d := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  have hmp := MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
  rw [stdGaussianRow_def, ← hmp.map_eq, Measure.map_map (by fun_prop) e.measurable]
  have hcomp : ((fun q : FeatureVec d × FeatureVec d => fun k => (q.1 k - q.2 k) / Real.sqrt 2) ∘
      e) = fun r k => (fun p : ℝ × ℝ => (p.1 - p.2) / Real.sqrt 2) (r k) := by
    ext r k; simp [e, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rw [hcomp, Measure.pi_map_pi (μ := fun _ : Fin d => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (f := fun _ (p : ℝ × ℝ) => (p.1 - p.2) / Real.sqrt 2) (fun _ => by fun_prop)]
  simp_rw [map_sub_div_sqrt_two_gaussianReal]

/-- Every distinct pair `i ≠ j` has the same swap probability
`q = (altMeasure d 1 ρ 1).real {q | Real.sign ρ * vecInner (q.1 0) (q.2 0) < 0}`. -/
theorem measureReal_swapEvent_eq_single (d n : ℕ) (ρ : ℝ) {i j : Fin n} (hij : i ≠ j) :
    (altMeasure d n ρ 1).real (swapEvent ρ i j) =
      (altMeasure d 1 ρ 1).real {q | Real.sign ρ * vecInner (q.1 0) (q.2 0) < 0} := by
  let rp : Fin n → DatabasePair d n → FeatureVec d × FeatureVec d := fun a p => (p.1 a, p.2 a)
  have hrp_meas : ∀ a : Fin n, Measurable (rp a) := fun a =>
    ((measurable_pi_apply a).comp measurable_fst).prodMk
      ((measurable_pi_apply a).comp measurable_snd)
  have hind : IndepFun (rp i) (rp j) (altMeasure d n ρ 1) :=
    (iIndepFun_rowPair d n ρ).indepFun hij
  have hmap_ij : (altMeasure d n ρ 1).map (fun p => (rp i p, rp j p)) =
      (rowPairMeasure d ρ).prod (rowPairMeasure d ρ) := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (hrp_meas i).aemeasurable (hrp_meas j).aemeasurable).mp hind,
      map_rowPair_altMeasure_one d n ρ i, map_rowPair_altMeasure_one d n ρ j]
  let S2 : Set ((FeatureVec d × FeatureVec d) × (FeatureVec d × FeatureVec d)) :=
    {w | Real.sign ρ * vecInner (w.1.1 - w.2.1) (w.1.2 - w.2.2) < 0}
  have hS2_meas : MeasurableSet S2 := by
    have hm : Measurable (fun w : (FeatureVec d × FeatureVec d) × (FeatureVec d × FeatureVec d) =>
        Real.sign ρ * vecInner (w.1.1 - w.2.1) (w.1.2 - w.2.2)) := by
      simp only [vecInner_apply, Pi.sub_apply]; fun_prop
    exact measurableSet_lt hm measurable_const
  have hpair_meas : Measurable (fun p : DatabasePair d n => (rp i p, rp j p)) :=
    (hrp_meas i).prodMk (hrp_meas j)
  have hpre_S2 : (fun p : DatabasePair d n => (rp i p, rp j p)) ⁻¹' S2 = swapEvent ρ i j := rfl
  have hlhs : (altMeasure d n ρ 1).real (swapEvent ρ i j) =
      ((rowPairMeasure d ρ).prod (rowPairMeasure d ρ)).real S2 := by
    rw [← hpre_S2, Measure.real, Measure.real, ← hmap_ij, Measure.map_apply hpair_meas hS2_meas]
  rw [hlhs]
  let diffRow : FeatureVec d × FeatureVec d → FeatureVec d :=
    fun q k => (q.1 k - q.2 k) / Real.sqrt 2
  let diffPair : (FeatureVec d × FeatureVec d) × (FeatureVec d × FeatureVec d) →
      DatabasePair d 1 :=
    fun w => (fun _ => diffRow (w.1.1, w.2.1), fun _ => diffRow (w.1.2, w.2.2))
  have hdiffPair_meas : Measurable diffPair := by
    change Measurable (fun w : (FeatureVec d × FeatureVec d) × (FeatureVec d × FeatureVec d) =>
      (fun _ : Fin 1 => diffRow (w.1.1, w.2.1), fun _ : Fin 1 => diffRow (w.1.2, w.2.2)))
    dsimp [diffRow]
    fun_prop
  have hdiff_map : ((rowPairMeasure d ρ).prod (rowPairMeasure d ρ)).map diffPair =
      altMeasure d 1 ρ 1 := by
    let g : FeatureVec d × FeatureVec d → FeatureVec d × FeatureVec d :=
      fun q => (q.1, corrStep ρ q.1 q.2)
    have hg : Measurable g := measurable_fst.prodMk (measurable_corrStep d ρ)
    rw [rowPairMeasure, Measure.map_prod_map ((stdGaussianRow d).prod (stdGaussianRow d))
      ((stdGaussianRow d).prod (stdGaussianRow d)) hg hg]
    rw [Measure.map_map hdiffPair_meas (hg.prodMap hg)]
    let swapMid : (FeatureVec d × FeatureVec d) × (FeatureVec d × FeatureVec d) →
        (FeatureVec d × FeatureVec d) × (FeatureVec d × FeatureVec d) :=
      fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))
    have hmp_mid : MeasurePreserving swapMid
        (((stdGaussianRow d).prod (stdGaussianRow d)).prod
          ((stdGaussianRow d).prod (stdGaussianRow d)))
        (((stdGaussianRow d).prod (stdGaussianRow d)).prod
          ((stdGaussianRow d).prod (stdGaussianRow d))) := by
      let μ := stdGaussianRow d
      have hsm : Measurable swapMid := by dsimp [swapMid]; fun_prop
      refine ⟨hsm, ?_⟩
      symm
      refine Measure.prod_eq fun s t hs ht => ?_
      rw [Measure.map_apply hsm (hs.prod ht), ← lintegral_indicator_one ((hs.prod ht).preimage hsm)]
      have hfac : ∀ w : (FeatureVec d × FeatureVec d) × (FeatureVec d × FeatureVec d),
          (swapMid ⁻¹' (s ×ˢ t)).indicator (fun _ => (1 : ℝ≥0∞)) w =
            s.indicator (fun _ => (1 : ℝ≥0∞)) (w.1.1, w.2.1) *
              t.indicator (fun _ => (1 : ℝ≥0∞)) (w.1.2, w.2.2) := by
        intro w; by_cases h1 : (w.1.1, w.2.1) ∈ s <;> by_cases h2 : (w.1.2, w.2.2) ∈ t <;>
          simp [swapMid, h1, h2]
      have hfac' : (swapMid ⁻¹' (s ×ˢ t)).indicator
          (1 : ((FeatureVec d × FeatureVec d) × (FeatureVec d × FeatureVec d)) → ℝ≥0∞) =
          fun w => s.indicator (fun _ => (1 : ℝ≥0∞)) (w.1.1, w.2.1) *
            t.indicator (fun _ => (1 : ℝ≥0∞)) (w.1.2, w.2.2) := funext hfac
      rw [hfac']
      have hm1 : Measurable (fun p : FeatureVec d × FeatureVec d =>
          s.indicator (fun _ => (1 : ℝ≥0∞)) p) := measurable_const.indicator hs
      have hm2 : Measurable (fun p : FeatureVec d × FeatureVec d =>
          t.indicator (fun _ => (1 : ℝ≥0∞)) p) := measurable_const.indicator ht
      have hmsw : Measurable (fun w : (FeatureVec d × FeatureVec d) ×
          (FeatureVec d × FeatureVec d) =>
          s.indicator (fun _ => (1 : ℝ≥0∞)) (w.1.1, w.2.1) *
            t.indicator (fun _ => (1 : ℝ≥0∞)) (w.1.2, w.2.2)) :=
        (hm1.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd))).mul
          (hm2.comp ((measurable_snd.comp measurable_fst).prodMk
            (measurable_snd.comp measurable_snd)))
      rw [lintegral_prod _ hmsw.aemeasurable]
      have hstep : ∀ p : FeatureVec d × FeatureVec d,
          ∫⁻ q : FeatureVec d × FeatureVec d,
            s.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, q.1) *
              t.indicator (fun _ => (1 : ℝ≥0∞)) (p.2, q.2)
            ∂(μ.prod μ) =
          (∫⁻ x₂, s.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, x₂) ∂μ) *
            (∫⁻ y₂, t.indicator (fun _ => (1 : ℝ≥0∞)) (p.2, y₂) ∂μ) := fun p =>
        lintegral_prod_mul (hm1.comp (measurable_const.prodMk measurable_id)).aemeasurable
          (hm2.comp (measurable_const.prodMk measurable_id)).aemeasurable
      rw [lintegral_congr fun p => hstep p]
      have hms_int : Measurable (fun x₁ : FeatureVec d =>
          ∫⁻ x₂, s.indicator (fun _ => (1 : ℝ≥0∞)) (x₁, x₂) ∂μ) :=
        hm1.lintegral_prod_right'
      have hmt_int : Measurable (fun y₁ : FeatureVec d =>
          ∫⁻ y₂, t.indicator (fun _ => (1 : ℝ≥0∞)) (y₁, y₂) ∂μ) :=
        hm2.lintegral_prod_right'
      rw [lintegral_prod_mul hms_int.aemeasurable hmt_int.aemeasurable,
        ← lintegral_prod _ hm1.aemeasurable, ← lintegral_prod _ hm2.aemeasurable,
        lintegral_indicator_const hs, lintegral_indicator_const ht, one_mul, one_mul]
    have hlin : (diffPair ∘ Prod.map g g) =
        (corrMap (d := d) (n := 1) ρ 1) ∘
          (fun u : (FeatureVec d × FeatureVec d) × (FeatureVec d × FeatureVec d) =>
            (fun _ : Fin 1 => diffRow u.1, fun _ : Fin 1 => diffRow u.2)) ∘ swapMid := by
      ext w m k <;> simp [diffPair, diffRow, g, swapMid, corrMap_apply, corrStep_apply]; ring
    have hdiff_mid_meas : Measurable (fun u : (FeatureVec d × FeatureVec d) ×
        (FeatureVec d × FeatureVec d) =>
        (fun _ : Fin 1 => diffRow u.1, fun _ : Fin 1 => diffRow u.2)) := by
      dsimp [diffRow]; fun_prop
    rw [hlin, ← Measure.map_map (measurable_corrMap ρ 1) (hdiff_mid_meas.comp hmp_mid.measurable),
      ← Measure.map_map hdiff_mid_meas hmp_mid.measurable, hmp_mid.map_eq, altMeasure_def]
    congr 1
    let toDb1 : FeatureVec d ≃ᵐ Database d 1 :=
      (MeasurableEquiv.funUnique (Fin 1) (FeatureVec d)).symm
    have hdb1 : (stdGaussianRow d).map toDb1 = stdDatabaseMeasure d 1 := by
      rw [stdDatabaseMeasure_def]
      exact (MeasureTheory.measurePreserving_funUnique (stdGaussianRow d) (Fin 1)).symm.map_eq
    have h1 : ((stdGaussianRow d).prod (stdGaussianRow d)).map (toDb1 ∘ diffRow) =
        stdDatabaseMeasure d 1 := by
      rw [← Measure.map_map toDb1.measurable (by dsimp [diffRow]; fun_prop),
        map_sub_div_sqrt_two_stdGaussianRow d, hdb1]
    have hcomp_prod : (fun u : (FeatureVec d × FeatureVec d) × (FeatureVec d × FeatureVec d) =>
        (fun _ : Fin 1 => diffRow u.1, fun _ : Fin 1 => diffRow u.2)) =
        Prod.map (toDb1 ∘ diffRow) (toDb1 ∘ diffRow) := by
      ext u m k <;> rfl
    rw [nullMeasure_def, ← h1, hcomp_prod,
      Measure.map_prod_map ((stdGaussianRow d).prod (stdGaussianRow d))
        ((stdGaussianRow d).prod (stdGaussianRow d))
        (toDb1.measurable.comp (by dsimp [diffRow]; fun_prop))
        (toDb1.measurable.comp (by dsimp [diffRow]; fun_prop))]
  let S1 : Set (DatabasePair d 1) := {q | Real.sign ρ * vecInner (q.1 0) (q.2 0) < 0}
  have hS1_meas : MeasurableSet S1 := by
    have hm : Measurable (fun q : DatabasePair d 1 => Real.sign ρ * vecInner (q.1 0) (q.2 0)) := by
      simp only [vecInner_apply]; fun_prop
    exact measurableSet_lt hm measurable_const
  have hpre_eq : diffPair ⁻¹' S1 = S2 := by
    ext w
    simp only [S1, S2, Set.mem_preimage, Set.mem_ofPred_eq, diffPair, diffRow]
    have hinner : vecInner (fun k => (w.1.1 k - w.2.1 k) / Real.sqrt 2)
        (fun k => (w.1.2 k - w.2.2 k) / Real.sqrt 2) =
        (1 / 2 : ℝ) * vecInner (w.1.1 - w.2.1) (w.1.2 - w.2.2) := by
      simp only [vecInner_apply, Pi.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_mul_div_comm, Real.mul_self_sqrt zero_le_two]
      ring
    rw [hinner]
    constructor <;> intro h <;> linarith
  rw [← hdiff_map, Measure.real, Measure.real, Measure.map_apply hdiffPair_meas hS1_meas, hpre_eq]

private lemma map_scale_gaussianReal {ρ : ℝ} (hρ : |ρ| < 1) :
    (gaussianReal 0 1).map (fun u : ℝ => Real.sqrt (1 - ρ ^ 2) * u) =
      (gaussianReal 0 1).withDensity (fun x =>
        ENNReal.ofReal ((1 / Real.sqrt (1 - ρ ^ 2)) *
          Real.exp (-(ρ ^ 2 * x ^ 2 / (2 * (1 - ρ ^ 2)))))) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  let v : ℝ≥0 := ⟨1 - ρ ^ 2, h1.le⟩
  have hv : v ≠ 0 := by rw [ne_eq, ← NNReal.coe_inj]; exact h1.ne'
  rw [gaussianReal_map_const_mul, mul_zero]
  have hv_eq : NNReal.mk (Real.sqrt (1 - ρ ^ 2) ^ 2) (sq_nonneg _) * 1 = v := by
    ext; simp [v, Real.sq_sqrt h1.le]; rfl
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal
      ((1 / Real.sqrt (1 - ρ ^ 2)) * Real.exp (-(ρ ^ 2 * x ^ 2 / (2 * (1 - ρ ^ 2)))))) := by
    fun_prop
  rw [hv_eq, gaussianReal_of_var_ne_zero 0 hv, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul volume (measurable_gaussianPDF 0 1) hm]
  refine withDensity_congr_ae (.of_forall fun x => ?_)
  change ENNReal.ofReal (gaussianPDFReal 0 v x) =
    ENNReal.ofReal (gaussianPDFReal 0 1 x) * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  congr 1
  rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  have hv_coe : (v : ℝ) = 1 - ρ ^ 2 := rfl
  rw [hv_coe, sub_zero]
  have h1ne : 1 - ρ ^ 2 ≠ 0 := h1.ne'
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x / Real.sqrt (1 - ρ ^ 2)) ^ 2 / 2)) /
          Real.sqrt (1 - ρ ^ 2)
      = (Real.sqrt (2 * Real.pi))⁻¹ * (1 / Real.sqrt (1 - ρ ^ 2)) *
          (Real.exp (-(x ^ 2 / 2)) * Real.exp (-(ρ ^ 2 * x ^ 2 / (2 * (1 - ρ ^ 2))))) := by
        rw [← Real.exp_add]
        have hexp : -((x / Real.sqrt (1 - ρ ^ 2)) ^ 2 / 2) =
            -(x ^ 2 / 2) + -(ρ ^ 2 * x ^ 2 / (2 * (1 - ρ ^ 2))) := by
          rw [div_pow, hsq]; field_simp; ring
        rw [hexp]; ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
          (1 / Real.sqrt (1 - ρ ^ 2) * Real.exp (-(ρ ^ 2 * x ^ 2 / (2 * (1 - ρ ^ 2))))) := by
        ring

private lemma map_scale_stdGaussianRow (d : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    (stdGaussianRow d).map (fun u : FeatureVec d => fun k => Real.sqrt (1 - ρ ^ 2) * u k) =
      (stdGaussianRow d).withDensity (fun x =>
        ENNReal.ofReal ((1 - ρ ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-(ρ ^ 2 * vecNormSq x / (2 * (1 - ρ ^ 2)))))) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  let w1D : ℝ → ℝ := fun x =>
    (1 / Real.sqrt (1 - ρ ^ 2)) * Real.exp (-(ρ ^ 2 * x ^ 2 / (2 * (1 - ρ ^ 2))))
  have hw_nn : ∀ x, 0 ≤ w1D x := fun x => by dsimp [w1D]; positivity
  have hsf : ∀ _ : Fin d,
      SigmaFinite ((gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (w1D x))) := fun _ => by
    rw [← map_scale_gaussianReal hρ]
    exact inferInstance
  rw [stdGaussianRow_def,
    show (fun u : FeatureVec d => fun k => Real.sqrt (1 - ρ ^ 2) * u k) =
      fun u k => (fun t => Real.sqrt (1 - ρ ^ 2) * t) (u k) from rfl,
    Measure.pi_map_pi (μ := fun _ : Fin d => gaussianReal 0 1)
      (f := fun _ (t : ℝ) => Real.sqrt (1 - ρ ^ 2) * t) (fun _ => by fun_prop)]
  simp_rw [map_scale_gaussianReal hρ]
  rw [TauCeti.pi_withDensity (fun _ : Fin d => gaussianReal 0 1)
    (f := fun _ x => ENNReal.ofReal (w1D x)) (fun _ => by dsimp [w1D]; fun_prop)]
  refine withDensity_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => hw_nn (x k)]
  congr 1
  dsimp [w1D]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_div, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  congr 1
  rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1.le,
    ← Real.rpow_neg h1.le]
  congr 1; ring

private lemma single_swap_prob_eq_scaled_integral (d : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    let E : Set (DatabasePair d 1) := {q | Real.sign ρ * vecInner (q.1 0) (q.2 0) < 0}
    (altMeasure d 1 ρ 1).real E =
      (1 - ρ ^ 2) ^ ((d : ℝ) / 2) *
        ∫ q in E, Real.exp (ρ * vecInner (q.1 0) (q.2 0)) ∂(nullMeasure d 1) := by
  intro E
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have hE_meas : MeasurableSet E := by
    have hm : Measurable (fun q : DatabasePair d 1 => Real.sign ρ * vecInner (q.1 0) (q.2 0)) := by
      simp only [vecInner_apply]; fun_prop
    exact measurableSet_lt hm measurable_const
  let scRow : FeatureVec d → FeatureVec d := fun u k => Real.sqrt (1 - ρ ^ 2) * u k
  let scDb : Database d 1 → Database d 1 := fun X i => scRow (X i)
  let scPair : DatabasePair d 1 → DatabasePair d 1 := Prod.map scDb scDb
  have hmap_db : (stdDatabaseMeasure d 1).map scDb =
      (stdDatabaseMeasure d 1).withDensity (fun X =>
        ENNReal.ofReal ((1 - ρ ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-(ρ ^ 2 * vecNormSq (X 0) / (2 * (1 - ρ ^ 2)))))) := by
    let e := MeasurableEquiv.funUnique (Fin 1) (FeatureVec d)
    have hmp := MeasureTheory.measurePreserving_funUnique (stdGaussianRow d) (Fin 1)
    rw [stdDatabaseMeasure_def]
    have hsc : scDb = e.symm ∘ scRow ∘ e := by
      ext X i k; fin_cases i; simp [scDb, scRow, e]
    rw [hsc, ← Measure.map_map e.symm.measurable (by dsimp [scRow]; fun_prop),
      ← Measure.map_map (by dsimp [scRow]; fun_prop) e.measurable]
    change Measure.map e.symm (Measure.map scRow (Measure.map e
      (Measure.pi fun _ => stdGaussianRow d))) = _
    have hmap_e : Measure.map e (Measure.pi fun _ => stdGaussianRow d) = stdGaussianRow d :=
      hmp.map_eq
    rw [hmap_e, map_scale_stdGaussianRow d hρ]
    ext s hs
    have hfm : Measurable (fun u : FeatureVec d => ENNReal.ofReal
        ((1 - ρ ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-(ρ ^ 2 * vecNormSq u / (2 * (1 - ρ ^ 2)))))) := by
      simp only [vecNormSq_apply]; fun_prop
    rw [Measure.map_apply e.symm.measurable hs, withDensity_apply _ (e.symm.measurable hs),
      withDensity_apply _ hs]
    conv_lhs => rw [← hmp.map_eq]
    rw [setLIntegral_map (e.symm.measurable hs) hfm e.measurable]
    have hpre_eq : e ⁻¹' (e.symm ⁻¹' s) = s := by ext X; simp
    rw [hpre_eq]
    rfl
  let wDb : Database d 1 → ℝ := fun X =>
    (1 - ρ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(ρ ^ 2 * vecNormSq (X 0) / (2 * (1 - ρ ^ 2))))
  have hwDb_nn : ∀ X, 0 ≤ wDb X := fun X => by dsimp [wDb]; positivity
  have hwDb_meas : Measurable wDb := by dsimp [wDb]; fun_prop
  have hE_pre : scPair ⁻¹' E = E := by
    ext q
    simp only [E, scPair, scDb, scRow, Set.mem_preimage, Set.mem_ofPred_eq, Prod.map]
    have hinner : vecInner (fun k => Real.sqrt (1 - ρ ^ 2) * q.1 0 k)
        (fun k => Real.sqrt (1 - ρ ^ 2) * q.2 0 k) =
        (1 - ρ ^ 2) * vecInner (q.1 0) (q.2 0) := by
      simp only [vecInner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc (Real.sqrt (1 - ρ ^ 2) * q.1 0 k) * (Real.sqrt (1 - ρ ^ 2) * q.2 0 k)
          = (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2)) * (q.1 0 k * q.2 0 k) := by ring
        _ = (1 - ρ ^ 2) * (q.1 0 k * q.2 0 k) := by rw [Real.mul_self_sqrt h1.le]
    rw [hinner, ← mul_assoc, mul_comm (Real.sign ρ) (1 - ρ ^ 2), mul_assoc,
      mul_neg_iff, mul_neg_iff]
    constructor
    · rintro (⟨hpos, hneg⟩ | ⟨hneg, hpos⟩)
      · exact hneg
      · exact absurd hneg (not_lt.mpr h1.le)
    · intro h
      exact Or.inl ⟨h1, h⟩
  let g : DatabasePair d 1 → ℝ := fun q =>
    E.indicator (fun p => Real.exp (ρ * vecInner (p.1 0) (p.2 0) / (1 - ρ ^ 2))) q
  have hg_meas : Measurable g :=
    (Real.continuous_exp.measurable.comp (by simp only [vecInner_apply]; fun_prop)).indicator
      hE_meas
  have hg_nn : ∀ q, 0 ≤ g q := fun q => Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) q
  have hg_comp : ∀ q, g (scPair q) =
      E.indicator (fun p => Real.exp (ρ * vecInner (p.1 0) (p.2 0))) q := by
    intro q
    by_cases hq : q ∈ E
    · have hq' : scPair q ∈ E := by rwa [← Set.mem_preimage, hE_pre]
      simp only [g, Set.indicator_of_mem hq, Set.indicator_of_mem hq']
      have hinner : vecInner ((scPair q).1 0) ((scPair q).2 0) =
          (1 - ρ ^ 2) * vecInner (q.1 0) (q.2 0) := by
        simp only [scPair, scDb, scRow, Prod.map, vecInner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        calc (Real.sqrt (1 - ρ ^ 2) * q.1 0 k) * (Real.sqrt (1 - ρ ^ 2) * q.2 0 k)
            = (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2)) * (q.1 0 k * q.2 0 k) := by ring
          _ = (1 - ρ ^ 2) * (q.1 0 k * q.2 0 k) := by rw [Real.mul_self_sqrt h1.le]
      rw [hinner, mul_left_comm, mul_div_cancel_left₀ _ h1.ne']
    · have hq' : scPair q ∉ E := by rwa [← Set.mem_preimage, hE_pre]
      simp only [g, Set.indicator_of_notMem hq, Set.indicator_of_notMem hq']
  have hlint_prod :
      ∫⁻ q, ENNReal.ofReal (g (scPair q)) ∂(nullMeasure d 1) =
        ∫⁻ q, ENNReal.ofReal (g q * wDb q.1 * wDb q.2) ∂(nullMeasure d 1) := by
    rw [nullMeasure_def, lintegral_prod]
    swap
    · exact (hg_meas.comp (by dsimp [scPair, scDb, scRow]; fun_prop)).ennreal_ofReal.aemeasurable
    have hinner_step : ∀ X : Database d 1,
        (∫⁻ Y, ENNReal.ofReal (g (scDb X, scDb Y)) ∂(stdDatabaseMeasure d 1)) =
          ∫⁻ Y, ENNReal.ofReal (g (scDb X, Y) * wDb Y) ∂(stdDatabaseMeasure d 1) := by
      intro X
      have hmY : Measurable (fun Y : Database d 1 => ENNReal.ofReal (g (scDb X, Y))) :=
        (hg_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      rw [← lintegral_map hmY (by dsimp [scDb, scRow]; fun_prop), hmap_db,
        lintegral_withDensity_eq_lintegral_mul _ hwDb_meas.ennreal_ofReal hmY]
      refine lintegral_congr fun Y => ?_
      change ENNReal.ofReal (wDb Y) * ENNReal.ofReal (g (scDb X, Y)) =
        ENNReal.ofReal (g (scDb X, Y) * wDb Y)
      rw [← ENNReal.ofReal_mul (hwDb_nn _), mul_comm]
    have hscDb_meas : Measurable scDb := by dsimp [scDb, scRow]; fun_prop
    dsimp only [scPair, Prod.map]
    simp_rw [hinner_step]
    have hm_sw1 : Measurable (Function.uncurry fun X Y : Database d 1 =>
        ENNReal.ofReal (g (scDb X, Y) * wDb Y)) := by
      change Measurable (fun p : DatabasePair d 1 => ENNReal.ofReal (g (scDb p.1, p.2) * wDb p.2))
      fun_prop
    rw [lintegral_lintegral_swap hm_sw1.aemeasurable]
    have houter_step : ∀ Y : Database d 1,
        (∫⁻ X, ENNReal.ofReal (g (scDb X, Y) * wDb Y) ∂(stdDatabaseMeasure d 1)) =
          ∫⁻ X, ENNReal.ofReal (g (X, Y) * wDb X * wDb Y) ∂(stdDatabaseMeasure d 1) := by
      intro Y
      have hmX : Measurable (fun X : Database d 1 => ENNReal.ofReal (g (X, Y) * wDb Y)) :=
        ((hg_meas.comp (measurable_id.prodMk measurable_const)).mul
          measurable_const).ennreal_ofReal
      rw [← lintegral_map hmX hscDb_meas, hmap_db,
        lintegral_withDensity_eq_lintegral_mul _ hwDb_meas.ennreal_ofReal hmX]
      refine lintegral_congr fun X => ?_
      change ENNReal.ofReal (wDb X) * ENNReal.ofReal (g (X, Y) * wDb Y) =
        ENNReal.ofReal (g (X, Y) * wDb X * wDb Y)
      rw [← ENNReal.ofReal_mul (hwDb_nn _)]
      congr 1; ring
    simp_rw [houter_step]
    have hm_sw2 : Measurable (Function.uncurry fun X Y : Database d 1 =>
        ENNReal.ofReal (g (X, Y) * wDb X * wDb Y)) := by
      change Measurable (fun p : DatabasePair d 1 =>
        ENNReal.ofReal (g (p.1, p.2) * wDb p.1 * wDb p.2))
      fun_prop
    rw [← lintegral_lintegral_swap hm_sw2.aemeasurable]
    symm
    exact lintegral_prod
      (fun q : DatabasePair d 1 => ENNReal.ofReal (g q * wDb q.1 * wDb q.2))
      hm_sw2.aemeasurable
  have hprod_eq : ∀ q : DatabasePair d 1,
      (1 - ρ ^ 2) ^ ((d : ℝ) / 2) * (g q * wDb q.1 * wDb q.2) =
        E.indicator (likelihoodRatio d 1 ρ 1) q := by
    intro q
    by_cases hq : q ∈ E
    · simp only [g, Set.indicator_of_mem hq, wDb]
      rw [likelihoodRatio_eq_exp d 1 hρ 1 q]
      simp only [Nat.mul_one, Fin.sum_univ_one, Equiv.Perm.coe_one, id_eq]
      have hrpow : (1 - ρ ^ 2) ^ ((d : ℝ) / 2) *
          ((1 - ρ ^ 2) ^ (-(d : ℝ) / 2) * (1 - ρ ^ 2) ^ (-(d : ℝ) / 2)) =
          (1 - ρ ^ 2) ^ (-(d : ℝ) / 2) := by
        rw [← mul_assoc, ← Real.rpow_add h1]
        have hsum : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
        rw [hsum, Real.rpow_zero, one_mul]
      calc (1 - ρ ^ 2) ^ ((d : ℝ) / 2) *
              (Real.exp (ρ * vecInner (q.1 0) (q.2 0) / (1 - ρ ^ 2)) *
                ((1 - ρ ^ 2) ^ (-(d : ℝ) / 2) *
                  Real.exp (-(ρ ^ 2 * vecNormSq (q.1 0) / (2 * (1 - ρ ^ 2))))) *
                ((1 - ρ ^ 2) ^ (-(d : ℝ) / 2) *
                  Real.exp (-(ρ ^ 2 * vecNormSq (q.2 0) / (2 * (1 - ρ ^ 2))))))
          = ((1 - ρ ^ 2) ^ ((d : ℝ) / 2) *
              ((1 - ρ ^ 2) ^ (-(d : ℝ) / 2) * (1 - ρ ^ 2) ^ (-(d : ℝ) / 2))) *
              (Real.exp (ρ * vecInner (q.1 0) (q.2 0) / (1 - ρ ^ 2)) *
                Real.exp (-(ρ ^ 2 * vecNormSq (q.1 0) / (2 * (1 - ρ ^ 2)))) *
                Real.exp (-(ρ ^ 2 * vecNormSq (q.2 0) / (2 * (1 - ρ ^ 2))))) := by ring
        _ = (1 - ρ ^ 2) ^ (-(d : ℝ) / 2) *
              Real.exp (-((ρ ^ 2 * (vecNormSq (q.1 0) + vecNormSq (q.2 0)) -
                2 * ρ * vecInner (q.1 0) (q.2 0)) / (2 * (1 - ρ ^ 2)))) := by
            rw [hrpow, ← Real.exp_add, ← Real.exp_add]
            congr 2; have h1ne : 1 - ρ ^ 2 ≠ 0 := h1.ne'; field_simp; ring
    · simp [g, hq]
  have hfin : (altMeasure d 1 ρ 1) E =
      ENNReal.ofReal ((1 - ρ ^ 2) ^ ((d : ℝ) / 2)) *
        ∫⁻ q, ENNReal.ofReal
          (E.indicator (fun p => Real.exp (ρ * vecInner (p.1 0) (p.2 0))) q)
          ∂(nullMeasure d 1) := by
    rw [altMeasure_eq_withDensity d 1 hρ 1, withDensity_apply _ hE_meas, ← lintegral_indicator
      hE_meas]
    have hind_ofReal : ∀ q,
        E.indicator (fun p => ENNReal.ofReal (likelihoodRatio d 1 ρ 1 p)) q =
          ENNReal.ofReal (E.indicator (likelihoodRatio d 1 ρ 1) q) := by
      intro q; by_cases hq : q ∈ E <;> simp [hq]
    simp_rw [hind_ofReal, ← hprod_eq,
      ENNReal.ofReal_mul (Real.rpow_nonneg h1.le _)]
    have hm_gw : Measurable (fun a : DatabasePair d 1 =>
        ENNReal.ofReal (g a * wDb a.1 * wDb a.2)) := by fun_prop
    rw [lintegral_const_mul _ hm_gw, ← hlint_prod]
    simp_rw [hg_comp]
  have h_on_E_le_one : ∀ q ∈ E, Real.exp (ρ * vecInner (q.1 0) (q.2 0)) ≤ 1 := by
    intro q hq
    refine Real.exp_le_one_iff.mpr ?_
    rcases lt_trichotomy ρ 0 with hlt | rfl | hgt
    · have hsign : Real.sign ρ = -1 := Real.sign_of_neg hlt
      have hv : 0 < vecInner (q.1 0) (q.2 0) := by
        have hq' : Real.sign ρ * vecInner (q.1 0) (q.2 0) < 0 := hq
        rw [hsign] at hq'; linarith
      nlinarith
    · simp
    · have hsign : Real.sign ρ = 1 := Real.sign_of_pos hgt
      have hv : vecInner (q.1 0) (q.2 0) < 0 := by
        have hq' : Real.sign ρ * vecInner (q.1 0) (q.2 0) < 0 := hq
        rw [hsign, one_mul] at hq'; exact hq'
      nlinarith
  have hint_ind : Integrable
      (E.indicator (fun p : DatabasePair d 1 => Real.exp (ρ * vecInner (p.1 0) (p.2 0))))
      (nullMeasure d 1) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun q => ?_)
    · exact ((Real.continuous_exp.measurable.comp
        (by simp only [vecInner_apply]; fun_prop)).indicator hE_meas).aestronglyMeasurable
    · by_cases hq : q ∈ E
      · simp only [Set.indicator_of_mem hq, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact h_on_E_le_one q hq
      · simp [hq]
  rw [Measure.real, hfin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg h1.le _),
    ← integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun q => Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) q)
      hint_ind.aestronglyMeasurable,
    integral_indicator hE_meas]

private lemma gaussianReal_singleton (x : ℝ) : gaussianReal 0 1 {x} = 0 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (MeasurableSet.singleton x),
    Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]

private lemma measure_vecInner_eq_zero_null (d : ℕ) (hd : 1 ≤ d) :
    (nullMeasure d 1) {q | vecInner (q.1 0) (q.2 0) = 0} = 0 := by
  let k0 : Fin d := ⟨0, hd⟩
  let Z : Set (DatabasePair d 1) := {q | vecInner (q.1 0) (q.2 0) = 0}
  have hZ_meas : MeasurableSet Z :=
    measurableSet_eq_fun (by simp only [vecInner_apply]; fun_prop) measurable_const
  let e1 := MeasurableEquiv.funUnique (Fin 1) (FeatureVec d)
  have hmp1 := MeasureTheory.measurePreserving_funUnique (stdGaussianRow d) (Fin 1)
  rw [nullMeasure_def, Measure.prod_apply hZ_meas]
  have hslice_zero : ∀ᵐ X ∂(stdDatabaseMeasure d 1),
      (stdDatabaseMeasure d 1) (Prod.mk X ⁻¹' Z) = 0 := by
    have hX_nonzero : ∀ᵐ X ∂(stdDatabaseMeasure d 1), X 0 k0 ≠ 0 := by
      simp_rw [ae_iff, not_not]
      have hpre : {X : Database d 1 | X 0 k0 = 0} = (fun X : Database d 1 => X 0 k0) ⁻¹' {0} :=
        rfl
      have hmap_k0 : (stdDatabaseMeasure d 1).map (fun X : Database d 1 => X 0 k0) =
          gaussianReal 0 1 := by
        have hcomp : (fun X : Database d 1 => X 0 k0) = Function.eval k0 ∘ e1 := rfl
        rw [hcomp, ← Measure.map_map (measurable_pi_apply k0) e1.measurable,
          stdDatabaseMeasure_def,
          show Measure.map e1 (Measure.pi fun _ => stdGaussianRow d) = stdGaussianRow d
            from hmp1.map_eq,
          stdGaussianRow_def,
          (MeasureTheory.measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) k0).map_eq]
      rw [hpre, ← Measure.map_apply (by fun_prop) (MeasurableSet.singleton 0), hmap_k0]
      exact gaussianReal_singleton 0
    filter_upwards [hX_nonzero] with X hX0
    have hpre_e1 : (stdDatabaseMeasure d 1) (Prod.mk X ⁻¹' Z) =
        (stdGaussianRow d) {v : FeatureVec d | vecInner (X 0) v = 0} := by
      rw [stdDatabaseMeasure_def]
      have hm_map : (stdGaussianRow d).map e1.symm = Measure.pi fun _ : Fin 1 => stdGaussianRow d :=
        hmp1.symm.map_eq
      rw [← hm_map, Measure.map_apply e1.symm.measurable (hZ_meas.preimage measurable_prodMk_left)]
      rfl
    rw [hpre_e1, stdGaussianRow_def]
    let eSub := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (· = k0)
    have hmpSub := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin d => (gaussianReal 0 1 : Measure ℝ)) (· = k0)
    have hs_meas : MeasurableSet {v : FeatureVec d | vecInner (X 0) v = 0} := by
      have hm : Measurable (fun v : FeatureVec d => vecInner (X 0) v) := by
        change Measurable (fun v : FeatureVec d => ∑ k : Fin d, X 0 k * v k); fun_prop
      exact measurableSet_eq_fun hm measurable_const
    rw [← hmpSub.symm.map_eq, Measure.map_apply eSub.symm.measurable hs_meas,
      Measure.prod_apply_symm (hs_meas.preimage eSub.symm.measurable)]
    refine (lintegral_congr_ae (.of_forall fun rest => ?_)).trans lintegral_zero
    let C : ℝ := ∑ k ∈ Finset.univ.erase k0, X 0 k *
      (eSub.symm (fun _ => 0, rest)) k
    have hsingle : (fun a : {k : Fin d // k = k0} → ℝ => eSub.symm (a, rest)) ⁻¹'
        {v : FeatureVec d | vecInner (X 0) v = 0} =
        (fun a : {k : Fin d // k = k0} → ℝ => a ⟨k0, rfl⟩) ⁻¹' ({-C / X 0 k0} : Set ℝ) := by
      ext a
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      rw [vecInner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
      have hk0_val : eSub.symm (a, rest) k0 = a ⟨k0, rfl⟩ := by
        simp [eSub, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
      have hrest_val : ∑ k ∈ Finset.univ.erase k0, X 0 k * eSub.symm (a, rest) k = C := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k ≠ k0 := (Finset.mem_erase.mp hk).1
        simp [eSub, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hne]
      rw [hk0_val, hrest_val]
      constructor
      · intro h; rw [eq_div_iff hX0]; linarith
      · intro h; have := (eq_div_iff hX0).mp h; linarith
    have hsub_eq : (fun x : {x : Fin d // x = k0} → ℝ => (x, rest)) ⁻¹'
        (eSub.symm ⁻¹' {v : FeatureVec d | vecInner (X 0) v = 0}) =
        (fun a : {x : Fin d // x = k0} → ℝ => a ⟨k0, rfl⟩) ⁻¹' ({-C / X 0 k0} : Set ℝ) :=
      hsingle
    rw [hsub_eq, ← Measure.map_apply (measurable_pi_apply (⟨k0, rfl⟩ : {x : Fin d // x = k0}))
      (MeasurableSet.singleton _)]
    have hmp_ev := (@MeasureTheory.measurePreserving_eval {x : Fin d // x = k0} (fun _ => ℝ)
      (Subtype.fintype fun x => x = k0) _ (fun _ => (gaussianReal 0 1 : Measure ℝ)) _
      ⟨k0, rfl⟩).map_eq
    rw [hmp_ev]
    exact gaussianReal_singleton _
  rw [lintegral_congr_ae hslice_zero, lintegral_zero]

private lemma integral_sq_vecInner_null (d : ℕ) :
    ∫ q : DatabasePair d 1, vecInner (q.1 0) (q.2 0) ^ 2 ∂(nullMeasure d 1) = d := by
  let μ1 : Measure ℝ := gaussianReal 0 1
  have hmean : ∫ x : ℝ, x ∂μ1 = 0 := by simp [μ1]
  have hsq1 : ∫ x : ℝ, x ^ 2 ∂μ1 = 1 := by
    have hv : Var[id; μ1] = 1 := by simp [μ1, variance_id_gaussianReal]
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simpa [hmean] using hv
  have hint1 : Integrable (fun x : ℝ => x) μ1 :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hint2 : Integrable (fun x : ℝ => x ^ 2) μ1 := by
    simpa using (memLp_id_gaussianReal 2).integrable_sq
  have hrow_int1 : ∀ k : Fin d, Integrable (fun u : FeatureVec d => u k) (stdGaussianRow d) :=
    fun k => by
      rw [stdGaussianRow_def]
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin d => μ1) k)
        |>.integrable_comp_of_integrable hint1
  have hrow_int2 : ∀ k : Fin d, Integrable (fun u : FeatureVec d => u k ^ 2) (stdGaussianRow d) :=
    fun k => by
      rw [stdGaussianRow_def]
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin d => μ1) k)
        |>.integrable_comp_of_integrable hint2
  have hrow_mean : ∀ k : Fin d, ∫ u : FeatureVec d, u k ∂(stdGaussianRow d) = 0 := fun k => by
    rw [stdGaussianRow_def]
    have hmap := (MeasureTheory.measurePreserving_eval (fun _ : Fin d => μ1) k).map_eq
    have heq := integral_map (measurable_pi_apply k).aemeasurable (f := id)
      (by rw [hmap]; exact measurable_id.aestronglyMeasurable)
    rw [hmap] at heq
    exact heq.symm.trans hmean
  have hrow_sq : ∀ k : Fin d, ∫ u : FeatureVec d, u k ^ 2 ∂(stdGaussianRow d) = 1 := fun k => by
    rw [stdGaussianRow_def]
    have hmap := (MeasureTheory.measurePreserving_eval (fun _ : Fin d => μ1) k).map_eq
    have heq := integral_map (measurable_pi_apply k).aemeasurable (f := fun x : ℝ => x ^ 2)
      (by rw [hmap]; exact ((measurable_id (α := ℝ)).pow_const 2).aestronglyMeasurable)
    rw [hmap] at heq
    exact heq.symm.trans hsq1
  have hindep_coord : Pairwise fun k l : Fin d =>
      IndepFun (fun u : FeatureVec d => u k) (fun u : FeatureVec d => u l) (stdGaussianRow d) := by
    intro k l hkl
    rw [stdGaussianRow_def]
    exact (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin d => μ1)
      (X := fun _ (x : ℝ) => x) (fun _ => measurable_id.aemeasurable)).indepFun hkl
  have hrow_prod_int : ∀ k l : Fin d,
      Integrable (fun u : FeatureVec d => u k * u l) (stdGaussianRow d) := fun k l => by
    by_cases hkl : k = l
    · subst hkl; simpa only [← sq] using hrow_int2 k
    · exact (hindep_coord hkl).integrable_mul (hrow_int1 k) (hrow_int1 l)
  have hrow_prod_val : ∀ k l : Fin d,
      ∫ u : FeatureVec d, u k * u l ∂(stdGaussianRow d) = if k = l then 1 else 0 := fun k l => by
    by_cases hkl : k = l
    · subst hkl; simp only [ite_true, ← sq, hrow_sq k]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hkl]
      rw [(hindep_coord hkl).integral_fun_mul_eq_mul_integral
        (hrow_int1 k).aestronglyMeasurable (hrow_int1 l).aestronglyMeasurable,
        hrow_mean k, hrow_mean l, mul_zero]
  have hmp1 := MeasureTheory.measurePreserving_funUnique (stdGaussianRow d) (Fin 1)
  have hdb_eq : ∀ f : FeatureVec d → ℝ,
      ∫ X : Database d 1, f (X 0) ∂(stdDatabaseMeasure d 1) = ∫ u, f u ∂(stdGaussianRow d) :=
    fun f => by
      rw [stdDatabaseMeasure_def]
      exact hmp1.integral_comp' (g := f)
  have hdb_int : ∀ f : FeatureVec d → ℝ, Integrable f (stdGaussianRow d) →
      Integrable (fun X : Database d 1 => f (X 0)) (stdDatabaseMeasure d 1) := fun f hf => by
    rw [stdDatabaseMeasure_def]
    exact hmp1.integrable_comp_of_integrable hf
  have hint_prod : ∀ k l : Fin d,
      Integrable (fun q : DatabasePair d 1 => (q.1 0 k * q.1 0 l) * (q.2 0 k * q.2 0 l))
        (nullMeasure d 1) := fun k l => by
    rw [nullMeasure_def]
    exact (hdb_int _ (hrow_prod_int k l)).mul_prod (hdb_int _ (hrow_prod_int k l))
  have hexpand : ∀ q : DatabasePair d 1,
      vecInner (q.1 0) (q.2 0) ^ 2 =
        ∑ k : Fin d, ∑ l : Fin d, (q.1 0 k * q.1 0 l) * (q.2 0 k * q.2 0 l) := fun q => by
    rw [vecInner_apply, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun k _ =>
    integrable_finsetSum Finset.univ fun l _ => hint_prod k l]
  have hinner_sum : ∀ k : Fin d,
      (∫ q : DatabasePair d 1, ∑ l : Fin d, (q.1 0 k * q.1 0 l) * (q.2 0 k * q.2 0 l)
        ∂(nullMeasure d 1)) = 1 := fun k => by
    rw [integral_finsetSum Finset.univ fun l _ => hint_prod k l]
    have hterm : ∀ l : Fin d,
        (∫ q : DatabasePair d 1, (q.1 0 k * q.1 0 l) * (q.2 0 k * q.2 0 l)
          ∂(nullMeasure d 1)) = if k = l then 1 else 0 := fun l => by
      rw [nullMeasure_def, integral_prod_mul (f := fun X : Database d 1 => X 0 k * X 0 l)
        (g := fun Y : Database d 1 => Y 0 k * Y 0 l),
        hdb_eq (fun u => u k * u l), hrow_prod_val k l]
      split_ifs <;> norm_num
    simp_rw [hterm]
    simp
  simp_rw [hinner_sum]
  simp

private lemma measurePreserving_neg_fst_null (d : ℕ) :
    MeasurePreserving (fun q : DatabasePair d 1 => (-q.1, q.2))
      (nullMeasure d 1) (nullMeasure d 1) := by
  have h1d : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨measurable_neg, ?_⟩
    rw [gaussianReal_map_neg, neg_zero]
  have hrow : MeasurePreserving (fun u : FeatureVec d => -u)
      (stdGaussianRow d) (stdGaussianRow d) := by
    rw [stdGaussianRow_def]
    exact MeasureTheory.measurePreserving_pi (fun _ : Fin d => gaussianReal 0 1)
      (fun _ : Fin d => gaussianReal 0 1) (fun _ => h1d)
  have hdb : MeasurePreserving (fun X : Database d 1 => -X)
      (stdDatabaseMeasure d 1) (stdDatabaseMeasure d 1) := by
    rw [stdDatabaseMeasure_def]
    exact MeasureTheory.measurePreserving_pi (fun _ : Fin 1 => stdGaussianRow d)
      (fun _ : Fin 1 => stdGaussianRow d) (fun _ => hrow)
  rw [nullMeasure_def]
  exact hdb.prod (MeasurePreserving.id _)

private lemma measureReal_vecInner_neg_half (d : ℕ) (hd : 1 ≤ d) :
    (nullMeasure d 1).real {q : DatabasePair d 1 | vecInner (q.1 0) (q.2 0) < 0} = 1 / 2 := by
  let flip : DatabasePair d 1 → DatabasePair d 1 := fun q => (-q.1, q.2)
  have hflip_mp := measurePreserving_neg_fst_null d
  let A : Set (DatabasePair d 1) := {q | vecInner (q.1 0) (q.2 0) < 0}
  let B : Set (DatabasePair d 1) := {q | 0 < vecInner (q.1 0) (q.2 0)}
  let Z : Set (DatabasePair d 1) := {q | vecInner (q.1 0) (q.2 0) = 0}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt (by simp only [vecInner_apply]; fun_prop) measurable_const
  have hB_meas : MeasurableSet B :=
    measurableSet_lt measurable_const (by simp only [vecInner_apply]; fun_prop)
  have hZ_meas : MeasurableSet Z :=
    measurableSet_eq_fun (by simp only [vecInner_apply]; fun_prop) measurable_const
  have hpre : flip ⁻¹' A = B := by
    ext q
    have hneg : vecInner (-q.1 0) (q.2 0) = -vecInner (q.1 0) (q.2 0) := by
      simp only [vecInner_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    simp only [A, B, flip, Set.mem_preimage, Set.mem_ofPred_eq, Pi.neg_apply, hneg, neg_lt_zero]
  have hAB : (nullMeasure d 1).real A = (nullMeasure d 1).real B := by
    rw [Measure.real, Measure.real, ← hflip_mp.measure_preimage hA_meas.nullMeasurableSet, hpre]
  have hZ0 : (nullMeasure d 1).real Z = 0 := by
    rw [Measure.real, measure_vecInner_eq_zero_null d hd, ENNReal.toReal_zero]
  have huniv : A ∪ (B ∪ Z) = Set.univ := by
    ext q; simp only [A, B, Z, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_trichotomy (vecInner (q.1 0) (q.2 0)) 0 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hdisjABZ : Disjoint A (B ∪ Z) := Set.disjoint_left.mpr fun q hA hBZ => by
    rcases hBZ with hB | hZ
    · have : vecInner (q.1 0) (q.2 0) < 0 := hA
      have : 0 < vecInner (q.1 0) (q.2 0) := hB
      linarith
    · have : vecInner (q.1 0) (q.2 0) < 0 := hA
      have : vecInner (q.1 0) (q.2 0) = 0 := hZ
      linarith
  have hdisjBZ : Disjoint B Z := Set.disjoint_left.mpr fun q hB hZ => by
    have : 0 < vecInner (q.1 0) (q.2 0) := hB
    have : vecInner (q.1 0) (q.2 0) = 0 := hZ
    linarith
  have hsum := MeasureTheory.measureReal_union (μ := nullMeasure d 1) hdisjABZ
    (hB_meas.union hZ_meas) (measure_ne_top _ _) (measure_ne_top _ _)
  rw [huniv, probReal_univ, MeasureTheory.measureReal_union (μ := nullMeasure d 1) hdisjBZ
    hZ_meas (measure_ne_top _ _) (measure_ne_top _ _), hZ0, add_zero, ← hAB] at hsum
  linarith

/-- Lower bound on the single-pair swap probability:
`(1 - ρ ^ 2) ^ (d / 2) * ((1 / 4) * exp (-2 * |ρ| * √d)) ≤ q`. -/
theorem single_swap_prob_ge (d : ℕ) (hd : 1 ≤ d) {ρ : ℝ} (hρ_ne : ρ ≠ 0)
    (hρ : |ρ| < 1) :
    (1 - ρ ^ 2) ^ ((d : ℝ) / 2) * ((1 / 4 : ℝ) * Real.exp (-2 * |ρ| * Real.sqrt d)) ≤
      (altMeasure d 1 ρ 1).real
        {q : DatabasePair d 1 | Real.sign ρ * vecInner (q.1 0) (q.2 0) < 0} := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  let E : Set (DatabasePair d 1) := {q | Real.sign ρ * vecInner (q.1 0) (q.2 0) < 0}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt (measurable_const.mul (by simp only [vecInner_apply]; fun_prop))
      measurable_const
  let F : Set (DatabasePair d 1) :=
    E ∩ {q | -2 * Real.sqrt d ≤ Real.sign ρ * vecInner (q.1 0) (q.2 0)}
  have hF_meas : MeasurableSet F :=
    hE_meas.inter (measurableSet_le measurable_const
      (measurable_const.mul (by simp only [vecInner_apply]; fun_prop)))
  have hF_sub : F ⊆ E := Set.inter_subset_left
  have hint_exp : IntegrableOn
      (fun q : DatabasePair d 1 => Real.exp (ρ * vecInner (q.1 0) (q.2 0))) E
      (nullMeasure d 1) := by
    have hm : Measurable (fun q : DatabasePair d 1 => Real.exp (ρ * vecInner (q.1 0) (q.2 0))) :=
      Real.continuous_exp.measurable.comp (by simp only [vecInner_apply]; fun_prop)
    refine (integrableOn_const (C := (1 : ℝ)) (measure_ne_top (nullMeasure d 1) E)).mono'
      hm.aestronglyMeasurable ?_
    refine (ae_restrict_mem hE_meas).mono fun q hq => ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    rcases lt_trichotomy ρ 0 with hlt | rfl | hgt
    · have hsign : Real.sign ρ = -1 := Real.sign_of_neg hlt
      have hv : 0 < vecInner (q.1 0) (q.2 0) := by
        have hq' : Real.sign ρ * vecInner (q.1 0) (q.2 0) < 0 := hq
        rw [hsign] at hq'; linarith
      nlinarith
    · exact absurd rfl hρ_ne
    · have hsign : Real.sign ρ = 1 := Real.sign_of_pos hgt
      have hv : vecInner (q.1 0) (q.2 0) < 0 := by
        have hq' : Real.sign ρ * vecInner (q.1 0) (q.2 0) < 0 := hq
        rw [hsign, one_mul] at hq'; exact hq'
      nlinarith
  have h_lb_on_F : ∀ q ∈ F,
      Real.exp (-2 * |ρ| * Real.sqrt d) ≤ Real.exp (ρ * vecInner (q.1 0) (q.2 0)) := by
    intro q ⟨_, hqBd⟩
    refine Real.exp_le_exp.mpr ?_
    have hsign_eq : ρ * vecInner (q.1 0) (q.2 0) =
        |ρ| * (Real.sign ρ * vecInner (q.1 0) (q.2 0)) := by
      rcases lt_trichotomy ρ 0 with hlt | rfl | hgt
      · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; ring
      · exact absurd rfl hρ_ne
      · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; ring
    rw [hsign_eq]
    have hmul := mul_le_mul_of_nonneg_left hqBd (abs_nonneg ρ)
    linarith
  have hint_F :
      (nullMeasure d 1).real F * Real.exp (-2 * |ρ| * Real.sqrt d) ≤
        ∫ q in E, Real.exp (ρ * vecInner (q.1 0) (q.2 0)) ∂(nullMeasure d 1) := by
    calc (nullMeasure d 1).real F * Real.exp (-2 * |ρ| * Real.sqrt d)
        = ∫ _ in F, Real.exp (-2 * |ρ| * Real.sqrt d) ∂(nullMeasure d 1) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ q in F, Real.exp (ρ * vecInner (q.1 0) (q.2 0)) ∂(nullMeasure d 1) :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            (hint_exp.mono_set hF_sub) hF_meas h_lb_on_F
      _ ≤ ∫ q in E, Real.exp (ρ * vecInner (q.1 0) (q.2 0)) ∂(nullMeasure d 1) :=
          setIntegral_mono_set hint_exp (.of_forall fun _ => Real.exp_nonneg _)
            hF_sub.eventuallySubset
  have hP_E : (nullMeasure d 1).real E = 1 / 2 := by
    rcases lt_trichotomy ρ 0 with hlt | rfl | hgt
    · have hsign : Real.sign ρ = -1 := Real.sign_of_neg hlt
      have hpre : E = {q : DatabasePair d 1 | 0 < vecInner (q.1 0) (q.2 0)} := by
        ext q; simp only [E, Set.mem_ofPred_eq, hsign]; constructor <;> intro h <;> linarith
      have hflip_mp := measurePreserving_neg_fst_null d
      have hmeasA : MeasurableSet {q : DatabasePair d 1 | vecInner (q.1 0) (q.2 0) < 0} :=
        measurableSet_lt (by simp only [vecInner_apply]; fun_prop) measurable_const
      have hpreA : (fun q : DatabasePair d 1 => (-q.1, q.2)) ⁻¹'
          {q : DatabasePair d 1 | vecInner (q.1 0) (q.2 0) < 0} = E := by
        ext q
        have hneg : vecInner (-q.1 0) (q.2 0) = -vecInner (q.1 0) (q.2 0) := by
          simp only [vecInner_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
        simp only [hpre, Set.mem_preimage, Set.mem_ofPred_eq, Pi.neg_apply, hneg, neg_lt_zero]
      rw [← hpreA, Measure.real, hflip_mp.measure_preimage hmeasA.nullMeasurableSet,
        ← Measure.real]
      exact measureReal_vecInner_neg_half d hd
    · exact absurd rfl hρ_ne
    · have hsign : Real.sign ρ = 1 := Real.sign_of_pos hgt
      have hpre : E = {q : DatabasePair d 1 | vecInner (q.1 0) (q.2 0) < 0} := by
        ext q; simp only [E, Set.mem_ofPred_eq, hsign, one_mul]
      rw [hpre]
      exact measureReal_vecInner_neg_half d hd
  let G : Set (DatabasePair d 1) :=
    {q | 4 * (d : ℝ) ≤ (Real.sign ρ * vecInner (q.1 0) (q.2 0)) ^ 2}
  have hsign_sq : Real.sign ρ ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hρ_ne with hlt | hgt
    · rw [Real.sign_of_neg hlt]; norm_num
    · rw [Real.sign_of_pos hgt]; norm_num
  have hint_sq : Integrable (fun q : DatabasePair d 1 =>
      (Real.sign ρ * vecInner (q.1 0) (q.2 0)) ^ 2) (nullMeasure d 1) := by
    have heq : (fun q : DatabasePair d 1 => (Real.sign ρ * vecInner (q.1 0) (q.2 0)) ^ 2) =
        fun q => vecInner (q.1 0) (q.2 0) ^ 2 := by
      ext q; rw [mul_pow, hsign_sq, one_mul]
    rw [heq]
    have hμ1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal 2).integrable_sq
    have hμ0 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    have hrow1 : ∀ k : Fin d, Integrable (fun u : FeatureVec d => u k) (stdGaussianRow d) :=
      fun k => by
        rw [stdGaussianRow_def]
        exact (MeasureTheory.measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) k)
          |>.integrable_comp_of_integrable hμ0
    have hrow2 : ∀ k : Fin d,
        Integrable (fun u : FeatureVec d => u k ^ 2) (stdGaussianRow d) := fun k => by
      rw [stdGaussianRow_def]
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) k)
        |>.integrable_comp_of_integrable hμ1
    have hindep : Pairwise fun k l : Fin d =>
        IndepFun (fun u : FeatureVec d => u k) (fun u : FeatureVec d => u l)
          (stdGaussianRow d) := by
      intro k l hkl
      rw [stdGaussianRow_def]
      exact (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin d => gaussianReal 0 1)
        (X := fun _ (x : ℝ) => x) (fun _ => measurable_id.aemeasurable)).indepFun hkl
    have hmp1 := MeasureTheory.measurePreserving_funUnique (stdGaussianRow d) (Fin 1)
    have hdb : ∀ k l : Fin d,
        Integrable (fun X : Database d 1 => X 0 k * X 0 l) (stdDatabaseMeasure d 1) :=
      fun k l => by
        rw [stdDatabaseMeasure_def]
        have hrow_kl : Integrable (fun u : FeatureVec d => u k * u l) (stdGaussianRow d) := by
          by_cases hkl : k = l
          · subst hkl; simpa only [← sq] using hrow2 k
          · exact (hindep hkl).integrable_mul (hrow1 k) (hrow1 l)
        exact hmp1.integrable_comp_of_integrable (g := fun u => u k * u l) hrow_kl
    have hexp : (fun q : DatabasePair d 1 => vecInner (q.1 0) (q.2 0) ^ 2) =
        fun q => ∑ k : Fin d, ∑ l : Fin d, (q.1 0 k * q.1 0 l) * (q.2 0 k * q.2 0 l) := by
      ext q; rw [vecInner_apply, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hexp]
    refine integrable_finsetSum Finset.univ fun k _ =>
      integrable_finsetSum Finset.univ fun l _ => ?_
    rw [nullMeasure_def]
    exact (hdb k l).mul_prod (hdb k l)
  have hP_G : (nullMeasure d 1).real G ≤ 1 / 4 := by
    have hd_pos : (0 : ℝ) < 4 * (d : ℝ) := by positivity
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := nullMeasure d 1)
      (.of_forall fun _ => sq_nonneg _) hint_sq (4 * (d : ℝ))
    have hval : ∫ q : DatabasePair d 1,
        (Real.sign ρ * vecInner (q.1 0) (q.2 0)) ^ 2 ∂(nullMeasure d 1) = d := by
      have heq : (fun q : DatabasePair d 1 => (Real.sign ρ * vecInner (q.1 0) (q.2 0)) ^ 2) =
          fun q => vecInner (q.1 0) (q.2 0) ^ 2 := by
        ext q; rw [mul_pow, hsign_sq, one_mul]
      rw [heq, integral_sq_vecInner_null d]
    have heqG : {q : DatabasePair d 1 | 4 * (d : ℝ) ≤
        (Real.sign ρ * vecInner (q.1 0) (q.2 0)) ^ 2} = G := rfl
    rw [heqG, hval] at hmarkov
    have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    nlinarith
  have hE_sub : E ⊆ F ∪ G := by
    intro q hqE
    by_cases hbd : -2 * Real.sqrt d ≤ Real.sign ρ * vecInner (q.1 0) (q.2 0)
    · exact Or.inl ⟨hqE, hbd⟩
    · refine Or.inr ?_
      have hlt : Real.sign ρ * vecInner (q.1 0) (q.2 0) < -2 * Real.sqrt d := lt_of_not_ge hbd
      have hgt : 2 * Real.sqrt d < -(Real.sign ρ * vecInner (q.1 0) (q.2 0)) := by linarith
      have hsq_gt : (2 * Real.sqrt d) ^ 2 < (-(Real.sign ρ * vecInner (q.1 0) (q.2 0))) ^ 2 :=
        sq_lt_sq' (by have := Real.sqrt_nonneg d; linarith) hgt
      rw [neg_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hsq_gt
      change 4 * (d : ℝ) ≤ (Real.sign ρ * vecInner (q.1 0) (q.2 0)) ^ 2
      linarith
  have hP_F : 1 / 4 ≤ (nullMeasure d 1).real F := by
    have hunion := (measureReal_mono hE_sub (measure_ne_top (nullMeasure d 1) _)).trans
      (measureReal_union_le F G)
    linarith
  rw [single_swap_prob_eq_scaled_integral d hρ]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hP_F (Real.exp_nonneg _)).trans hint_F)
    (Real.rpow_nonneg h1.le _)

end SwapLowerBound

end Papers.arxiv_2206_12011

end
