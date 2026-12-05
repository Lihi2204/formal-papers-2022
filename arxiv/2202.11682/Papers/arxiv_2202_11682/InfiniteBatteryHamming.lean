module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omur Ozel, Aylin Yener, Sennur Ulukus,
"State Amplification and Masking While Timely Updating", arXiv:2202.11682 (v1),
https://arxiv.org/abs/2202.11682. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.InformationTheory.Entropy.DiscreteBits
public import PaperLib.InformationTheory.Entropy.Finite.BinaryEntropy
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2202_11682.Model

import Papers.arxiv_2202_11682.RenewalAoI

/-!
# Hamming-Weight Typicality for i.i.d. Bernoulli Energy Arrivals

Definition of `hammingTypicalSet`, Hoeffding tail bound
(`toOuterMeasure_compl_hammingTypicalSet_le`), and binary-entropy cardinality upper bound
(`exists_hammingTypicalSet_card_le`) used to compress energy-arrival blocks for state amplification.
All theorems are proved under standard Lean axioms only.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2202_11682

section HammingTypicality

/-- Hamming-weight typical set of length-`k` binary vectors around mean `q`. -/
def hammingTypicalSet (k : ℕ) (q γ : ℝ) : Finset (Fin k → Bool) :=
  Finset.univ.filter fun u ↦
    |(∑ i : Fin k, if u i then (1 : ℝ) else 0) - (k : ℝ) * q| ≤ γ * (k : ℝ)

/-- Hoeffding tail bound for `hammingTypicalSet`: atypicality probability is
`≤ 2 exp(-2 γ^2 k)`. -/
lemma toOuterMeasure_compl_hammingTypicalSet_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    ((PMF.pi (fun _ : Fin k ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
      (hammingTypicalSet k q γ : Set (Fin k → Bool))ᶜ).toReal ≤
      2 * Real.exp (-2 * γ ^ 2 * (k : ℝ)) := by
  let μk := (PMF.pi (fun _ : Fin k ↦ InformationTheory.bernoulliPMF q)).toMeasure
  have hpi : ((PMF.pi (fun _ : Fin k ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
      (hammingTypicalSet k q γ : Set (Fin k → Bool))ᶜ).toReal =
      (μk (hammingTypicalSet k q γ : Set (Fin k → Bool))ᶜ).toReal := by
    rw [show μk _ = _ from PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete]
  rw [hpi]
  have hmap := map_energySeqMeasure_fin q k
  have hmeas_proj : Measurable (fun (ω : ℕ → Bool) (i : Fin k) ↦ ω i.1) :=
    Measurable.of_eval fun i : Fin k ↦ measurable_pi_apply i.1
  have hle_m : μk (hammingTypicalSet k q γ : Set (Fin k → Bool))ᶜ ≤
      ENNReal.ofReal (2 * Real.exp (-2 * γ ^ 2 * (k : ℝ))) := by
    dsimp only [μk]
    rw [← hmap, Measure.map_apply hmeas_proj MeasurableSet.of_discrete]
    have hsub : (fun (ω : ℕ → Bool) (i : Fin k) ↦ ω i.1) ⁻¹'
        (hammingTypicalSet k q γ : Set (Fin k → Bool))ᶜ ⊆
        {ω : ℕ → Bool | γ * (k : ℝ) ≤ |∑ i ∈ Finset.range k, energyRV i ω - (k : ℝ) * q|} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, hammingTypicalSet,
        Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hω
      simp only [Set.mem_ofPred_eq]
      have hsum_eq : ∑ i ∈ Finset.range k, energyRV i ω =
          ∑ i : Fin k, if ω i.1 then (1 : ℝ) else 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ if ω j then (1 : ℝ) else 0)]
        exact Finset.sum_congr rfl fun j _ ↦ energyRV_apply j ω
      rw [hsum_eq]; exact hω.le
    calc energySeqMeasure q ((fun (ω : ℕ → Bool) (i : Fin k) ↦ ω i.1) ⁻¹'
            (hammingTypicalSet k q γ : Set (Fin k → Bool))ᶜ)
        ≤ energySeqMeasure q {ω | γ * (k : ℝ) ≤
            |∑ i ∈ Finset.range k, energyRV i ω - (k : ℝ) * q|} := measure_mono hsub
      _ ≤ ENNReal.ofReal (2 * Real.exp (-2 * (γ * (k : ℝ)) ^ 2 / (k : ℝ))) :=
          measure_abs_sum_energyRV_ge_le hq0 hq1 k (by positivity)
      _ ≤ ENNReal.ofReal (2 * Real.exp (-2 * γ ^ 2 * (k : ℝ))) := by
          apply ENNReal.ofReal_le_ofReal
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp
          · have hkp : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
            have heq : -2 * (γ * (k : ℝ)) ^ 2 / (k : ℝ) = -2 * γ ^ 2 * (k : ℝ) := by
              field_simp [hkp.ne']
            rw [heq]
  have htr := (ENNReal.toReal_le_toReal (measure_ne_top μk _) ENNReal.ofReal_ne_top).mpr hle_m
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr

/-- Cardinality of binary vectors of length `k` with Hamming weight `≤ m` equals
`∑ j ∈ Finset.range (m + 1), k.choose j`. -/
private lemma card_filter_hammingWeight_le (k m : ℕ) :
    (Finset.univ.filter fun u : Fin k → Bool ↦
      (∑ i : Fin k, if u i then 1 else 0) ≤ m).card =
      ∑ j ∈ Finset.range (m + 1), k.choose j := by
  let w : (Fin k → Bool) → ℕ := fun u ↦ ∑ i : Fin k, if u i then 1 else 0
  have hpart : (Finset.univ.filter fun u : Fin k → Bool ↦ w u ≤ m) =
      (Finset.range (m + 1)).biUnion fun j ↦ Finset.univ.filter fun u : Fin k → Bool ↦ w u = j := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    exact ⟨fun h ↦ ⟨w u, by omega, rfl⟩, fun ⟨j, hj, heq⟩ ↦ by omega⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbij : (Finset.univ.filter fun u : Fin k → Bool ↦ w u = j).card =
        (Finset.powersetCard j (Finset.univ : Finset (Fin k))).card := by
      refine Finset.card_bij (fun u _ ↦ Finset.univ.filter fun i : Fin k ↦ u i = true) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        have hw : w u = j := (Finset.mem_filter.mp hu).2
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]; exact hw
      · intro u₁ _ u₂ _ heq
        funext i
        have hmem : i ∈ Finset.univ.filter (fun x : Fin k ↦ u₁ x = true) ↔
            i ∈ Finset.univ.filter (fun x : Fin k ↦ u₂ x = true) := by rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases h1 : u₁ i <;> cases h2 : u₂ i <;> simp_all
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        refine ⟨fun i ↦ decide (i ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only [w]
          rw [← hs.2, Finset.card_eq_sum_ones]
          have : (∑ i : Fin k, if decide (i ∈ s) = true then 1 else 0) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ∈ s), 1 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ by by_cases h : i ∈ s <;> simp [h]
          rw [this]; congr 1; ext i; simp
        · ext i; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
    have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
    exact hne (e1.symm.trans e2)

/-- Existence of a Hamming-weight tolerance `γ > 0` for any `q ∈ (0, 1)` and `η > 0` such that
`|hammingTypicalSet k q γ| ≤ 2^(k * (H_b(q) + η))` for all `k ≥ 1`. -/
lemma exists_hammingTypicalSet_card_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ γ > 0, ∀ k : ℕ, 1 ≤ k →
      ((hammingTypicalSet k q γ).card : ℝ) ≤
        (2 : ℝ) ^ ((k : ℝ) * (InformationTheory.realBinaryEntropyBits q + η)) := by
  rcases lt_trichotomy q (1 / 2) with hlt | rfl | hgt
  · -- Case `0 < q < 1 / 2`: pick `γ > 0` with `q + γ ≤ 1 / 2` and `H_b(q + γ) ≤ H_b(q) + η`.
    have hcont := (InformationTheory.continuous_realBinaryEntropyBits.continuousAt (x := q))
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont η hη
    let γ : ℝ := min ((1 / 2 - q) / 2) (δ / 2)
    have hγ_pos : 0 < γ := by positivity
    have hqγ_le : q + γ ≤ 1 / 2 := by have : γ ≤ (1 / 2 - q) / 2 := min_le_left _ _; linarith
    have hHb_le : InformationTheory.realBinaryEntropyBits (q + γ) ≤
        InformationTheory.realBinaryEntropyBits q + η := by
      have hdist : dist (q + γ) q < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hγ_pos]
        have : γ ≤ δ / 2 := min_le_right _ _; linarith
      have := hδ hdist
      rw [Real.dist_eq] at this
      linarith [(abs_le.mp this.le).2]
    refine ⟨γ, hγ_pos, fun k hk ↦ ?_⟩
    let m : ℕ := Nat.floor ((q + γ) * (k : ℝ))
    have hm_le_real : (m : ℝ) ≤ (q + γ) * (k : ℝ) := Nat.floor_le (by positivity)
    have h2m : 2 * m ≤ k := by
      have h1 : (2 * (m : ℝ)) ≤ (k : ℝ) := by nlinarith
      exact_mod_cast h1
    have hsub : hammingTypicalSet k q γ ⊆
        Finset.univ.filter fun u : Fin k → Bool ↦ (∑ i : Fin k, if u i then 1 else 0) ≤ m := by
      intro u hu
      have hmem := (Finset.mem_filter.mp hu).2
      have hle_r : ((∑ i : Fin k, if u i then 1 else 0 : ℕ) : ℝ) ≤ (q + γ) * (k : ℝ) := by
        have hcast : ((∑ i : Fin k, if u i then 1 else 0 : ℕ) : ℝ) =
            ∑ i : Fin k, if u i then (1 : ℝ) else 0 := by
          rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ by cases u i <;> simp
        rw [hcast]; linarith [(abs_le.mp hmem).2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_floor hle_r⟩
    have hcard : ((hammingTypicalSet k q γ).card : ℝ) ≤
        ∑ j ∈ Finset.range (m + 1), (k.choose j : ℝ) := by
      have h1 : (hammingTypicalSet k q γ).card ≤ ∑ j ∈ Finset.range (m + 1), k.choose j :=
        (Finset.card_le_card hsub).trans (card_filter_hammingWeight_le k m).le
      exact_mod_cast h1
    have hsum := InformationTheory.sum_choose_le_two_rpow_mul_realBinaryEntropyBits h2m
    have hkp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hmk_le : (m : ℝ) / (k : ℝ) ≤ q + γ := (div_le_iff₀ hkp).mpr hm_le_real
    have hmono : InformationTheory.realBinaryEntropyBits ((m : ℝ) / (k : ℝ)) ≤
        InformationTheory.realBinaryEntropyBits (q + γ) :=
      InformationTheory.strictMonoOn_realBinaryEntropyBits.monotoneOn
        ⟨by positivity, hmk_le.trans hqγ_le⟩ ⟨by positivity, hqγ_le⟩ hmk_le
    have hexp : (k : ℝ) * InformationTheory.realBinaryEntropyBits ((m : ℝ) / (k : ℝ)) ≤
        (k : ℝ) * (InformationTheory.realBinaryEntropyBits q + η) :=
      mul_le_mul_of_nonneg_left (hmono.trans hHb_le) hkp.le
    exact (hcard.trans hsum).trans (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)
  · -- Case `q = 1 / 2`: `|hammingTypicalSet| ≤ 2^k = 2^(k * 1) ≤ 2^(k * (1 + η))`.
    refine ⟨1 / 4, by norm_num, fun k hk ↦ ?_⟩
    have hcard : ((hammingTypicalSet k (1 / 2) (1 / 4)).card : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
      have h1 : (hammingTypicalSet k (1 / 2) (1 / 4)).card ≤ 2 ^ k := by
        simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
          Finset.card_le_univ (hammingTypicalSet k (1 / 2) (1 / 4))
      have h2 : ((hammingTypicalSet k (1 / 2) (1 / 4)).card : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast h1
      simpa [Real.rpow_natCast] using h2
    have hH : InformationTheory.realBinaryEntropyBits (1 / 2) = 1 :=
      (InformationTheory.realBinaryEntropyBits_eq_one_iff (1 / 2)).mpr rfl
    have hkp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [hH]
    exact hcard.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith))
  · -- Case `1 / 2 < q < 1`: complement bits `u ↦ fun i ↦ !(u i)` reduces to `1 - q < 1 / 2`.
    have h1q0 : 0 < 1 - q := by linarith
    have h1q_half : 1 - q < 1 / 2 := by linarith
    have hcont := (InformationTheory.continuous_realBinaryEntropyBits.continuousAt (x := 1 - q))
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont η hη
    let γ : ℝ := min ((1 / 2 - (1 - q)) / 2) (δ / 2)
    have hγ_pos : 0 < γ := by positivity
    have hqγ_le : (1 - q) + γ ≤ 1 / 2 := by
      have : γ ≤ (1 / 2 - (1 - q)) / 2 := min_le_left _ _; linarith
    have hHsym : InformationTheory.realBinaryEntropyBits (1 - q) =
        InformationTheory.realBinaryEntropyBits q :=
      InformationTheory.realBinaryEntropyBits_one_sub q
    have hHb_le : InformationTheory.realBinaryEntropyBits ((1 - q) + γ) ≤
        InformationTheory.realBinaryEntropyBits q + η := by
      have hdist : dist ((1 - q) + γ) (1 - q) < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hγ_pos]
        have : γ ≤ δ / 2 := min_le_right _ _; linarith
      have := hδ hdist
      rw [Real.dist_eq, hHsym] at this
      linarith [(abs_le.mp this.le).2]
    refine ⟨γ, hγ_pos, fun k hk ↦ ?_⟩
    -- Bijection `u ↦ fun i ↦ !(u i)` maps `hammingTypicalSet k q γ` into `hammingTypicalSet k (1 -
    -- q) γ`.
    have hcard_eq : (hammingTypicalSet k q γ).card = (hammingTypicalSet k (1 - q) γ).card := by
      refine Finset.card_bij (fun (u : Fin k → Bool) _ i ↦ !(u i)) ?_ ?_ ?_
      · intro u hu
        have hmem := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hsum_flip : (∑ i : Fin k, if !(u i) then (1 : ℝ) else 0) =
            (k : ℝ) - ∑ i : Fin k, if u i then (1 : ℝ) else 0 := by
          have h1 : (∑ i : Fin k, if !(u i) then (1 : ℝ) else 0) +
              (∑ i : Fin k, if u i then (1 : ℝ) else 0) = (k : ℝ) := by
            rw [← Finset.sum_add_distrib]
            calc ∑ i : Fin k, ((if !(u i) then (1 : ℝ) else 0) + if u i then 1 else 0)
                = ∑ _i : Fin k, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by cases u i <;> simp
              _ = (k : ℝ) := by simp [Finset.sum_const]
          linarith
        rw [hsum_flip]
        have heq : (k : ℝ) - (∑ i : Fin k, if u i then (1 : ℝ) else 0) - (k : ℝ) * (1 - q) =
            -((∑ i : Fin k, if u i then (1 : ℝ) else 0) - (k : ℝ) * q) := by ring
        rw [heq, abs_neg]; exact hmem
      · intro u₁ _ u₂ _ heq
        funext i
        have := congrFun heq i
        cases h1 : u₁ i <;> cases h2 : u₂ i <;> simp_all
      · intro v hv
        have hmem := (Finset.mem_filter.mp hv).2
        refine ⟨fun i ↦ !(v i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          funext fun i ↦ Bool.not_not (v i)⟩
        have hsum_flip : (∑ i : Fin k, if !(v i) then (1 : ℝ) else 0) =
            (k : ℝ) - ∑ i : Fin k, if v i then (1 : ℝ) else 0 := by
          have h1 : (∑ i : Fin k, if !(v i) then (1 : ℝ) else 0) +
              (∑ i : Fin k, if v i then (1 : ℝ) else 0) = (k : ℝ) := by
            rw [← Finset.sum_add_distrib]
            calc ∑ i : Fin k, ((if !(v i) then (1 : ℝ) else 0) + if v i then 1 else 0)
                = ∑ _i : Fin k, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by cases v i <;> simp
              _ = (k : ℝ) := by simp [Finset.sum_const]
          linarith
        rw [hsum_flip]
        have heq : (k : ℝ) - (∑ i : Fin k, if v i then (1 : ℝ) else 0) - (k : ℝ) * q =
            -((∑ i : Fin k, if v i then (1 : ℝ) else 0) - (k : ℝ) * (1 - q)) := by ring
        rw [heq, abs_neg]; exact hmem
    rw [hcard_eq]
    let m : ℕ := Nat.floor (((1 - q) + γ) * (k : ℝ))
    have hm_le_real : (m : ℝ) ≤ ((1 - q) + γ) * (k : ℝ) := Nat.floor_le (by positivity)
    have h2m : 2 * m ≤ k := by
      have h1 : (2 * (m : ℝ)) ≤ (k : ℝ) := by nlinarith
      exact_mod_cast h1
    have hsub : hammingTypicalSet k (1 - q) γ ⊆
        Finset.univ.filter fun u : Fin k → Bool ↦ (∑ i : Fin k, if u i then 1 else 0) ≤ m := by
      intro u hu
      have hmem := (Finset.mem_filter.mp hu).2
      have hle_r : ((∑ i : Fin k, if u i then 1 else 0 : ℕ) : ℝ) ≤ ((1 - q) + γ) * (k : ℝ) := by
        have hcast : ((∑ i : Fin k, if u i then 1 else 0 : ℕ) : ℝ) =
            ∑ i : Fin k, if u i then (1 : ℝ) else 0 := by
          rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ by cases u i <;> simp
        rw [hcast]; linarith [(abs_le.mp hmem).2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_floor hle_r⟩
    have hcard : ((hammingTypicalSet k (1 - q) γ).card : ℝ) ≤
        ∑ j ∈ Finset.range (m + 1), (k.choose j : ℝ) := by
      have h1 : (hammingTypicalSet k (1 - q) γ).card ≤ ∑ j ∈ Finset.range (m + 1), k.choose j :=
        (Finset.card_le_card hsub).trans (card_filter_hammingWeight_le k m).le
      exact_mod_cast h1
    have hsum := InformationTheory.sum_choose_le_two_rpow_mul_realBinaryEntropyBits h2m
    have hkp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hmk_le : (m : ℝ) / (k : ℝ) ≤ (1 - q) + γ := (div_le_iff₀ hkp).mpr hm_le_real
    have hmono : InformationTheory.realBinaryEntropyBits ((m : ℝ) / (k : ℝ)) ≤
        InformationTheory.realBinaryEntropyBits ((1 - q) + γ) :=
      InformationTheory.strictMonoOn_realBinaryEntropyBits.monotoneOn
        ⟨by positivity, hmk_le.trans hqγ_le⟩ ⟨by positivity, hqγ_le⟩ hmk_le
    have hexp : (k : ℝ) * InformationTheory.realBinaryEntropyBits ((m : ℝ) / (k : ℝ)) ≤
        (k : ℝ) * (InformationTheory.realBinaryEntropyBits q + η) :=
      mul_le_mul_of_nonneg_left (hmono.trans hHb_le) hkp.le
    exact (hcard.trans hsum).trans (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)


end HammingTypicality

end Papers.arxiv_2202_11682

end
