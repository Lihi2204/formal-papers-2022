module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cai, Zhuoran Yang, Zhaoran Wang,
   "Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable
   Sample Efficiency", arXiv:2204.09787 (v1), https://arxiv.org/abs/2204.09787. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sharpness Counterexample for Pathwise Quadratic-Variation Pinelis Claims (`Lemma \ref{pinelis}`)

This module constructs an explicit stopped asymmetric Bernoulli martingale on `Fin 26` starting at
`M 0 = 0` whose realized pathwise quadratic variation satisfies
`∑' k, ‖M (k + 1) ω - M k ω‖ ^ 2 ≤ 1` everywhere, yet
`μ.real {ω | ∃ j : ℕ, (25 / 7 : ℝ) ≤ ‖M j ω‖} = (5 / 6 : ℝ) ^ 25 > 2 * exp (-(25 / 7)^2 / 2)`.
This refutes the pathwise sum-of-squares hypothesis in `Lemma \ref{pinelis}`
(`appendix.tex:1878-1887`).

## Main declarations

* `Papers.arxiv_2204_09787.pinelis_pathwise_counterexample`: explicit finite-space counterexample
  to the pathwise quadratic-variation formulation of Pinelis's inequality.

## Source correspondence & notes

* `appendix.tex` §F.3 & §H (`Lemma \ref{pinelis}`, `appendix.tex:1878-1887`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2204_09787

private def sharpWeight (i : Fin 26) : ℝ :=
  if (i : ℕ) < 25 then (5 / 6 : ℝ) ^ (i : ℕ) * (1 / 6 : ℝ) else (5 / 6 : ℝ) ^ 25

private lemma sharpWeight_nonneg (i : Fin 26) : 0 ≤ sharpWeight i := by
  unfold sharpWeight; split_ifs <;> positivity

private lemma sharpWeight_tail_fin26 (k : ℕ) (hk : k ≤ 25) :
    (∑ ω : Fin 26, if k ≤ (ω : ℕ) then sharpWeight ω else 0) = (5 / 6 : ℝ) ^ k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hk
  revert k hk
  induction d with
  | zero =>
    intro k _ hd
    have hk25 : k = 25 := by omega
    subst hk25
    rw [Finset.sum_eq_single (25 : Fin 26)]
    · simp [sharpWeight]
    · intro ω _ hne
      have : ¬ 25 ≤ (ω : ℕ) := by
        have := ω.isLt; have : (ω : ℕ) ≠ 25 := fun h ↦ hne (Fin.ext h); omega
      simp [this]
    · intro hmem; exact absurd (Finset.mem_univ (25 : Fin 26)) hmem
  | succ d ih =>
    intro k hk hd
    have hk25 : k < 25 := by omega
    have hsucc := ih (k + 1) (by omega) (by omega)
    let k₀ : Fin 26 := ⟨k, by omega⟩
    have hsplit : (∑ ω : Fin 26, if k ≤ (ω : ℕ) then sharpWeight ω else 0) =
        (∑ ω : Fin 26, if (ω : ℕ) = k then sharpWeight ω else 0) +
        ∑ ω : Fin 26, if k + 1 ≤ (ω : ℕ) then sharpWeight ω else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rcases lt_trichotomy (ω : ℕ) k with hlt | heq | hgt
      · simp [hlt.not_ge, hlt.ne, show ¬ k + 1 ≤ (ω : ℕ) by omega]
      · simp [heq, show ¬ k + 1 ≤ k by omega]
      · simp [hgt.le, hgt.ne', show k + 1 ≤ (ω : ℕ) by omega]
    have h1 : (∑ ω : Fin 26, if (ω : ℕ) = k then sharpWeight ω else 0) = sharpWeight k₀ := by
      rw [Finset.sum_eq_single k₀]
      · simp [k₀]
      · intro ω _ hne; simp [show (ω : ℕ) ≠ k from fun h ↦ hne (Fin.ext h)]
      · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    rw [hsplit, h1, hsucc]
    simp [k₀, sharpWeight, hk25]; ring

private lemma sharpWeight_sum_univ : ∑ i : Fin 26, sharpWeight i = 1 := by
  simpa using sharpWeight_tail_fin26 0 (Nat.zero_le 25)

private def sharpMeasure : Measure (Fin 26) :=
  Measure.sum fun i : Fin 26 ↦ ENNReal.ofReal (sharpWeight i) • Measure.dirac i

private lemma sharpMeasure_isProbability : IsProbabilityMeasure sharpMeasure := ⟨by
  rw [sharpMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sharpWeight_nonneg i), sharpWeight_sum_univ,
    ENNReal.ofReal_one]⟩

private lemma sharpMeasure_real_singleton (i : Fin 26) : sharpMeasure.real {i} = sharpWeight i := by
  rw [measureReal_def, sharpMeasure, Measure.sum_apply _ (measurableSet_singleton i)]
  have hterm : ∀ j : Fin 26,
      (ENNReal.ofReal (sharpWeight j) • Measure.dirac j) ({i} : Set (Fin 26)) =
        if j = i then ENNReal.ofReal (sharpWeight i) else 0 := fun j ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton i),
      Set.indicator_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp_rw [hterm, tsum_fintype]
  simp [ENNReal.toReal_ofReal (sharpWeight_nonneg i)]

private lemma setIntegral_sharpMeasure (s : Set (Fin 26)) (f : Fin 26 → ℝ) :
    ∫ ω in s, f ω ∂sharpMeasure =
      ∑ ω : Fin 26, s.indicator (fun ω ↦ sharpWeight ω * f ω) ω := by
  classical
  have _ := sharpMeasure_isProbability
  let fs : Finset (Fin 26) := Finset.univ.filter (· ∈ s)
  have hcoe : (fs : Set (Fin 26)) = s := by ext x; simp [fs]
  rw [← hcoe, setIntegral_finset fs Integrable.of_finite.integrableOn]
  simp only [sharpMeasure_real_singleton, smul_eq_mul, fs, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ s <;> simp [hω]

private def sharpFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 26)) where
  seq k := MeasurableSpace.comap (fun ω : Fin 26 ↦ min (ω : ℕ) k) ⊤
  mono' i j hij := by
    have hcomp : (fun ω : Fin 26 ↦ min (ω : ℕ) i) =
        (fun m : ℕ ↦ min m i) ∘ (fun ω : Fin 26 ↦ min (ω : ℕ) j) := by
      ext ω; simp only [Function.comp_apply, min_assoc, min_eq_right hij]
    change MeasurableSpace.comap (fun ω : Fin 26 ↦ min (ω : ℕ) i) ⊤ ≤
      MeasurableSpace.comap (fun ω : Fin 26 ↦ min (ω : ℕ) j) ⊤
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' _ _ _ := trivial

private def sharpDelta (k : ℕ) (ω : Fin 26) : ℝ :=
  if k < 25 then
    if (ω : ℕ) = k then -(5 / 7 : ℝ)
    else if k < (ω : ℕ) then (1 / 7 : ℝ) else 0
  else 0

private def sharpWalk (n : ℕ) (ω : Fin 26) : ℝ :=
  ∑ k ∈ Finset.range n, sharpDelta k ω

private lemma sharpDelta_stronglyMeasurable (k : ℕ) :
    StronglyMeasurable[sharpFiltration (k + 1)] (sharpDelta k) := by
  let g : ℕ → ℝ := fun m ↦
    if k < 25 then if m = k then -(5 / 7 : ℝ) else if k < m then (1 / 7 : ℝ) else 0 else 0
  have hcomp : sharpDelta k = g ∘ (fun ω : Fin 26 ↦ min (ω : ℕ) (k + 1)) := by
    ext ω; simp only [Function.comp_apply, sharpDelta, g]
    by_cases hk : k < 25
    · simp only [hk, ↓reduceIte]
      rcases lt_trichotomy (ω : ℕ) k with hlt | heq | hgt
      · rw [min_eq_left (by omega : (ω : ℕ) ≤ k + 1)]
      · rw [show min (ω : ℕ) (k + 1) = k by omega, heq]
      · rw [show min (ω : ℕ) (k + 1) = k + 1 by omega]
        simp [show k < k + 1 by omega, hgt.ne', hgt]
    · simp [hk]
  rw [hcomp]
  let _ : MeasurableSpace (Fin 26) := sharpFiltration (k + 1)
  exact (StronglyMeasurable.of_discrete (f := g)).comp_measurable (comap_measurable _)

private lemma setIntegral_sharpFiltration_sharpDelta {k : ℕ} {A : Set (Fin 26)}
    (hA : MeasurableSet[sharpFiltration k] A) :
    ∫ ω in A, sharpDelta k ω ∂sharpMeasure = 0 := by
  classical
  rw [setIntegral_sharpMeasure]
  by_cases hk : k < 25
  · obtain ⟨S, _, hSA⟩ := hA
    by_cases hkS : k ∈ S
    · have hmem : ∀ ω : Fin 26, k ≤ (ω : ℕ) → ω ∈ A := fun ω hω ↦ by
        rw [← hSA]; simpa [Set.mem_preimage, min_eq_right hω] using hkS
      have hsplit : (∑ ω : Fin 26, A.indicator (fun ω ↦ sharpWeight ω * sharpDelta k ω) ω) =
          (∑ ω : Fin 26, if (ω : ℕ) = k then sharpWeight ω * (-(5 / 7 : ℝ)) else 0) +
          (∑ ω : Fin 26, if k + 1 ≤ (ω : ℕ) then sharpWeight ω * (1 / 7 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rcases lt_trichotomy (ω : ℕ) k with hlt | heq | hgt
        · have hnot : ¬ k + 1 ≤ (ω : ℕ) := by omega
          by_cases hωA : ω ∈ A
          · simp [Set.indicator_of_mem hωA, sharpDelta, hk, hlt.ne, hlt.not_gt, hnot]
          · simp [Set.indicator_of_notMem hωA, hlt.ne, hnot]
        · have hωA : ω ∈ A := hmem ω heq.ge
          simp [Set.indicator_of_mem hωA, sharpDelta, hk, heq]
        · have hωA : ω ∈ A := hmem ω hgt.le
          simp [Set.indicator_of_mem hωA, sharpDelta, hk, hgt.ne', hgt,
            show k + 1 ≤ (ω : ℕ) by omega]
      let k₀ : Fin 26 := ⟨k, by omega⟩
      have h1 : (∑ ω : Fin 26, if (ω : ℕ) = k then sharpWeight ω * (-(5 / 7 : ℝ)) else 0) =
          (5 / 6 : ℝ) ^ k * (1 / 6 : ℝ) * (-(5 / 7 : ℝ)) := by
        rw [Finset.sum_eq_single k₀]
        · simp [k₀, sharpWeight, hk]
        · intro ω _ hne; simp [show (ω : ℕ) ≠ k from fun h ↦ hne (Fin.ext h)]
        · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
      have h2 : (∑ ω : Fin 26, if k + 1 ≤ (ω : ℕ) then sharpWeight ω * (1 / 7 : ℝ) else 0) =
          (5 / 6 : ℝ) ^ (k + 1) * (1 / 7 : ℝ) := by
        have hfact :
            (∑ ω : Fin 26, if k + 1 ≤ (ω : ℕ) then sharpWeight ω * (1 / 7 : ℝ) else 0) =
              (∑ ω : Fin 26, if k + 1 ≤ (ω : ℕ) then sharpWeight ω else 0) * (1 / 7 : ℝ) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
        rw [hfact, sharpWeight_tail_fin26 (k + 1) (by omega)]
      rw [hsplit, h1, h2]; ring
    · refine Finset.sum_eq_zero fun ω _ ↦ ?_
      by_cases hωA : ω ∈ A
      · have hlt : (ω : ℕ) < k := by
          by_contra hge
          have hω_le : k ≤ (ω : ℕ) := not_lt.mp hge
          rw [← hSA] at hωA
          exact hkS (by simpa [Set.mem_preimage, min_eq_right hω_le] using hωA)
        simp [Set.indicator_of_mem hωA, sharpDelta, hlt.ne, hlt.not_gt]
      · simp [Set.indicator_of_notMem hωA]
  · refine Finset.sum_eq_zero fun ω _ ↦ ?_
    by_cases hωA : ω ∈ A
    · simp [Set.indicator_of_mem hωA, sharpDelta, hk]
    · simp [Set.indicator_of_notMem hωA]

private lemma martingale_sharpWalk : Martingale sharpWalk sharpFiltration sharpMeasure := by
  have _ := sharpMeasure_isProbability
  have hadp : StronglyAdapted sharpFiltration sharpWalk := fun n ↦ by
    rw [show sharpWalk n = ∑ k ∈ Finset.range n, sharpDelta k from
      funext fun ω ↦ by simp [sharpWalk]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (sharpDelta_stronglyMeasurable k).mono
        (sharpFiltration.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  have hint : ∀ n, Integrable (sharpWalk n) sharpMeasure := fun n ↦ Integrable.of_finite
  refine martingale_of_setIntegral_eq_succ hadp hint fun k s hs ↦ ?_
  have hsplit : ∀ ω, sharpWalk (k + 1) ω = sharpWalk k ω + sharpDelta k ω := fun ω ↦ by
    simp [sharpWalk, Finset.sum_range_succ]
  simp_rw [hsplit]
  rw [integral_add (hint k).integrableOn Integrable.of_finite.integrableOn,
    setIntegral_sharpFiltration_sharpDelta hs, add_zero]

private lemma sharpWalk_sum_sq_le (ω : Fin 26) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖sharpWalk (k + 1) ω - sharpWalk k ω‖ ^ 2 ≤ 1 := by
  have hinc : ∀ k, ‖sharpWalk (k + 1) ω - sharpWalk k ω‖ ^ 2 = ‖sharpDelta k ω‖ ^ 2 := fun k ↦ by
    simp [sharpWalk, Finset.sum_range_succ]
  simp_rw [hinc]
  have hle_25 : ∑ k ∈ Finset.range N, ‖sharpDelta k ω‖ ^ 2 ≤
      ∑ k ∈ Finset.range 25, ‖sharpDelta k ω‖ ^ 2 := by
    rcases le_total N 25 with hN | hN
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun _ _ _ ↦ sq_nonneg _
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
      clear hN
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc, Finset.sum_range_succ]
        have hzero : ‖sharpDelta (25 + d) ω‖ ^ 2 = 0 := by
          have hk : ¬ (25 + d < 25) := by omega
          simp [sharpDelta, hk]
        rw [hzero, add_zero]; exact ih
  refine hle_25.trans ?_
  have hpt : ∀ k ∈ Finset.range 25,
      ‖sharpDelta k ω‖ ^ 2 ≤ (1 / 49 : ℝ) + if (ω : ℕ) = k then (24 / 49 : ℝ) else 0 := by
    intro k hk
    have hk25 : k < 25 := Finset.mem_range.mp hk
    by_cases heq : (ω : ℕ) = k
    · simp only [sharpDelta, hk25, ↓reduceIte, heq, Real.norm_eq_abs, abs_neg]; norm_num
    · by_cases hlt : k < (ω : ℕ)
      · simp [sharpDelta, hk25, heq, hlt]; norm_num
      · simp [sharpDelta, hk25, heq, hlt]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hite : (∑ k ∈ Finset.range 25, if (ω : ℕ) = k then (24 / 49 : ℝ) else 0) ≤ 24 / 49 := by
    simp only [Finset.sum_ite_eq]
    split_ifs
    · exact le_rfl
    · norm_num
  linarith

private lemma sharpWalk_eq_of_le (ω : Fin 26) {j : ℕ} (hj : j ≤ min (ω : ℕ) 25) :
    sharpWalk j ω = (j : ℝ) / 7 := by
  induction j with
  | zero => simp [sharpWalk]
  | succ j ih =>
    have hj25 : j < 25 := by omega
    have hjω : j < (ω : ℕ) := by omega
    rw [sharpWalk, Finset.sum_range_succ, ← sharpWalk, ih (by omega)]
    simp [sharpDelta, hj25, hjω.ne', hjω]
    ring

private lemma sharpWalk_add_eq (ω : Fin 26) (hω : (ω : ℕ) < 25) (d : ℕ) :
    sharpWalk ((ω : ℕ) + 1 + d) ω = ((ω : ℕ) : ℝ) / 7 - 5 / 7 := by
  induction d with
  | zero =>
    rw [add_zero, sharpWalk, Finset.sum_range_succ, ← sharpWalk, sharpWalk_eq_of_le ω (by omega)]
    simp [sharpDelta, hω]; ring
  | succ d ih =>
    rw [← add_assoc, sharpWalk, Finset.sum_range_succ, ← sharpWalk, ih]
    have hne : (ω : ℕ) ≠ (ω : ℕ) + 1 + d := by omega
    have hnot : ¬ (ω : ℕ) + 1 + d < (ω : ℕ) := by omega
    by_cases hk : (ω : ℕ) + 1 + d < 25 <;> simp [sharpDelta, hk, hne, hnot]

private lemma sharpWalk_eval_lt (ω : Fin 26) (hω : (ω : ℕ) < 25) (j : ℕ) :
    ‖sharpWalk j ω‖ < 25 / 7 := by
  rw [Real.norm_eq_abs]
  by_cases hj : j ≤ (ω : ℕ)
  · rw [sharpWalk_eq_of_le ω (by omega), abs_of_nonneg (by positivity)]
    have hj_le : (j : ℝ) ≤ 24 := by exact_mod_cast hj.trans (Nat.le_of_lt_succ hω)
    linarith
  · have hj_eq : j = (ω : ℕ) + 1 + (j - ((ω : ℕ) + 1)) := by omega
    rw [hj_eq, sharpWalk_add_eq ω hω, abs_lt]
    have hω_le : ((ω : ℕ) : ℝ) ≤ 24 := by exact_mod_cast Nat.le_of_lt_succ hω
    constructor <;> linarith

/-- **Sharpness counterexample for Pinelis's inequality (`Lemma \ref{pinelis}`,
`appendix.tex:1878-1887`)**: there exists a probability space, filtration, and real-valued
martingale `M` with `M 0 = 0` whose pathwise quadratic variation satisfies
`∀ ω, ∑ k ∈ Finset.range N, ‖M (k + 1) ω - M k ω‖ ^ 2 ≤ 1` (and
`∑' k, ‖M (k + 1) ω - M k ω‖ ^ 2 ≤ 1`), yet
`μ.real {ω | ∃ j : ℕ, (25 / 7 : ℝ) ≤ ‖M j ω‖} = (5 / 6 : ℝ) ^ 25 > 2 * exp (-(25 / 7)^2 / 2)`.
Thus a pathwise sum-of-squares hypothesis cannot replace deterministic $L^\infty$ increment bounds
in Pinelis's exponential inequality. -/
theorem pinelis_pathwise_counterexample :
    ∃ (μ : Measure (Fin 26)) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 26)))
      (M : ℕ → Fin 26 → ℝ),
      IsProbabilityMeasure μ ∧
      Martingale M ℱ μ ∧
      M 0 = 0 ∧
      M 1 0 ≠ M 1 1 ∧
      (∀ ω, ∀ N, ∑ k ∈ Finset.range N, ‖M (k + 1) ω - M k ω‖ ^ 2 ≤ 1) ∧
      (∀ ω, Summable (fun k ↦ ‖M (k + 1) ω - M k ω‖ ^ 2)) ∧
      (∀ ω, ∑' k, ‖M (k + 1) ω - M k ω‖ ^ 2 ≤ 1) ∧
      μ.real {ω | ∃ j : ℕ, (25 / 7 : ℝ) ≤ ‖M j ω‖} = (5 / 6 : ℝ) ^ 25 ∧
      2 * Real.exp (-(25 / 7 : ℝ) ^ 2 / 2) < μ.real {ω | ∃ j : ℕ, (25 / 7 : ℝ) ≤ ‖M j ω‖} := by
  have hM0 : sharpWalk 0 = 0 := by ext ω; simp [sharpWalk]
  have hM1_ne : sharpWalk 1 0 ≠ sharpWalk 1 1 := by simp [sharpWalk, sharpDelta]; norm_num
  have hsumm : ∀ ω : Fin 26, Summable (fun k ↦ ‖sharpWalk (k + 1) ω - sharpWalk k ω‖ ^ 2) :=
    fun ω ↦ summable_of_ne_finset_zero (s := Finset.range 25) fun k hk ↦ by
      have hk25 : ¬ k < 25 := by simpa [Finset.mem_range] using hk
      simp [sharpWalk, Finset.sum_range_succ, sharpDelta, hk25]
  have htsum_le : ∀ ω : Fin 26, ∑' k, ‖sharpWalk (k + 1) ω - sharpWalk k ω‖ ^ 2 ≤ 1 :=
    fun ω ↦ Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) (sharpWalk_sum_sq_le ω)
  have hset : {ω : Fin 26 | ∃ j : ℕ, (25 / 7 : ℝ) ≤ ‖sharpWalk j ω‖} = {(25 : Fin 26)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj⟩; by_contra hne
      have hω_lt : (ω : ℕ) < 25 := by
        have := ω.isLt; have hne25 : (ω : ℕ) ≠ 25 := fun h ↦ hne (Fin.ext h); omega
      linarith [sharpWalk_eval_lt ω hω_lt j]
    · rintro rfl; refine ⟨25, ?_⟩
      rw [sharpWalk_eq_of_le (25 : Fin 26) (by simp), Real.norm_of_nonneg (by positivity)]; norm_num
  have hprob : sharpMeasure.real {ω | ∃ j : ℕ, (25 / 7 : ℝ) ≤ ‖sharpWalk j ω‖} =
      (5 / 6 : ℝ) ^ 25 := by
    rw [hset, sharpMeasure_real_singleton]; simp [sharpWeight]
  have hlt : 2 * Real.exp (-(25 / 7 : ℝ) ^ 2 / 2) < (5 / 6 : ℝ) ^ 25 := by
    have hexp_gt : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp_inv : (Real.exp 1)⁻¹ < 10 / 27 := by
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    have hexp_6 : Real.exp (-6) < (10 / 27 : ℝ) ^ 6 := by
      have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg, h6, ← inv_pow]
      exact pow_lt_pow_left₀ hexp_inv (inv_pos.mpr (Real.exp_pos 1)).le (by norm_num)
    have hexp_le : Real.exp (-(25 / 7 : ℝ) ^ 2 / 2) ≤ Real.exp (-6) :=
      Real.exp_le_exp.mpr (by norm_num)
    have hnum : 2 * (10 / 27 : ℝ) ^ 6 < (5 / 6 : ℝ) ^ 25 := by norm_num
    linarith
  refine ⟨sharpMeasure, sharpFiltration, sharpWalk, sharpMeasure_isProbability,
    martingale_sharpWalk, hM0, hM1_ne, sharpWalk_sum_sq_le, hsumm, htsum_le, hprob, hprob ▸ hlt⟩

end Papers.arxiv_2204_09787
