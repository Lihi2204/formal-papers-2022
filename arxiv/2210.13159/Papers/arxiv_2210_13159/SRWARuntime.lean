module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Hendrik Lorenz, Florian Wörz, "Towards
   an Understanding of Long-Tailed Runtimes of SLS Algorithms", arXiv:2210.13159 (v1),
   https://arxiv.org/abs/2210.13159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2210_13159.SRWAEvents

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# SRWA Hitting-Time Runtime, Almost-Sure Termination, and Bellman Recursion

Hitting-time runtime `#Flips(G)` (`srwaFlips`, `srwaFlipsReal`), almost-everywhere trajectory
invariants, almost-sure termination, finiteness of expected runtime (`< ⊤`), and Bellman equation.

## Main declarations

- `srwaFlips`, `srwaFlipsReal`, `assignFlips`, `ae_markovChainLaw_step_rel`,
  `ae_srwa_step_support`, `ae_srwa_evalCNF_true_absorbing`, `ae_srwa_chosen_some_mem_unsat`,
  `ae_srwa_neverSel_inter_flips_eq`, `srwaPathLaw_flips_eq_top_eq_zero`,
  `srwaPathLaw_expectedFlips_lt_top`, `srwaPathLaw_expectedFlips_bellman`.

## Source correspondence

`main.tex`: `\label{def:NumberOfFlips}`,
`\label{ex:EFlipsFundLGegebenL}`, `\label{ex:WalkNotation}`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_13159

open BooleanFunction

section HittingTimeAndTermination

variable {n : ℕ}

/-- Number of flips (hitting time) until `G` is satisfied along path `ω`. -/
def srwaFlips (G : CNFFormula n) (ω : ℕ → SRWAState n) : ℕ∞ :=
  sInf {t : ℕ∞ | ∃ k : ℕ, t = k ∧ evalCNF G (ω k).assign = true}
lemma srwaFlips_def (G : CNFFormula n) (ω : ℕ → SRWAState n) :
    srwaFlips G ω = sInf {t : ℕ∞ | ∃ k : ℕ, t = k ∧ evalCNF G (ω k).assign = true} := by
  rw [srwaFlips]

lemma srwaFlips_eq_coe_iff {G : CNFFormula n} {ω : ℕ → SRWAState n} {i : ℕ} :
    srwaFlips G ω = (i : ℕ∞) ↔
      evalCNF G (ω i).assign = true ∧ ∀ j < i, evalCNF G (ω j).assign = false := by
  rw [srwaFlips_def]; constructor
  · intro hs
    have hj : ∀ j < i, evalCNF G (ω j).assign = false := fun j hji ↦ by
      by_contra htf
      have hle := sInf_le (s := {t : ℕ∞ | ∃ k : ℕ, t = k ∧ evalCNF G (ω k).assign = true})
        ⟨j, rfl, Bool.eq_true_of_not_eq_false htf⟩
      rw [hs] at hle; exact absurd (Nat.cast_le.mp hle) (Nat.not_le_of_gt hji)
    refine ⟨?_, hj⟩; by_contra htf
    have hle : ((i + 1 : ℕ) : ℕ∞) ≤
        sInf {t : ℕ∞ | ∃ k : ℕ, t = k ∧ evalCNF G (ω k).assign = true} := by
      refine le_sInf ?_; rintro t ⟨k, rfl, hk⟩; refine Nat.cast_le.mpr ?_
      rcases Nat.lt_trichotomy k i with hlt | rfl | hgt
      · exact absurd hk (by simp [hj k hlt])
      · exact absurd hk htf
      · exact hgt
    rw [hs] at hle; exact absurd (Nat.cast_le.mp hle) (Nat.not_le_of_gt (Nat.lt_succ_self i))
  · rintro ⟨hi, hj⟩; refine le_antisymm (sInf_le ⟨i, rfl, hi⟩) (le_sInf ?_)
    rintro t ⟨k, rfl, hk⟩; refine Nat.cast_le.mpr ?_
    by_contra hki; exact absurd hk (by simp [hj k (Nat.lt_of_not_ge hki)])

lemma srwaFlips_eq_top_iff {G : CNFFormula n} {ω : ℕ → SRWAState n} :
    srwaFlips G ω = ⊤ ↔ ∀ k : ℕ, evalCNF G (ω k).assign = false := by
  rw [srwaFlips_def]; constructor
  · intro hs k; by_contra htf
    have hle := sInf_le (s := {t : ℕ∞ | ∃ k : ℕ, t = k ∧ evalCNF G (ω k).assign = true})
      ⟨k, rfl, Bool.eq_true_of_not_eq_false htf⟩
    rw [hs] at hle; exact absurd hle (not_le_of_gt (ENat.natCast_lt_top k))
  · intro h; refine eq_top_iff.mpr (le_sInf ?_)
    rintro t ⟨k, rfl, hk⟩; exact absurd hk (by simp [h k])

lemma coe_lt_srwaFlips_iff {G : CNFFormula n} {ω : ℕ → SRWAState n} {m : ℕ} :
    (m : ℕ∞) < srwaFlips G ω ↔ ∀ j ≤ m, evalCNF G (ω j).assign = false := by
  cases hfl : srwaFlips G ω with
  | top => simp [srwaFlips_eq_top_iff.mp hfl]
  | coe i =>
    rcases srwaFlips_eq_coe_iff.mp hfl with ⟨hi, hj⟩; rw [Nat.cast_lt]
    exact ⟨fun hmi j hjm ↦ hj j (Nat.lt_of_le_of_lt hjm hmi), fun hall ↦ by
      by_contra him; exact absurd hi (by simp [hall i (Nat.le_of_not_lt him)])⟩

lemma srwaFlips_eq_zero_of_evalCNF_true {G : CNFFormula n} {ω : ℕ → SRWAState n}
    (h0 : evalCNF G (ω 0).assign = true) : srwaFlips G ω = 0 :=
  srwaFlips_eq_coe_iff.mpr ⟨h0, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩

lemma srwaFlips_consPath_of_evalCNF_false {G : CNFFormula n} {s₀ : SRWAState n}
    (hs₀ : evalCNF G s₀.assign = false) (ω : ℕ → SRWAState n) :
    srwaFlips G (consPath s₀ ω) = 1 + srwaFlips G ω := by
  cases hfl : srwaFlips G ω with
  | top =>
    have hall := srwaFlips_eq_top_iff.mp hfl
    rw [add_top, srwaFlips_eq_top_iff]; intro k; cases k <;> simp [hs₀, hall]
  | coe i =>
    rcases srwaFlips_eq_coe_iff.mp hfl with ⟨hi, hj⟩
    rw [← Nat.cast_one, ← Nat.cast_add, srwaFlips_eq_coe_iff]
    refine ⟨by simpa [add_comm] using hi, fun j hji ↦ ?_⟩
    cases j with | zero => simpa using hs₀ | succ j => simpa using hj j (by omega)

lemma srwaFlips_shiftN {G : CNFFormula n} {ω : ℕ → SRWAState n} {c : ℕ}
    (hc : ∀ j < c, evalCNF G (ω j).assign = false) :
    srwaFlips G ω = (c : ℕ∞) + srwaFlips G (shiftN (SRWAState n) c ω) := by
  induction c generalizing ω with
  | zero => simp [shiftN_zero]
  | succ c ih =>
    have hsh : consPath (ω 0) (shiftN (SRWAState n) 1 ω) = ω := by
      funext k; cases k <;> simp
    have hs1 := ih (ω := shiftN (SRWAState n) 1 ω) fun j hj ↦ by
      simpa [Nat.add_comm] using hc (j + 1) (Nat.succ_lt_succ hj)
    have hsc : shiftN (SRWAState n) c (shiftN (SRWAState n) 1 ω) =
        shiftN (SRWAState n) (c + 1) ω := by funext k; simp [← Nat.add_assoc, Nat.add_comm]
    conv_lhs => rw [← hsh]
    rw [srwaFlips_consPath_of_evalCNF_false (hc 0 (Nat.succ_pos c)), hs1, hsc]
    simp only [Nat.cast_add, Nat.cast_one]; rw [add_left_comm, ← add_assoc]

/-- Extended real-valued (`ℝ≥0∞`) runtime random variable `ENat.toENNReal (srwaFlips G ω)`. -/
def srwaFlipsReal (G : CNFFormula n) (ω : ℕ → SRWAState n) : ℝ≥0∞ :=
  ENat.toENNReal (srwaFlips G ω)
lemma srwaFlipsReal_def (G : CNFFormula n) :
    srwaFlipsReal G = fun ω ↦ ENat.toENNReal (srwaFlips G ω) := by ext ω; rw [srwaFlipsReal]
@[simp] lemma srwaFlipsReal_apply (G : CNFFormula n) (ω : ℕ → SRWAState n) :
    srwaFlipsReal G ω = ENat.toENNReal (srwaFlips G ω) := by rw [srwaFlipsReal_def]
lemma srwaFlipsReal_eq_coe {G : CNFFormula n} {ω : ℕ → SRWAState n} {i : ℕ}
    (h : srwaFlips G ω = (i : ℕ∞)) : srwaFlipsReal G ω = i := by
  rw [srwaFlipsReal_apply, h, ENat.toENNReal_coe]

lemma srwaFlipsReal_eq_tsum (G : CNFFormula n) (ω : ℕ → SRWAState n) :
    srwaFlipsReal G ω =
      ∑' m : ℕ, if ∀ j ≤ m, evalCNF G (ω j).assign = false then (1 : ℝ≥0∞) else 0 := by
  rw [srwaFlipsReal_apply]
  cases hfl : srwaFlips G ω with
  | top =>
    have hall := srwaFlips_eq_top_iff.mp hfl
    rw [ENat.toENNReal_top,
      tsum_congr fun m ↦ ite_eq_left_iff.mpr fun nh ↦ (nh (fun j _ ↦ hall j)).elim]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe i =>
    rcases srwaFlips_eq_coe_iff.mp hfl with ⟨hi, hj⟩
    rw [ENat.toENNReal_coe, tsum_eq_sum (s := Finset.range i)]
    · rw [Finset.sum_congr rfl fun m hm ↦ ite_eq_left_iff.mpr fun nh ↦ (nh fun j hjm ↦
            hj j (Nat.lt_of_le_of_lt hjm (Finset.mem_range.mp hm))).elim,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · exact fun m hm ↦ ite_eq_right_iff.mpr fun hall ↦
        absurd hi (by simp [hall i (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))])

/-- Assignment-only version of `srwaFlipsReal`, used for Markov quotient invariance. -/
def assignFlips (G : CNFFormula n) (αs : ℕ → Fin n → Bool) : ℝ≥0∞ :=
  ∑' m : ℕ, if ∀ j ≤ m, evalCNF G (αs j) = false then (1 : ℝ≥0∞) else 0
lemma assignFlips_def (G : CNFFormula n) : assignFlips G = fun αs ↦
    ∑' m : ℕ, if ∀ j ≤ m, evalCNF G (αs j) = false then (1 : ℝ≥0∞) else 0 := by
  ext αs; rw [assignFlips]
lemma srwaFlipsReal_eq_assignFlips (G : CNFFormula n) (ω : ℕ → SRWAState n) :
    srwaFlipsReal G ω = assignFlips G (assignPath ω) := by
  rw [srwaFlipsReal_eq_tsum, assignFlips_def]; simp [assignPath_apply]
lemma measurable_assignFlips (G : CNFFormula n) : Measurable (assignFlips G) := by
  rw [assignFlips_def]
  refine Measurable.tsum fun m ↦ Measurable.ite ?_ measurable_const measurable_const
  rw [show {αs : ℕ → Fin n → Bool | ∀ j ≤ m, evalCNF G (αs j) = false} =
      ⋂ j ∈ Finset.range (m + 1), (fun αs : ℕ → Fin n → Bool ↦ αs j) ⁻¹'
        {α | evalCNF G α = false} by ext; simp]
  exact Finset.measurableSet_biInter _ fun j _ ↦ (measurable_pi_apply j) .of_discrete
lemma measurable_srwaFlipsReal (G : CNFFormula n) : Measurable (srwaFlipsReal G) := by
  rw [show srwaFlipsReal G = assignFlips G ∘ assignPath from
    funext (srwaFlipsReal_eq_assignFlips G)]
  exact (measurable_assignFlips G).comp measurable_assignPath
private lemma measurableSet_unsatPrefix (G : CNFFormula n) (m : ℕ) :
    MeasurableSet {ω : ℕ → SRWAState n | ∀ j ≤ m, evalCNF G (ω j).assign = false} := by
  rw [show {ω : ℕ → SRWAState n | ∀ j ≤ m, evalCNF G (ω j).assign = false} =
      ⋂ j ∈ Finset.range (m + 1), (fun ω : ℕ → SRWAState n ↦ ω j) ⁻¹'
        {s | evalCNF G s.assign = false} by ext ω; simp]
  exact Finset.measurableSet_biInter _ fun j _ ↦ (measurable_evalState j) .of_discrete
lemma measurableSet_srwaFlips_le (G : CNFFormula n) (m : ℕ) :
    MeasurableSet {ω : ℕ → SRWAState n | srwaFlips G ω ≤ (m : ℕ∞)} := by
  rw [show {ω : ℕ → SRWAState n | srwaFlips G ω ≤ (m : ℕ∞)} =
      ({ω : ℕ → SRWAState n | ∀ j ≤ m, evalCNF G (ω j).assign = false})ᶜ by
    ext ω; rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← coe_lt_srwaFlips_iff,
      not_lt]]
  exact (measurableSet_unsatPrefix G m).compl
lemma measurableSet_srwaFlips_eq_coe (G : CNFFormula n) (i : ℕ) :
    MeasurableSet {ω : ℕ → SRWAState n | srwaFlips G ω = (i : ℕ∞)} := by
  rw [show {ω : ℕ → SRWAState n | srwaFlips G ω = (i : ℕ∞)} =
      ((fun ω : ℕ → SRWAState n ↦ ω i) ⁻¹' {s | evalCNF G s.assign = true}) ∩
        ⋂ j ∈ Finset.range i, (fun ω : ℕ → SRWAState n ↦ ω j) ⁻¹'
          {s | evalCNF G s.assign = false} by ext ω; simp [srwaFlips_eq_coe_iff]]
  exact ((measurable_evalState i) .of_discrete).inter
    (Finset.measurableSet_biInter _ fun j _ ↦ (measurable_evalState j) .of_discrete)
lemma measurableSet_srwaFlips_eq_top (G : CNFFormula n) :
    MeasurableSet {ω : ℕ → SRWAState n | srwaFlips G ω = ⊤} := by
  rw [show {ω : ℕ → SRWAState n | srwaFlips G ω = ⊤} =
      ⋂ k : ℕ, (fun ω : ℕ → SRWAState n ↦ ω k) ⁻¹' {s | evalCNF G s.assign = false} by
    ext ω; simp [srwaFlips_eq_top_iff]]
  exact MeasurableSet.iInter fun k ↦ (measurable_evalState k) .of_discrete
lemma lintegral_srwaFlipsReal (G : CNFFormula n) (μ : Measure (ℕ → SRWAState n)) :
    ∫⁻ ω, srwaFlipsReal G ω ∂μ =
      ∑' m : ℕ, μ {ω | ∀ j ≤ m, evalCNF G (ω j).assign = false} := by
  have hm : ∀ m : ℕ, Measurable (fun ω : ℕ → SRWAState n ↦
      if ∀ j ≤ m, evalCNF G (ω j).assign = false then (1 : ℝ≥0∞) else 0) := fun m ↦
    Measurable.ite (measurableSet_unsatPrefix G m) measurable_const measurable_const
  simp_rw [srwaFlipsReal_eq_tsum]; rw [lintegral_tsum (fun m ↦ (hm m).aemeasurable)]
  refine tsum_congr fun m ↦ ?_
  rw [← setLIntegral_one, ← lintegral_indicator (measurableSet_unsatPrefix G m)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases h : ∀ j ≤ m, evalCNF G (ω j).assign = false
  · rw [ite_eq_left_iff.mpr fun nh ↦ (nh h).elim, Set.indicator_of_mem h]
  · rw [ite_eq_right_iff.mpr fun hh ↦ (h hh).elim, Set.indicator_of_notMem h]

lemma srwaFlipsReal_consPath_of_evalCNF_false {G : CNFFormula n} {s₀ : SRWAState n}
    (hs₀ : evalCNF G s₀.assign = false) (ω : ℕ → SRWAState n) :
    srwaFlipsReal G (consPath s₀ ω) = 1 + srwaFlipsReal G ω := by
  rw [srwaFlipsReal_apply, srwaFlips_consPath_of_evalCNF_false hs₀,
    ENat.toENNReal_add, ENat.toENNReal_one, srwaFlipsReal_apply]

lemma srwaFlipsReal_shiftN {G : CNFFormula n} {ω : ℕ → SRWAState n} {c : ℕ}
    (hc : ∀ j < c, evalCNF G (ω j).assign = false) :
    srwaFlipsReal G ω = (c : ℝ≥0∞) + srwaFlipsReal G (shiftN (SRWAState n) c ω) := by
  rw [srwaFlipsReal_apply, srwaFlips_shiftN hc, ENat.toENNReal_add, ENat.toENNReal_coe,
    srwaFlipsReal_apply]

/-- General almost-everywhere one-step relation along a discrete Markov chain path. -/
lemma ae_markovChainLaw_step_rel {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (ν : Measure S)
    (κ : Kernel S S) [IsMarkovKernel κ] (R : S → S → Prop)
    (hR : ∀ s₁, κ s₁ {s₂ | ¬R s₁ s₂} = 0) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw ν κ), ∀ t : ℕ, R (ω t) (ω (t + 1)) := by
  refine ae_all_iff.mpr fun t ↦ ae_iff.mpr ?_
  have hpair : Measurable (fun ω : ℕ → S ↦ (ω t, ω (t + 1))) :=
    (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
  let B : Set (S × S) := {p | ¬R p.1 p.2}
  have hmB : MeasurableSet B := (Set.to_countable B).measurableSet
  change TauCeti.Probability.markovChainLaw ν κ ((fun ω ↦ (ω t, ω (t + 1))) ⁻¹' B) = 0
  rw [← Measure.map_apply hpair hmB, TauCeti.Probability.markovChainLaw_map_pair_succ,
    Measure.compProd_apply hmB]
  exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hmB)).mpr
    (Filter.Eventually.of_forall hR)

/-- Almost-everywhere one-step support invariant along an `SRWA` trajectory. -/
lemma ae_srwa_step_support {G : CNFFormula n} (hG : SatisfiableCNF G)
    (ν : Measure (SRWAState n)) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw ν (srwaKernel G hG)),
      ∀ t : ℕ, if evalCNF G (ω t).assign = true then ω (t + 1) = ⟨(ω t).assign, none⟩
        else ∃ K ∈ unsatClauses G (ω t).assign, ∃ u ∈ K,
          ω (t + 1) = ⟨flipVar (ω t).assign u.var, some K⟩ := by
  let R : SRWAState n → SRWAState n → Prop := fun s₁ s₂ ↦
    if evalCNF G s₁.assign = true then s₂ = ⟨s₁.assign, none⟩
    else ∃ K ∈ unsatClauses G s₁.assign, ∃ u ∈ K, s₂ = ⟨flipVar s₁.assign u.var, some K⟩
  refine ae_markovChainLaw_step_rel ν (srwaKernel G hG) R fun s₁ ↦ ?_
  rw [srwaKernel_apply, ← setLIntegral_one, ← lintegral_indicator .of_discrete]
  by_cases hsat : evalCNF G s₁.assign = true
  · rw [srwaStepPMF_of_evalCNF_true hG hsat, PMF.toMeasure_pure, lintegral_dirac]
    exact Set.indicator_of_notMem
      (by simp only [Set.mem_ofPred_eq, not_not, R, hsat, ↓reduceIte]) _
  · have hunsat : evalCNF G s₁.assign = false := Bool.eq_false_iff.mpr hsat
    rw [lintegral_srwaStepPMF_of_evalCNF_false hG hunsat, mul_eq_zero]; right
    refine Finset.sum_eq_zero fun K hK ↦
      mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun u hu ↦ ?_))
    exact Set.indicator_of_notMem (by
      simp only [Set.mem_ofPred_eq, not_not, R, hunsat, Bool.false_eq_true, ↓reduceIte]
      exact ⟨K, hK, u, hu, rfl⟩) _

lemma ae_srwa_evalCNF_true_absorbing {G : CNFFormula n} (hG : SatisfiableCNF G)
    (ν : Measure (SRWAState n)) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw ν (srwaKernel G hG)),
      ∀ t k : ℕ, t < k → evalCNF G (ω t).assign = true → ω k = ⟨(ω t).assign, none⟩ := by
  refine (ae_srwa_step_support hG ν).mono fun ω hω t k htk hsat ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt htk)
  induction m with
  | zero => have h1 := hω t; simp only [hsat, ↓reduceIte] at h1; exact h1
  | succ m ih =>
    have hk := ih (by omega); have hstep := hω (t + 1 + m)
    have hsat' : evalCNF G (ω (t + 1 + m)).assign = true := by rw [hk]; exact hsat
    simp only [hsat', ↓reduceIte] at hstep
    rw [show t + 1 + (m + 1) = (t + 1 + m) + 1 by omega, hstep, hk]

lemma ae_srwa_chosen_some_mem_unsat {G : CNFFormula n} (hG : SatisfiableCNF G)
    (ν : Measure (SRWAState n)) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw ν (srwaKernel G hG)),
      ∀ t : ℕ, ∀ K : Clause n, (ω (t + 1)).chosen = some K →
        K ∈ unsatClauses G (ω t).assign := by
  refine (ae_srwa_step_support hG ν).mono fun ω hω t K hK ↦ ?_
  have ht := hω t
  by_cases hsat : evalCNF G (ω t).assign = true
  · simp [hsat] at ht; simp [ht] at hK
  · simp only [hsat, Bool.false_eq_true, ↓reduceIte] at ht
    rcases ht with ⟨K', hK', _, _, heq⟩
    exact (Option.some.inj ((congrArg SRWAState.chosen heq).symm.trans hK)) ▸ hK'

/-- On `srwaPathLaw (F ∪ L) hFL α`, `{ω | srwaFlips (F ∪ L) ω = i} ∩ neverSelEvent L` agrees
a.e. with `{ω | srwaFlips (F ∪ L) ω = i} ∩ ⋂ j ∈ Icc 1 i, {selInd L j ω = 0}`. -/
lemma ae_srwa_neverSel_inter_flips_eq {F L : CNFFormula n} (hFL : SatisfiableCNF (F ∪ L))
    (α : Fin n → Bool) (i : ℕ) :
    (neverSelEvent L ∩ {ω | srwaFlips (F ∪ L) ω = (i : ℕ∞)} : Set (ℕ → SRWAState n))
      =ᵐ[srwaPathLaw (F ∪ L) hFL α]
        (⋂ j ∈ Finset.Icc 1 i, {ω | selInd L j ω = 0}) ∩
          {ω | srwaFlips (F ∪ L) ω = (i : ℕ∞)} := by
  rw [srwaPathLaw_def]
  filter_upwards [ae_srwa_evalCNF_true_absorbing hFL (srwaInitLaw α)] with ω hω
  refine ⟨fun ⟨hn, hfl⟩ ↦ ⟨?_, hfl⟩, fun ⟨hIcc, hfl⟩ ↦ ⟨?_, hfl⟩⟩
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact fun j hj ↦ mem_neverSelEvent_iff.mp hn j (Finset.mem_Icc.mp hj).1
  · rw [mem_neverSelEvent_iff]; intro c hc
    by_cases hci : c ≤ i
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hIcc
      exact hIcc c (Finset.mem_Icc.mpr ⟨hc, hci⟩)
    · have hwc := hω i c (Nat.lt_of_not_ge hci) (srwaFlips_eq_coe_iff.mp hfl).1
      rw [selInd_apply, hwc]; simp

/-- Walk-position probability at step `0` (`ex:WalkNotation` (i)). -/
lemma srwaPathLaw_walkAt_zero (G : CNFFormula n) (hG : SatisfiableCNF G) (α β : Fin n → Bool) :
    srwaPathLaw G hG α (walkAtEvent 0 β) = if β = α then 1 else 0 := by
  rw [walkAtEvent_def, show {ω : ℕ → SRWAState n | (ω 0).assign = β} =
        (fun ω : ℕ → SRWAState n ↦ ω 0) ⁻¹' {s | s.assign = β} from rfl,
    ← Measure.map_apply (measurable_evalState 0) .of_discrete, srwaPathLaw_def,
    TauCeti.Probability.markovChainLaw_map_eval_zero, srwaInitLaw_def,
    Measure.dirac_apply' _ .of_discrete]
  by_cases h : β = α <;> simp [h, eq_comm]

/-- On `FirstSel(c + 1)`, the assignment at step `c` cannot satisfy `L`. -/
lemma srwaPathLaw_firstSel_inter_walkAt_eq_zero_of_evalCNF_L_true {F L : CNFFormula n}
    (hFL : SatisfiableCNF (F ∪ L)) (α β : Fin n → Bool) (c : ℕ) (hβ : evalCNF L β = true) :
    srwaPathLaw (F ∪ L) hFL α (firstSelEvent L c ∩ walkAtEvent c β) = 0 := by
  rw [srwaPathLaw_def]
  refine measure_mono_null ?_ (ae_iff.mp (ae_srwa_chosen_some_mem_unsat hFL (srwaInitLaw α)))
  rintro ω ⟨hfs, hwa⟩ hω
  have hsel := (mem_firstSelEvent_iff.mp hfs).1; rw [selInd_apply] at hsel
  have hex : ∃ K ∈ L, (ω (c + 1)).chosen = some K := by by_contra h; simp [h] at hsel
  rcases hex with ⟨K, hKL, hch⟩
  have huns := hω c K hch; rw [mem_walkAtEvent_iff.mp hwa, mem_unsatClauses_iff] at huns
  exact absurd (evalCNF_eq_true_iff.mp hβ K hKL) (by simp [huns.2])

/-- On `FirstSel(c + 1)`, no assignment at any step `t ≤ c` can satisfy `F ∪ L`. -/
lemma srwaPathLaw_firstSel_inter_walkAt_eq_zero_of_evalCNF_true {F L : CNFFormula n}
    (hFL : SatisfiableCNF (F ∪ L)) (α β : Fin n → Bool) (c t : ℕ) (htc : t ≤ c)
    (hβ : evalCNF (F ∪ L) β = true) :
    srwaPathLaw (F ∪ L) hFL α (firstSelEvent L c ∩ walkAtEvent t β) = 0 := by
  rw [srwaPathLaw_def]
  refine measure_mono_null ?_ (ae_iff.mp (ae_srwa_evalCNF_true_absorbing hFL (srwaInitLaw α)))
  rintro ω ⟨hfs, hwa⟩ hω
  have hsel := (mem_firstSelEvent_iff.mp hfs).1
  have hwc := hω t (c + 1) (Nat.lt_succ_of_le htc) ((mem_walkAtEvent_iff.mp hwa).symm ▸ hβ)
  rw [selInd_apply, hwc] at hsel; simp at hsel

private def diffCount {n : ℕ} (α β : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ α i ≠ β i).card
private lemma diffCount_le {n : ℕ} (α β : Fin n → Bool) : diffCount α β ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
private lemma diffCount_eq_zero_iff {n : ℕ} {α β : Fin n → Bool} : diffCount α β = 0 ↔ α = β := by
  simp [diffCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, funext_iff]
private lemma diffCount_flipVar_lt {n : ℕ} {α β : Fin n → Bool} {x : Fin n} (hx : α x ≠ β x) :
    diffCount (flipVar α x) β < diffCount α β := by
  refine Finset.card_lt_card ⟨fun i hi ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases hix : i = x
    · subst hix; rw [flipVar_self] at hi; cases ha : α i <;> cases hb : β i <;> simp_all
    · rwa [flipVar_of_ne α hix] at hi
  · have hxmem : x ∈ Finset.univ.filter fun i : Fin n ↦ α i ≠ β i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hxnot : x ∉ Finset.univ.filter fun i : Fin n ↦ flipVar α x i ≠ β i := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, flipVar_self]
      cases ha : α x <;> cases hb : β x <;> simp_all
    exact hxnot (hsub hxmem)

private noncomputable def minStepProb (n : ℕ) (G : CNFFormula n) : ℝ≥0∞ :=
  ((max G.card 1 : ℕ) * max (Fintype.card (Literal n)) 1 : ℝ≥0∞)⁻¹
private lemma minStepProb_pos (n : ℕ) (G : CNFFormula n) : 0 < minStepProb n G :=
  ENNReal.inv_pos.mpr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
private lemma minStepProb_le_one (n : ℕ) (G : CNFFormula n) : minStepProb n G ≤ 1 := by
  refine ENNReal.inv_le_one.mpr ?_
  exact_mod_cast Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))

private lemma markovChainLaw_dirac_unfold_evalCNF_false {G : CNFFormula n} (hG : SatisfiableCNF G)
    {s₀ : SRWAState n} (hunsat : evalCNF G s₀.assign = false)
    {f : (ℕ → SRWAState n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (srwaKernel G hG)) =
      ((unsatClauses G s₀.assign).card : ℝ≥0∞)⁻¹ *
        ∑ K ∈ unsatClauses G s₀.assign, (K.card : ℝ≥0∞)⁻¹ * ∑ u ∈ K,
          ∫⁻ ω', f (consPath s₀ ω') ∂(TauCeti.Probability.markovChainLaw
            (Measure.dirac ⟨flipVar s₀.assign u.var, some K⟩) (srwaKernel G hG)) := by
  let g : SRWAState n → ℝ≥0∞ := fun s₁ ↦ ∫⁻ ω', f (consPath s₀ ω')
    ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₁) (srwaKernel G hG))
  have h1 := markovChainLaw_dirac_lintegral_unfold (srwaKernel G hG) s₀ hf
  have hsum : (∑ s₁ : SRWAState n, srwaKernel G hG s₀ {s₁} * g s₁) =
      ∫⁻ s₁, g s₁ ∂(srwaStepPMF G hG s₀).toMeasure := by
    rw [lintegral_countable']; simp_rw [srwaKernel_apply_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rw [tsum_eq_sum (s := Finset.univ) (fun x hx ↦ (hx (Finset.mem_univ x)).elim)]
    exact Finset.sum_congr rfl fun s₁ _ ↦ mul_comm _ _
  rw [h1, hsum]; exact lintegral_srwaStepPMF_of_evalCNF_false hG hunsat g

private lemma markovChainLaw_flips_le_pow {G : CNFFormula n} (hG : SatisfiableCNF G)
    {αs : Fin n → Bool} (hαs : evalCNF G αs = true) :
    ∀ d : ℕ, ∀ s₀ : SRWAState n, diffCount s₀.assign αs ≤ d →
      (minStepProb n G) ^ d ≤
        TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (srwaKernel G hG)
          {ω | srwaFlips G ω ≤ (d : ℕ∞)} := by
  intro d; induction d with
  | zero =>
    intro s₀ hd
    have heq : s₀.assign = αs := diffCount_eq_zero_iff.mp (Nat.le_zero.mp hd)
    have h0 : TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (srwaKernel G hG)
        ({ω : ℕ → SRWAState n | srwaFlips G ω ≤ (0 : ℕ∞)})ᶜ = 0 :=
      measure_mono_null (show ({ω : ℕ → SRWAState n | srwaFlips G ω ≤ (0 : ℕ∞)})ᶜ ⊆
          {ω | ω 0 ≠ s₀} from fun ω hω (h0 : ω 0 = s₀) ↦ hω (le_of_eq
          (srwaFlips_eq_zero_of_evalCNF_true (by rw [h0, heq]; exact hαs))))
        (ae_iff.mp (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (srwaKernel G hG) s₀))
    rw [pow_zero, (prob_compl_eq_zero_iff (measurableSet_srwaFlips_le G 0)).mp h0]
  | succ d ih =>
    intro s₀ hd
    by_cases hsat : evalCNF G s₀.assign = true
    · have h0 : TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (srwaKernel G hG)
          ({ω : ℕ → SRWAState n | srwaFlips G ω ≤ ((d + 1 : ℕ) : ℕ∞)})ᶜ = 0 :=
        measure_mono_null (show ({ω : ℕ → SRWAState n | srwaFlips G ω ≤ ((d + 1 : ℕ) : ℕ∞)})ᶜ ⊆
            {ω | ω 0 ≠ s₀} from fun ω hω (h0 : ω 0 = s₀) ↦ hω (by
            change srwaFlips G ω ≤ _
            rw [srwaFlips_eq_zero_of_evalCNF_true (by rw [h0]; exact hsat)]; exact zero_le))
          (ae_iff.mp
            (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (srwaKernel G hG) s₀))
      rw [(prob_compl_eq_zero_iff (measurableSet_srwaFlips_le G (d + 1))).mp h0]
      exact pow_le_one₀ zero_le (minStepProb_le_one n G)
    · have hunsat : evalCNF G s₀.assign = false := Bool.eq_false_iff.mpr hsat
      obtain ⟨K₀, hK₀⟩ := (evalCNF_eq_false_iff_unsatClauses_nonempty G s₀.assign).mp hunsat
      obtain ⟨u₀, hu₀, hu₀t⟩ := evalClause_eq_true_iff.mp
        (evalCNF_eq_true_iff.mp hαs K₀ (mem_unsatClauses_iff.mp hK₀).1)
      have hu₀f := evalClause_eq_false_iff.mp (mem_unsatClauses_iff.mp hK₀).2 u₀ hu₀
      have hdiff_ne : s₀.assign u₀.var ≠ αs u₀.var := fun heq ↦ by
        rw [Literal.eval_def] at hu₀f; simp_all
      have hd' : diffCount (flipVar s₀.assign u₀.var) αs ≤ d :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (diffCount_flipVar_lt hdiff_ne) hd)
      let E : Set (ℕ → SRWAState n) := {ω | srwaFlips G ω ≤ ((d + 1 : ℕ) : ℕ∞)}
      have hmE := measurableSet_srwaFlips_le G (d + 1)
      let φ : Clause n → Literal n → ℝ≥0∞ := fun K u ↦
        ∫⁻ ω', (E.indicator fun _ ↦ (1 : ℝ≥0∞)) (consPath s₀ ω')
          ∂(TauCeti.Probability.markovChainLaw
            (Measure.dirac ⟨flipVar s₀.assign u.var, some K⟩) (srwaKernel G hG))
      rw [← setLIntegral_one, ← lintegral_indicator hmE]
      change minStepProb n G ^ (d + 1) ≤ ∫⁻ ω, E.indicator (fun _ ↦ 1) ω ∂_
      rw [markovChainLaw_dirac_unfold_evalCNF_false hG hunsat
        (Measurable.indicator measurable_const hmE)]
      have hqle : minStepProb n G ≤
          ((unsatClauses G s₀.assign).card : ℝ≥0∞)⁻¹ * (K₀.card : ℝ≥0∞)⁻¹ := by
        rw [minStepProb, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
          (Or.inl (ENNReal.natCast_ne_top _))]
        exact mul_le_mul' (ENNReal.inv_le_inv.mpr (by exact_mod_cast
            (Finset.card_le_card (unsatClauses_subset G s₀.assign)).trans (le_max_left _ _)))
          (ENNReal.inv_le_inv.mpr (by exact_mod_cast
            (Finset.card_le_univ K₀).trans (le_max_left _ _)))
      have hg_ge : (minStepProb n G) ^ d ≤ φ K₀ u₀ := by
        refine (ih ⟨flipVar s₀.assign u₀.var, some K₀⟩ hd').trans_eq ?_
        have hpre : consPath s₀ ⁻¹' E = {ω' : ℕ → SRWAState n | srwaFlips G ω' ≤ (d : ℕ∞)} := by
          ext ω'; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E,
            srwaFlips_consPath_of_evalCNF_false hunsat]
          cases srwaFlips G ω' with | top => simp | coe m => norm_cast; omega
        rw [← hpre, ← setLIntegral_one, ← lintegral_indicator (measurable_consPath s₀ hmE)]; rfl
      have hle_u : φ K₀ u₀ ≤ ∑ u ∈ K₀, φ K₀ u :=
        Finset.single_le_sum (f := φ K₀) (fun _ _ ↦ zero_le) hu₀
      have hle_K : (K₀.card : ℝ≥0∞)⁻¹ * ∑ u ∈ K₀, φ K₀ u ≤
          ∑ K ∈ unsatClauses G s₀.assign, (K.card : ℝ≥0∞)⁻¹ * ∑ u ∈ K, φ K u :=
        Finset.single_le_sum (f := fun K ↦ (K.card : ℝ≥0∞)⁻¹ * ∑ u ∈ K, φ K u)
          (fun _ _ ↦ zero_le) hK₀
      refine le_trans (le_of_eq (pow_succ _ _))
        ((mul_le_mul_of_nonneg_left hqle zero_le).trans ?_)
      rw [mul_comm (minStepProb n G ^ d), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (hg_ge.trans hle_u) zero_le).trans hle_K) zero_le

private lemma markovChainLaw_unsat_prefix_le_pow {G : CNFFormula n} (hG : SatisfiableCNF G)
    (s₀ : SRWAState n) (k : ℕ) :
    TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (srwaKernel G hG)
        {ω | ∀ j < k * (n + 1), evalCNF G (ω j).assign = false} ≤
      (1 - (minStepProb n G) ^ n) ^ k := by
  obtain ⟨αs, hαs⟩ := (satisfiableCNF_iff G).mp hG
  induction k generalizing s₀ with
  | zero => simp
  | succ k ih =>
    let c := k * (n + 1)
    let μ₀ := TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (srwaKernel G hG)
    let A : (Fin n → Bool) → Set (Fin (c + 1) → SRWAState n) := fun β ↦
      {w | (∀ j : Fin c, evalCNF G (w (Fin.castSucc j)).assign = false) ∧
        (w (Fin.last c)).assign = β}
    have hAm : ∀ β, MeasurableSet (A β) := fun β ↦ (Set.to_countable _).measurableSet
    have hs_meas : MeasurableSet {ω : ℕ → SRWAState n |
        ∀ j ≤ n, evalCNF G (shiftN (SRWAState n) c ω j).assign = false} :=
      (measurableSet_unsatPrefix G n).preimage (measurable_shiftN c)
    have hpart : {ω : ℕ → SRWAState n | ∀ j < (k + 1) * (n + 1), evalCNF G (ω j).assign = false} =
        ⋃ β : Fin n → Bool, (TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A β) ∩
          {ω | ∀ j ≤ n, evalCNF G (shiftN (SRWAState n) c ω j).assign = false} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        TauCeti.Probability.prefixProj_apply, A, shiftN_apply]
      constructor
      · intro h; refine ⟨(ω c).assign, ⟨fun j ↦ h j.1 (Nat.lt_of_lt_of_le j.2
          (Nat.mul_le_mul_right _ (Nat.le_succ k))), rfl⟩, fun j hj ↦ h (j + c) ?_⟩
        rw [Nat.succ_mul]; dsimp only [c]; omega
      · rintro ⟨β, ⟨h1, _⟩, h3⟩ j hj; rw [Nat.succ_mul] at hj
        by_cases hjc : j < c
        · exact h1 ⟨j, hjc⟩
        · simpa [Nat.sub_add_cancel (Nat.le_of_not_lt hjc)] using
            h3 (j - c) (by dsimp only [c]; omega)
    let S_n : Set (ℕ → Fin n → Bool) := {αp | ∀ j ≤ n, evalCNF G (αp j) = false}
    have hmS_n : MeasurableSet S_n := by
      rw [show S_n = ⋂ j ∈ Finset.range (n + 1), (fun αp ↦ αp j) ⁻¹' {α | evalCNF G α = false} by
        ext; simp [S_n]]
      exact Finset.measurableSet_biInter _ fun j _ ↦ (measurable_pi_apply j) .of_discrete
    let g : (ℕ → Fin n → Bool) → ℝ≥0∞ := S_n.indicator fun _ ↦ 1
    have hgm : Measurable g := Measurable.indicator measurable_const hmS_n
    have hdisj : Pairwise (Disjoint on fun β : Fin n → Bool ↦
        (TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A β) ∩
          {ω | ∀ j ≤ n, evalCNF G (shiftN (SRWAState n) c ω j).assign = false}) :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne ((h1.2).symm.trans h2.2)
    have hm_set : ∀ β : Fin n → Bool, MeasurableSet
        ((TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A β) ∩
          {ω | ∀ j ≤ n, evalCNF G (shiftN (SRWAState n) c ω j).assign = false}) := fun β ↦
      ((TauCeti.Probability.measurable_prefixProj (c + 1)) (hAm β)).inter hs_meas
    rw [hpart, measure_iUnion hdisj hm_set, tsum_fintype]
    have hterm : ∀ β : Fin n → Bool,
        μ₀ ((TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A β) ∩
          {ω | ∀ j ≤ n, evalCNF G (shiftN (SRWAState n) c ω j).assign = false}) ≤
          μ₀ (TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A β) *
            (1 - (minStepProb n G) ^ n) := fun β ↦ by
      have hind : μ₀ ((TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A β) ∩
            {ω | ∀ j ≤ n, evalCNF G (shiftN (SRWAState n) c ω j).assign = false}) =
          ∫⁻ ω in TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A β,
            g (fun t ↦ (shiftN (SRWAState n) c ω t).assign) ∂μ₀ := by
        rw [← setLIntegral_one, inter_comm, ← setLIntegral_indicator hs_meas]
        refine setLIntegral_congr_fun
          ((TauCeti.Probability.measurable_prefixProj (c + 1)) (hAm β)) fun ω _ ↦ ?_
        dsimp only [g]
        by_cases h : ∀ j ≤ n, evalCNF G (shiftN (SRWAState n) c ω j).assign = false
        · have h1 : ω ∈ {ω : ℕ → SRWAState n |
              ∀ j ≤ n, evalCNF G (shiftN (SRWAState n) c ω j).assign = false} := h
          have h2 : (fun t ↦ (shiftN (SRWAState n) c ω t).assign) ∈ S_n := h
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h1 : ω ∉ {ω : ℕ → SRWAState n |
              ∀ j ≤ n, evalCNF G (shiftN (SRWAState n) c ω j).assign = false} := h
          have h2 : (fun t ↦ (shiftN (SRWAState n) c ω t).assign) ∉ S_n := h
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [hind]; dsimp only [μ₀]
      rw [markovChainLaw_dirac_setLIntegral_prefixProj_shiftN (srwaKernel G hG) SRWAState.assign
        measurable_from_top (fun _ _ h ↦ srwaKernel_congr_assign G hG h) c s₀ ⟨β, none⟩ β rfl
        (hAm β) (fun _ hw ↦ hw.2) hgm]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hsub : ∫⁻ ω, g (fun t ↦ (ω t).assign)
            ∂(TauCeti.Probability.markovChainLaw (Measure.dirac ⟨β, none⟩) (srwaKernel G hG)) =
          TauCeti.Probability.markovChainLaw (Measure.dirac ⟨β, none⟩) (srwaKernel G hG)
            ({ω | srwaFlips G ω ≤ (n : ℕ∞)})ᶜ := by
        rw [← setLIntegral_one, ← lintegral_indicator (measurableSet_srwaFlips_le G n).compl]
        refine lintegral_congr fun ω ↦ ?_
        have heq : (fun t ↦ (ω t).assign) ∈ S_n ↔
            ω ∈ ({ω : ℕ → SRWAState n | srwaFlips G ω ≤ (n : ℕ∞)})ᶜ := by
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, coe_lt_srwaFlips_iff, S_n]
        by_cases h : (fun t ↦ (ω t).assign) ∈ S_n
        · dsimp only [g]; rw [Set.indicator_of_mem h, Set.indicator_of_mem (heq.mp h)]
        · dsimp only [g]; rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (heq.not.mp h)]
      rw [hsub, measure_compl (measurableSet_srwaFlips_le G n) (measure_ne_top _ _), measure_univ]
      exact tsub_le_tsub_left
        (markovChainLaw_flips_le_pow hG hαs n ⟨β, none⟩ (diffCount_le _ _)) 1
    refine (Finset.sum_le_sum fun β _ ↦ hterm β).trans ?_; rw [← Finset.sum_mul, pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    have hU : (⋃ β : Fin n → Bool, TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A β) =
        {ω | ∀ j < c, evalCNF G (ω j).assign = false} := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_preimage, TauCeti.Probability.prefixProj_apply,
        Set.mem_ofPred_eq, A]
      exact ⟨fun ⟨_, h1, _⟩ j hj ↦ h1 ⟨j, hj⟩, fun h ↦ ⟨(ω c).assign, fun j ↦ h j.1 j.2, rfl⟩⟩
    have hdisjA : Pairwise (Disjoint on fun β : Fin n → Bool ↦
        TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A β) := fun _ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne ((h1.2).symm.trans h2.2)
    have hsumU : (∑ β : Fin n → Bool,
        μ₀ (TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A β)) =
        μ₀ (⋃ β : Fin n → Bool,
          TauCeti.Probability.prefixProj (SRWAState n) (c + 1) ⁻¹' A β) := by
      rw [measure_iUnion hdisjA
          (fun β ↦ (TauCeti.Probability.measurable_prefixProj (c + 1)) (hAm β)), tsum_fintype]
    rw [hsumU, hU]; exact ih s₀

/-- Almost-sure termination: never reaching a satisfying assignment has measure `0`. -/
lemma srwaPathLaw_flips_eq_top_eq_zero (G : CNFFormula n) (hG : SatisfiableCNF G)
    (α : Fin n → Bool) : srwaPathLaw G hG α {ω | srwaFlips G ω = ⊤} = 0 := by
  let r := 1 - (minStepProb n G) ^ n
  have hr : r < 1 := ENNReal.sub_lt_self (by norm_num) one_ne_zero
    (ENNReal.pow_pos (minStepProb_pos n G) n).ne'
  have hle : ∀ k : ℕ, srwaPathLaw G hG α {ω | srwaFlips G ω = ⊤} ≤ r ^ k := fun k ↦ by
    rw [srwaPathLaw_def, srwaInitLaw_def]
    refine le_trans (measure_mono ?_) (markovChainLaw_unsat_prefix_le_pow hG ⟨α, none⟩ k)
    exact fun ω hω j _ ↦ srwaFlips_eq_top_iff.mp hω j
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) (Filter.Eventually.of_forall hle)) zero_le

lemma srwaUniformPathLaw_flips_eq_top_eq_zero (G : CNFFormula n) (hG : SatisfiableCNF G) :
    srwaUniformPathLaw G hG {ω | srwaFlips G ω = ⊤} = 0 := by
  rw [law_of_total_probability_ennreal_fintype (B := initEvent)
    (measurableSet_srwaFlips_eq_top G) measurableSet_initEvent
    pairwise_disjoint_initEvent iUnion_initEvent]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [srwaUniformPathLaw_cond_initEvent, srwaPathLaw_flips_eq_top_eq_zero, zero_mul]

/-- Expected runtime from any starting assignment `α` is finite (`< ⊤`). -/
lemma srwaPathLaw_expectedFlips_lt_top (G : CNFFormula n) (hG : SatisfiableCNF G)
    (α : Fin n → Bool) : ∫⁻ ω, srwaFlipsReal G ω ∂(srwaPathLaw G hG α) < ⊤ := by
  let r := 1 - (minStepProb n G) ^ n
  let a : ℕ → ℝ≥0∞ := fun m ↦ srwaPathLaw G hG α {ω | ∀ j ≤ m, evalCNF G (ω j).assign = false}
  have ha_le : ∀ k j : ℕ, a (k * (n + 1) + j) ≤ r ^ k := fun k j ↦ by
    rw [show a (k * (n + 1) + j) = srwaPathLaw G hG α
        {ω | ∀ i ≤ k * (n + 1) + j, evalCNF G (ω i).assign = false} from rfl,
      srwaPathLaw_def, srwaInitLaw_def]
    refine le_trans (measure_mono ?_) (markovChainLaw_unsat_prefix_le_pow hG ⟨α, none⟩ k)
    exact fun ω hω i hi ↦ hω i (by omega)
  have hsum_range : ∀ K : ℕ, ∑ m ∈ Finset.range (K * (n + 1)), a m ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * ∑ k ∈ Finset.range K, r ^ k := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.succ_mul, Finset.sum_range_add]
      conv_rhs => rw [Finset.sum_range_succ, mul_add]
      refine add_le_add ih ((Finset.sum_le_sum fun j _ ↦ ha_le K j).trans_eq ?_)
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htsum_le : ∑' m : ℕ, a m ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (1 - r)⁻¹ := by
    rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    let K := s.sup id + 1
    have hsK : s ⊆ Finset.range (K * (n + 1)) := fun m hm ↦ Finset.mem_range.mpr (by
      have hm1 : m ≤ s.sup id := Finset.le_sup (f := id) hm
      have hK : K ≤ K * (n + 1) := Nat.le_mul_of_pos_right K (Nat.succ_pos n)
      omega)
    refine (Finset.sum_le_sum_of_subset hsK).trans ((hsum_range K).trans ?_)
    rw [← ENNReal.tsum_geometric r]
    exact mul_le_mul_of_nonneg_left (sum_le_tsum _) zero_le
  have hr : r < 1 := ENNReal.sub_lt_self (by norm_num) one_ne_zero
    (ENNReal.pow_pos (minStepProb_pos n G) n).ne'
  rw [lintegral_srwaFlipsReal]
  exact lt_of_le_of_lt htsum_le (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
    (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr)))

lemma srwaUniformPathLaw_expectedFlips_lt_top (G : CNFFormula n) (hG : SatisfiableCNF G) :
    ∫⁻ ω, srwaFlipsReal G ω ∂(srwaUniformPathLaw G hG) < ⊤ := by
  rw [law_of_total_expectation_ennreal_fintype (B := initEvent) (srwaFlipsReal G)
    measurableSet_initEvent pairwise_disjoint_initEvent iUnion_initEvent]
  refine ENNReal.sum_lt_top.mpr fun α _ ↦ ENNReal.mul_lt_top ?_ (measure_lt_top _ _)
  rw [srwaUniformPathLaw_cond_initEvent]; exact srwaPathLaw_expectedFlips_lt_top G hG α

/-- Bellman equation for expected SRWA runtime from a falsifying assignment `α`. -/
lemma srwaPathLaw_expectedFlips_bellman (G : CNFFormula n) (hG : SatisfiableCNF G)
    {α : Fin n → Bool} (hunsat : evalCNF G α = false) :
    ∫⁻ ω, srwaFlipsReal G ω ∂(srwaPathLaw G hG α) = 1 + ((unsatClauses G α).card : ℝ≥0∞)⁻¹ *
      ∑ K ∈ unsatClauses G α, (K.card : ℝ≥0∞)⁻¹ * ∑ u ∈ K,
        ∫⁻ ω, srwaFlipsReal G ω ∂(srwaPathLaw G hG (flipVar α u.var)) := by
  rw [srwaPathLaw_unfold_lintegral G hG hunsat (measurable_srwaFlipsReal G)]
  have hterm : ∀ K ∈ unsatClauses G α, ∀ u ∈ K,
      ∫⁻ ω', srwaFlipsReal G (consPath ⟨α, none⟩ ω')
        ∂(TauCeti.Probability.markovChainLaw (Measure.dirac ⟨flipVar α u.var, some K⟩)
          (srwaKernel G hG)) =
        1 + ∫⁻ ω, srwaFlipsReal G ω ∂(srwaPathLaw G hG (flipVar α u.var)) := fun K _ u _ ↦ by
    have hcon : ∀ ω' : ℕ → SRWAState n,
        srwaFlipsReal G (consPath ⟨α, none⟩ ω') = 1 + assignFlips G (assignPath ω') := fun ω' ↦ by
      rw [srwaFlipsReal_consPath_of_evalCNF_false hunsat, srwaFlipsReal_eq_assignFlips]
    simp_rw [hcon]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]; congr 1
    have hmap : (TauCeti.Probability.markovChainLaw (Measure.dirac ⟨flipVar α u.var, some K⟩)
          (srwaKernel G hG)).map assignPath =
        (TauCeti.Probability.markovChainLaw (Measure.dirac ⟨flipVar α u.var, none⟩)
          (srwaKernel G hG)).map assignPath := by
      rw [assignPath_def]
      exact markovChainLaw_dirac_map_projPath_congr (srwaKernel G hG) SRWAState.assign
        measurable_from_top (fun _ _ h ↦ srwaKernel_congr_assign G hG h) rfl
    rw [← lintegral_map (measurable_assignFlips G) measurable_assignPath, hmap,
      lintegral_map (measurable_assignFlips G) measurable_assignPath]
    simp_rw [← srwaFlipsReal_eq_assignFlips]; rw [srwaPathLaw_def, srwaInitLaw_def]
  have hU := (evalCNF_eq_false_iff_unsatClauses_nonempty G α).mp hunsat
  have hKsum : ∀ K ∈ unsatClauses G α, (K.card : ℝ≥0∞)⁻¹ *
      ∑ u ∈ K, ∫⁻ ω', srwaFlipsReal G (consPath ⟨α, none⟩ ω')
        ∂(TauCeti.Probability.markovChainLaw (Measure.dirac ⟨flipVar α u.var, some K⟩)
          (srwaKernel G hG)) =
      1 + (K.card : ℝ≥0∞)⁻¹ *
        ∑ u ∈ K, ∫⁻ ω, srwaFlipsReal G ω ∂(srwaPathLaw G hG (flipVar α u.var)) := fun K hK ↦ by
    rw [Finset.sum_congr rfl (fun u hu ↦ hterm K hK u hu), Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one, mul_add,
      ENNReal.inv_mul_cancel
        (Nat.cast_ne_zero.mpr (clauseNonempty_of_mem_unsatClauses hG hK).card_ne_zero)
        (ENNReal.natCast_ne_top _)]
  rw [Finset.sum_congr rfl hKsum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, mul_add, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hU.card_ne_zero)
      (ENNReal.natCast_ne_top _)]

end HittingTimeAndTermination

end Papers.arxiv_2210_13159
