module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christo Kurisummoottil Thomas, Walid Saad,
   "Neuro-Symbolic Causal Reasoning Meets Signaling Game for Emergent Semantic Communications",
   arXiv:2210.12040 (v1), https://arxiv.org/abs/2210.12040. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12040.Defs

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Signaling Game Equilibria, Refutations, and Semantic Voronoi Partitions (`arXiv:2210.12040v1`)

Formalization of the two-player contextual signaling game analysis from Section III.D-E and
Appendices C-D of Thomas and Saad (`arXiv:2210.12040v1`), under standard Lean axioms:

1. **Proposition 1 (`Solution_NashEq`, Eq. 10-11, `main.tex:599-623`)**:
   - `prop1SpeakerUpdate` and `prop1ListenerUpdate` define the speaker and listener alternating
     updates from Eq. (10) and Eq. (11).
   - `prop1_speaker_eq10_not_localNE` and `prop1_speaker_eq10_normalized_not_localNE`: formal
     refutations showing both raw and normalized Eq. (10) fail speaker local optimality (and
     local Nash equilibrium) on a concrete strictly Slater-feasible finite signaling game for
     every `λ_s ≥ 0` and `α`.
   - `listenerUtility_convexOn_nonneg` and `listenerUtility_convex_in_listener`: convexity of the
     listener objective `πl ↦ G.listenerUtility πs πl c`.
   - `prop1_listener_eq11_uniform_suboptimal`: formal refutation on a strictly positive similarity
     and strictly positive informative speaker-policy game showing the normalized Eq. (11) fixed
     point at the uniform listener policy fails local NE optimality.
2. **Proposition 2 (`Solution_NashEq_Convergence`, `main.tex:631-634`)**:
   - `alg1InitPolicies` and `listenerTaylorSurrogate` model Algorithm 1 (`main.tex:656`) and the
     Taylor/MM surrogate (`main.tex:1156-1169`).
   - `prop2_unif_listener_is_global_min` and `prop2_alg1_not_converge_localNE`: formal refutation
     on a strictly positive similarity game showing Algorithm 1 initialized at uniform policies
     stays at a normalized Eq. (11) / surrogate stationary point that is actually a global
     minimizer of `listenerUtility` and not a local Nash equilibrium.
3. **Theorem 1 (`analysis_NashEq`, `main.tex:682-692`, Appendix D `1185-1212`)**:
   - `expectedSpeakerSemanticInfo_nonneg_of_valid` and `theorem1_part1_uniform_optimal`: Part 1
     (global optimality of the uniform speaker policy and marginal Shannon entropy `log |U|`).
   - `theorem1_part2_bijection_false`: formal refutation of Part 2 (`λ_s > 1` separating
     bijection claim), both when `|U| ≠ |W|` and when `|W| = |U| = 2`, with strictly positive
     policies.
   - `theorem1_part3_pooling_zero_info` and `isValidListenerPolicy_jointPrior`: Part 3 (zero
     speaker and listener semantic information for pooling policies, and validity of the joint
     prior listener policy over arbitrary finite context spaces).
   - `expectedSemanticDistance`, `semanticDistance_self`, `semanticDistance_nonneg`,
     `theorem1_part4_voronoi_minimizes_semanticDistance`,
     `theorem1_part4_bayesian_decoder_optimal`, and `theorem1_part4_exists_voronoi_equilibrium`:
     Part 4 (Voronoi cell characterization, Bayesian decoder optimality, and existence of a joint
     Voronoi-Bayesian equilibrium).

## Source correspondence

- `main.tex` (`arXiv:2210.12040v1`): Section III.D-E
  (`Solution_NashEq`, `Solution_NashEq_Convergence`, `alg_ta_CSG`, `analysis_NashEq`) and
  Appendices C-D (`Proof_Solution_NashEq`, `proof_analysis_NashEq`).

## Formalization notes

See `Papers/arxiv_2210_12040/README.md` (`## Formalization Notes`) for details of the formal
refutations formalized here.
-/

public section

namespace Papers.arxiv_2210_12040

open InformationTheory ProbabilityTheory
open SignalingGame (IsSeparatingPolicy IsPoolingPolicy)
open scoped BigOperators

/-! ### 1. General Marginal and Information-Theoretic Helpers -/

section GeneralHelpers

private lemma signalMarg_nonneg {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) {πs : W → U → ℝ} (hπs : IsValidSpeakerPolicy πs)
    (c : C) (u : U) : 0 ≤ G.signalMarg πs c u := by
  rw [SignalingGame.signalMarg_def]
  exact Finset.sum_nonneg fun z _ ↦
    mul_nonneg ((isValidSpeakerPolicy_iff.mp hπs z).nonneg u) ((G.hStateCond c).nonneg z)

private lemma sum_signalMarg {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) {πs : W → U → ℝ} (hπs : IsValidSpeakerPolicy πs) (c : C) :
    ∑ u : U, G.signalMarg πs c u = 1 := by
  simp only [SignalingGame.signalMarg_def]
  rw [Finset.sum_comm]
  calc
    ∑ z : W, ∑ u : U, πs z u * G.stateCond c z
      = ∑ z : W, (∑ u : U, πs z u) * G.stateCond c z := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ z : W, G.stateCond c z := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [(isValidSpeakerPolicy_iff.mp hπs z).sum_eq_one, one_mul]
    _ = 1 := (G.hStateCond c).sum_eq_one

private lemma isProbDist_signalMarg {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) {πs : W → U → ℝ} (hπs : IsValidSpeakerPolicy πs) (c : C) :
    IsProbDist (G.signalMarg πs c) :=
  isProbDist_iff.mpr ⟨signalMarg_nonneg G hπs c, sum_signalMarg G hπs c⟩

private lemma eq_zero_of_signalMarg_eq_zero {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) {πs : W → U → ℝ} (hπs : IsValidSpeakerPolicy πs)
    {c : C} {z : W} (hz : G.stateCond c z ≠ 0) {u : U}
    (hm : G.signalMarg πs c u = 0) : πs z u = 0 := by
  rw [SignalingGame.signalMarg_def] at hm
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun z' _ ↦
    mul_nonneg ((isValidSpeakerPolicy_iff.mp hπs z').nonneg u)
      ((G.hStateCond c).nonneg z')).mp hm z (Finset.mem_univ z)
  exact (mul_eq_zero.mp hterm).resolve_right hz

/-- Nonnegativity of expected speaker semantic information for any valid speaker policy. -/
theorem expectedSpeakerSemanticInfo_nonneg_of_valid {C W U : Type*}
    [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) (c : C) {πs : W → U → ℝ} (hπs : IsValidSpeakerPolicy πs) :
    0 ≤ G.expectedSpeakerSemanticInfo πs c := by
  rw [SignalingGame.expectedSpeakerSemanticInfo_def]
  refine Finset.sum_nonneg fun z _ ↦ ?_
  by_cases hz : G.stateCond c z = 0
  · simp [hz]
  · have hkl : 0 ≤ discreteKLDiv (πs z) (G.signalMarg πs c) :=
      discreteKLDiv_nonneg (isValidSpeakerPolicy_iff.mp hπs z).nonneg
        (signalMarg_nonneg G hπs c) (isValidSpeakerPolicy_iff.mp hπs z).sum_eq_one
        (sum_signalMarg G hπs c) fun u hu ↦ eq_zero_of_signalMarg_eq_zero G hπs hz hu
    rw [discreteKLDiv_eq_sum] at hkl
    exact mul_nonneg (mul_nonneg ((G.hStateCond c).nonneg z) hkl) (G.hSemInfoNonneg c z)

private lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma log_two_le_ten : Real.log 2 ≤ 10 := by
  have h2 : (2 : ℝ) < Real.exp 10 := by
    have := Real.add_one_lt_exp (show (10 : ℝ) ≠ 0 by norm_num)
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h2 |>.le

private lemma eq_zero_of_pi_mix_open {α : Type*} [TopologicalSpace α]
    {S : Set α} (hS : IsOpen S) {f : ℝ → α} (hf : Continuous f) {x₀ : α} (hx₀ : f 0 = x₀)
    (hxS : x₀ ∈ S) : ∃ ε ∈ Set.Ioo (0 : ℝ) 1, f ε ∈ S := by
  have hOpen : IsOpen (f ⁻¹' S) := hS.preimage hf
  have h0 : (0 : ℝ) ∈ f ⁻¹' S := by simpa [hx₀] using hxS
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hOpen 0 h0
  refine ⟨min (δ / 2) (1 / 2), ⟨lt_min (half_pos hδpos) (by norm_num), ?_⟩, ?_⟩
  · exact (min_le_right _ _).trans_lt (by norm_num)
  · apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_pos (lt_min (half_pos hδpos) (by norm_num))]
    exact (min_le_left _ _).trans_lt (half_lt_self hδpos)

end GeneralHelpers

/-! ### 2. Proposition 1: Update Formulas, Formal Refutations, and Listener Convexity -/

section Proposition1

/-- Speaker policy update rule derived from the Lagrangian first-order condition. -/
noncomputable def prop1SpeakerUpdate {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) (c : C) (πPrev : U → ℝ) (πl : U → W × C → ℝ)
    (α : W → ℝ) (lamS : ℝ) (z : W) (u : U) : ℝ :=
  πPrev u * Real.exp
    ((-1 / (G.stateSemanticInfo c z * G.stateCond c z)) *
      (lamS * (G.transmitCost u - Real.log (πl u (z, c))) - α z) - 1)

/-- Definitional equality for `prop1SpeakerUpdate`. -/
lemma prop1SpeakerUpdate_def {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) (c : C) (πPrev : U → ℝ) (πl : U → W × C → ℝ)
    (α : W → ℝ) (lamS : ℝ) :
    prop1SpeakerUpdate G c πPrev πl α lamS = fun z u ↦
      πPrev u * Real.exp
        ((-1 / (G.stateSemanticInfo c z * G.stateCond c z)) *
          (lamS * (G.transmitCost u - Real.log (πl u (z, c))) - α z) - 1) := by
  rfl

/-- Evaluation lemma for `prop1SpeakerUpdate`. -/
@[simp] lemma prop1SpeakerUpdate_apply {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) (c : C) (πPrev : U → ℝ) (πl : U → W × C → ℝ)
    (α : W → ℝ) (lamS : ℝ) (z : W) (u : U) :
    prop1SpeakerUpdate G c πPrev πl α lamS z u =
      πPrev u * Real.exp
        ((-1 / (G.stateSemanticInfo c z * G.stateCond c z)) *
          (lamS * (G.transmitCost u - Real.log (πl u (z, c))) - α z) - 1) := by
  rfl

/-- Listener policy update rule derived from the linearized Lagrangian first-order condition. -/
noncomputable def prop1ListenerUpdate {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) (c : C) (πs : W → U → ℝ) (πlPrev : U → W × C → ℝ)
    (α : U → ℝ) (z : W) (u : U) (p : W × C) : ℝ :=
  (G.signalMarg πs c u)⁻¹ * Real.exp
    ((-1 / (πs z u * G.stateSemanticInfo c p.1 * G.similarity p.1 z)) *
      (α u - πs z u * G.stateSemanticInfo c p.1 * G.similarity p.1 z *
        Real.log (πlPrev u p)))

/-- Definitional equality for `prop1ListenerUpdate`. -/
lemma prop1ListenerUpdate_def {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) (c : C) (πs : W → U → ℝ) (πlPrev : U → W × C → ℝ)
    (α : U → ℝ) (z : W) :
    prop1ListenerUpdate G c πs πlPrev α z = fun u p ↦
      (G.signalMarg πs c u)⁻¹ * Real.exp
        ((-1 / (πs z u * G.stateSemanticInfo c p.1 * G.similarity p.1 z)) *
          (α u - πs z u * G.stateSemanticInfo c p.1 * G.similarity p.1 z *
            Real.log (πlPrev u p))) := by
  rfl

/-- Evaluation lemma for `prop1ListenerUpdate`. -/
@[simp] lemma prop1ListenerUpdate_apply {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) (c : C) (πs : W → U → ℝ) (πlPrev : U → W × C → ℝ)
    (α : U → ℝ) (z : W) (u : U) (p : W × C) :
    prop1ListenerUpdate G c πs πlPrev α z u p =
      (G.signalMarg πs c u)⁻¹ * Real.exp
        ((-1 / (πs z u * G.stateSemanticInfo c p.1 * G.similarity p.1 z)) *
          (α u - πs z u * G.stateSemanticInfo c p.1 * G.similarity p.1 z *
            Real.log (πlPrev u p))) := by
  rfl

/-- Concrete two-state, two-signal signaling game used to refute Eq. (10) speaker optimality. -/
noncomputable def prop1SpeakerGame : SignalingGame (Fin 1) (Fin 2) (Fin 2) where
  ctxPrior := fun _ ↦ 1
  hCtxPrior := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩
  stateCond := fun _ z ↦ if z = 0 then 1 / 4 else 3 / 4
  hStateCond := fun _ ↦ isProbDist_iff.mpr
    ⟨fun z ↦ by fin_cases z <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  stateSemanticInfo := fun _ _ ↦ 1
  hSemInfoNonneg := fun _ _ ↦ by norm_num
  similarity := fun z₁ z₂ ↦ if z₁ = z₂ then 1 else 0
  hSimMem := fun z₁ z₂ ↦ by
    split_ifs <;> [exact unitInterval.one_mem; exact unitInterval.zero_mem]
  transmitCost := fun u ↦ if u = 0 then 0 else 1
  costBound := Real.log 2 + 1 / 4

private lemma prop1SpeakerGame_cost_eval (πs : Fin 2 → Fin 2 → ℝ) :
    let πl : Fin 2 → Fin 2 × Fin 1 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
    prop1SpeakerGame.expectedCostSurprisal πs πl 0 =
      ∑ u : Fin 2, prop1SpeakerGame.signalMarg πs 0 u *
        ((if u = 0 then (0 : ℝ) else 1) + Real.log 2) := by
  intro πl
  rw [SignalingGame.expectedCostSurprisal_def]
  simp only [SignalingGame.signalMarg_def, prop1SpeakerGame, πl, one_div, Real.log_inv,
    sub_neg_eq_add]
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte]
  ring

private lemma prop1SpeakerGame_eq10_not_localNE (lamS : ℝ) (hLam : 0 ≤ lamS)
    (α : Fin 2 → ℝ) :
    let πPrev : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let πl : Fin 2 → Fin 2 × Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    let πs := prop1SpeakerUpdate prop1SpeakerGame 0 πPrev πl α lamS
    (¬ (IsValidSpeakerPolicy πs ∧
      prop1SpeakerGame.expectedCostSurprisal πs πl 0 ≤ prop1SpeakerGame.costBound ∧
      ∃ Ms : Set (Fin 2 → Fin 2 → ℝ), IsOpen Ms ∧ πs ∈ Ms ∧
        ∀ πs' ∈ Ms, IsValidSpeakerPolicy πs' →
          prop1SpeakerGame.expectedCostSurprisal πs' πl 0 ≤ prop1SpeakerGame.costBound →
          prop1SpeakerGame.speakerUtility πs' 0 ≤ prop1SpeakerGame.speakerUtility πs 0)) ∧
    ¬ prop1SpeakerGame.IsLocalSignalingNE 0 πs πl := by
  let G := prop1SpeakerGame
  let πPrev : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let πl : Fin 2 → Fin 2 × Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  set πs := prop1SpeakerUpdate G 0 πPrev πl α lamS
  have hSpkNotOpt :
      ¬ (IsValidSpeakerPolicy πs ∧
        G.expectedCostSurprisal πs πl 0 ≤ G.costBound ∧
        ∃ Ms : Set (Fin 2 → Fin 2 → ℝ), IsOpen Ms ∧ πs ∈ Ms ∧
          ∀ πs' ∈ Ms, IsValidSpeakerPolicy πs' →
            G.expectedCostSurprisal πs' πl 0 ≤ G.costBound →
            G.speakerUtility πs' 0 ≤ G.speakerUtility πs 0) := by
    rintro ⟨hValid, hFeas, ⟨Ms, hMsOpen, hπsMs, hMax⟩⟩
    rcases hLam.eq_or_lt with rfl | hLamPos
    · have hEq : ∀ z : Fin 2, πs z 0 = πs z 1 := fun z ↦ by
        simp [πs, prop1SpeakerUpdate_apply, πPrev]
      have hHalf : ∀ z : Fin 2, πs z 0 = 1 / 2 ∧ πs z 1 = 1 / 2 := fun z ↦ by
        have hsum := (isValidSpeakerPolicy_iff.mp hValid z).sum_eq_one
        rw [Fin.sum_univ_two] at hsum
        have hEz := hEq z
        exact ⟨by linarith, by linarith⟩
      have hCost : G.expectedCostSurprisal πs πl 0 = Real.log 2 + 1 / 2 := by
        rw [prop1SpeakerGame_cost_eval πs]
        simp only [SignalingGame.signalMarg_def, prop1SpeakerGame, (hHalf 0).1, (hHalf 1).1,
          (hHalf 0).2, (hHalf 1).2, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
        ring
      have hBound : G.costBound = Real.log 2 + 1 / 4 := rfl
      linarith
    · have hπs_pos : ∀ z u : Fin 2, 0 < πs z u := fun z u ↦
        mul_pos (by norm_num [πPrev]) (Real.exp_pos _)
      have hRatio0 : πs 0 0 / πs 0 1 = Real.exp (4 * lamS) := by
        simp only [πs, prop1SpeakerUpdate_apply, πPrev, πl, G, prop1SpeakerGame]
        rw [mul_div_mul_left _ _ (by norm_num), ← Real.exp_sub]
        congr 1
        simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
        ring
      have hRatio1 : πs 1 0 / πs 1 1 = Real.exp (4 / 3 * lamS) := by
        simp only [πs, prop1SpeakerUpdate_apply, πPrev, πl, G, prop1SpeakerGame]
        rw [mul_div_mul_left _ _ (by norm_num), ← Real.exp_sub]
        congr 1
        simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
        ring
      have hNe : πs 0 0 ≠ πs 1 0 := by
        intro h0
        have hs0 := (isValidSpeakerPolicy_iff.mp hValid 0).sum_eq_one
        have hs1 := (isValidSpeakerPolicy_iff.mp hValid 1).sum_eq_one
        rw [Fin.sum_univ_two] at hs0 hs1
        have h1 : πs 0 1 = πs 1 1 := by linarith
        have hExp : Real.exp (4 * lamS) = Real.exp (4 / 3 * lamS) := by
          rw [← hRatio0, ← hRatio1, h0, h1]
        have hArg := Real.exp_injective hExp
        linarith
      set m : Fin 2 → ℝ := G.signalMarg πs 0
      have hm_pos : ∀ u : Fin 2, 0 < m u := fun u ↦ by
        simp only [m, SignalingGame.signalMarg_def, Fin.sum_univ_two, G, prop1SpeakerGame,
          Fin.isValue, ↓reduceIte, one_ne_zero]
        linarith [hπs_pos 0 u, hπs_pos 1 u]
      have hm_sum : ∑ u : Fin 2, m u = 1 := sum_signalMarg G hValid 0
      have hNeMarg : πs 0 0 ≠ m 0 := by
        intro hm0
        have hm_eval : m 0 = (1 / 4 : ℝ) * πs 0 0 + (3 / 4 : ℝ) * πs 1 0 := by
          simp only [m, SignalingGame.signalMarg_def, Fin.sum_univ_two, G, prop1SpeakerGame,
            Fin.isValue, ↓reduceIte, one_ne_zero]
          ring
        apply hNe
        linarith
      let πMix : ℝ → Fin 2 → Fin 2 → ℝ := fun ε z u ↦ (1 - ε) * πs z u + ε * m u
      have hCont : Continuous πMix := by
        refine continuous_pi fun z ↦ continuous_pi fun u ↦ ?_
        exact ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      obtain ⟨ε, ⟨hε0, hε1⟩, hεMs⟩ :=
        eq_zero_of_pi_mix_open hMsOpen hCont (by ext z u; simp [πMix]) hπsMs
      have hεValid : IsValidSpeakerPolicy (πMix ε) := isValidSpeakerPolicy_iff.mpr fun z ↦
        isProbDist_iff.mpr
          ⟨fun u ↦ add_nonneg (mul_nonneg (by linarith) (hπs_pos z u).le)
              (mul_nonneg hε0.le (hm_pos u).le),
           by
             simp only [πMix, Finset.sum_add_distrib, ← Finset.mul_sum,
               (isValidSpeakerPolicy_iff.mp hValid z).sum_eq_one, hm_sum]
             ring⟩
      have hεMarg : ∀ u : Fin 2, G.signalMarg (πMix ε) 0 u = m u := fun u ↦ by
        simp only [SignalingGame.signalMarg_def, πMix]
        calc
          ∑ z : Fin 2, ((1 - ε) * πs z u + ε * m u) * G.stateCond 0 z
            = (1 - ε) * (∑ z : Fin 2, πs z u * G.stateCond 0 z) +
                ε * m u * (∑ z : Fin 2, G.stateCond 0 z) := by
              simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = (1 - ε) * m u + ε * m u * 1 := by
              rw [← SignalingGame.signalMarg_def, (G.hStateCond 0).sum_eq_one]
          _ = m u := by ring
      have hεFeas : G.expectedCostSurprisal (πMix ε) πl 0 ≤ G.costBound := by
        have hεMarg' : ∀ u : Fin 2, prop1SpeakerGame.signalMarg (πMix ε) 0 u = m u := hεMarg
        change prop1SpeakerGame.expectedCostSurprisal (πMix ε) πl 0 ≤ prop1SpeakerGame.costBound
        rw [prop1SpeakerGame_cost_eval (πMix ε)]
        simp only [hεMarg']
        change ∑ u : Fin 2, prop1SpeakerGame.signalMarg πs 0 u *
            ((if u = 0 then (0 : ℝ) else 1) + Real.log 2) ≤ prop1SpeakerGame.costBound
        rw [← prop1SpeakerGame_cost_eval πs]
        exact hFeas
      have hTermLe : ∀ z u : Fin 2,
          πMix ε z u * Real.log (πMix ε z u / m u) ≤
            (1 - ε) * (πs z u * Real.log (πs z u / m u)) := fun z u ↦ by
        have hcvx := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (hπs_pos z u).le)
          (Set.mem_Ici.mpr (hm_pos u).le) (by linarith : 0 ≤ 1 - ε) hε0.le (by ring)
        simp only [smul_eq_mul] at hcvx
        have hmix_pos : 0 < πMix ε z u :=
          add_pos (mul_pos (by linarith) (hπs_pos z u)) (mul_pos hε0 (hm_pos u))
        rw [Real.log_div hmix_pos.ne' (hm_pos u).ne',
          Real.log_div (hπs_pos z u).ne' (hm_pos u).ne']
        change πMix ε z u * (Real.log (πMix ε z u) - Real.log (m u)) ≤ _
        have hlin : πMix ε z u * Real.log (m u) =
            (1 - ε) * (πs z u * Real.log (m u)) + ε * (m u * Real.log (m u)) := by
          simp only [πMix]; ring
        linarith
      have hTermLt :
          πMix ε 0 0 * Real.log (πMix ε 0 0 / m 0) <
            (1 - ε) * (πs 0 0 * Real.log (πs 0 0 / m 0)) := by
        have hscvx := Real.strictConvexOn_mul_log.2 (Set.mem_Ici.mpr (hπs_pos 0 0).le)
          (Set.mem_Ici.mpr (hm_pos 0).le) hNeMarg (by linarith : 0 < 1 - ε) hε0 (by ring)
        simp only [smul_eq_mul] at hscvx
        have hmix_pos : 0 < πMix ε 0 0 :=
          add_pos (mul_pos (by linarith) (hπs_pos 0 0)) (mul_pos hε0 (hm_pos 0))
        rw [Real.log_div hmix_pos.ne' (hm_pos 0).ne',
          Real.log_div (hπs_pos 0 0).ne' (hm_pos 0).ne']
        change πMix ε 0 0 * (Real.log (πMix ε 0 0) - Real.log (m 0)) < _
        have hlin : πMix ε 0 0 * Real.log (m 0) =
            (1 - ε) * (πs 0 0 * Real.log (m 0)) + ε * (m 0 * Real.log (m 0)) := by
          simp only [πMix]; ring
        linarith
      have hInfoLt : G.expectedSpeakerSemanticInfo (πMix ε) 0 <
          (1 - ε) * G.expectedSpeakerSemanticInfo πs 0 := by
        rw [SignalingGame.expectedSpeakerSemanticInfo_def,
          SignalingGame.expectedSpeakerSemanticInfo_def]
        simp only [hεMarg]
        change ∑ z : Fin 2, G.stateCond 0 z *
            (∑ u : Fin 2, πMix ε z u * Real.log (πMix ε z u / m u)) * G.stateSemanticInfo 0 z <
          (1 - ε) * ∑ z : Fin 2, G.stateCond 0 z *
            (∑ u : Fin 2, πs z u * Real.log (πs z u / m u)) * G.stateSemanticInfo 0 z
        simp only [Fin.sum_univ_two, G, prop1SpeakerGame, Fin.isValue, ↓reduceIte, one_ne_zero,
          mul_one]
        have h00 := hTermLt
        have h01 := hTermLe 0 1
        have h10 := hTermLe 1 0
        have h11 := hTermLe 1 1
        have hComb :
            1 / 4 * (πMix ε 0 0 * Real.log (πMix ε 0 0 / m 0) +
                πMix ε 0 1 * Real.log (πMix ε 0 1 / m 1)) +
              3 / 4 * (πMix ε 1 0 * Real.log (πMix ε 1 0 / m 0) +
                πMix ε 1 1 * Real.log (πMix ε 1 1 / m 1)) <
            1 / 4 * ((1 - ε) * (πs 0 0 * Real.log (πs 0 0 / m 0)) +
                (1 - ε) * (πs 0 1 * Real.log (πs 0 1 / m 1))) +
              3 / 4 * ((1 - ε) * (πs 1 0 * Real.log (πs 1 0 / m 0)) +
                (1 - ε) * (πs 1 1 * Real.log (πs 1 1 / m 1))) := by
          linarith
        exact hComb.trans_eq (by ring)
      have hInfoNN : 0 ≤ G.expectedSpeakerSemanticInfo πs 0 :=
        expectedSpeakerSemanticInfo_nonneg_of_valid G 0 hValid
      have hUtilGt : G.speakerUtility πs 0 < G.speakerUtility (πMix ε) 0 := by
        rw [SignalingGame.speakerUtility_def, SignalingGame.speakerUtility_def]
        nlinarith
      exact absurd (hMax (πMix ε) hεMs hεValid hεFeas) (not_le_of_gt hUtilGt)
  refine ⟨hSpkNotOpt, fun hNE ↦ ?_⟩
  rw [SignalingGame.isLocalSignalingNE_def] at hNE
  exact hSpkNotOpt ⟨hNE.1, hNE.2.2.1, hNE.2.2.2.1⟩

/-- Counterexample refuting the speaker update rule as a speaker local optimum (and hence as a
local Nash equilibrium) on a strictly Slater-feasible signaling game with positive prior, positive
listener policy, and uniform `πPrev` for every multiplier `lamS ≥ 0` and normalization vector `α`.
-/
theorem prop1_speaker_eq10_not_localNE :
    ∃ (G : SignalingGame (Fin 1) (Fin 2) (Fin 2))
      (πPrev : Fin 2 → ℝ) (πl : Fin 2 → Fin 2 × Fin 1 → ℝ),
      IsProbDist πPrev ∧ (∀ u, 0 < πPrev u) ∧ (∀ u, πPrev u = 1 / 2) ∧
      IsValidListenerPolicy πl ∧ (∀ u p, 0 < πl u p) ∧
      (∃ πs0, IsValidSpeakerPolicy πs0 ∧ G.expectedCostSurprisal πs0 πl 0 < G.costBound) ∧
      (∀ z, 0 < G.stateSemanticInfo 0 z) ∧
      (∀ z, 0 < G.stateCond 0 z) ∧
      ∀ (lamS : ℝ), 0 ≤ lamS → ∀ (α : Fin 2 → ℝ),
        let πs := prop1SpeakerUpdate G 0 πPrev πl α lamS
        (¬ (IsValidSpeakerPolicy πs ∧
          G.expectedCostSurprisal πs πl 0 ≤ G.costBound ∧
          ∃ Ms : Set (Fin 2 → Fin 2 → ℝ), IsOpen Ms ∧ πs ∈ Ms ∧
            ∀ πs' ∈ Ms, IsValidSpeakerPolicy πs' →
              G.expectedCostSurprisal πs' πl 0 ≤ G.costBound →
              G.speakerUtility πs' 0 ≤ G.speakerUtility πs 0)) ∧
        ¬ G.IsLocalSignalingNE 0 πs πl := by
  let G := prop1SpeakerGame
  let πPrev : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let πl : Fin 2 → Fin 2 × Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  refine ⟨G, πPrev, πl, isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [πPrev]⟩,
    fun _ ↦ by norm_num [πPrev], fun _ ↦ rfl,
    isValidListenerPolicy_iff.mpr fun _ ↦ isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [πl]⟩,
    fun _ _ ↦ by norm_num [πl], ?_, fun z ↦ by simp [G, prop1SpeakerGame],
    fun z ↦ by fin_cases z <;> simp [G, prop1SpeakerGame],
    fun lamS hLam α ↦ prop1SpeakerGame_eq10_not_localNE lamS hLam α⟩
  let πs0 : Fin 2 → Fin 2 → ℝ := fun _ u ↦ if u = 0 then 1 else 0
  refine ⟨πs0, isValidSpeakerPolicy_iff.mpr fun _ ↦ isProbDist_iff.mpr
    ⟨fun u ↦ by fin_cases u <;> norm_num [πs0], by simp [πs0]⟩, ?_⟩
  rw [prop1SpeakerGame_cost_eval πs0]
  simp only [SignalingGame.signalMarg_def, G, prop1SpeakerGame, πs0, Fin.sum_univ_two,
    Fin.isValue, ↓reduceIte, one_mul, zero_mul, add_zero, one_ne_zero]
  linarith

/-- Normalized Eq. (10) speaker update on `prop1SpeakerGame` is always a valid speaker policy,
yet still fails to be a local Nash equilibrium for every `lamS ≥ 0` and every `α`. -/
theorem prop1_speaker_eq10_normalized_not_localNE (lamS : ℝ) (hLam : 0 ≤ lamS)
    (α : Fin 2 → ℝ) :
    let πPrev : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let πl : Fin 2 → Fin 2 × Fin 1 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
    let raw := prop1SpeakerUpdate prop1SpeakerGame 0 πPrev πl α lamS
    let πsNorm : Fin 2 → Fin 2 → ℝ := fun z u ↦ raw z u / ∑ u' : Fin 2, raw z u'
    IsValidSpeakerPolicy πsNorm ∧ ¬ prop1SpeakerGame.IsLocalSignalingNE 0 πsNorm πl := by
  intro πPrev πl raw πsNorm
  have hRawPos : ∀ z u : Fin 2, 0 < raw z u := fun z u ↦
    mul_pos (by norm_num [πPrev]) (Real.exp_pos _)
  have hSumPos : ∀ z : Fin 2, 0 < ∑ u' : Fin 2, raw z u' := fun z ↦
    Finset.sum_pos (fun u' _ ↦ hRawPos z u') Finset.univ_nonempty
  have hValid : IsValidSpeakerPolicy πsNorm := isValidSpeakerPolicy_iff.mpr fun z ↦
    isProbDist_iff.mpr ⟨fun u ↦ div_nonneg (hRawPos z u).le (hSumPos z).le,
      by simp only [πsNorm, ← Finset.sum_div, div_self (hSumPos z).ne']⟩
  let w : Fin 2 → ℝ := fun z ↦ (1 / 4 : ℝ) * (if z = 0 then 1 else 3)
  let α' : Fin 2 → ℝ := fun z ↦ α z - w z * Real.log (∑ u' : Fin 2, raw z u')
  have hEq : πsNorm = prop1SpeakerUpdate prop1SpeakerGame 0 πPrev πl α' lamS := by
    ext z u
    have hw : prop1SpeakerGame.stateSemanticInfo 0 z * prop1SpeakerGame.stateCond 0 z = w z := by
      fin_cases z <;> simp [prop1SpeakerGame, w]; norm_num
    have hwne : w z ≠ 0 := by fin_cases z <;> norm_num [w]
    have hArg : (-1 / w z) *
        (lamS * (prop1SpeakerGame.transmitCost u - Real.log (πl u (z, 0))) - α' z) - 1 =
        ((-1 / w z) *
          (lamS * (prop1SpeakerGame.transmitCost u - Real.log (πl u (z, 0))) - α z) - 1) -
          Real.log (∑ u' : Fin 2, raw z u') := by
      dsimp only [α']; field_simp [hwne]; ring
    simp only [πsNorm, prop1SpeakerUpdate_apply, hw, hArg]
    rw [Real.exp_sub, Real.exp_log (hSumPos z), ← mul_div_assoc]
    simp only [raw, prop1SpeakerUpdate_apply, hw]
  exact ⟨hValid, hEq ▸ (prop1SpeakerGame_eq10_not_localNE lamS hLam α').2⟩

private lemma convexOn_mul_log_div (a : ℝ) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ t * Real.log (t / a)) := by
  by_cases ha : a = 0
  · subst ha
    simpa using (convexOn_const (0 : ℝ) (convex_Ici (0 : ℝ)))
  · have hlin : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ -Real.log a * t) :=
      (LinearMap.mul ℝ ℝ (-Real.log a)).convexOn (convex_Ici (0 : ℝ))
    refine (Real.convexOn_mul_log.add hlin).congr fun t ht ↦ ?_
    rcases (Set.mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
    · simp
    · simp only [Pi.add_apply]
      rw [Real.log_div ht_pos.ne' ha]
      ring

/-- Convexity of the listener utility functional on nonnegative listener policies. -/
theorem listenerUtility_convexOn_nonneg {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) (c : C) {πs : W → U → ℝ} (hπs : ∀ z u, 0 ≤ πs z u) :
    ConvexOn ℝ {πl : U → W × C → ℝ | ∀ u p, 0 ≤ πl u p}
      (fun πl ↦ G.listenerUtility πs πl c) := by
  have hConvSet : Convex ℝ {πl : U → W × C → ℝ | ∀ u p, 0 ≤ πl u p} := by
    intro πl₁ h₁ πl₂ h₂ a b ha hb _ u p
    exact add_nonneg (mul_nonneg ha (h₁ u p)) (mul_nonneg hb (h₂ u p))
  refine ⟨hConvSet, fun πl₁ h₁ πl₂ h₂ a b ha hb hab ↦ ?_⟩
  simp only [SignalingGame.listenerUtility_def, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hsum_term : ∀ z : W, ∀ u : U, ∀ p : W × C,
      ((a * πl₁ u p + b * πl₂ u p) *
          Real.log ((a * πl₁ u p + b * πl₂ u p) / G.stateCond p.2 p.1) *
          G.similarity p.1 z) ≤
        a * (πl₁ u p * Real.log (πl₁ u p / G.stateCond p.2 p.1) * G.similarity p.1 z) +
          b * (πl₂ u p * Real.log (πl₂ u p / G.stateCond p.2 p.1) * G.similarity p.1 z) := by
    intro z u p
    have hcvx := (convexOn_mul_log_div (G.stateCond p.2 p.1)).2
      (Set.mem_Ici.mpr (h₁ u p)) (Set.mem_Ici.mpr (h₂ u p)) ha hb hab
    simp only [smul_eq_mul] at hcvx
    have hmul := mul_le_mul_of_nonneg_right hcvx (G.hSimMem p.1 z).1
    linarith
  calc
    ∑ z : W, G.stateCond c z * G.stateSemanticInfo c z *
        ∑ u : U, πs z u * ∑ p : W × C,
          (a * πl₁ u p + b * πl₂ u p) *
            Real.log ((a * πl₁ u p + b * πl₂ u p) / G.stateCond p.2 p.1) * G.similarity p.1 z
      ≤ ∑ z : W, G.stateCond c z * G.stateSemanticInfo c z *
          ∑ u : U, πs z u * ∑ p : W × C,
            (a * (πl₁ u p * Real.log (πl₁ u p / G.stateCond p.2 p.1) * G.similarity p.1 z) +
              b * (πl₂ u p * Real.log (πl₂ u p / G.stateCond p.2 p.1) * G.similarity p.1 z)) := by
        refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_
          (mul_nonneg ((G.hStateCond c).nonneg z) (G.hSemInfoNonneg c z))
        refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ (hπs z u)
        exact Finset.sum_le_sum fun p _ ↦ hsum_term z u p
    _ = a * (∑ z : W, G.stateCond c z * G.stateSemanticInfo c z *
            ∑ u : U, πs z u * ∑ p : W × C,
              πl₁ u p * Real.log (πl₁ u p / G.stateCond p.2 p.1) * G.similarity p.1 z) +
          b * (∑ z : W, G.stateCond c z * G.stateSemanticInfo c z *
            ∑ u : U, πs z u * ∑ p : W × C,
              πl₂ u p * Real.log (πl₂ u p / G.stateCond p.2 p.1) * G.similarity p.1 z) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
        simp only [mul_left_comm]

/-- Convexity of the listener utility functional on the convex polytope of valid listener
policies. -/
theorem listenerUtility_convex_in_listener {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) (c : C) {πs : W → U → ℝ} (hπs : IsValidSpeakerPolicy πs) :
    ConvexOn ℝ {πl : U → W × C → ℝ | IsValidListenerPolicy πl}
      (fun πl ↦ G.listenerUtility πs πl c) := by
  have hConvSet : Convex ℝ {πl : U → W × C → ℝ | IsValidListenerPolicy πl} := by
    intro πl₁ h₁ πl₂ h₂ a b ha hb hab
    rw [Set.mem_ofPred_eq, isValidListenerPolicy_iff] at h₁ h₂ ⊢
    intro u
    refine isProbDist_iff.mpr ⟨fun p ↦ add_nonneg (mul_nonneg ha ((h₁ u).nonneg p))
      (mul_nonneg hb ((h₂ u).nonneg p)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      (h₁ u).sum_eq_one, (h₂ u).sum_eq_one]
    linarith
  have hSub : {πl : U → W × C → ℝ | IsValidListenerPolicy πl} ⊆
      {πl : U → W × C → ℝ | ∀ u p, 0 ≤ πl u p} := fun _ h u p ↦
    (isValidListenerPolicy_iff.mp h u).nonneg p
  exact (listenerUtility_convexOn_nonneg G c fun z u ↦
    (isValidSpeakerPolicy_iff.mp hπs z).nonneg u).subset hSub hConvSet

/-- Concrete two-state, two-signal signaling game with strictly positive similarity used in the
listener optimality and convergence refutations. -/
noncomputable def posSimGame : SignalingGame (Fin 1) (Fin 2) (Fin 2) where
  ctxPrior := fun _ ↦ 1
  hCtxPrior := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩
  stateCond := fun _ _ ↦ 1 / 2
  hStateCond := fun _ ↦ isProbDist_iff.mpr
    ⟨fun _ ↦ by norm_num, by simp⟩
  stateSemanticInfo := fun _ _ ↦ 1
  hSemInfoNonneg := fun _ _ ↦ by norm_num
  similarity := fun z₁ z₂ ↦ if z₁ = z₂ then 1 else 1 / 2
  hSimMem := fun z₁ z₂ ↦ by
    split_ifs
    · exact unitInterval.one_mem
    · exact ⟨by norm_num, by norm_num⟩
  transmitCost := fun _ ↦ 0
  costBound := 10

private lemma posSimGame_listenerUtility_infoSpeaker (πl : Fin 2 → Fin 2 × Fin 1 → ℝ) :
    let πs : Fin 2 → Fin 2 → ℝ := fun z u ↦ if z = u then 3 / 4 else 1 / 4
    posSimGame.listenerUtility πs πl 0 =
      (7 / 16 : ℝ) * (πl 0 (0, 0) * Real.log (πl 0 (0, 0) / (1 / 2)) +
          πl 1 (1, 0) * Real.log (πl 1 (1, 0) / (1 / 2))) +
        (5 / 16 : ℝ) * (πl 0 (1, 0) * Real.log (πl 0 (1, 0) / (1 / 2)) +
          πl 1 (0, 0) * Real.log (πl 1 (0, 0) / (1 / 2))) := by
  intro πs
  rw [SignalingGame.listenerUtility_def]
  simp only [posSimGame, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
    ↓reduceIte, zero_ne_one, one_ne_zero, πs]
  ring

/-- Counterexample refuting the listener update rule as a local Nash equilibrium on a game with
strictly positive similarity and strictly positive informative speaker policy: all Eq. (11)
denominators are strictly positive, the uniform listener policy is an exact normalized Eq. (11)
fixed point yielding utility `0`, yet mixing toward the Dirac decoder strictly increases utility
in every open neighborhood. -/
theorem prop1_listener_eq11_uniform_suboptimal :
    ∃ (G : SignalingGame (Fin 1) (Fin 2) (Fin 2))
      (πs : Fin 2 → Fin 2 → ℝ) (πlUnif πlDirac : Fin 2 → Fin 2 × Fin 1 → ℝ)
      (α : Fin 2 → ℝ),
      (∀ z, 0 < G.stateSemanticInfo 0 z) ∧
      (∀ p : Fin 2 × Fin 1, 0 < G.stateCond p.2 p.1) ∧
      (∀ z₁ z₂, 0 < G.similarity z₁ z₂) ∧
      (∀ z u, 0 < πs z u) ∧
      (∀ z u (p : Fin 2 × Fin 1),
        0 < πs z u * G.stateSemanticInfo 0 p.1 * G.similarity p.1 z) ∧
      (∀ u, 0 < G.signalMarg πs 0 u) ∧
      (∀ u p, 0 < πlUnif u p) ∧
      πs 0 0 ≠ πs 1 0 ∧
      IsValidSpeakerPolicy πs ∧
      IsValidListenerPolicy πlUnif ∧ IsValidListenerPolicy πlDirac ∧
      G.expectedCostSurprisal πs πlUnif 0 ≤ G.costBound ∧
      (∀ z u p,
        prop1ListenerUpdate G 0 πs πlUnif α z u p /
          (∑ p' : Fin 2 × Fin 1, prop1ListenerUpdate G 0 πs πlUnif α z u p') =
          πlUnif u p) ∧
      G.listenerUtility πs πlUnif 0 = 0 ∧
      G.listenerUtility πs πlDirac 0 = (7 / 8 : ℝ) * Real.log 2 ∧
      0 < (7 / 8 : ℝ) * Real.log 2 ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        IsValidListenerPolicy (fun u p ↦ (1 - ε) * πlUnif u p + ε * πlDirac u p) ∧
        G.listenerUtility πs πlUnif 0 <
          G.listenerUtility πs (fun u p ↦ (1 - ε) * πlUnif u p + ε * πlDirac u p) 0) ∧
      ¬ G.IsLocalSignalingNE 0 πs πlUnif := by
  let G := posSimGame
  let πs : Fin 2 → Fin 2 → ℝ := fun z u ↦ if z = u then 3 / 4 else 1 / 4
  let πlUnif : Fin 2 → Fin 2 × Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  let πlDirac : Fin 2 → Fin 2 × Fin 1 → ℝ := fun u p ↦ if p.1.val = u.val then 1 else 0
  let α : Fin 2 → ℝ := fun _ ↦ 0
  have hπsPos : ∀ z u, 0 < πs z u := fun z u ↦ by dsimp [πs]; split_ifs <;> norm_num
  have hSimPos : ∀ z₁ z₂, 0 < G.similarity z₁ z₂ := fun z₁ z₂ ↦ by
    dsimp [G, posSimGame]; split_ifs <;> norm_num
  have hSemPos : ∀ z, 0 < G.stateSemanticInfo 0 z := fun _ ↦ by norm_num [G, posSimGame]
  have hDenPos : ∀ z u (p : Fin 2 × Fin 1),
      0 < πs z u * G.stateSemanticInfo 0 p.1 * G.similarity p.1 z :=
    fun z u p ↦ mul_pos (mul_pos (hπsPos z u) (hSemPos p.1)) (hSimPos p.1 z)
  have hπs : IsValidSpeakerPolicy πs := isValidSpeakerPolicy_iff.mpr fun z ↦ isProbDist_iff.mpr
    ⟨fun u ↦ (hπsPos z u).le,
     by fin_cases z <;> simp only [πs, Fin.sum_univ_two] <;> norm_num⟩
  have hπlU : IsValidListenerPolicy πlUnif := isValidListenerPolicy_iff.mpr fun _ ↦
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [πlUnif]⟩
  have hπlD : IsValidListenerPolicy πlDirac := isValidListenerPolicy_iff.mpr fun u ↦
    isProbDist_iff.mpr
      ⟨fun p ↦ by rcases p with ⟨z, c⟩; fin_cases u <;> fin_cases z <;> norm_num [πlDirac],
       by
         fin_cases u <;>
           simp only [πlDirac, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one] <;>
           norm_num⟩
  have hMarg : ∀ u : Fin 2, G.signalMarg πs 0 u = 1 / 2 := fun u ↦ by
    rw [SignalingGame.signalMarg_def]
    fin_cases u <;> simp [G, posSimGame, πs, Fin.sum_univ_two] <;> norm_num
  have hMargPos : ∀ u : Fin 2, 0 < G.signalMarg πs 0 u := fun u ↦ by
    rw [hMarg u]; norm_num
  have hFeas : G.expectedCostSurprisal πs πlUnif 0 ≤ G.costBound := by
    rw [SignalingGame.expectedCostSurprisal_def]
    have hEval : (∑ z : Fin 2, G.stateCond 0 z * ∑ u : Fin 2,
        πs z u * (G.transmitCost u - Real.log (πlUnif u (z, 0)))) = Real.log 2 := by
      simp only [G, posSimGame, πs, πlUnif, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        zero_ne_one, one_ne_zero, zero_sub, one_div, Real.log_inv, neg_neg]
      ring
    rw [hEval]
    exact log_two_le_ten
  have hFix : ∀ z u p, prop1ListenerUpdate G 0 πs πlUnif α z u p /
      (∑ p' : Fin 2 × Fin 1, prop1ListenerUpdate G 0 πs πlUnif α z u p') = πlUnif u p := by
    have hVal : ∀ z u p, prop1ListenerUpdate G 0 πs πlUnif α z u p = 1 := by
      intro z u p
      rw [prop1ListenerUpdate_apply, hMarg u]
      have hden : πs z u * G.stateSemanticInfo 0 p.1 * G.similarity p.1 z ≠ 0 :=
        (hDenPos z u p).ne'
      have hArg : (-1 / (πs z u * G.stateSemanticInfo 0 p.1 * G.similarity p.1 z)) *
          (α u - πs z u * G.stateSemanticInfo 0 p.1 * G.similarity p.1 z *
            Real.log (πlUnif u p)) = Real.log (1 / 2 : ℝ) := by
        simp only [α, πlUnif, zero_sub, neg_div, one_div, neg_mul_neg]
        exact inv_mul_cancel_left₀ hden _
      rw [hArg, Real.exp_log (by norm_num)]
      norm_num
    intro z u p
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, hVal]
    norm_num [πlUnif]
  have hUtilU : G.listenerUtility πs πlUnif 0 = 0 := by
    rw [show G.listenerUtility πs πlUnif 0 = posSimGame.listenerUtility πs πlUnif 0 from rfl,
      posSimGame_listenerUtility_infoSpeaker]
    simp [πlUnif]
  have hUtilD : G.listenerUtility πs πlDirac 0 = (7 / 8 : ℝ) * Real.log 2 := by
    rw [show G.listenerUtility πs πlDirac 0 = posSimGame.listenerUtility πs πlDirac 0 from rfl,
      posSimGame_listenerUtility_infoSpeaker]
    simp only [πlDirac, Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte, zero_ne_one,
      one_ne_zero, zero_mul, Real.log_zero, mul_zero, add_zero, one_div, div_inv_eq_mul, one_mul]
    ring
  have hPerturb : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      IsValidListenerPolicy (fun u p ↦ (1 - ε) * πlUnif u p + ε * πlDirac u p) ∧
      G.listenerUtility πs πlUnif 0 <
        G.listenerUtility πs (fun u p ↦ (1 - ε) * πlUnif u p + ε * πlDirac u p) 0 := by
    intro ε ⟨hε0, hε1⟩
    refine ⟨isValidListenerPolicy_iff.mpr fun u ↦ isProbDist_iff.mpr
      ⟨fun p ↦ add_nonneg
          (mul_nonneg (by linarith) ((isValidListenerPolicy_iff.mp hπlU u).nonneg p))
          (mul_nonneg hε0.le ((isValidListenerPolicy_iff.mp hπlD u).nonneg p)),
       by
         simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
           (isValidListenerPolicy_iff.mp hπlU u).sum_eq_one,
           (isValidListenerPolicy_iff.mp hπlD u).sum_eq_one]
         ring⟩, ?_⟩
    rw [hUtilU]
    change (0 : ℝ) < posSimGame.listenerUtility πs
      (fun u p ↦ (1 - ε) * πlUnif u p + ε * πlDirac u p) 0
    rw [posSimGame_listenerUtility_infoSpeaker]
    simp only [πlUnif, πlDirac, Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte,
      zero_ne_one, one_ne_zero]
    have hsimp1 : (1 - ε) * (1 / 2 : ℝ) + ε * 1 = (1 + ε) / 2 := by ring
    have hsimp0 : (1 - ε) * (1 / 2 : ℝ) + ε * 0 = (1 - ε) / 2 := by ring
    have hdiv1 : ((1 + ε) / 2 : ℝ) / (1 / 2) = 1 + ε := by ring
    have hdiv0 : ((1 - ε) / 2 : ℝ) / (1 / 2) = 1 - ε := by ring
    rw [hsimp1, hsimp0, hdiv1, hdiv0]
    have hscvx := Real.strictConvexOn_mul_log.2 (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ 1 + ε))
      (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ 1 - ε)) (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hscvx
    have hmid : (1 / 2 : ℝ) * (1 + ε) + (1 / 2 : ℝ) * (1 - ε) = 1 := by ring
    rw [hmid, Real.log_one, mul_zero] at hscvx
    have hlogPos : 0 < (1 + ε) * Real.log (1 + ε) :=
      mul_pos (by linarith) (Real.log_pos (by linarith))
    linarith
  refine ⟨G, πs, πlUnif, πlDirac, α, hSemPos,
    fun _ ↦ by norm_num [G, posSimGame], hSimPos, hπsPos, hDenPos, hMargPos,
    fun _ _ ↦ by norm_num [πlUnif], by norm_num [πs], hπs, hπlU, hπlD, hFeas, hFix, hUtilU, hUtilD,
    mul_pos (by norm_num) log_two_pos, hPerturb, ?_⟩
  intro hNE
  rw [SignalingGame.isLocalSignalingNE_def] at hNE
  obtain ⟨_, _, _, _, ⟨Ml, hMlOpen, hπlMl, hMax⟩⟩ := hNE
  let πMix : ℝ → Fin 2 → Fin 2 × Fin 1 → ℝ := fun ε u p ↦ (1 - ε) * πlUnif u p + ε * πlDirac u p
  have hCont : Continuous πMix := by
    refine continuous_pi fun u ↦ continuous_pi fun p ↦ ?_
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  obtain ⟨ε, hεIoo, hεMl⟩ :=
    eq_zero_of_pi_mix_open hMlOpen hCont (by ext u p; simp [πMix]) hπlMl
  exact absurd (hMax (πMix ε) hεMl (hPerturb ε hεIoo).1) (not_le_of_gt (hPerturb ε hεIoo).2)

end Proposition1

/-! ### 3. Proposition 2: Algorithm 1 Uniform Initialization and MM/Taylor Surrogate -/

section Proposition2

/-- Uniform initialization of speaker and listener policies in the alternating minimization
algorithm. -/
noncomputable def alg1InitPolicies (W U C : Type*) [Fintype W] [Fintype U] [Fintype C] :
    (W → U → ℝ) × (U → W × C → ℝ) :=
  (fun _ _ ↦ (Fintype.card U : ℝ)⁻¹, fun _ _ ↦ (Fintype.card (W × C) : ℝ)⁻¹)

/-- Definitional equality for `alg1InitPolicies`. -/
lemma alg1InitPolicies_def (W U C : Type*) [Fintype W] [Fintype U] [Fintype C] :
    alg1InitPolicies W U C =
      (fun _ _ ↦ (Fintype.card U : ℝ)⁻¹, fun _ _ ↦ (Fintype.card (W × C) : ℝ)⁻¹) := by
  rfl

/-- Evaluation lemma for the speaker component of `alg1InitPolicies`. -/
@[simp] lemma alg1InitPolicies_fst_apply (W U C : Type*) [Fintype W] [Fintype U] [Fintype C]
    (z : W) (u : U) :
    (alg1InitPolicies W U C).1 z u = (Fintype.card U : ℝ)⁻¹ := by
  rfl

/-- Evaluation lemma for the listener component of `alg1InitPolicies`. -/
@[simp] lemma alg1InitPolicies_snd_apply (W U C : Type*) [Fintype W] [Fintype U] [Fintype C]
    (u : U) (p : W × C) :
    (alg1InitPolicies W U C).2 u p = (Fintype.card (W × C) : ℝ)⁻¹ := by
  rfl

/-- First-order Taylor surrogate lower bound for the listener objective around a reference
policy. -/
noncomputable def listenerTaylorSurrogate {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) (c : C) (πs : W → U → ℝ) (πlPrev πl : U → W × C → ℝ) : ℝ :=
  ∑ z : W, G.stateCond c z * G.stateSemanticInfo c z *
    ∑ u : U, πs z u * ∑ p : W × C,
      (πlPrev u p * Real.log (πlPrev u p / G.stateCond p.2 p.1) +
        (1 + Real.log (πlPrev u p / G.stateCond p.2 p.1)) * (πl u p - πlPrev u p)) *
      G.similarity p.1 z

/-- Definitional equality for `listenerTaylorSurrogate`. -/
lemma listenerTaylorSurrogate_def {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) (c : C) (πs : W → U → ℝ) (πlPrev πl : U → W × C → ℝ) :
    listenerTaylorSurrogate G c πs πlPrev πl =
      ∑ z : W, G.stateCond c z * G.stateSemanticInfo c z *
        ∑ u : U, πs z u * ∑ p : W × C,
          (πlPrev u p * Real.log (πlPrev u p / G.stateCond p.2 p.1) +
            (1 + Real.log (πlPrev u p / G.stateCond p.2 p.1)) * (πl u p - πlPrev u p)) *
          G.similarity p.1 z := by
  rfl

/-- Equality of the Taylor surrogate and listener utility at the reference policy. -/
@[simp] lemma listenerTaylorSurrogate_self {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) (c : C) (πs : W → U → ℝ) (πlPrev : U → W × C → ℝ) :
    listenerTaylorSurrogate G c πs πlPrev πlPrev = G.listenerUtility πs πlPrev c := by
  simp [listenerTaylorSurrogate_def, SignalingGame.listenerUtility_def]

private lemma taylor_mul_log_div_le {a t₀ t : ℝ} (ha : 0 < a) (ht₀ : 0 < t₀) (ht : 0 ≤ t) :
    t₀ * Real.log (t₀ / a) + (1 + Real.log (t₀ / a)) * (t - t₀) ≤ t * Real.log (t / a) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_mul, zero_sub]
    linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos ht₀ ht_pos)
    rw [Real.log_div ht₀.ne' ht_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ht_pos.le
    have hsimp : t * (t₀ / t - 1) = t₀ - t := by field_simp [ht_pos.ne']
    rw [Real.log_div ht₀.ne' ha.ne', Real.log_div ht_pos.ne' ha.ne']
    linarith

/-- Majorization-minimization lower bound: `listenerTaylorSurrogate ≤ listenerUtility` on
positive reference policies and positive state conditionals. -/
theorem listenerTaylorSurrogate_le_listenerUtility {C W U : Type*}
    [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) (c : C) {πs : W → U → ℝ} (hπs : IsValidSpeakerPolicy πs)
    {πlPrev πl : U → W × C → ℝ} (hCondPos : ∀ p : W × C, 0 < G.stateCond p.2 p.1)
    (hPrevPos : ∀ u p, 0 < πlPrev u p) (hπlNN : ∀ u p, 0 ≤ πl u p) :
    listenerTaylorSurrogate G c πs πlPrev πl ≤ G.listenerUtility πs πl c := by
  rw [listenerTaylorSurrogate_def, SignalingGame.listenerUtility_def]
  refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_
    (mul_nonneg ((G.hStateCond c).nonneg z) (G.hSemInfoNonneg c z))
  refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_
    ((isValidSpeakerPolicy_iff.mp hπs z).nonneg u)
  refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_ (G.hSimMem p.1 z).1
  exact taylor_mul_log_div_le (hCondPos p) (hPrevPos u p) (hπlNN u p)

private lemma posSimGame_listenerUtility_unifSpeaker (πl : Fin 2 → Fin 2 × Fin 1 → ℝ) :
    let πs : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    posSimGame.listenerUtility πs πl 0 =
      (3 / 8 : ℝ) * (πl 0 (0, 0) * Real.log (πl 0 (0, 0) / (1 / 2)) +
        πl 0 (1, 0) * Real.log (πl 0 (1, 0) / (1 / 2)) +
        πl 1 (0, 0) * Real.log (πl 1 (0, 0) / (1 / 2)) +
        πl 1 (1, 0) * Real.log (πl 1 (1, 0) / (1 / 2))) := by
  intro πs
  rw [SignalingGame.listenerUtility_def]
  simp only [posSimGame, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
    ↓reduceIte, zero_ne_one, one_ne_zero, πs]
  ring

/-- On `posSimGame` under the uniform speaker policy `πsUnif`, the uniform listener policy
`πlUnif` is actually a global minimizer (rather than a local maximizer) of `listenerUtility`. -/
theorem prop2_unif_listener_is_global_min :
    let πsUnif := (alg1InitPolicies (Fin 2) (Fin 2) (Fin 1)).1
    let πlUnif := (alg1InitPolicies (Fin 2) (Fin 2) (Fin 1)).2
    ∀ πl, IsValidListenerPolicy πl →
      posSimGame.listenerUtility πsUnif πlUnif 0 ≤ posSimGame.listenerUtility πsUnif πl 0 := by
  intro πsUnif πlUnif πl hπl
  have hUnifS : πsUnif = fun _ _ ↦ (1 / 2 : ℝ) := by ext; simp [πsUnif]
  have hUnifL : πlUnif = fun _ _ ↦ (1 / 2 : ℝ) := by ext; simp [πlUnif]
  rw [hUnifS, hUnifL, posSimGame_listenerUtility_unifSpeaker,
    posSimGame_listenerUtility_unifSpeaker]
  simp only [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.log_one, mul_zero, add_zero]
  have hnn : ∀ u p, 0 ≤ πl u p := fun u p ↦ (isValidListenerPolicy_iff.mp hπl u).nonneg p
  have hS0 := (isValidListenerPolicy_iff.mp hπl 0).sum_eq_one
  have hS1 := (isValidListenerPolicy_iff.mp hπl 1).sum_eq_one
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one] at hS0 hS1
  have hcvx := convexOn_mul_log_div (1 / 2 : ℝ)
  have h0 := hcvx.2 (Set.mem_Ici.mpr (hnn 0 (0, 0))) (Set.mem_Ici.mpr (hnn 0 (1, 0)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h1 := hcvx.2 (Set.mem_Ici.mpr (hnn 1 (0, 0))) (Set.mem_Ici.mpr (hnn 1 (1, 0)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, show (1 / 2 : ℝ) * πl 0 (0, 0) + (1 / 2) * πl 0 (1, 0) =
    1 / 2 by linarith,
    show (1 / 2 : ℝ) * πl 1 (0, 0) + (1 / 2) * πl 1 (1, 0) = 1 / 2 by linarith,
    div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.log_one, mul_zero] at h0 h1
  linarith

/-- Counterexample refuting convergence of the alternating minimization algorithm to a local Nash
equilibrium on a game with strictly positive similarity: uniform initialization `(πsUnif, πlUnif)`
has strictly positive Eq. (11) denominators everywhere, maximizes both the speaker objective and
the listener Taylor surrogate, and is an exact normalized Eq. (11) fixed point, yet
`¬ G.IsLocalSignalingNE 0 πsUnif πlUnif`. -/
theorem prop2_alg1_not_converge_localNE :
    ∃ (G : SignalingGame (Fin 1) (Fin 2) (Fin 2)),
      let πsUnif := (alg1InitPolicies (Fin 2) (Fin 2) (Fin 1)).1
      let πlUnif := (alg1InitPolicies (Fin 2) (Fin 2) (Fin 1)).2
      let πlDirac0 : Fin 2 → Fin 2 × Fin 1 → ℝ := fun u p ↦
        if u = 0 then (if p.1 = 0 then 1 else 0) else πlUnif u p
      (∀ z, 0 < G.stateSemanticInfo 0 z) ∧
      (∀ p : Fin 2 × Fin 1, 0 < G.stateCond p.2 p.1) ∧
      (∀ z₁ z₂ : Fin 2, 0 < G.similarity z₁ z₂) ∧
      (∀ z u, 0 < πsUnif z u) ∧
      (∀ u p, 0 < πlUnif u p) ∧
      (∀ z u (p : Fin 2 × Fin 1),
        0 < πsUnif z u * G.stateSemanticInfo 0 p.1 * G.similarity p.1 z) ∧
      (∀ u, 0 < G.signalMarg πsUnif 0 u) ∧
      IsValidSpeakerPolicy πsUnif ∧
      IsValidListenerPolicy πlUnif ∧
      IsValidListenerPolicy πlDirac0 ∧
      G.expectedCostSurprisal πsUnif πlUnif 0 ≤ G.costBound ∧
      (∀ πs, IsValidSpeakerPolicy πs → G.expectedCostSurprisal πs πlUnif 0 ≤ G.costBound →
        G.speakerUtility πs 0 ≤ G.speakerUtility πsUnif 0) ∧
      (∀ πl, IsValidListenerPolicy πl →
        listenerTaylorSurrogate G 0 πsUnif πlUnif πl ≤
          listenerTaylorSurrogate G 0 πsUnif πlUnif πlUnif) ∧
      (∀ z u p,
        prop1ListenerUpdate G 0 πsUnif πlUnif (fun _ ↦ 0) z u p /
          (∑ p' : Fin 2 × Fin 1,
            prop1ListenerUpdate G 0 πsUnif πlUnif (fun _ ↦ 0) z u p') =
          πlUnif u p) ∧
      G.listenerUtility πsUnif πlUnif 0 = 0 ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        IsValidListenerPolicy (fun u p ↦ (1 - ε) * πlUnif u p + ε * πlDirac0 u p) ∧
        G.listenerUtility πsUnif πlUnif 0 <
          G.listenerUtility πsUnif (fun u p ↦ (1 - ε) * πlUnif u p + ε * πlDirac0 u p) 0) ∧
      ¬ G.IsLocalSignalingNE 0 πsUnif πlUnif := by
  let G := posSimGame
  let πsUnif := (alg1InitPolicies (Fin 2) (Fin 2) (Fin 1)).1
  let πlUnif := (alg1InitPolicies (Fin 2) (Fin 2) (Fin 1)).2
  let πlDirac0 : Fin 2 → Fin 2 × Fin 1 → ℝ := fun u p ↦
    if u = 0 then (if p.1 = 0 then 1 else 0) else πlUnif u p
  have hUnifS : πsUnif = fun _ _ ↦ (1 / 2 : ℝ) := by
    ext z u; simp [πsUnif]
  have hUnifL : πlUnif = fun _ _ ↦ (1 / 2 : ℝ) := by
    ext u p; simp [πlUnif]
  have hSemPos : ∀ z, 0 < G.stateSemanticInfo 0 z := fun _ ↦ by norm_num [G, posSimGame]
  have hSimPos : ∀ z₁ z₂ : Fin 2, 0 < G.similarity z₁ z₂ := fun z₁ z₂ ↦ by
    dsimp [G, posSimGame]; split_ifs <;> norm_num
  have hUnifSPos : ∀ z u, 0 < πsUnif z u := fun _ _ ↦ by norm_num [hUnifS]
  have hUnifLPos : ∀ u p, 0 < πlUnif u p := fun _ _ ↦ by norm_num [hUnifL]
  have hDenPos : ∀ z u (p : Fin 2 × Fin 1),
      0 < πsUnif z u * G.stateSemanticInfo 0 p.1 * G.similarity p.1 z :=
    fun z u p ↦ mul_pos (mul_pos (hUnifSPos z u) (hSemPos p.1)) (hSimPos p.1 z)
  have hMargVal : ∀ u : Fin 2, G.signalMarg πsUnif 0 u = 1 / 2 := fun u ↦ by
    simp [SignalingGame.signalMarg_def, G, posSimGame, hUnifS]
  have hMargPos : ∀ u : Fin 2, 0 < G.signalMarg πsUnif 0 u := fun u ↦ by
    rw [hMargVal u]; norm_num
  have hπs : IsValidSpeakerPolicy πsUnif := isValidSpeakerPolicy_iff.mpr fun _ ↦
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [hUnifS], by simp [hUnifS]⟩
  have hπlU : IsValidListenerPolicy πlUnif := isValidListenerPolicy_iff.mpr fun _ ↦
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [hUnifL], by simp [hUnifL]⟩
  have hπlD : IsValidListenerPolicy πlDirac0 := isValidListenerPolicy_iff.mpr fun u ↦
    isProbDist_iff.mpr
      ⟨fun p ↦ by
         fin_cases u <;> rcases p with ⟨z, c⟩ <;> fin_cases z <;> norm_num [πlDirac0, hUnifL],
       by
         fin_cases u <;>
           simp only [πlDirac0, hUnifL, Fintype.sum_prod_type, Fin.sum_univ_two,
             Fin.sum_univ_one] <;> norm_num⟩
  have hFeas : G.expectedCostSurprisal πsUnif πlUnif 0 ≤ G.costBound := by
    rw [SignalingGame.expectedCostSurprisal_def]
    simp only [G, posSimGame, hUnifS, hUnifL, Fin.sum_univ_two, Fin.isValue, zero_sub, one_div,
      Real.log_inv, neg_neg]
    have hEq : (2⁻¹ : ℝ) * ((2⁻¹ : ℝ) * Real.log 2 + 2⁻¹ * Real.log 2) +
        2⁻¹ * (2⁻¹ * Real.log 2 + 2⁻¹ * Real.log 2) = Real.log 2 := by ring
    rw [hEq]
    exact log_two_le_ten
  have hSpkOpt : ∀ πs, IsValidSpeakerPolicy πs →
      G.expectedCostSurprisal πs πlUnif 0 ≤ G.costBound →
      G.speakerUtility πs 0 ≤ G.speakerUtility πsUnif 0 := by
    intro πs hValid _
    have hNN := expectedSpeakerSemanticInfo_nonneg_of_valid G 0 hValid
    have hZero : G.expectedSpeakerSemanticInfo πsUnif 0 = 0 := by
      rw [SignalingGame.expectedSpeakerSemanticInfo_def]
      have hMarg : ∀ u : Fin 2, G.signalMarg (fun _ _ ↦ (2⁻¹ : ℝ)) 0 u = 2⁻¹ := fun u ↦ by
        simp [SignalingGame.signalMarg_def, G, posSimGame]
      simp only [hUnifS, one_div]
      simp [hMarg]
    rw [SignalingGame.speakerUtility_def, SignalingGame.speakerUtility_def, hZero]
    linarith
  have hSurrConst : ∀ πl, IsValidListenerPolicy πl →
      listenerTaylorSurrogate G 0 πsUnif πlUnif πl = 0 := by
    intro πl hValid
    rw [listenerTaylorSurrogate_def]
    have hStep : ∑ z : Fin 2, G.stateCond 0 z * G.stateSemanticInfo 0 z *
        ∑ u : Fin 2, πsUnif z u * ∑ p : Fin 2 × Fin 1,
          (πlUnif u p * Real.log (πlUnif u p / G.stateCond p.2 p.1) +
            (1 + Real.log (πlUnif u p / G.stateCond p.2 p.1)) * (πl u p - πlUnif u p)) *
          G.similarity p.1 z =
        (3 / 8 : ℝ) * ((πl 0 (0, 0) - 1 / 2) + (πl 0 (1, 0) - 1 / 2) +
          (πl 1 (0, 0) - 1 / 2) + (πl 1 (1, 0) - 1 / 2)) := by
      simp only [hUnifL, G, posSimGame, hUnifS, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.log_one, mul_zero, add_zero, zero_add]
      ring
    rw [hStep]
    have hS0 := (isValidListenerPolicy_iff.mp hValid 0).sum_eq_one
    have hS1 := (isValidListenerPolicy_iff.mp hValid 1).sum_eq_one
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one] at hS0 hS1
    linarith
  have hSurrOpt : ∀ πl, IsValidListenerPolicy πl →
      listenerTaylorSurrogate G 0 πsUnif πlUnif πl ≤
        listenerTaylorSurrogate G 0 πsUnif πlUnif πlUnif := by
    intro πl hValid
    rw [hSurrConst πl hValid, hSurrConst πlUnif hπlU]
  have hFix : ∀ z u p,
      prop1ListenerUpdate G 0 πsUnif πlUnif (fun _ ↦ 0) z u p /
        (∑ p' : Fin 2 × Fin 1,
          prop1ListenerUpdate G 0 πsUnif πlUnif (fun _ ↦ 0) z u p') =
        πlUnif u p := by
    have hVal : ∀ z u p,
        prop1ListenerUpdate G 0 πsUnif πlUnif (fun _ ↦ 0) z u p = 1 := by
      intro z u p
      rw [prop1ListenerUpdate_apply, hMargVal u]
      have hden : πsUnif z u * G.stateSemanticInfo 0 p.1 * G.similarity p.1 z ≠ 0 :=
        (hDenPos z u p).ne'
      have hArg : (-1 / (πsUnif z u * G.stateSemanticInfo 0 p.1 * G.similarity p.1 z)) *
          ((0 : ℝ) - πsUnif z u * G.stateSemanticInfo 0 p.1 * G.similarity p.1 z *
            Real.log (πlUnif u p)) = Real.log (1 / 2 : ℝ) := by
        simp only [hUnifL, zero_sub, neg_div, one_div, neg_mul_neg]
        exact inv_mul_cancel_left₀ hden _
      rw [hArg, Real.exp_log (by norm_num)]
      norm_num
    intro z u p
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, hVal]
    norm_num [hUnifL]
  have hUtilU : G.listenerUtility πsUnif πlUnif 0 = 0 := by
    rw [show G.listenerUtility πsUnif πlUnif 0 =
        posSimGame.listenerUtility (fun _ _ ↦ 1 / 2) πlUnif 0 by simp [G, hUnifS]]
    rw [posSimGame_listenerUtility_unifSpeaker]
    simp [hUnifL]
  have hPerturb : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      IsValidListenerPolicy (fun u p ↦ (1 - ε) * πlUnif u p + ε * πlDirac0 u p) ∧
      G.listenerUtility πsUnif πlUnif 0 <
        G.listenerUtility πsUnif (fun u p ↦ (1 - ε) * πlUnif u p + ε * πlDirac0 u p) 0 := by
    intro ε ⟨hε0, hε1⟩
    refine ⟨isValidListenerPolicy_iff.mpr fun u ↦ isProbDist_iff.mpr
      ⟨fun p ↦ add_nonneg
          (mul_nonneg (by linarith) ((isValidListenerPolicy_iff.mp hπlU u).nonneg p))
          (mul_nonneg hε0.le ((isValidListenerPolicy_iff.mp hπlD u).nonneg p)),
       by
         simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
           (isValidListenerPolicy_iff.mp hπlU u).sum_eq_one,
           (isValidListenerPolicy_iff.mp hπlD u).sum_eq_one]
         ring⟩, ?_⟩
    rw [hUtilU]
    rw [show G.listenerUtility πsUnif (fun u p ↦ (1 - ε) * πlUnif u p + ε * πlDirac0 u p) 0 =
        posSimGame.listenerUtility (fun _ _ ↦ 1 / 2)
          (fun u p ↦ (1 - ε) * πlUnif u p + ε * πlDirac0 u p) 0 by simp [G, hUnifS]]
    rw [posSimGame_listenerUtility_unifSpeaker]
    simp only [hUnifL, πlDirac0, Fin.isValue, ↓reduceIte, one_ne_zero]
    have h00 : (1 - ε) * (1 / 2 : ℝ) + ε * 1 = (1 + ε) / 2 := by ring
    have h10 : (1 - ε) * (1 / 2 : ℝ) + ε * 0 = (1 - ε) / 2 := by ring
    have h1 : (1 - ε) * (1 / 2 : ℝ) + ε * (1 / 2 : ℝ) = 1 / 2 := by ring
    have hd1 : ((1 + ε) / 2 : ℝ) / (1 / 2) = 1 + ε := by ring
    have hd2 : ((1 - ε) / 2 : ℝ) / (1 / 2) = 1 - ε := by ring
    rw [h00, h10, h1, div_self (by norm_num), Real.log_one, mul_zero, add_zero, add_zero,
      hd1, hd2]
    have hscvx := Real.strictConvexOn_mul_log.2 (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ 1 + ε))
      (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ 1 - ε)) (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hscvx
    have hmid : (1 / 2 : ℝ) * (1 + ε) + (1 / 2 : ℝ) * (1 - ε) = 1 := by ring
    rw [hmid, Real.log_one, mul_zero] at hscvx
    linarith
  refine ⟨G, hSemPos, fun _ ↦ by norm_num [G, posSimGame], hSimPos, hUnifSPos, hUnifLPos,
    hDenPos, hMargPos, hπs, hπlU, hπlD, hFeas, hSpkOpt, hSurrOpt, hFix, hUtilU, hPerturb, ?_⟩
  intro hNE
  rw [SignalingGame.isLocalSignalingNE_def] at hNE
  obtain ⟨_, _, _, _, ⟨Ml, hMlOpen, hπlMl, hMax⟩⟩ := hNE
  let πMix : ℝ → Fin 2 → Fin 2 × Fin 1 → ℝ := fun ε u p ↦ (1 - ε) * πlUnif u p + ε * πlDirac0 u p
  have hCont : Continuous πMix := by
    refine continuous_pi fun u ↦ continuous_pi fun p ↦ ?_
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  obtain ⟨ε, hεIoo, hεMl⟩ := eq_zero_of_pi_mix_open hMlOpen hCont
    (by ext u p; simp only [πMix, sub_zero, one_mul, zero_mul, add_zero]; rfl) hπlMl
  exact absurd (hMax (πMix ε) hεMl (hPerturb ε hεIoo).1) (not_le_of_gt (hPerturb ε hεIoo).2)

end Proposition2

/-! ### 4. Theorem 1: Equilibria Classification, Part-2 Refutation, and Voronoi Optimality -/

section Theorem1

/-- For any nonempty representation vocabulary `U`, the uniform speaker policy
`πsUnif _ u = |U|⁻¹` is valid, induces uniform signal marginal `|U|⁻¹` with Shannon entropy
`log |U|`, achieves zero speaker semantic information and zero speaker utility, and globally
maximizes `speakerUtility` over all valid speaker policies. -/
theorem theorem1_part1_uniform_optimal {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    [Nonempty U] (G : SignalingGame C W U) (c : C) :
    let πsUnif : W → U → ℝ := fun _ _ ↦ (Fintype.card U : ℝ)⁻¹
    IsValidSpeakerPolicy πsUnif ∧
    G.expectedSpeakerSemanticInfo πsUnif c = 0 ∧
    G.speakerUtility πsUnif c = 0 ∧
    (∀ πs : W → U → ℝ, IsValidSpeakerPolicy πs →
      G.speakerUtility πs c ≤ G.speakerUtility πsUnif c) ∧
    (∀ u : U, G.signalMarg πsUnif c u = (Fintype.card U : ℝ)⁻¹) ∧
    (∑ u : U, Real.negMulLog (G.signalMarg πsUnif c u) = Real.log (Fintype.card U)) := by
  intro πsUnif
  have hCardPos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hValid : IsValidSpeakerPolicy πsUnif := isValidSpeakerPolicy_iff.mpr fun _ ↦
    isProbDist_iff.mpr
      ⟨fun _ ↦ inv_nonneg.mpr hCardPos.le, by
        dsimp only [πsUnif]
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]⟩
  have hMarg : ∀ u : U, G.signalMarg πsUnif c u = (Fintype.card U : ℝ)⁻¹ := fun u ↦ by
    rw [SignalingGame.signalMarg_def]
    calc
      ∑ z : W, (Fintype.card U : ℝ)⁻¹ * G.stateCond c z
        = (Fintype.card U : ℝ)⁻¹ * ∑ z : W, G.stateCond c z := (Finset.mul_sum _ _ _).symm
      _ = (Fintype.card U : ℝ)⁻¹ * 1 := by rw [(G.hStateCond c).sum_eq_one]
      _ = (Fintype.card U : ℝ)⁻¹ := mul_one _
  have hInfo : G.expectedSpeakerSemanticInfo πsUnif c = 0 := by
    rw [SignalingGame.expectedSpeakerSemanticInfo_def]
    simp [πsUnif, hMarg]
  have hUtil : G.speakerUtility πsUnif c = 0 := by
    rw [SignalingGame.speakerUtility_def, hInfo, neg_zero]
  have hOpt : ∀ πs : W → U → ℝ, IsValidSpeakerPolicy πs →
      G.speakerUtility πs c ≤ G.speakerUtility πsUnif c := by
    intro πs hπs
    rw [SignalingGame.speakerUtility_def, hUtil, neg_nonpos]
    exact expectedSpeakerSemanticInfo_nonneg_of_valid G c hπs
  have hEnt : ∑ u : U, Real.negMulLog (G.signalMarg πsUnif c u) = Real.log (Fintype.card U) := by
    simp only [hMarg, Real.negMulLog, Real.log_inv, mul_neg]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [neg_mul, neg_neg, ← mul_assoc, mul_inv_cancel₀ hCardPos.ne', one_mul]
  exact ⟨hValid, hInfo, hUtil, hOpt, hMarg, hEnt⟩

/-- Refutation of the separating bijection optimality claim (`lamS > 1`):
(a) no bijection `W ≃ U` exists whenever `|U| ≠ |W|`;
(b) even when `|W| = |U| = 2`, on a feasible zero-cost signaling game every separating bijection
`f : Fin 2 ≃ Fin 2` achieves strictly worse speaker utility and strictly worse Lagrangian score
than the uniform policy for every `lamS > 1`. -/
theorem theorem1_part2_bijection_false :
    (∀ (W U : Type _) [Fintype W] [Fintype U],
      Fintype.card U ≠ Fintype.card W → IsEmpty (W ≃ U)) ∧
    (∃ (G : SignalingGame (Fin 1) (Fin 2) (Fin 2))
      (πl : Fin 2 → Fin 2 × Fin 1 → ℝ) (πsUnif : Fin 2 → Fin 2 → ℝ),
      (∀ u, G.transmitCost u = 0) ∧
      (∀ z, 0 < G.stateSemanticInfo 0 z) ∧
      (∀ z, 0 < G.stateCond 0 z) ∧
      (∀ u p, 0 < πl u p) ∧
      (∀ z u, 0 < πsUnif z u) ∧
      IsValidListenerPolicy πl ∧ IsValidSpeakerPolicy πsUnif ∧
      G.expectedCostSurprisal πsUnif πl 0 ≤ G.costBound ∧
      ∀ (lamS : ℝ), 1 < lamS → ∀ (f : Fin 2 ≃ Fin 2),
        let πsBij : Fin 2 → Fin 2 → ℝ := fun z u ↦ if u = f z then 1 else 0
        IsValidSpeakerPolicy πsBij ∧
        IsSeparatingPolicy πsBij ∧
        G.expectedCostSurprisal πsBij πl 0 ≤ G.costBound ∧
        G.speakerUtility πsBij 0 = -Real.log 2 ∧
        G.speakerUtility πsBij 0 < G.speakerUtility πsUnif 0 ∧
        G.speakerUtility πsBij 0 - lamS * G.expectedCostSurprisal πsBij πl 0 <
          G.speakerUtility πsUnif 0 - lamS * G.expectedCostSurprisal πsUnif πl 0) := by
  refine ⟨fun W U _ _ hne ↦ ⟨fun e ↦ hne (Fintype.card_congr e).symm⟩, ?_⟩
  let G := posSimGame
  let πl : Fin 2 → Fin 2 × Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  let πsUnif : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hπl : IsValidListenerPolicy πl := isValidListenerPolicy_iff.mpr fun _ ↦
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [πl]⟩
  have hπsU : IsValidSpeakerPolicy πsUnif := isValidSpeakerPolicy_iff.mpr fun _ ↦
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [πsUnif]⟩
  have hCostUnif : G.expectedCostSurprisal πsUnif πl 0 = Real.log 2 := by
    rw [SignalingGame.expectedCostSurprisal_def]
    simp only [G, posSimGame, πsUnif, πl, Fin.sum_univ_two, zero_sub, one_div, Real.log_inv,
      neg_neg]
    ring
  have hUtilUnif : G.speakerUtility πsUnif 0 = 0 := by
    have hMarg : ∀ u : Fin 2, G.signalMarg (fun _ _ ↦ (2⁻¹ : ℝ)) 0 u = 2⁻¹ := fun u ↦ by
      simp [SignalingGame.signalMarg_def, G, posSimGame]
    rw [SignalingGame.speakerUtility_def, SignalingGame.expectedSpeakerSemanticInfo_def]
    simp only [πsUnif, one_div]
    simp [hMarg]
  refine ⟨G, πl, πsUnif, fun _ ↦ rfl, fun _ ↦ by norm_num [G, posSimGame],
    fun _ ↦ by norm_num [G, posSimGame], fun _ _ ↦ by norm_num [πl],
    fun _ _ ↦ by norm_num [πsUnif], hπl, hπsU,
    by rw [hCostUnif]; exact log_two_le_ten, ?_⟩
  intro lamS _ f πsBij
  have hValidB : IsValidSpeakerPolicy πsBij := isValidSpeakerPolicy_iff.mpr fun z ↦
    isProbDist_iff.mpr
      ⟨fun u ↦ by dsimp only [πsBij]; split_ifs <;> norm_num, by simp [πsBij, Finset.sum_ite_eq']⟩
  have hSepB : IsSeparatingPolicy πsBij := by
    rw [SignalingGame.isSeparatingPolicy_def]
    exact ⟨f, f.injective, fun z ↦ by simp [πsBij]⟩
  have hCostBij : G.expectedCostSurprisal πsBij πl 0 = Real.log 2 := by
    rw [SignalingGame.expectedCostSurprisal_def]
    simp only [G, posSimGame, πsBij, πl, zero_sub, one_div, Real.log_inv, neg_neg,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.sum_mul, Fin.sum_univ_two]
    norm_num
  have hMargB : ∀ u : Fin 2, G.signalMarg πsBij 0 u = 1 / 2 := fun u ↦ by
    rw [SignalingGame.signalMarg_def]
    have hsum : (∑ z : Fin 2, (if u = f z then (1 : ℝ) else 0) * (1 / 2)) =
        ∑ v : Fin 2, (if u = v then (1 : ℝ) else 0) * (1 / 2) :=
      Equiv.sum_comp f (fun v ↦ (if u = v then (1 : ℝ) else 0) * (1 / 2))
    change (∑ z : Fin 2, (if u = f z then (1 : ℝ) else 0) * (1 / 2)) = 1 / 2
    rw [hsum]
    simp
  have hUtilBij : G.speakerUtility πsBij 0 = -Real.log 2 := by
    rw [SignalingGame.speakerUtility_def, SignalingGame.expectedSpeakerSemanticInfo_def]
    have hSum : (∑ z : Fin 2, G.stateCond 0 z *
        (∑ u : Fin 2, πsBij z u * Real.log (πsBij z u / G.signalMarg πsBij 0 u)) *
        G.stateSemanticInfo 0 z) = Real.log 2 := by
      have hInner : ∀ z : Fin 2, (∑ u : Fin 2, (if u = f z then (1 : ℝ) else 0) *
          Real.log ((if u = f z then (1 : ℝ) else 0) / (1 / 2))) = Real.log 2 := fun z ↦ by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          one_div, div_inv_eq_mul]
      simp_rw [hMargB]
      dsimp only [G, posSimGame, πsBij]
      simp only [hInner, mul_one, Fin.sum_univ_two]
      ring
    rw [hSum]
  refine ⟨hValidB, hSepB, by rw [hCostBij]; exact log_two_le_ten, hUtilBij, ?_, ?_⟩
  · rw [hUtilBij, hUtilUnif]
    linarith [log_two_pos]
  · rw [hUtilBij, hUtilUnif, hCostBij, hCostUnif]
    linarith [log_two_pos]

/-- Any valid pooling speaker policy conveys zero expected speaker semantic information; moreover,
if the listener policy at the pooled signal matches the state conditional distribution
`G.stateCond c' z'` (which is a valid listener policy whenever `C` is a singleton), the expected
listener utility vanishes as well. -/
theorem theorem1_part3_pooling_zero_info {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) (c : C) {πs : W → U → ℝ} (hValid : IsValidSpeakerPolicy πs)
    (hPool : IsPoolingPolicy πs) :
    G.expectedSpeakerSemanticInfo πs c = 0 ∧
    (∀ (πl : U → W × C → ℝ) (u₀ : U), (∀ z : W, πs z u₀ = 1) →
      (∀ z' : W, ∀ c' : C, πl u₀ (z', c') = G.stateCond c' z') →
      G.listenerUtility πs πl c = 0) ∧
    (∀ [Subsingleton C],
      IsValidListenerPolicy (fun (_ : U) p ↦ G.stateCond p.2 p.1)) := by
  classical
  rw [SignalingGame.isPoolingPolicy_def] at hPool
  have hDet : ∀ (u₀ : U), (∀ z : W, πs z u₀ = 1) →
      ∀ z u, πs z u = if u = u₀ then 1 else 0 := by
    intro u₀ hu₀ z u
    split_ifs with hu
    · subst hu; exact hu₀ z
    · have hsum := (isValidSpeakerPolicy_iff.mp hValid z).sum_eq_one
      have hRest : ∑ u' ∈ Finset.univ.erase u₀, πs z u' = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ (πs z) (Finset.mem_univ u₀)
        rw [hu₀ z, hsum] at hsplit
        linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦
        (isValidSpeakerPolicy_iff.mp hValid z).nonneg u').mp hRest u
        (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u₀, hu₀⟩ := hPool
    have hpi := hDet u₀ hu₀
    have hMarg0 : G.signalMarg πs c u₀ = 1 := by
      rw [SignalingGame.signalMarg_def]
      simp only [hu₀, one_mul, (G.hStateCond c).sum_eq_one]
    rw [SignalingGame.expectedSpeakerSemanticInfo_def]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hInner : ∑ u : U, πs z u * Real.log (πs z u / G.signalMarg πs c u) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u = u₀
      · subst hu
        simp [hu₀ z, hMarg0]
      · rw [hpi z u, ite_eq_right_iff.mpr fun h ↦ absurd h hu, zero_mul]
    simp [hInner]
  · intro πl u₀ hu₀ hπl
    have hpi := hDet u₀ hu₀
    rw [SignalingGame.listenerUtility_def]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hInner : ∑ u : U, πs z u * ∑ p : W × C,
        πl u p * Real.log (πl u p / G.stateCond p.2 p.1) * G.similarity p.1 z = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u = u₀
      · subst hu
        have hP : ∑ p : W × C,
            πl u p * Real.log (πl u p / G.stateCond p.2 p.1) * G.similarity p.1 z = 0 := by
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          rw [hπl p.1 p.2]
          by_cases h0 : G.stateCond p.2 p.1 = 0
          · simp [h0]
          · simp [div_self h0]
        rw [hP, mul_zero]
      · rw [hpi z u, ite_eq_right_iff.mpr fun h ↦ absurd h hu, zero_mul]
    simp [hInner]
  · intro _
    have hNe : Nonempty C := G.hCtxPrior.nonempty
    have hCardC : Fintype.card C = 1 := (Fintype.card_eq_one_iff).mpr
      ⟨Classical.arbitrary C, fun c' ↦ Subsingleton.elim c' _⟩
    refine isValidListenerPolicy_iff.mpr fun _ ↦
      isProbDist_iff.mpr ⟨fun p ↦ (G.hStateCond p.2).nonneg p.1, ?_⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [(G.hStateCond _).sum_eq_one, Finset.sum_const, Finset.card_univ,
      hCardC, one_nsmul]

/-- For any signaling game over arbitrary finite context and state spaces, the joint prior
`π(z, c) = π(c) * π(z | c)` defines a valid signal-independent listener policy. -/
theorem isValidListenerPolicy_jointPrior {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) :
    IsValidListenerPolicy (fun (_ : U) (p : W × C) ↦ G.ctxPrior p.2 * G.stateCond p.2 p.1) := by
  refine isValidListenerPolicy_iff.mpr fun _ ↦
    isProbDist_iff.mpr ⟨fun p ↦ mul_nonneg (G.hCtxPrior.nonneg p.2) ((G.hStateCond p.2).nonneg p.1),
      ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.mul_sum, (G.hStateCond _).sum_eq_one, mul_one, G.hCtxPrior.sum_eq_one]

/-- Expected semantic distance across states `z : W` under encoder `enc` and decoder `dec`. -/
noncomputable def expectedSemanticDistance {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    [DecidableEq W] (G : SignalingGame C W U) (c : C) (H : W → Finset W)
    (le : W → W → Prop) [DecidableRel le] (condProb : W → W → ℝ) (prior : W → ℝ)
    (enc : W → U) (dec : U → W) : ℝ :=
  ∑ z : W, G.stateCond c z * semanticDistance H le condProb prior z (dec (enc z))

/-- Definitional equality for `expectedSemanticDistance`. -/
lemma expectedSemanticDistance_def {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    [DecidableEq W] (G : SignalingGame C W U) (c : C) (H : W → Finset W)
    (le : W → W → Prop) [DecidableRel le] (condProb : W → W → ℝ) (prior : W → ℝ)
    (enc : W → U) (dec : U → W) :
    expectedSemanticDistance G c H le condProb prior enc dec =
      ∑ z : W, G.stateCond c z * semanticDistance H le condProb prior z (dec (enc z)) := by
  rfl

/-- Semantic distance from any state to itself vanishes. -/
@[simp] theorem semanticDistance_self {W : Type*} [DecidableEq W] (H : W → Finset W)
    (le : W → W → Prop) [DecidableRel le] (condProb : W → W → ℝ) (prior : W → ℝ) (z : W) :
    semanticDistance H le condProb prior z z = 0 := by
  rw [semanticDistance_def]
  simp

/-- Nonnegativity of semantic distance when `prior` is strictly positive on `H z` and
`le z y → prior y ≤ condProb z y`. -/
theorem semanticDistance_nonneg {W : Type*} [DecidableEq W] (H : W → Finset W)
    (le : W → W → Prop) [DecidableRel le] (condProb : W → W → ℝ) (prior : W → ℝ)
    (z zHat : W) (hPrior : ∀ y ∈ H z, 0 < prior y)
    (hMon : ∀ y ∈ H z, le z y → prior y ≤ condProb z y) :
    0 ≤ semanticDistance H le condProb prior z zHat := by
  rw [semanticDistance_def]
  refine Finset.sum_nonneg fun y hy ↦ ?_
  have hyH : y ∈ H z := (Finset.mem_sdiff.mp hy).1
  rw [pointwiseSemanticInfo_def]
  split_ifs with hle
  · exact Real.log_nonneg ((one_le_div (hPrior y hyH)).mpr (hMon y hyH hle))
  · exact le_rfl

/-- Voronoi tessellation optimality: an encoder `enc : W → U` minimizes `expectedSemanticDistance`
for a fixed decoder `dec : U → W` if and only if every state `z` with positive probability
`G.stateCond c z > 0` is assigned a signal `enc z` whose decoded state `dec (enc z)` lies in the
semantic Voronoi cell of `z`. -/
theorem theorem1_part4_voronoi_minimizes_semanticDistance {C W U : Type*}
    [Fintype C] [Fintype W] [Fintype U] [DecidableEq W]
    (G : SignalingGame C W U) (c : C) (H : W → Finset W)
    (le : W → W → Prop) [DecidableRel le] (condProb : W → W → ℝ) (prior : W → ℝ)
    (enc : W → U) (dec : U → W) :
    (∀ enc' : W → U,
      expectedSemanticDistance G c H le condProb prior enc dec ≤
        expectedSemanticDistance G c H le condProb prior enc' dec) ↔
    (∀ z : W, G.stateCond c z = 0 ∨
      ∀ u' : U, semanticDistance H le condProb prior z (dec (enc z)) ≤
        semanticDistance H le condProb prior z (dec u')) := by
  constructor
  · intro hMin z
    by_cases hz : G.stateCond c z = 0
    · exact Or.inl hz
    · right
      intro u'
      have hzPos : 0 < G.stateCond c z := lt_of_le_of_ne ((G.hStateCond c).nonneg z) (Ne.symm hz)
      let enc' : W → U := fun z' ↦ if z' = z then u' else enc z'
      have hLe := hMin enc'
      rw [expectedSemanticDistance_def, expectedSemanticDistance_def] at hLe
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)] at hLe
      have hRest : ∑ z' ∈ Finset.univ.erase z,
          G.stateCond c z' * semanticDistance H le condProb prior z' (dec (enc' z')) =
          ∑ z' ∈ Finset.univ.erase z,
            G.stateCond c z' * semanticDistance H le condProb prior z' (dec (enc z')) := by
        refine Finset.sum_congr rfl fun z' hz' ↦ ?_
        simp [enc', (Finset.mem_erase.mp hz').1]
      simp only [enc', ↓reduceIte] at hLe hRest
      rw [hRest] at hLe
      exact le_of_mul_le_mul_left (by linarith) hzPos
  · intro hVor enc'
    rw [expectedSemanticDistance_def, expectedSemanticDistance_def]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    rcases hVor z with hz0 | hzVor
    · simp [hz0]
    · exact mul_le_mul_of_nonneg_left (hzVor (enc' z)) ((G.hStateCond c).nonneg z)

/-- Bayesian decoder optimality: for a fixed encoder `enc : W → U`, a decoder `dec : U → W`
minimizes `expectedSemanticDistance` over all decoders `dec' : U → W` if and only if for every
signal `u : U` and every candidate reconstruction `zHat : W`, `dec u` minimizes the posterior
expected semantic distance over the fiber `{z : W | enc z = u}`. -/
theorem theorem1_part4_bayesian_decoder_optimal {C W U : Type*}
    [Fintype C] [Fintype W] [Fintype U] [DecidableEq W] [DecidableEq U]
    (G : SignalingGame C W U) (c : C) (H : W → Finset W)
    (le : W → W → Prop) [DecidableRel le] (condProb : W → W → ℝ) (prior : W → ℝ)
    (enc : W → U) (dec : U → W) :
    (∀ dec' : U → W,
      expectedSemanticDistance G c H le condProb prior enc dec ≤
        expectedSemanticDistance G c H le condProb prior enc dec') ↔
    (∀ (u : U) (zHat : W),
      ∑ z ∈ Finset.univ.filter (fun z ↦ enc z = u),
        G.stateCond c z * semanticDistance H le condProb prior z (dec u) ≤
      ∑ z ∈ Finset.univ.filter (fun z ↦ enc z = u),
        G.stateCond c z * semanticDistance H le condProb prior z zHat) := by
  have hFiber : ∀ d : U → W, expectedSemanticDistance G c H le condProb prior enc d =
      ∑ u : U, ∑ z ∈ Finset.univ.filter (fun z ↦ enc z = u),
        G.stateCond c z * semanticDistance H le condProb prior z (d u) := fun d ↦ by
    rw [expectedSemanticDistance_def, ← Finset.sum_fiberwise Finset.univ enc
      (fun z ↦ G.stateCond c z * semanticDistance H le condProb prior z (d (enc z)))]
    exact Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
  refine ⟨fun hMin u zHat ↦ ?_, fun hBayes dec' ↦ ?_⟩
  · let dec' : U → W := fun u' ↦ if u' = u then zHat else dec u'
    have hLe := hMin dec'
    rw [hFiber dec, hFiber dec', ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)] at hLe
    have hRest : ∑ u' ∈ Finset.univ.erase u, ∑ z ∈ Finset.univ.filter (fun z ↦ enc z = u'),
        G.stateCond c z * semanticDistance H le condProb prior z (dec' u') =
        ∑ u' ∈ Finset.univ.erase u, ∑ z ∈ Finset.univ.filter (fun z ↦ enc z = u'),
          G.stateCond c z * semanticDistance H le condProb prior z (dec u') :=
      Finset.sum_congr rfl fun u' hu' ↦ by simp [dec', (Finset.mem_erase.mp hu').1]
    simp only [dec', ↓reduceIte] at hLe hRest
    linarith
  · rw [hFiber dec, hFiber dec']
    exact Finset.sum_le_sum fun u _ ↦ hBayes u (dec' u)

/-- Existence of a joint encoder-decoder minimum of `expectedSemanticDistance` over finite spaces
`[Nonempty W] [Nonempty U]`, simultaneously satisfying the speaker Voronoi tessellation condition
and the listener Bayesian decoder condition. -/
theorem theorem1_part4_exists_voronoi_equilibrium {C W U : Type*}
    [Fintype C] [Fintype W] [Fintype U] [DecidableEq W] [DecidableEq U]
    [Nonempty W] [Nonempty U]
    (G : SignalingGame C W U) (c : C) (H : W → Finset W)
    (le : W → W → Prop) [DecidableRel le] (condProb : W → W → ℝ) (prior : W → ℝ) :
    ∃ (enc : W → U) (dec : U → W),
      (∀ (enc' : W → U) (dec' : U → W),
        expectedSemanticDistance G c H le condProb prior enc dec ≤
          expectedSemanticDistance G c H le condProb prior enc' dec') ∧
      (∀ z : W, G.stateCond c z = 0 ∨
        ∀ u' : U, semanticDistance H le condProb prior z (dec (enc z)) ≤
          semanticDistance H le condProb prior z (dec u')) ∧
      (∀ (u : U) (zHat : W),
        ∑ z ∈ Finset.univ.filter (fun z ↦ enc z = u),
          G.stateCond c z * semanticDistance H le condProb prior z (dec u) ≤
        ∑ z ∈ Finset.univ.filter (fun z ↦ enc z = u),
          G.stateCond c z * semanticDistance H le condProb prior z zHat) := by
  obtain ⟨⟨enc, dec⟩, hMin⟩ := Finite.exists_min
    (fun p : (W → U) × (U → W) ↦ expectedSemanticDistance G c H le condProb prior p.1 p.2)
  exact ⟨enc, dec, fun enc' dec' ↦ hMin (enc', dec'),
    (theorem1_part4_voronoi_minimizes_semanticDistance G c H le condProb prior enc dec).mp
      (fun enc' ↦ hMin (enc', dec)),
    (theorem1_part4_bayesian_decoder_optimal G c H le condProb prior enc dec).mp
      (fun dec' ↦ hMin (enc, dec'))⟩

end Theorem1

end Papers.arxiv_2210_12040
