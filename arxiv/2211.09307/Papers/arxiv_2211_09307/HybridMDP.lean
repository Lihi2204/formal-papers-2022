module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Gokce Dogan, Martina Cardone,
   Christina Fragouli, "Proactive Resilient Transmission and Scheduling Mechanisms for mmWave
   Networks", arXiv:2211.09307 (v1), https://arxiv.org/abs/2211.09307. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2211_09307.Defs
public import Papers.arxiv_2211_09307.LPProperties

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hybrid Scheduling MDP, Algorithm 1, SAC Objective, and Example 6

Formalization of Section II.B (Eq. (3)) and Section IV.B (MDP state/action/reward formulation,
informed exploration, Algorithm 1 , and Example 6) of `arXiv:2211.09307v1`
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_09307

open scoped BigOperators Papers.arxiv_2211_09307
open TauCeti

universe u

section HybridMDP

variable {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}

/-- Converts a rate vector `s : Fin k → ℝ` on selected paths `P` into a path activation schedule
`x_p = s_i / C_{P_i}` on the range of `P` and `0` elsewhere. -/
noncomputable def rateToSchedule {k : ℕ} (G : FD121Network Q) (P : Fin k → SimplePath Q)
    (s : Fin k → ℝ) : SimplePath Q → ℝ :=
  fun p ↦ @dite _ (∃ i : Fin k, P i = p) (Classical.propDecidable _)
    (fun h ↦ s h.choose / pathCap G p) (fun _ ↦ 0)

/-- Total end-to-end packet rate `R = ∑_i s_i` across the `k` selected paths. -/
@[expose] def totalPathRate {k : ℕ} (s : Fin k → ℝ) : ℝ := ∑ i : Fin k, s i

/-- Feasibility of a state vector `s : Fin k → ℝ` under LP `P1` constraints
(`bare_jrnl_new_sample4.tex:501`). -/
@[expose] def IsValidState [∀ u v, Finite (Q u v)] {k : ℕ} (G : FD121Network Q)
    (P : Fin k → SimplePath Q) (s : Fin k → ℝ) : Prop :=
  IsFeasibleSchedule G (rateToSchedule G P s)

theorem isValidState_zero [∀ u v, Finite (Q u v)] {k : ℕ} (G : FD121Network Q)
    (P : Fin k → SimplePath Q) : IsValidState G P 0 := by
  classical
  have h0 : rateToSchedule G P 0 = 0 := by ext p; unfold rateToSchedule; split_ifs <;> simp
  rw [IsValidState, h0]; exact isFeasibleSchedule_zero G

theorem approxCapObj_rateToSchedule [∀ u v, Finite (Q u v)] {k : ℕ} (G : FD121Network Q)
    {P : Fin k → SimplePath Q} (hP : Function.Injective P) (s : Fin k → ℝ) :
    approxCapObj G (rateToSchedule G P s) = totalPathRate s := by
  classical
  rw [approxCapObj_def, totalPathRate]
  have hmem : ∀ i : Fin k, rateToSchedule G P s (P i) * pathCap G (P i) = s i := fun i ↦ by
    unfold rateToSchedule; have hex : ∃ j : Fin k, P j = P i := ⟨i, rfl⟩
    rw [dite_eq_left hex, hP hex.choose_spec, div_mul_cancel₀ _ (pathCap_pos G (P i)).ne']
  calc ∑ p : SimplePath Q, rateToSchedule G P s p * pathCap G p
      = ∑ p ∈ Finset.univ.image P, rateToSchedule G P s p * pathCap G p :=
        (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by
          unfold rateToSchedule
          rw [dite_eq_right (fun ⟨i, hi⟩ ↦ hp (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)),
            zero_mul]).symm
    _ = ∑ i : Fin k, rateToSchedule G P s (P i) * pathCap G (P i) :=
        Finset.sum_image (fun _ _ _ _ h ↦ hP h)
    _ = ∑ i : Fin k, s i := Finset.sum_congr rfl fun i _ ↦ hmem i

/-- State transition of the hybrid scheduling MDP: moves to `s + a` if valid, otherwise stays at
`s` (`bare_jrnl_new_sample4.tex:479`). -/
noncomputable def mdpStep [∀ u v, Finite (Q u v)] {k : ℕ} (G : FD121Network Q)
    (P : Fin k → SimplePath Q) (s a : Fin k → ℝ) : Fin k → ℝ :=
  @ite _ (IsValidState G P (s + a)) (Classical.propDecidable _) (s + a) s

theorem mdpStep_eq_add_of_valid [∀ u v, Finite (Q u v)] {k : ℕ} (G : FD121Network Q)
    (P : Fin k → SimplePath Q) {s a : Fin k → ℝ} (h : IsValidState G P (s + a)) :
    mdpStep G P s a = s + a := by classical exact ite_eq_left h

theorem mdpStep_eq_self_of_not_valid [∀ u v, Finite (Q u v)] {k : ℕ} (G : FD121Network Q)
    (P : Fin k → SimplePath Q) {s a : Fin k → ℝ} (h : ¬ IsValidState G P (s + a)) :
    mdpStep G P s a = s := by classical exact ite_eq_right h

theorem isValidState_mdpStep [∀ u v, Finite (Q u v)] {k : ℕ} (G : FD121Network Q)
    (P : Fin k → SimplePath Q) {s : Fin k → ℝ} (hs : IsValidState G P s) (a : Fin k → ℝ) :
    IsValidState G P (mdpStep G P s a) := by
  by_cases h : IsValidState G P (s + a)
  · rwa [mdpStep_eq_add_of_valid G P h]
  · rwa [mdpStep_eq_self_of_not_valid G P h]

/-- Episode early-termination predicate `R ≥ R*` (`bare_jrnl_new_sample4.tex:460`). -/
@[expose] def isTerminalRate (R_star R : ℝ) : Prop := R_star ≤ R

/-- Shaped reward function `r(R) = 1` if `R ≥ R*` and `exp(R) / κ` otherwise
(`bare_jrnl_new_sample4.tex:460`). -/
@[expose] noncomputable def mdpReward (R_star κ R : ℝ) : ℝ :=
  @ite _ (R_star ≤ R) (Classical.propDecidable _) 1 (Real.exp R / κ)

theorem mdpReward_def (R_star κ R : ℝ) :
    mdpReward R_star κ R = @ite _ (R_star ≤ R) (Classical.propDecidable _) 1 (Real.exp R / κ) :=
  rfl

theorem mdpReward_of_ge {R_star κ R : ℝ} (h : R_star ≤ R) : mdpReward R_star κ R = 1 :=
  ite_eq_left_iff.2 fun hc ↦ absurd h hc

theorem mdpReward_of_lt {R_star κ R : ℝ} (h : R < R_star) :
    mdpReward R_star κ R = Real.exp R / κ := ite_eq_right_iff.2 fun hc ↦ absurd hc (not_le.2 h)

theorem mdpReward_pos {R_star κ R : ℝ} (hκ : 0 < κ) : 0 < mdpReward R_star κ R := by
  by_cases h : R_star ≤ R
  · rw [mdpReward_of_ge h]; exact zero_lt_one
  · rw [mdpReward_of_lt (lt_of_not_ge h)]; exact div_pos (Real.exp_pos R) hκ

theorem mdpReward_nonneg {R_star κ R : ℝ} (hκ : 0 < κ) : 0 ≤ mdpReward R_star κ R :=
  (mdpReward_pos hκ).le

theorem mdpReward_lt_one {R_star κ R : ℝ} (hκ : 0 < κ) (hR : R < R_star)
    (hexp : Real.exp R < κ) : mdpReward R_star κ R < 1 := by
  rw [mdpReward_of_lt hR]; exact (div_lt_one hκ).2 hexp

theorem mdpReward_eq_one_iff {R_star κ R : ℝ} (hκ : 0 < κ) (hexp : Real.exp R < κ) :
    mdpReward R_star κ R = 1 ↔ R_star ≤ R :=
  ⟨fun h ↦ by by_contra hlt; exact (mdpReward_lt_one hκ (lt_of_not_ge hlt) hexp).ne h,
    mdpReward_of_ge⟩

theorem mdpReward_strictMono_below {R_star κ R₁ R₂ : ℝ} (hκ : 0 < κ)
    (h12 : R₁ < R₂) (h2 : R₂ < R_star) : mdpReward R_star κ R₁ < mdpReward R_star κ R₂ := by
  rw [mdpReward_of_lt (h12.trans h2), mdpReward_of_lt h2]
  exact div_lt_div_of_pos_right (Real.exp_strictMono h12) hκ

/-- Markov decision process specification for Section IV.B hybrid scheduling. -/
structure HybridMDP {N : ℕ} (Q : Fin (N + 2) → Fin (N + 2) → Type u) [∀ u v, Finite (Q u v)]
    (k : ℕ) where
  /-- Underlying `N`-relay Gaussian FD 1-2-1 network. -/
  network : FD121Network Q
  /-- Selected `k`-element path family `P_k`. -/
  paths : Fin k → SimplePath Q
  paths_injective : Function.Injective paths
  /-- Desired target end-to-end packet rate `R*`. -/
  targetRate : ℝ
  /-- Reward-shaping scaling constant `κ > 0`. -/
  kappa : ℝ
  kappa_pos : 0 < kappa

/-- Predicate stating that `P` is ordered in non-increasing order of path success probability. -/
@[expose] def IsSortedBySuccessProb {k : ℕ} (G : FD121Network Q) (P : Fin k → SimplePath Q) :
    Prop := Antitone fun i : Fin k ↦ pathSuccessProb G (P i)

/-- Permutation sorting `P` in non-increasing order of path success probability. -/
noncomputable def sortBySuccessProb {k : ℕ} (G : FD121Network Q) (P : Fin k → SimplePath Q) :
    Equiv.Perm (Fin k) := Tuple.sortDesc fun i : Fin k ↦ pathSuccessProb G (P i)

theorem isSortedBySuccessProb_sort {k : ℕ} (G : FD121Network Q) (P : Fin k → SimplePath Q) :
    IsSortedBySuccessProb G (P ∘ sortBySuccessProb G P) :=
  Tuple.antitone_sortDesc fun i : Fin k ↦ pathSuccessProb G (P i)

/-- Informed exploration action vector assigning sampled values `u i` to the top `m` paths and
`0` to the remaining paths (`bare_jrnl_new_sample4.tex:507`). -/
@[expose] def informedExplorationAction (k m : ℕ) (u : Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ if i.val < m then u i else 0

theorem informedExplorationAction_zero_of_ge {k m : ℕ} (u : Fin k → ℝ) {i : Fin k}
    (hi : m ≤ i.val) : informedExplorationAction k m u i = 0 := ite_eq_right (not_lt.2 hi)

theorem informedExplorationAction_mem_Icc {k m : ℕ} {u : Fin k → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (i : Fin k) :
    informedExplorationAction k m u i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold informedExplorationAction; split_ifs; exacts [hu i, ⟨le_rfl, zero_le_one⟩]

theorem informedExploration_top_m_ge {k m : ℕ} (G : FD121Network Q) {P : Fin k → SimplePath Q}
    (hsort : IsSortedBySuccessProb G P) {i j : Fin k} (hi : i.val < m) (hj : m ≤ j.val) :
    pathSuccessProb G (P j) ≤ pathSuccessProb G (P i) :=
  hsort (Fin.le_iff_val_le_val.2 (by omega))

/-- Outcome returned after simulating an episode of Algorithm 1. -/
structure EpisodeOutcome (k : ℕ) where
  /-- Final packet-rate state vector at episode termination. -/
  finalState : Fin k → ℝ
  /-- Reward received at the final step. -/
  lastReward : ℝ
  /-- Whether the episode terminated early upon reaching `R*`. -/
  terminatedEarly : Bool

/-- Recursive step loop of an Algorithm 1 episode from step index `t` and state `s`. -/
noncomputable def runEpisodeAux [∀ u v, Finite (Q u v)] {k : ℕ} (M : HybridMDP Q k)
    (policy : ℕ → (Fin k → ℝ) → (Fin k → ℝ)) : ℕ → ℕ → (Fin k → ℝ) → EpisodeOutcome k
  | 0, _, s => ⟨s, mdpReward M.targetRate M.kappa (totalPathRate s), false⟩
  | steps + 1, t, s =>
    let s' := mdpStep M.network M.paths s (policy t s); let R := totalPathRate s'
    let r := mdpReward M.targetRate M.kappa R
    @ite _ (M.targetRate ≤ R) (Classical.propDecidable _) ⟨s', r, true⟩
      (runEpisodeAux M policy steps (t + 1) s')

/-- Runs a horizon-`T` episode of Algorithm 1 starting from the zero state `s_0 = 0`. -/
noncomputable def runEpisode [∀ u v, Finite (Q u v)] {k : ℕ} (M : HybridMDP Q k)
    (policy : ℕ → (Fin k → ℝ) → (Fin k → ℝ)) (T : ℕ) : EpisodeOutcome k :=
  runEpisodeAux M policy T 0 0

theorem runEpisode_valid [∀ u v, Finite (Q u v)] {k : ℕ} (M : HybridMDP Q k)
    (policy : ℕ → (Fin k → ℝ) → (Fin k → ℝ)) (T : ℕ) :
    IsValidState M.network M.paths (runEpisode M policy T).finalState := by
  classical
  have h : ∀ steps t {s}, IsValidState M.network M.paths s →
      IsValidState M.network M.paths (runEpisodeAux M policy steps t s).finalState := fun steps ↦ by
    induction steps with
    | zero => exact fun _ _ hs ↦ hs
    | succ _ ih =>
      intro t s hs; unfold runEpisodeAux; dsimp only; split_ifs
      exacts [isValidState_mdpStep M.network M.paths hs _,
        ih (t + 1) (isValidState_mdpStep M.network M.paths hs _)]
  exact h T 0 (isValidState_zero M.network M.paths)

theorem runEpisode_early_spec [∀ u v, Finite (Q u v)] {k : ℕ} (M : HybridMDP Q k)
    (policy : ℕ → (Fin k → ℝ) → (Fin k → ℝ)) (T : ℕ)
    (h : (runEpisode M policy T).terminatedEarly = true) :
    M.targetRate ≤ totalPathRate (runEpisode M policy T).finalState ∧
    (runEpisode M policy T).lastReward = 1 := by
  classical
  have haux : ∀ steps t s, (runEpisodeAux M policy steps t s).terminatedEarly = true →
      M.targetRate ≤ totalPathRate (runEpisodeAux M policy steps t s).finalState ∧
      (runEpisodeAux M policy steps t s).lastReward = 1 := fun steps ↦ by
    induction steps with
    | zero => intro _ _ h0; simp [runEpisodeAux] at h0
    | succ _ ih =>
      intro t s h0; unfold runEpisodeAux at h0 ⊢; dsimp only at h0 ⊢; split_ifs at h0 ⊢ with hR
      exacts [⟨hR, mdpReward_of_ge hR⟩, ih (t + 1) _ h0]
  exact haux T 0 0 h

/-- Finite-horizon maximum-entropy (SAC) objective `J(π)` (Eq. (3)). -/
@[expose] noncomputable def sacObjective {Ω : Type*} [MeasurableSpace Ω]
    (T : ℕ) (γ : ℝ) (μ : MeasureTheory.Measure Ω) (reward entropy : ℕ → Ω → ℝ) : ℝ :=
  ∑ t ∈ Finset.range (T + 1), ∫ ω, (reward t ω + γ * entropy t ω) ∂μ

theorem sacObjective_def {Ω : Type*} [MeasurableSpace Ω] (T : ℕ) (γ : ℝ)
    (μ : MeasureTheory.Measure Ω) (reward entropy : ℕ → Ω → ℝ) :
    sacObjective T γ μ reward entropy =
      ∑ t ∈ Finset.range (T + 1), ∫ ω, (reward t ω + γ * entropy t ω) ∂μ := rfl

theorem sacObjective_zero_temp {Ω : Type*} [MeasurableSpace Ω] (T : ℕ)
    (μ : MeasureTheory.Measure Ω) (reward entropy : ℕ → Ω → ℝ) :
    sacObjective T 0 μ reward entropy =
      ∑ t ∈ Finset.range (T + 1), ∫ ω, reward t ω ∂μ := by simp [sacObjective_def]

theorem sacObjective_eq_add_mul {Ω : Type*} [MeasurableSpace Ω] (T : ℕ) (γ : ℝ)
    (μ : MeasureTheory.Measure Ω) (reward entropy : ℕ → Ω → ℝ)
    (hr : ∀ t ∈ Finset.range (T + 1), MeasureTheory.Integrable (reward t) μ)
    (he : ∀ t ∈ Finset.range (T + 1), MeasureTheory.Integrable (entropy t) μ) :
    sacObjective T γ μ reward entropy =
      (∑ t ∈ Finset.range (T + 1), ∫ ω, reward t ω ∂μ) +
        γ * (∑ t ∈ Finset.range (T + 1), ∫ ω, entropy t ω ∂μ) := by
  rw [sacObjective_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [MeasureTheory.integral_add (hr t ht) ((he t ht).const_mul γ),
    MeasureTheory.integral_const_mul]

/-- Two-path additive state transition `[1, 2] + [0.2, 0.7] = [1.2, 2.7]` (Example 6). -/
theorem example6_next_state :
    (![(1 : ℝ), 2] : Fin 2 → ℝ) + ![(0.2 : ℝ), 0.7] = ![(1.2 : ℝ), 2.7] := by
  ext i; fin_cases i <;> norm_num

theorem example6_mdpStep [∀ u v, Finite (Q u v)] (G : FD121Network Q) (P : Fin 2 → SimplePath Q)
    (hvalid : IsValidState G P ![(1.2 : ℝ), 2.7]) :
    mdpStep G P ![(1 : ℝ), 2] ![(0.2 : ℝ), 0.7] = ![(1.2 : ℝ), 2.7] := by
  rw [mdpStep_eq_add_of_valid G P (by rwa [example6_next_state]), example6_next_state]

/-- Any nonnegative rate vector `s` on an injective path family `P` whose total activation time
`∑ i, s i / C_{P_i}` is at most `1` is a valid MDP state under LP `P1`. -/
theorem isValidState_of_sum_div_le_one [∀ u v, Finite (Q u v)] {k : ℕ} (G : FD121Network Q)
    {P : Fin k → SimplePath Q} (hP : Function.Injective P) {s : Fin k → ℝ}
    (hs_nonneg : ∀ i : Fin k, 0 ≤ s i)
    (hsum : ∑ i : Fin k, s i / pathCap G (P i) ≤ 1) : IsValidState G P s := by
  classical
  have hx_nonneg : ∀ p : SimplePath Q, 0 ≤ rateToSchedule G P s p := fun p ↦ by
    unfold rateToSchedule; split_ifs with h
    · exact div_nonneg (hs_nonneg h.choose) (pathCap_pos G p).le
    · exact le_rfl
  have hx_sum : ∑ p : SimplePath Q, rateToSchedule G P s p ≤ 1 := by
    have hmem : ∀ i : Fin k, rateToSchedule G P s (P i) = s i / pathCap G (P i) := fun i ↦ by
      unfold rateToSchedule
      have hex : ∃ j : Fin k, P j = P i := ⟨i, rfl⟩
      rw [dite_eq_left hex, hP hex.choose_spec]
    calc ∑ p : SimplePath Q, rateToSchedule G P s p
        = ∑ p ∈ Finset.univ.image P, rateToSchedule G P s p :=
          (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by
            unfold rateToSchedule
            exact dite_eq_right fun ⟨i, hi⟩ ↦ hp (Finset.mem_image.2 ⟨i, Finset.mem_univ i,
              hi⟩)).symm
      _ = ∑ i : Fin k, rateToSchedule G P s (P i) :=
          Finset.sum_image (fun _ _ _ _ h ↦ hP h)
      _ = ∑ i : Fin k, s i / pathCap G (P i) := Finset.sum_congr rfl fun i _ ↦ hmem i
      _ ≤ 1 := hsum
  refine ⟨hx_nonneg, fun i _ ↦ ?_, fun i _ ↦ ?_⟩
  · calc ∑ p : SimplePath Q, rateToSchedule G P s p * txCoeff G i p
        ≤ ∑ p : SimplePath Q, rateToSchedule G P s p :=
          Finset.sum_le_sum fun p _ ↦
            mul_le_of_le_one_right (hx_nonneg p) (txCoeff_le_one G i p)
      _ ≤ 1 := hx_sum
  · calc ∑ p : SimplePath Q, rateToSchedule G P s p * rxCoeff G i p
        ≤ ∑ p : SimplePath Q, rateToSchedule G P s p :=
          Finset.sum_le_sum fun p _ ↦
            mul_le_of_le_one_right (hx_nonneg p) (rxCoeff_le_one G i p)
      _ ≤ 1 := hx_sum

/-- Adjacency predicate for a 4-node (`N = 2`) two-parallel-path network witnessing `HybridMDP`,
nonzero `IsValidState`, `runEpisode_early_spec`, and `example6_mdpStep`. -/
@[expose] def ex6Adj (u v : Fin 4) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3)

/-- Quiver of directed links for the 4-node two-parallel-path network witnessing Example 6 and
`HybridMDP`. -/
abbrev ex6Q (u v : Fin 4) : Type := PLift (ex6Adj u v)

/-- Four-node FD 1-2-1 network with link capacities `10` and blockage probability `1/5`. -/
@[expose] noncomputable def ex6Net : FD121Network ex6Q where
  cap {_ _} _ := 10
  cap_pos {_ _} _ := by norm_num
  blockProb {_ _} _ := (1 / 5 : ℝ)
  blockProb_nonneg {_ _} _ := by norm_num
  blockProb_le_one {_ _} _ := by norm_num

/-- First two-hop path `0 → 1 → 3` in `ex6Net`. -/
@[expose] def ex6Path1 : SimplePath ex6Q :=
  ⟨(((ArrowWalk.nil (sourceNode 2) : ArrowWalk ex6Q (sourceNode 2)
    (sourceNode 2)).cons (PLift.up (by simp [ex6Adj, sourceNode_def]))).cons
    (PLift.up (by simp [ex6Adj, destNode_def]) : ex6Q 1 (destNode 2))),
    by rw [ArrowWalk.isPath_def]; simp [sourceNode_def, destNode_def]⟩

/-- Second two-hop path `0 → 2 → 3` in `ex6Net`. -/
@[expose] def ex6Path2 : SimplePath ex6Q :=
  ⟨(((ArrowWalk.nil (sourceNode 2) : ArrowWalk ex6Q (sourceNode 2)
    (sourceNode 2)).cons (PLift.up (by simp [ex6Adj, sourceNode_def]))).cons
    (PLift.up (by simp [ex6Adj, destNode_def]) : ex6Q 2 (destNode 2))),
    by rw [ArrowWalk.isPath_def]; simp [sourceNode_def, destNode_def]⟩

/-- Selected 2-path family `P_2 = ![ex6Path1, ex6Path2]` for Example 6. -/
@[expose] def ex6Paths : Fin 2 → SimplePath ex6Q := ![ex6Path1, ex6Path2]

private theorem ex6Paths_injective : Function.Injective ex6Paths := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have hverts := congrArg (fun p : SimplePath ex6Q ↦ p.walk.vertices) hij
    simp [ex6Paths, ex6Path1, ex6Path2, sourceNode_def, destNode_def] at hverts
  · exfalso
    have hverts := congrArg (fun p : SimplePath ex6Q ↦ p.walk.vertices) hij
    simp [ex6Paths, ex6Path1, ex6Path2, sourceNode_def, destNode_def] at hverts
  · rfl

/-- Concrete non-degenerate `HybridMDP` on `ex6Net` with `k = 2` injective paths, target rate
`R* = 3.5 > 0`, and shaping constant `κ = 1000 > 0`. -/
noncomputable def ex6HybridMDP : HybridMDP ex6Q 2 where
  network := ex6Net
  paths := ex6Paths
  paths_injective := ex6Paths_injective
  targetRate := 3.5
  kappa := 1000
  kappa_pos := by norm_num

private theorem ex6Net_isValidState_of_sum_le_ten {s : Fin 2 → ℝ} (h0 : 0 ≤ s 0) (h1 : 0 ≤ s 1)
    (hsum : s 0 + s 1 ≤ 10) : IsValidState ex6Net ex6Paths s := by
  apply isValidState_of_sum_div_le_one ex6Net ex6Paths_injective
  · intro i; fin_cases i <;> assumption
  · have hcap : ∀ i : Fin 2, pathCap ex6Net (ex6Paths i) = 10 := fun i ↦
      pathCap_eq_const ex6Net (fun _ _ _ ↦ rfl) (ex6Paths i)
    rw [Fin.sum_univ_two, hcap 0, hcap 1]
    linarith

/-- Non-vacuity witness for `example6_mdpStep` and nonzero `IsValidState`: on `ex6Net` with
injective `ex6Paths`, both `![1, 2]` and `![1.2, 2.7]` are valid states and `mdpStep` transitions
`![1, 2]` under action `![0.2, 0.7]` to `![1.2, 2.7]`. -/
theorem example6_mdpStep_nonvacuous :
    Function.Injective ex6Paths ∧
    IsValidState ex6Net ex6Paths ![(1 : ℝ), 2] ∧
    IsValidState ex6Net ex6Paths ![(1.2 : ℝ), 2.7] ∧
    mdpStep ex6Net ex6Paths ![(1 : ℝ), 2] ![(0.2 : ℝ), 0.7] = ![(1.2 : ℝ), 2.7] := by
  have hv1 : IsValidState ex6Net ex6Paths ![(1 : ℝ), 2] :=
    ex6Net_isValidState_of_sum_le_ten (by norm_num) (by norm_num) (by norm_num)
  have hv2 : IsValidState ex6Net ex6Paths ![(1.2 : ℝ), 2.7] :=
    ex6Net_isValidState_of_sum_le_ten (by norm_num) (by norm_num) (by norm_num)
  exact ⟨ex6Paths_injective, hv1, hv2, example6_mdpStep ex6Net ex6Paths hv2⟩

/-- Non-vacuity witness for `HybridMDP` and `runEpisode_early_spec`: on `ex6HybridMDP`
(`targetRate = 3.5 > 0`, `k = 2`), a two-step policy reaches `![1.2, 2.7]` with total rate
`3.9 ≥ 3.5`, terminating early with reward `1`. -/
theorem hybridMDP_runEpisode_early_nonvacuous :
    ∃ (policy : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      0 < ex6HybridMDP.targetRate ∧
      (runEpisode ex6HybridMDP policy 2).terminatedEarly = true ∧
      (runEpisode ex6HybridMDP policy 2).finalState = ![(1.2 : ℝ), 2.7] ∧
      (runEpisode ex6HybridMDP policy 2).lastReward = 1 := by
  let policy : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun t _ ↦ if t = 0 then ![(1 : ℝ), 2] else ![(0.2 : ℝ), 0.7]
  have hv1 : IsValidState ex6Net ex6Paths ![(1 : ℝ), 2] := example6_mdpStep_nonvacuous.2.1
  have hstep0 : mdpStep ex6HybridMDP.network ex6HybridMDP.paths 0 (policy 0 0) = ![(1 : ℝ), 2] := by
    have h0 : (0 : Fin 2 → ℝ) + policy 0 0 = ![(1 : ℝ), 2] := by
      simp [policy]
    rw [mdpStep_eq_add_of_valid ex6HybridMDP.network ex6HybridMDP.paths (by rwa [h0]), h0]
  have hstep1 : mdpStep ex6HybridMDP.network ex6HybridMDP.paths ![(1 : ℝ), 2]
      (policy 1 ![(1 : ℝ), 2]) = ![(1.2 : ℝ), 2.7] := by
    simpa [policy, ex6HybridMDP] using example6_mdpStep_nonvacuous.2.2.2
  have hlt : ¬ ex6HybridMDP.targetRate ≤ totalPathRate ![(1 : ℝ), 2] := by
    simp [ex6HybridMDP, totalPathRate, Fin.sum_univ_two]; norm_num
  have hge : ex6HybridMDP.targetRate ≤ totalPathRate ![(1.2 : ℝ), 2.7] := by
    simp [ex6HybridMDP, totalPathRate, Fin.sum_univ_two]; norm_num
  have hrun : runEpisode ex6HybridMDP policy 2 = ⟨![(1.2 : ℝ), 2.7], 1, true⟩ := by
    unfold runEpisode runEpisodeAux
    dsimp only
    rw [hstep0, ite_eq_right hlt]
    unfold runEpisodeAux
    dsimp only
    rw [hstep1, ite_eq_left hge, mdpReward_of_ge hge]
  refine ⟨policy, by norm_num [ex6HybridMDP], ?_, ?_, ?_⟩ <;> simp [hrun]

end HybridMDP

end Papers.arxiv_2211_09307
