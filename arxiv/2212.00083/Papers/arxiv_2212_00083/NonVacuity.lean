module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miranda Christ, Mihalis Yannakakis, "The
   Smoothed Complexity of Policy Iteration for Markov Decision Processes", arXiv:2212.00083,
   https://arxiv.org/abs/2212.00083. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00083.SimpleGreedy
public import Papers.arxiv_2212_00083.FullGreedy
public import Papers.arxiv_2212_00083.RobustGreedy
public import Papers.arxiv_2212_00083.ReachabilityGreedy
public import Papers.arxiv_2212_00083.Melekopoglou
public import Papers.arxiv_2212_00083.MelekopoglouDiff
public import Papers.arxiv_2212_00083.SimplexBounds

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Joint Non-Vacuity Witnesses (`arXiv:2212.00083`)

Provides unconditional, non-degenerate joint-hypothesis witnesses confirming that every headline
theorem in `Papers.arxiv_2212_00083` applies to concrete, non-trivial mathematical instances
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control
open PaperLib.Optimization.LinearProgramming

/-- Generic existence of an infinite Greedy PI run starting from any initial policy `π₀` on any
finite MDP with finite action sets. -/
theorem exists_greedyStep_run {S : Type*} {A : S → Type*} [Fintype S] [DecidableEq S]
    [∀ s, Finite (A s)] (M : AbsorbingMDP S A ℝ) (π₀ : AbsorbingMDP.Policy S A) :
    ∃ πs : ℕ → AbsorbingMDP.Policy S A,
      πs 0 = π₀ ∧ ∀ t, M.IsGreedyStep (πs t) (πs (t + 1)) := by
  classical
  let _ : ∀ s, Fintype (A s) := fun s ↦ Fintype.ofFinite (A s)
  let stepFn : AbsorbingMDP.Policy S A → AbsorbingMDP.Policy S A := fun π s ↦
    if _ : M.Switchable π s then
      (Finset.exists_max_image Finset.univ (M.appeal π s) ⟨π s, Finset.mem_univ _⟩).choose
    else π s
  have hstepFn : ∀ π, M.IsGreedyStep π (stepFn π) := fun π ↦ by
    rw [AbsorbingMDP.isGreedyStep_iff]
    intro s
    constructor
    · intro hns; dsimp only [stepFn]; exact dite_eq_right hns
    · intro hsw a; dsimp only [stepFn]; rw [dite_eq_left hsw]
      exact (Finset.exists_max_image Finset.univ (M.appeal π s)
        ⟨π s, Finset.mem_univ _⟩).choose_spec.2 a (Finset.mem_univ a)
  refine ⟨fun t ↦ Nat.rec π₀ (fun _ π ↦ stepFn π) t, rfl, fun t ↦ hstepFn _⟩

/-- Non-vacuity witness for Section 3.1 `theorem_hybrid` (`n = 2`, `r(i) = 2^(2(i+1))`,
`ε = 1/10`): the joint hypotheses hold unconditionally and yield a `9`-switch run. -/
theorem nonvacuity_theorem_hybrid :
    ∃ (πs : ℕ → AbsorbingMDP.Policy (SimpleState 2) (SimpleAction 2)),
      (∀ t < 3 * (2 ^ 2 - 1),
        ∃ s, (simpleMDP 2 (fun i ↦ (2 : ℝ) ^ (2 * (i.val + 1))) (1 / 10)).Switchable (πs t) s) ∧
      (∀ π' s,
        (simpleMDP 2 (fun i ↦ (2 : ℝ) ^ (2 * (i.val + 1))) (1 / 10)).val π' s ≤
          (simpleMDP 2 (fun i ↦ (2 : ℝ) ^ (2 * (i.val + 1))) (1 / 10)).val
            (πs (3 * (2 ^ 2 - 1))) s) := by
  classical
  let r : Fin 2 → ℝ := fun i ↦ (2 : ℝ) ^ (2 * (i.val + 1))
  let M := simpleMDP 2 r (1 / 10)
  let stepFn : AbsorbingMDP.Policy (SimpleState 2) (SimpleAction 2) →
      AbsorbingMDP.Policy (SimpleState 2) (SimpleAction 2) := fun π s ↦
    match s with
    | .b i =>
      if M.Switchable π (.b i) then
        if π (.b i) then false
        else decide ((∀ u, IsNonBit u → ¬M.Switchable π u) ∧ ∀ j : Fin 2, j < i → π (.b j) = true)
      else π (.b i)
    | u =>
      if M.Switchable π u then
        (Finset.exists_max_image Finset.univ (M.appeal π u) ⟨π u, Finset.mem_univ _⟩).choose
      else π u
  have hstepFn : ∀ π, IsHybridStep 2 r (1 / 10) π (stepFn π) := fun π ↦ by
    refine ⟨fun s hs ↦ ?_, fun i ↦ ?_⟩
    · cases s with
      | b _ => exact hs.elim
      | cTop | dTop | sink => exact ⟨fun _ ↦ rfl, fun _ _ ↦ le_rfl⟩
      | w _ | c _ | d _ =>
        constructor
        · intro hns; dsimp only [stepFn]; exact ite_eq_right hns
        · intro hsw a; dsimp only [stepFn]; rw [ite_eq_left hsw]
          exact (Finset.exists_max_image Finset.univ (M.appeal π _)
            ⟨π _, Finset.mem_univ _⟩).choose_spec.2 a (Finset.mem_univ a)
    · refine ⟨fun hns ↦ ?_, fun hsw ht ↦ ?_, fun hsw hf ↦ ?_⟩
      · dsimp only [stepFn]; exact ite_eq_right hns
      · dsimp only [stepFn]; rw [ite_eq_left hsw, ite_eq_left ht]
      · dsimp only [stepFn]
        rw [ite_eq_left hsw, ite_eq_right (by simp [hf]), decide_eq_true_iff]
  let πs : ℕ → AbsorbingMDP.Policy (SimpleState 2) (SimpleAction 2) :=
    fun t ↦ Nat.rec (simpleAllZeroPolicy 2) (fun _ π ↦ stepFn π) t
  have hrun : AbsorbingMDP.IsRun (IsHybridStep 2 r (1 / 10)) (simpleAllZeroPolicy 2)
      (3 * (2 ^ 2 - 1)) πs := by
    rw [AbsorbingMDP.isRun_iff]; exact ⟨rfl, fun t _ ↦ hstepFn _⟩
  have hres := theorem_hybrid (n := 2) (r := r) (ε := 1 / 10) (by norm_num)
    (fun i ↦ simple_concrete_reward_growth (n := 2) (by norm_num) (by norm_num) i) πs hrun
  exact ⟨πs, hres.2.1, hres.2.2⟩

/-- Non-vacuity witness for Section 3.2 `theorem_fullconstruction` (`n = 2`, concrete
parameters). -/
theorem nonvacuity_theorem_fullconstruction :
    ∃ (πs : ℕ → AbsorbingMDP.Policy (FullState 2) (FullAction 2)) (T : ℕ) (ts : Fin (2 ^ 2) → ℕ),
      StrictMono ts ∧ 2 ^ 2 - 1 ≤ T ∧
      (∀ t < T, ∃ s,
        (fullMDP (fullConcreteParams 2) (fullConcreteParams_good (by omega))).Switchable
        (πs t) s) ∧
      (fullMDP (fullConcreteParams 2) (fullConcreteParams_good (by omega))).IsLocallyOptimal
        (πs T) := by
  have hP := fullConcreteParams_good (n := 2) (by omega)
  obtain ⟨πs, h0, hstep⟩ := exists_greedyStep_run (fullMDP (fullConcreteParams 2) hP)
    (fullAllZeroPolicy 2)
  obtain ⟨T, ts, hmono, _, _, hge, _, hsw, hopt⟩ :=
    theorem_fullconstruction (n := 2) hP πs h0 hstep
  exact ⟨πs, T, ts, hmono, hge, hsw, hopt⟩

/-- Non-vacuity witness for Section 3.3 `theorem_robustconstruction` (`n = 17`, unperturbed
`M' = robustMDP 17 _`, `σ = 1 / (3000 * 17 ^ 2)`). -/
theorem nonvacuity_theorem_robustconstruction :
    ∃ (πs : ℕ → AbsorbingMDP.Policy (RobustState 17) (RobustAction 17)) (T : ℕ)
      (ts : Fin (2 ^ 17) → ℕ),
      StrictMono ts ∧ 2 ^ 17 - 1 ≤ T ∧
      (∀ t < T, ∃ u, (robustMDP 17 (by omega)).Switchable (πs t) u) ∧
      (robustMDP 17 (by omega)).IsLocallyOptimal (πs T) := by
  let M := robustMDP 17 (by omega)
  obtain ⟨πs, h0, hstep⟩ := exists_greedyStep_run M (robustAllZeroPolicy 17)
  obtain ⟨T, ts, hmono, _, _, hge, _, hsw, hopt⟩ :=
    theorem_robustconstruction (n := 17) (by omega)
      (WithinPerturbationRadius.refl M (by positivity)) le_rfl πs h0 hstep
  exact ⟨πs, T, ts, hmono, hge, hsw, hopt⟩

/-- Non-vacuity witness for Section 3.3 `theorem_robust_subexp` (`n = 1500`, `σ = 1 / N`). -/
theorem nonvacuity_theorem_robust_subexp :
    let N := Fintype.card (RobustState 1500)
    N ≤ 25 * 1500 ^ 3 ∧
    (2 : ℝ) ^ (((N : ℝ) / 25) ^ (1 / 3 : ℝ)) ≤ (2 : ℝ) ^ 1500 ∧
    ∃ (πs : ℕ → AbsorbingMDP.Policy (RobustState 1500) (RobustAction 1500)) (T : ℕ),
      2 ^ 1500 - 1 ≤ T ∧ (robustMDP 1500 (by omega)).IsLocallyOptimal (πs T) := by
  let M := robustMDP 1500 (by omega)
  obtain ⟨πs, h0, hstep⟩ := exists_greedyStep_run M (robustAllZeroPolicy 1500)
  obtain ⟨hN, hpow, T, _, _, hge, _, hopt⟩ :=
    theorem_robust_subexp (n := 1500) (by omega)
      (WithinPerturbationRadius.refl M (by positivity)) πs h0 hstep
  exact ⟨hN, hpow, πs, T, hge, hopt⟩

/-- Non-vacuity witness for Section 4 `theorem_reachability_greedy` (`n = 8`, `6n + 4 = 52`
states). -/
theorem nonvacuity_theorem_reachability_greedy :
    Fintype.card (ReachState 8) = 52 ∧
    ∃ (πs : ℕ → AbsorbingMDP.Policy (ReachState 8) (ReachAction 8)) (T : ℕ),
      2 ^ 8 - 1 ≤ T ∧ (reachMDP 8 (by omega)).IsLocallyOptimal (πs T) := by
  let M := reachMDP 8 (by omega)
  obtain ⟨πs, h0, hstep⟩ := exists_greedyStep_run M (reachAllZeroPolicy 8)
  obtain ⟨hcard, T, _, _, _, _, hge, _, _, hopt⟩ :=
    theorem_reachability_greedy (n := 8) (by omega) πs h0 hstep
  exact ⟨by omega, πs, T, hge, hopt⟩

/-- Non-vacuity witness for Section 5.1 `theorem_simple` (`n = 3`, `p = 1/2`, `c = 1`). -/
theorem nonvacuity_theorem_simple :
    ∃ (πs : ℕ → AbsorbingMDP.Policy (BasicState 3) (BasicAction 3)),
      (∀ t < 2 ^ 3 - 1, ∃ s,
        (basicMDP 3 (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 1).Switchable
          (πs t) s) ∧
      (basicMDP 3 (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 1).IsLocallyOptimal
        (πs (2 ^ 3 - 1)) := by
  let M := basicMDP 3 (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 1
  have hrun_ex : ∃ πs', AbsorbingMDP.IsRun M.IsSimpleStep (basicAllZeroPolicy 3)
      (2 ^ 3 - 1) πs' := by
    let p : Fin 3 → ℝ := fun _ ↦ 1 / 2
    have hp0 : ∀ k : Fin 3, 0 < p k := fun _ ↦ by norm_num
    have hp1 : ∀ k : Fin 3, p k < 1 := fun _ ↦ by norm_num
    let d : (Fin 3 → Bool) → Fin 3 → ℝ :=
      fun b k ↦ basicDiff (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) 1 (basicLiftPolicy b) k
    obtain ⟨bs, hbs0, hbs⟩ := mc_exists_run (n := 3) (fun i _ ↦ hp0 i) (fun i _ ↦ hp1 i) d
      (fun b h0 ↦ by
        dsimp only [d]; rw [(lemma_diff_basic hp0 hp1 1 (basicLiftPolicy b)).1 h0]; norm_num)
      (fun b m hm ↦ (lemma_diff_basic hp0 hp1 1 (basicLiftPolicy b)).2 m hm)
      (fun b b' ↦ M.IsSimpleStep (basicLiftPolicy b) (basicLiftPolicy b'))
      (fun b b' hs ↦ by
        rw [AbsorbingMDP.isSimpleStep_iff] at hs
        obtain ⟨s, hsw, hmax, himp, hfix⟩ := hs
        obtain ⟨hnon, hmin⟩ := basicMDP_switchable_iff hp0 hp1 1 (basicLiftPolicy b)
        have hs_min : ∃ k : Fin 3, s = .minV k := by
          by_contra hno; push Not at hno; exact hnon s hno hsw
        obtain ⟨k, rfl⟩ := hs_min
        refine ⟨k, (hmin k).mp hsw, fun j hj hswj ↦ ?_, ?_, fun j hjk ↦ ?_⟩
        · have hle := hmax (.minV j) ((hmin j).mpr hswj)
          rw [basicState_minV_le_iff] at hle
          have : j.val ≤ k.val := hle; have : k.val < j.val := hj; omega
        · cases h1 : b k <;> cases h2 : b' k <;> try rfl
          all_goals
            have hEq : basicLiftPolicy b' (.minV k) = basicLiftPolicy b (.minV k) := by
              change b' k = b k; rw [h1, h2]
            rw [hEq, (basicMDP_isProper 3 p hp0 hp1 1 (basicLiftPolicy b)).appeal_self] at himp
            exact absurd himp (lt_irrefl _)
        · exact hfix (.minV j) (fun h ↦ hjk (BasicState.minV.inj h)))
      (fun b k hswk hmaxk ↦ by
        rw [AbsorbingMDP.isSimpleStep_iff]
        obtain ⟨hnon, hmin⟩ := basicMDP_switchable_iff hp0 hp1 1 (basicLiftPolicy b)
        refine ⟨.minV k, (hmin k).mpr hswk, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
        · have ht_min : ∃ j : Fin 3, t = .minV j := by
            by_contra hno; push Not at hno; exact hnon t hno ht
          obtain ⟨j, rfl⟩ := ht_min
          by_contra hgt
          rw [basicState_minV_le_iff] at hgt
          exact hmaxk j (lt_of_not_ge hgt) ((hmin j).mp ht)
        · have hπ := basicMDP_isProper 3 p hp0 hp1 1 (basicLiftPolicy b)
          have happ_f := basicMDP_appeal_minV_false 3 p (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le)
            1 (basicLiftPolicy b) k
          have happ_t := basicMDP_appeal_minV_true 3 p (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le)
            1 (basicLiftPolicy b) k
          change M.val (basicLiftPolicy b) (.minV k) <
            M.appeal (basicLiftPolicy b) (.minV k) (Function.update b k (!b k) k)
          rw [Function.update_self]
          rcases hswk with ⟨hb0, hneg⟩ | ⟨hb1, hpos⟩
          · rw [hb0, Bool.not_false, ← hπ.appeal_self,
              show basicLiftPolicy b (.minV k) = false from hb0, happ_f, happ_t]
            change M.val (basicLiftPolicy b) (basicChild0 k) -
              M.val (basicLiftPolicy b) (.randV k.succ) < 0 at hneg
            linarith
          · rw [hb1, Bool.not_true, ← hπ.appeal_self,
              show basicLiftPolicy b (.minV k) = true from hb1, happ_t, happ_f]
            change 0 < M.val (basicLiftPolicy b) (basicChild0 k) -
              M.val (basicLiftPolicy b) (.randV k.succ) at hpos
            linarith
        · cases t with
          | minV j =>
            have hjk : j ≠ k := fun h ↦ ht (by rw [h])
            exact Function.update_of_ne hjk _ _
          | _ => rfl)
      3 ⟨0, by decide⟩ (by simp) (fun _ ↦ false) (fun _ _ ↦ rfl) (fun j _ ↦ by
        left; refine ⟨rfl, ?_⟩
        change basicDiff (fun u ↦ (hp0 u).le)
          (fun u ↦ (hp1 u).le) 1 (basicLiftPolicy (fun _ ↦ false)) j < 0
        rw [lemma_diff_prod hp0 hp1 1 _ j]
        refine mul_neg_of_neg_of_pos (by norm_num)
          (Finset.prod_pos fun i _ ↦ by change 0 < p i - if false then 1 else 0; simpa using hp0 i))
    refine ⟨fun t ↦ basicLiftPolicy (bs t), ?_⟩
    rw [AbsorbingMDP.isRun_iff]
    refine ⟨?_, hbs⟩
    funext s; cases s with | minV k => exact congr_fun hbs0 k | _ => rfl
  obtain ⟨πs', hrun⟩ := hrun_ex
  obtain ⟨hsw, _, hopt⟩ :=
    theorem_simple (n := 3) (by omega) (p := fun _ ↦ 1 / 2) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (c := 1) (by norm_num) πs' hrun
  exact ⟨πs', hsw, hopt⟩

/-- Non-vacuity witness for Section 6 `theorem_simplex_bland` (`n = 3`, unperturbed, `σ = 1/9`). -/
theorem nonvacuity_theorem_simplex_bland :
    let R := basicRawMDP 3 (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    let M := R.withReachabilityReward .sink1 (-1)
    let _ : LinearOrder (ActionVar M) := instLinearOrderBasicActionVar M
    let D₀ := policyDictionary M (basicAllZeroPolicy 3)
    Fintype.card (BasicState 3) = 9 ∧ D₀.Feasible ∧
    ∃ D_opt, ∀ fuel ≥ 7, D₀.run fuel = .optimal D_opt := by
  have h := theorem_simplex_bland (n := 3) (by omega) (σ := 1 / 9) (by norm_num)
    (basicRawMDP 3 (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num))
    (WithinPerturbationRadius.refl _ (by norm_num)) 1 (by norm_num)
  obtain ⟨hcard, _, hfeas, _, D_opt, _, hopt⟩ := h
  exact ⟨hcard, hfeas, D_opt, fun fuel hf ↦ hopt fuel hf⟩

/-- Non-vacuity witness for Section 6 `theorem_simplex_dantzig` (`n = 7`, unperturbed,
`σ = 1 / 15 < 1 / 14`). -/
theorem nonvacuity_theorem_simplex_dantzig :
    let R := differenceRawMDP 7 (fun _ ↦ 1 / 2 + 1 / (2 * (7 : ℝ)))
      (fun _ _ ↦ 1 / 2 + 1 / (2 * (7 : ℝ))) (fun _ _ ↦ 1 / 2 + 1 / (2 * (7 : ℝ)))
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    let M := R.withReachabilityReward (.base .sink1) (-1)
    let _ : LinearOrder (ActionVar M) :=
      LinearOrder.lift' (Fintype.equivFin (ActionVar M)) (Fintype.equivFin _).injective
    let D₀ := policyDictionary M (diffAllZeroPolicy 7)
    Fintype.card (DiffState 7) ≤ 4040 * 7 ^ 2 + 2 * 7 + 3 ∧ D₀.Feasible ∧
    ∃ D_opt, ∀ fuel ≥ 2 ^ 7 - 1, D₀.dantzigRun fuel = .optimal D_opt := by
  let R := differenceRawMDP 7 (fun _ ↦ 1 / 2 + 1 / (2 * (7 : ℝ)))
    (fun _ _ ↦ 1 / 2 + 1 / (2 * (7 : ℝ))) (fun _ _ ↦ 1 / 2 + 1 / (2 * (7 : ℝ)))
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
  let M := R.withReachabilityReward (.base .sink1) (-1)
  let _ : LinearOrder (ActionVar M) :=
    LinearOrder.lift' (Fintype.equivFin (ActionVar M)) (Fintype.equivFin _).injective
  have h := theorem_simplex_dantzig (n := 7) (by omega) (σ := 1 / 15) (by norm_num)
    R (WithinPerturbationRadius.refl R (by norm_num)) 1 (by norm_num)
  obtain ⟨hcard, _, _, hfeas, _, D_opt, _, hopt⟩ := h
  exact ⟨hcard, hfeas, D_opt, fun fuel hf ↦ hopt fuel hf⟩

/-- Non-vacuity witness for Section 5.2 `theorem_topological` (`n = 3`, `p0 = 3/4`, `p = 1/2`,
`c = 1`, constant topological order `ord = 0`). -/
theorem nonvacuity_theorem_topological :
    let M := topologicalMDP 3 (by omega) (3 / 4) (fun _ ↦ 1 / 2)
      (by norm_num) (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 1
    ∃ (πs : ℕ → AbsorbingMDP.Policy (BasicState 3) (BasicAction 3)),
      (∀ t < 2 ^ 3 - 1, ∃ s, M.Switchable (πs t) s) ∧
      M.IsLocallyOptimal (πs (2 ^ 3 - 1)) := by
  classical
  let p : Fin 3 → ℝ := fun _ ↦ 1 / 2
  have hp00 : (0 : ℝ) < 3 / 4 := by norm_num
  have hp01 : (3 / 4 : ℝ) < 1 := by norm_num
  have hp0 : ∀ k : Fin 3, 0 < p k := fun _ ↦ by norm_num
  have hp1 : ∀ k : Fin 3, p k < 1 := fun _ ↦ by norm_num
  let M := topologicalMDP 3 (by omega) (3 / 4) p hp00.le hp01.le (fun k ↦ (hp0 k).le)
    (fun k ↦ (hp1 k).le) 1
  let d : (Fin 3 → Bool) → Fin 3 → ℝ :=
    fun b k ↦ topoDiff (by omega) hp00.le hp01.le (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) 1
      (basicLiftPolicy b) k
  obtain ⟨hd0, hd_step, hsw_iff⟩ :=
    topologicalMDP_diff_and_switchable (n := 3) (by omega) hp00 hp01 hp0 hp1
      (by dsimp [p]; norm_num) (c := 1) (by norm_num)
  have hrun_ex : ∃ πs, AbsorbingMDP.IsRun (M.IsTopologicalStep (fun _ ↦ 0))
      (basicAllZeroPolicy 3) (2 ^ 3 - 1) πs := by
    obtain ⟨bs, hbs0, hbs⟩ := mc_exists_run (n := 3) (fun i _ ↦ hp0 i) (fun i _ ↦ hp1 i) d
      (fun b _ ↦ hd0 (basicLiftPolicy b)) (fun b m hm ↦ hd_step (basicLiftPolicy b) m hm)
      (fun b b' ↦ M.IsTopologicalStep (fun _ ↦ 0) (basicLiftPolicy b) (basicLiftPolicy b'))
      (fun b b' hs ↦ by
        rw [AbsorbingMDP.isTopologicalStep_iff] at hs
        obtain ⟨s, hsw, _, hmax, himp, hfix⟩ := hs
        obtain ⟨hnon, hmin⟩ := hsw_iff (basicLiftPolicy b)
        have hs_min : ∃ k : Fin 3, s = .minV k := by
          by_contra hno; push Not at hno; exact hnon s hno hsw
        obtain ⟨k, rfl⟩ := hs_min
        refine ⟨k, (hmin k).mp hsw, fun j hj hswj ↦ ?_, ?_, fun j hjk ↦ ?_⟩
        · have hle := hmax (.minV j) ((hmin j).mpr hswj) rfl
          rw [basicState_minV_le_iff] at hle
          have : j.val ≤ k.val := hle; have : k.val < j.val := hj; omega
        · cases h1 : b k <;> cases h2 : b' k <;> try rfl
          all_goals
            have hEq : basicLiftPolicy b' (.minV k) = basicLiftPolicy b (.minV k) := by
              change b' k = b k; rw [h1, h2]
            rw [hEq, (topologicalMDP_isProper 3 (by omega) (3 / 4) p hp00 hp01 hp0 hp1 1
              (basicLiftPolicy b)).appeal_self] at himp
            exact absurd himp (lt_irrefl _)
        · exact hfix (.minV j) (fun h ↦ hjk (BasicState.minV.inj h)))
      (fun b k hswk hmaxk ↦ by
        rw [AbsorbingMDP.isTopologicalStep_iff]
        obtain ⟨hnon, hmin⟩ := hsw_iff (basicLiftPolicy b)
        refine ⟨.minV k, (hmin k).mpr hswk, fun _ _ ↦ le_rfl, fun t ht _ ↦ ?_, ?_, fun t ht ↦ ?_⟩
        · have ht_min : ∃ j : Fin 3, t = .minV j := by
            by_contra hno; push Not at hno; exact hnon t hno ht
          obtain ⟨j, rfl⟩ := ht_min
          by_contra hgt
          rw [basicState_minV_le_iff] at hgt
          exact hmaxk j (lt_of_not_ge hgt) ((hmin j).mp ht)
        · have hπ := topologicalMDP_isProper 3 (by omega) (3 / 4) p hp00 hp01 hp0 hp1 1
            (basicLiftPolicy b)
          have happ_f := topologicalMDP_appeal_minV_false 3 (by omega) (3 / 4) p hp00.le hp01.le
            (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) 1 (basicLiftPolicy b) k
          have happ_t := topologicalMDP_appeal_minV_true 3 (by omega) (3 / 4) p hp00.le hp01.le
            (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) 1 (basicLiftPolicy b) k
          change M.val (basicLiftPolicy b) (.minV k) <
            M.appeal (basicLiftPolicy b) (.minV k) (Function.update b k (!b k) k)
          rw [Function.update_self]
          rcases hswk with ⟨hb0, hneg⟩ | ⟨hb1, hpos⟩
          · rw [hb0, Bool.not_false, ← hπ.appeal_self,
              show basicLiftPolicy b (.minV k) = false from hb0, happ_f, happ_t]
            rw [show d b k = M.val (basicLiftPolicy b) (basicChild0 k) -
              M.val (basicLiftPolicy b) (.randV k.succ) from topoDiff_eq ..] at hneg
            linarith
          · rw [hb1, Bool.not_true, ← hπ.appeal_self,
              show basicLiftPolicy b (.minV k) = true from hb1, happ_t, happ_f]
            rw [show d b k = M.val (basicLiftPolicy b) (basicChild0 k) -
              M.val (basicLiftPolicy b) (.randV k.succ) from topoDiff_eq ..] at hpos
            linarith
        · cases t with
          | minV j =>
            have hjk : j ≠ k := fun h ↦ ht (by rw [h])
            exact Function.update_of_ne hjk _ _
          | _ => rfl)
      3 ⟨0, by decide⟩ (by simp) (fun _ ↦ false) (fun _ _ ↦ rfl) (fun j _ ↦ by
        left; refine ⟨rfl, ?_⟩
        have hstep_neg : ∀ m : ℕ, ∀ hm : m < 3, d (fun _ ↦ false) ⟨m, hm⟩ < 0 := by
          intro m; induction m with
          | zero => intro _; exact hd0 (basicLiftPolicy (fun _ ↦ false))
          | succ m ih =>
            intro hm; dsimp only [d]
            rw [hd_step (basicLiftPolicy (fun _ ↦ false)) m hm, basicLiftPolicy_minV]
            simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
            exact mul_neg_of_pos_of_neg (hp0 ⟨m + 1, hm⟩) (ih (by omega))
        exact hstep_neg j.val j.isLt)
    refine ⟨fun t ↦ basicLiftPolicy (bs t), ?_⟩
    rw [AbsorbingMDP.isRun_iff]; refine ⟨?_, hbs⟩
    funext s; cases s with | minV k => exact congr_fun hbs0 k | _ => rfl
  obtain ⟨πs, hrun⟩ := hrun_ex
  obtain ⟨hsw, _, hopt⟩ := theorem_topological (n := 3) (by omega) (p0 := 3 / 4) (p := p)
    hp00 hp01 hp0 hp1 (by dsimp [p]; norm_num) (c := 1) (by norm_num) (fun _ ↦ 0)
    (fun _ _ _ _ ↦ rfl) πs hrun
  exact ⟨πs, hsw, hopt⟩

end Papers.arxiv_2212_00083
