module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren Chunying, Wu Zijun, Xu Dachuan, Yang
   Xiaoguang, "$\frac{\rho}{1-\epsilon}$-approximate pure Nash equilibria algorithms for
   weighted congestion games and their runtimes", arXiv:2208.11309 (v1),
   https://arxiv.org/abs/2208.11309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11309.ApproxPotentials
import Mathlib.Order.Lattice.Nat

/-!
# Refined Approximate-Potential Best-Response Dynamics and Direct Termination

This module formalizes Section 3.2.1, Eq. (3.11), direct finite termination, and the Appendices
A.3–A.4 unilateral deviation bounds of Ren, Wu, Xu, and Yang (`arXiv:2208.11309v1`) for the
refined $\frac{\rho}{1-\varepsilon}$ best-response dynamic on a polynomial weighted congestion game
with $\rho = \frac{2 W (d + 1)}{2 W + d + 1}$. Logarithmic convergence bounds (Lemmas 8–9,
Theorems 5–6, and the Section 4 general-$\rho$ dynamic) are proved in `RefinedConvergence.lean`.

## Source Correspondence

- `refinedActivePlayers`, `IsRefinedOptimalMove`, `IsRefinedDynamicTrajectory`,
  `refinedDynamicStep`, `refinedDynamicStep_def`, `refinedDynamicSeq`, `refinedDynamicSeq_def`,
  `isRefinedDynamicTrajectory_refinedDynamicSeq`, `refinedStoppingTime`, `refinedRuntime`,
  `maxRefinedRuntime` — Section 3.2.1 and Algorithm 2.
- `refined_step_potential_decrement`, `refinedStoppingTime_equilibrium_and_linear_bound`,
  `refinedRuntime_equilibrium_and_linear_bound` — Eq. (3.11) and direct finite termination.
- `playerCost_update_le_one_add_pow_mul`, `playerCost_update_le_approxVarpi_mul` — Appendix A.3
  Eq. (A.8) and Appendix A.4 Eq. (A.10).

## Axioms & Assumptions

All declarations in this module are defined and proved under standard Lean axioms.

## Formalization Notes

As noted in `ApproxPotentials.lean`, Eq. (3.11) holds verbatim for the scaled potential
$\tilde{\Phi} = \rho \cdot \Phi$ (`scaledApproxPotential`) and with a factor $\rho^{-1}$ on $\Phi$
(`approxPotential`). See `Counterexamples.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_11309

open GameTheory

/-! ### Internal Structural and Potential-Decay Helpers -/

private lemma nonempty_resource_of_nonemptyStrategies {ι E : Type*} [Nonempty ι]
    {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) : Nonempty E := by
  obtain ⟨u₀⟩ := ‹Nonempty ι›
  obtain ⟨s₀, hs₀⟩ := hS.strategies_nonempty u₀
  obtain ⟨e₀, -⟩ := hS.strategy_nonempty hs₀
  exact ⟨e₀⟩

private lemma approxRatio_nonneg {W : ℝ} (hW : 0 ≤ W) (d : ℕ) : 0 ≤ approxRatio W d := by
  rw [approxRatio_def]; positivity

private lemma update_mem_profiles {ι E : Type*} [DecidableEq ι] {G : WeightedCongestionGame ι E}
    {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies) {u : ι} {s' : Finset E}
    (hs' : s' ∈ G.strategies u) : Function.update S u s' ∈ Set.pi Set.univ G.strategies := by
  intro v _
  by_cases hvu : v = u
  · subst hvu; simpa only [Function.update_self] using hs'
  · simpa only [Function.update_of_ne hvu] using hmem v trivial

private lemma minPosCoeff_le_playerCost_aux {ι E : Type*} [Fintype ι] [Finite E]
    {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (u : ι)
    {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies) :
    minPosCoeff d a ≤ G.playerCost u S := by
  obtain ⟨e₀, he₀⟩ := hS.strategy_nonempty (hmem u trivial)
  obtain ⟨k₀, hk₀, hpos₀⟩ := hL.exists_pos_coeff e₀
  have hload : 1 ≤ G.load S e₀ :=
    (hw.one_le_weight u).trans (G.weight_le_load_of_mem hw.weight_nonneg he₀)
  have h1 : minPosCoeff d a ≤ a e₀ k₀ * G.load S e₀ ^ k₀ :=
    (minPosCoeff_le_of_pos d a hk₀ hpos₀).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hload) hpos₀.le)
  have h2 : a e₀ k₀ * G.load S e₀ ^ k₀ ≤ G.latency e₀ (G.load S e₀) := by
    rw [hL.latency_eq e₀ (zero_le_one.trans hload)]
    exact Finset.single_le_sum
      (fun k hk ↦ mul_nonneg (hL.coeff_nonneg e₀ hk) (pow_nonneg (zero_le_one.trans hload) k)) hk₀
  have h3 : G.latency e₀ (G.load S e₀) ≤ G.playerCost u S := by
    rw [G.playerCost_apply]
    refine (Finset.single_le_sum
      (fun e _ ↦ hL.latency_nonneg e (G.load_nonneg hw.weight_nonneg S e)) he₀).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw.one_le_weight u)
      (Finset.sum_nonneg fun e _ ↦ hL.latency_nonneg e (G.load_nonneg hw.weight_nonneg S e))
  linarith

private lemma socialCost_le_card_mul_maxPlayerCost {ι E : Type*} [Fintype ι] [Finite E]
    {G : WeightedCongestionGame ι E} {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies) :
    G.socialCost S ≤ (Fintype.card ι : ℝ) * maxPlayerCost G := by
  rw [G.socialCost_apply]
  refine (Finset.sum_le_sum fun u _ ↦ le_maxPlayerCost hmem u).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma eps_mul_playerCost_lt_sub_of_approxMove {ι E : Type*} [Fintype ι] [DecidableEq ι]
    {G : WeightedCongestionGame ι E} {ρ ε : ℝ} (hε1 : ε < 1) {u : ι} {S : ι → Finset E}
    {s' : Finset E} (hmove : IsApproxCostMoveOn G.strategies G.playerCost (ρ / (1 - ε)) u S s') :
    ε * G.playerCost u S < G.playerCost u S - ρ * G.playerCost u (Function.update S u s') := by
  have h1 : 0 < 1 - ε := sub_pos.mpr hε1
  have hlt := mul_lt_mul_of_pos_left hmove.lt h1
  have hlhs : (1 - ε) * ((ρ / (1 - ε)) * G.playerCost u (Function.update S u s')) =
      ρ * G.playerCost u (Function.update S u s') := by field_simp [h1.ne']
  linarith

/-! ### Refined $\frac{\rho}{1-\varepsilon}$ Best-Response Dynamic -/

section RefinedDynamicModel

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]

/-- Players possessing a unilateral `(approxRatio W d / (1 - ε))`-improving move from `S`. -/
def refinedActivePlayers (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ)
    (S : ι → Finset E) : Set ι :=
  {u : ι | ∃ s', IsApproxCostMoveOn G.strategies G.playerCost (approxRatio W d / (1 - ε)) u S s'}

/-- Definitional unfolding of `refinedActivePlayers`. -/
theorem refinedActivePlayers_def (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ)
    (S : ι → Finset E) : refinedActivePlayers G W d ε S =
      {u : ι | ∃ s',
        IsApproxCostMoveOn G.strategies G.playerCost (approxRatio W d / (1 - ε)) u S s'} := by
  rfl

/-- Logical characterization of membership in `refinedActivePlayers`. -/
@[simp, grind =]
theorem mem_refinedActivePlayers_iff {G : WeightedCongestionGame ι E} {W : ℝ} {d : ℕ} {ε : ℝ}
    {S : ι → Finset E} {u : ι} : u ∈ refinedActivePlayers G W d ε S ↔
      ∃ s', IsApproxCostMoveOn G.strategies G.playerCost (approxRatio W d / (1 - ε)) u S s' := by
  rfl

/-- Given a best response `s_star` of `u` against `S` (`0 ≤ W`, `ε < 1`), `u` lies in
`refinedActivePlayers G W d ε S` iff `s_star` strictly improves cost beyond `ρ / (1 - ε)`. -/
theorem mem_refinedActivePlayers_iff_of_isCostBestResponseOn {G : WeightedCongestionGame ι E}
    {W : ℝ} (hW : 0 ≤ W) {d : ℕ} {ε : ℝ} (hε1 : ε < 1) {S : ι → Finset E} {u : ι}
    {s_star : Finset E} (hbr : IsCostBestResponseOn G.strategies G.playerCost u S s_star) :
    u ∈ refinedActivePlayers G W d ε S ↔
      (approxRatio W d / (1 - ε)) * G.playerCost u (Function.update S u s_star) <
        G.playerCost u S :=
  exists_isApproxCostMoveOn_iff_of_isCostBestResponseOn hbr
    (div_nonneg (approxRatio_nonneg hW d) (sub_pos.mpr hε1).le)

/-- For feasible `S`, `refinedActivePlayers G W d ε S` is nonempty iff `S` is not a
`(approxRatio W d / (1 - ε))`-approximate cost pure Nash equilibrium. -/
theorem refinedActivePlayers_nonempty_iff_not_equilibrium {G : WeightedCongestionGame ι E} {W : ℝ}
    {d : ℕ} {ε : ℝ} {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies) :
    (refinedActivePlayers G W d ε S).Nonempty ↔
      ¬ IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε)) S := by
  rw [isApproxCostNashEquilibriumOn_iff_not_exists_isApproxCostMoveOn hmem, not_not]; rfl

/-- Selection predicate for the refined $\frac{\rho}{1 - \varepsilon}$ dynamic maximizing
$c_u(S) - \rho c_u(s'_u, S_{-u})$ over `(approxRatio W d / (1 - ε))`-improving best responses. -/
def IsRefinedOptimalMove (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ)
    (S : ι → Finset E) (u_t : ι) (s_star : Finset E) : Prop :=
  IsCostBestResponseOn G.strategies G.playerCost u_t S s_star ∧
    IsApproxCostMoveOn G.strategies G.playerCost (approxRatio W d / (1 - ε)) u_t S s_star ∧
    ∀ u s', IsCostBestResponseOn G.strategies G.playerCost u S s' →
      IsApproxCostMoveOn G.strategies G.playerCost (approxRatio W d / (1 - ε)) u S s' →
      G.playerCost u S - approxRatio W d * G.playerCost u (Function.update S u s') ≤
        G.playerCost u_t S - approxRatio W d * G.playerCost u_t (Function.update S u_t s_star)

/-- Definitional unfolding of `IsRefinedOptimalMove`. -/
theorem isRefinedOptimalMove_def (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ)
    (S : ι → Finset E) (u_t : ι) (s_star : Finset E) :
    IsRefinedOptimalMove G W d ε S u_t s_star =
      (IsCostBestResponseOn G.strategies G.playerCost u_t S s_star ∧
        IsApproxCostMoveOn G.strategies G.playerCost (approxRatio W d / (1 - ε)) u_t S s_star ∧
        ∀ u s', IsCostBestResponseOn G.strategies G.playerCost u S s' →
          IsApproxCostMoveOn G.strategies G.playerCost (approxRatio W d / (1 - ε)) u S s' →
          G.playerCost u S - approxRatio W d * G.playerCost u (Function.update S u s') ≤
            G.playerCost u_t S -
              approxRatio W d * G.playerCost u_t (Function.update S u_t s_star)) := by
  rfl

/-- Logical characterization of `IsRefinedOptimalMove`. -/
@[simp, grind =]
theorem isRefinedOptimalMove_iff {G : WeightedCongestionGame ι E} {W : ℝ} {d : ℕ} {ε : ℝ}
    {S : ι → Finset E} {u_t : ι} {s_star : Finset E} :
    IsRefinedOptimalMove G W d ε S u_t s_star ↔
      IsCostBestResponseOn G.strategies G.playerCost u_t S s_star ∧
        IsApproxCostMoveOn G.strategies G.playerCost (approxRatio W d / (1 - ε)) u_t S s_star ∧
        ∀ u s', IsCostBestResponseOn G.strategies G.playerCost u S s' →
          IsApproxCostMoveOn G.strategies G.playerCost (approxRatio W d / (1 - ε)) u S s' →
          G.playerCost u S - approxRatio W d * G.playerCost u (Function.update S u s') ≤
            G.playerCost u_t S -
              approxRatio W d * G.playerCost u_t (Function.update S u_t s_star) := by
  rfl

/-- Under `NonemptyStrategies G`, `0 ≤ W`, `ε < 1`, and finite `E`, any feasible non-equilibrium
profile `S` admits an optimal refined move `(u_t, s_star)`. -/
theorem exists_isRefinedOptimalMove [Finite E] {G : WeightedCongestionGame ι E}
    (hS : NonemptyStrategies G) {W : ℝ} (hW : 0 ≤ W) (d : ℕ) {ε : ℝ} (hε1 : ε < 1)
    {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies)
    (hnot : ¬ IsApproxCostNashEquilibriumOn G.strategies G.playerCost
      (approxRatio W d / (1 - ε)) S) :
    ∃ u_t s_star, IsRefinedOptimalMove G W d ε S u_t s_star := by
  classical
  cases nonempty_fintype E
  have hbr_ex : ∀ u : ι, ∃ s, IsCostBestResponseOn G.strategies G.playerCost u S s := fun u ↦
    exists_isCostBestResponseOn_of_finite G.playerCost S (Set.toFinite _) (hS.strategies_nonempty u)
  let br : ι → Finset E := fun u ↦ (hbr_ex u).choose
  have hbr : ∀ u : ι, IsCostBestResponseOn G.strategies G.playerCost u S (br u) :=
    fun u ↦ (hbr_ex u).choose_spec
  let active : Finset ι := Finset.univ.filter fun u ↦
    IsApproxCostMoveOn G.strategies G.playerCost (approxRatio W d / (1 - ε)) u S (br u)
  obtain ⟨u₀, hu₀⟩ := (refinedActivePlayers_nonempty_iff_not_equilibrium hmem).mpr hnot
  have hu₀_lt := (mem_refinedActivePlayers_iff_of_isCostBestResponseOn hW hε1 (hbr u₀)).mp hu₀
  have hne : active.Nonempty := ⟨u₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ u₀, isApproxCostMoveOn_iff.mpr ⟨(hbr u₀).mem, hu₀_lt⟩⟩⟩
  obtain ⟨u_t, hu_t_mem, hu_t_max⟩ := Finset.exists_max_image active
    (fun u ↦ G.playerCost u S - approxRatio W d * G.playerCost u (Function.update S u (br u))) hne
  refine ⟨u_t, br u_t, hbr u_t, (Finset.mem_filter.mp hu_t_mem).2, fun u s' hbr' hmove' ↦ ?_⟩
  have hcost_eq : G.playerCost u (Function.update S u s') =
      G.playerCost u (Function.update S u (br u)) :=
    le_antisymm (hbr'.le (hbr u).mem) ((hbr u).le hbr'.mem)
  have hu_in : u ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ u,
    isApproxCostMoveOn_iff.mpr ⟨(hbr u).mem, hcost_eq ▸ hmove'.lt⟩⟩
  simpa only [hcost_eq] using hu_t_max u hu_in

/-- Valid execution trajectory of the refined $\frac{\rho}{1 - \varepsilon}$ dynamic from feasible
initial profile `S₀` under arbitrary tie-breaking among optimal active moves. -/
def IsRefinedDynamicTrajectory (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ)
    (S₀ : ι → Finset E) (traj : ℕ → ι → Finset E) : Prop :=
  S₀ ∈ Set.pi Set.univ G.strategies ∧ traj 0 = S₀ ∧
    ∀ t : ℕ,
      (IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
          (traj t) → traj (t + 1) = traj t) ∧
      (¬ IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
          (traj t) → ∃ u_t s_star, IsRefinedOptimalMove G W d ε (traj t) u_t s_star ∧
            traj (t + 1) = Function.update (traj t) u_t s_star)

/-- Definitional unfolding of `IsRefinedDynamicTrajectory`. -/
theorem isRefinedDynamicTrajectory_def (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ)
    (S₀ : ι → Finset E) (traj : ℕ → ι → Finset E) :
    IsRefinedDynamicTrajectory G W d ε S₀ traj =
      (S₀ ∈ Set.pi Set.univ G.strategies ∧ traj 0 = S₀ ∧
        ∀ t : ℕ,
          (IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
              (traj t) → traj (t + 1) = traj t) ∧
          (¬ IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
              (traj t) → ∃ u_t s_star, IsRefinedOptimalMove G W d ε (traj t) u_t s_star ∧
                traj (t + 1) = Function.update (traj t) u_t s_star)) := by
  rfl

/-- Logical characterization of `IsRefinedDynamicTrajectory`. -/
@[simp, grind =]
theorem isRefinedDynamicTrajectory_iff {G : WeightedCongestionGame ι E} {W : ℝ} {d : ℕ} {ε : ℝ}
    {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E} :
    IsRefinedDynamicTrajectory G W d ε S₀ traj ↔
      S₀ ∈ Set.pi Set.univ G.strategies ∧ traj 0 = S₀ ∧
        ∀ t : ℕ,
          (IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
              (traj t) → traj (t + 1) = traj t) ∧
          (¬ IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
              (traj t) → ∃ u_t s_star, IsRefinedOptimalMove G W d ε (traj t) u_t s_star ∧
                traj (t + 1) = Function.update (traj t) u_t s_star) := by
  rfl

/-- Every iterate `traj t` of a valid refined dynamic trajectory is a feasible strategy profile. -/
theorem IsRefinedDynamicTrajectory.mem_profiles {G : WeightedCongestionGame ι E} {W : ℝ} {d : ℕ}
    {ε : ℝ} {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E}
    (htraj : IsRefinedDynamicTrajectory G W d ε S₀ traj) :
    ∀ t : ℕ, traj t ∈ Set.pi Set.univ G.strategies
  | 0 => htraj.2.1 ▸ htraj.1
  | t + 1 => by
    have ih := htraj.mem_profiles t
    by_cases heq : IsApproxCostNashEquilibriumOn G.strategies G.playerCost
        (approxRatio W d / (1 - ε)) (traj t)
    · exact (htraj.2.2 t).1 heq ▸ ih
    · obtain ⟨u_t, s_star, hopt, hstep⟩ := (htraj.2.2 t).2 heq
      exact hstep ▸ update_mem_profiles ih hopt.1.mem

/-- Canonical deterministic single-step transition of the refined $\frac{\rho}{1 - \varepsilon}$
best-response dynamic. -/
noncomputable def refinedDynamicStep (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ)
    (S : ι → Finset E) : ι → Finset E := by
  classical
  exact if h : ∃ u_t s_star, IsRefinedOptimalMove G W d ε S u_t s_star then
    Function.update S h.choose h.choose_spec.choose
  else S

/-- Definitional unfolding of `refinedDynamicStep`. -/
theorem refinedDynamicStep_def (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ)
    (S : ι → Finset E) : refinedDynamicStep G W d ε S =
      @dite _ (∃ u_t s_star, IsRefinedOptimalMove G W d ε S u_t s_star) (Classical.propDecidable _)
        (fun h ↦ Function.update S h.choose h.choose_spec.choose) (fun _ ↦ S) := by
  dsimp only [refinedDynamicStep]
  split_ifs <;> rfl

/-- Canonical deterministic trajectory generated by iterating `refinedDynamicStep` from `S₀`. -/
noncomputable def refinedDynamicSeq (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ)
    (S₀ : ι → Finset E) (t : ℕ) : ι → Finset E :=
  (refinedDynamicStep G W d ε)^[t] S₀

/-- Definitional unfolding of `refinedDynamicSeq`. -/
theorem refinedDynamicSeq_def (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ)
    (S₀ : ι → Finset E) (t : ℕ) :
    refinedDynamicSeq G W d ε S₀ t = (refinedDynamicStep G W d ε)^[t] S₀ := by
  rfl

/-- Initial value of `refinedDynamicSeq` at `t = 0`. -/
@[simp, grind =]
theorem refinedDynamicSeq_zero (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ)
    (S₀ : ι → Finset E) : refinedDynamicSeq G W d ε S₀ 0 = S₀ := by
  rfl

/-- One-step recurrence for `refinedDynamicSeq`. -/
@[simp, grind =]
theorem refinedDynamicSeq_succ (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ)
    (S₀ : ι → Finset E) (t : ℕ) : refinedDynamicSeq G W d ε S₀ (t + 1) =
      refinedDynamicStep G W d ε (refinedDynamicSeq G W d ε S₀ t) :=
  Function.iterate_succ_apply' (refinedDynamicStep G W d ε) t S₀

/-- Under `NonemptyStrategies G`, `0 ≤ W`, `ε < 1`, and finite `E`, `refinedDynamicSeq G W d ε S₀`
is a valid refined dynamic trajectory from any feasible initial profile `S₀`. -/
theorem isRefinedDynamicTrajectory_refinedDynamicSeq [Finite E] {G : WeightedCongestionGame ι E}
    (hS : NonemptyStrategies G) {W : ℝ} (hW : 0 ≤ W) (d : ℕ) {ε : ℝ} (hε1 : ε < 1)
    {S₀ : ι → Finset E} (hS₀ : S₀ ∈ Set.pi Set.univ G.strategies) :
    IsRefinedDynamicTrajectory G W d ε S₀ (refinedDynamicSeq G W d ε S₀) := by
  have hmem : ∀ t : ℕ, refinedDynamicSeq G W d ε S₀ t ∈ Set.pi Set.univ G.strategies := by
    intro t; induction t with
    | zero => exact hS₀
    | succ t ih =>
      rw [refinedDynamicSeq_succ]; dsimp [refinedDynamicStep]; split_ifs with h
      · exact update_mem_profiles ih h.choose_spec.choose_spec.1.mem
      · exact ih
  refine ⟨hS₀, rfl, fun t ↦ ⟨fun heq ↦ ?_, fun hnot ↦ ?_⟩⟩
  · rw [refinedDynamicSeq_succ]; dsimp [refinedDynamicStep]; split_ifs with h
    · obtain ⟨u_t, s_star, hopt⟩ := h
      exact False.elim (not_lt_of_ge (heq.le hopt.2.1.mem) hopt.2.1.lt)
    · rfl
  · rw [refinedDynamicSeq_succ]; dsimp [refinedDynamicStep]; split_ifs with h
    · exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec, rfl⟩
    · exact False.elim (h (exists_isRefinedOptimalMove hS hW d hε1 (hmem t) hnot))

/-- Stopping time at which `traj` first reaches a `(approxRatio W d / (1 - ε))`-approximate cost
pure Nash equilibrium. -/
noncomputable def refinedStoppingTime (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ)
    (traj : ℕ → ι → Finset E) : ℕ :=
  sInf {t : ℕ |
    IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε)) (traj t)}

/-- Definitional unfolding of `refinedStoppingTime`. -/
theorem refinedStoppingTime_def (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ)
    (traj : ℕ → ι → Finset E) : refinedStoppingTime G W d ε traj =
      sInf {t : ℕ | IsApproxCostNashEquilibriumOn G.strategies G.playerCost
        (approxRatio W d / (1 - ε)) (traj t)} := by
  rfl

/-- Runtime $T_{\rho, \varepsilon}(S^{(0)})$ of the canonical refined dynamic starting from `S₀`. -/
noncomputable def refinedRuntime (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ)
    (S₀ : ι → Finset E) : ℕ :=
  refinedStoppingTime G W d ε (refinedDynamicSeq G W d ε S₀)

/-- Definitional unfolding of `refinedRuntime`. -/
theorem refinedRuntime_def (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ)
    (S₀ : ι → Finset E) :
    refinedRuntime G W d ε S₀ = refinedStoppingTime G W d ε (refinedDynamicSeq G W d ε S₀) := by
  rfl

/-- Worst-case runtime $T_{\rho, \varepsilon} = \max_{S^{(0)} \in \prod_u \Sigma_u}
T_{\rho, \varepsilon}(S^{(0)})$ over all feasible initial profiles. -/
noncomputable def maxRefinedRuntime (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ) : ℕ :=
  sSup (refinedRuntime G W d ε '' Set.pi Set.univ G.strategies)

/-- Definitional unfolding of `maxRefinedRuntime`. -/
theorem maxRefinedRuntime_def (G : WeightedCongestionGame ι E) (W : ℝ) (d : ℕ) (ε : ℝ) :
    maxRefinedRuntime G W d ε = sSup (refinedRuntime G W d ε '' Set.pi Set.univ G.strategies) := by
  rfl

/-- Over finite player and resource sets, `refinedRuntime G W d ε S₀ ≤ maxRefinedRuntime G W d ε`
for every feasible initial profile `S₀`. -/
theorem refinedRuntime_le_maxRefinedRuntime [Finite E] {G : WeightedCongestionGame ι E} {W : ℝ}
    {d : ℕ} {ε : ℝ} {S₀ : ι → Finset E} (hS₀ : S₀ ∈ Set.pi Set.univ G.strategies) :
    refinedRuntime G W d ε S₀ ≤ maxRefinedRuntime G W d ε :=
  le_csSup ((profiles_finite G).image _).bddAbove ⟨S₀, hS₀, rfl⟩

private lemma maxRefinedRuntime_cast_le_of_forall [Finite E] {G : WeightedCongestionGame ι E}
    (hS : NonemptyStrategies G) {W : ℝ} {d : ℕ} {ε B : ℝ}
    (hbound : ∀ S₀ ∈ Set.pi Set.univ G.strategies, (refinedRuntime G W d ε S₀ : ℝ) ≤ B) :
    (maxRefinedRuntime G W d ε : ℝ) ≤ B := by
  have hfin := (profiles_finite G).image (refinedRuntime G W d ε)
  have hne := hS.profiles_nonempty.image (refinedRuntime G W d ε)
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image hfin.toFinset id
    (hfin.toFinset_nonempty.mpr hne)
  have hm_set := hfin.mem_toFinset.mp hm_mem
  have heq : maxRefinedRuntime G W d ε = m := le_antisymm
    (csSup_le hne fun x hx ↦ hm_max x (hfin.mem_toFinset.mpr hx)) (le_csSup hfin.bddAbove hm_set)
  obtain ⟨S₀, hS₀, rfl⟩ := hm_set
  exact heq.symm ▸ hbound S₀ hS₀

private lemma refinedRuntime_bound_of_stoppingTime [Finite E] {G : WeightedCongestionGame ι E}
    (hS : NonemptyStrategies G) {W : ℝ} (hW : 0 ≤ W) {d : ℕ} {ε B : ℝ} (hε1 : ε < 1)
    (htraj_bound : ∀ S₀ (traj : ℕ → ι → Finset E), IsRefinedDynamicTrajectory G W d ε S₀ traj →
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
        (traj (refinedStoppingTime G W d ε traj)) ∧
      (refinedStoppingTime G W d ε traj : ℝ) ≤ B) :
    (∀ S₀ ∈ Set.pi Set.univ G.strategies,
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
        (refinedDynamicSeq G W d ε S₀ (refinedRuntime G W d ε S₀)) ∧
      (refinedRuntime G W d ε S₀ : ℝ) ≤ B) ∧
      (maxRefinedRuntime G W d ε : ℝ) ≤ B := by
  have hall : ∀ S₀ ∈ Set.pi Set.univ G.strategies,
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
        (refinedDynamicSeq G W d ε S₀ (refinedRuntime G W d ε S₀)) ∧
      (refinedRuntime G W d ε S₀ : ℝ) ≤ B := fun S₀ hS₀ ↦
    htraj_bound S₀ _ (isRefinedDynamicTrajectory_refinedDynamicSeq hS hW d hε1 hS₀)
  exact ⟨hall, maxRefinedRuntime_cast_le_of_forall hS fun S₀ hS₀ ↦ (hall S₀ hS₀).2⟩

end RefinedDynamicModel

/-! ### Stepwise Potential Decrement Chain and Direct Finite Termination -/

section DirectTermination

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  {G : WeightedCongestionGame ι E} {W A ε : ℝ} {d : ℕ} {a : E → ℕ → ℝ}

/-- Under the model conditions (`0 < ε < 1`), full potential-decrement chain for any optimal
refined move `(u_t, s_star)` and active player `u ∈ refinedActivePlayers G W d ε S` with best
response `s_u`, in both scaled (`scaledApproxPotential`) and unscaled (`approxPotential`) forms. -/
theorem refined_step_potential_decrement [Fintype E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε0 : 0 < ε) (hε1 : ε < 1)
    {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies) {u_t : ι} {s_star : Finset E}
    (hopt : IsRefinedOptimalMove G W d ε S u_t s_star) {u : ι}
    (hu : u ∈ refinedActivePlayers G W d ε S) {s_u : Finset E}
    (hbr : IsCostBestResponseOn G.strategies G.playerCost u S s_u) :
    0 < ε * minPosCoeff d a ∧ ε * minPosCoeff d a ≤ ε * G.playerCost u S ∧
      ε * G.playerCost u S <
        G.playerCost u S - approxRatio W d * G.playerCost u (Function.update S u s_u) ∧
      G.playerCost u S - approxRatio W d * G.playerCost u (Function.update S u s_u) ≤
        G.playerCost u_t S - approxRatio W d * G.playerCost u_t (Function.update S u_t s_star) ∧
      G.playerCost u_t S - approxRatio W d * G.playerCost u_t (Function.update S u_t s_star) ≤
        scaledApproxPotential G W d a S -
          scaledApproxPotential G W d a (Function.update S u_t s_star) ∧
      (approxRatio W d)⁻¹ *
          (G.playerCost u_t S -
            approxRatio W d * G.playerCost u_t (Function.update S u_t s_star)) ≤
        approxPotential G d a S - approxPotential G d a (Function.update S u_t s_star) ∧
      (approxRatio W d)⁻¹ * (ε * G.playerCost u S) <
        approxPotential G d a S - approxPotential G d a (Function.update S u_t s_star) := by
  have : Nonempty E := nonempty_resource_of_nonemptyStrategies hS
  have hW_nn : 0 ≤ W := zero_le_one.trans hw.one_le_upper
  have hρ_pos : 0 < approxRatio W d := approxRatio_pos (zero_lt_one.trans_le hw.one_le_upper) d
  have hmove_u := isApproxCostMoveOn_iff.mpr
    ⟨hbr.mem, (mem_refinedActivePlayers_iff_of_isCostBestResponseOn hW_nn hε1 hbr).mp hu⟩
  have h1 := eps_mul_playerCost_lt_sub_of_approxMove hε1 hmove_u
  have h2 := hopt.2.2 u s_u hbr hmove_u
  have h3 := isApproxCostPotentialOn_iff.mp (isApproxCostPotentialOn_scaledApproxPotential hw hL)
    S hmem u_t s_star hopt.1.mem
  have h4 : (approxRatio W d)⁻¹ *
        (G.playerCost u_t S - approxRatio W d * G.playerCost u_t (Function.update S u_t s_star)) ≤
      approxPotential G d a S - approxPotential G d a (Function.update S u_t s_star) := by
    refine le_of_mul_le_mul_left ?_ hρ_pos
    rw [← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul]
    rwa [scaledApproxPotential_apply, scaledApproxPotential_apply, ← mul_sub] at h3
  have h5 : (approxRatio W d)⁻¹ * (ε * G.playerCost u S) <
      approxPotential G d a S - approxPotential G d a (Function.update S u_t s_star) :=
    (mul_lt_mul_of_pos_left (h1.trans_le h2) (inv_pos.mpr hρ_pos)).trans_le h4
  exact ⟨mul_pos hε0 (minPosCoeff_pos hL),
    mul_le_mul_of_nonneg_left (minPosCoeff_le_playerCost_aux hS hw hL u hmem) hε0.le,
    h1, h2, h3, h4, h5⟩

/-- Direct finite termination, equilibrium attainment, and linear upper bound for any valid
trajectory of the refined $\frac{\rho}{1 - \varepsilon}$ dynamic. -/
theorem refinedStoppingTime_equilibrium_and_linear_bound [Fintype E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε0 : 0 < ε) (hε1 : ε < 1)
    {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E}
    (htraj : IsRefinedDynamicTrajectory G W d ε S₀ traj) :
    {t : ℕ |
        IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
          (traj t)}.Nonempty ∧
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
        (traj (refinedStoppingTime G W d ε traj)) ∧
      (refinedStoppingTime G W d ε traj : ℝ) ≤
        (scaledApproxPotential G W d a S₀ - approxRatio W d * minApproxPotential G d a) /
          (ε * minPosCoeff d a) ∧
      (scaledApproxPotential G W d a S₀ - approxRatio W d * minApproxPotential G d a) /
          (ε * minPosCoeff d a) ≤
        (approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G) / (ε * minPosCoeff d a) := by
  have : Nonempty E := nonempty_resource_of_nonemptyStrategies hS
  have hρ_pos : 0 < approxRatio W d := approxRatio_pos (zero_lt_one.trans_le hw.one_le_upper) d
  have hδ_pos : 0 < ε * minPosCoeff d a := mul_pos hε0 (minPosCoeff_pos hL)
  have hlin_of_not : ∀ T : ℕ,
      (∀ t < T, ¬ IsApproxCostNashEquilibriumOn G.strategies G.playerCost
        (approxRatio W d / (1 - ε)) (traj t)) →
      (T : ℝ) ≤ (scaledApproxPotential G W d a S₀ - approxRatio W d * minApproxPotential G d a) /
        (ε * minPosCoeff d a) := by
    intro T hnot
    have hsum : (T : ℝ) * (ε * minPosCoeff d a) ≤
        scaledApproxPotential G W d a (traj 0) - scaledApproxPotential G W d a (traj T) := calc
      (T : ℝ) * (ε * minPosCoeff d a) = ∑ _t ∈ Finset.range T, (ε * minPosCoeff d a) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T,
            (scaledApproxPotential G W d a (traj t) -
              scaledApproxPotential G W d a (traj (t + 1))) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        obtain ⟨u_t, s_star, hopt, hnext⟩ := (htraj.2.2 t).2 (hnot t (Finset.mem_range.mp ht))
        have hc := refined_step_potential_decrement hS hw hL hε0 hε1 (htraj.mem_profiles t)
          hopt ⟨s_star, hopt.2.1⟩ hopt.1
        rw [hnext]; linarith [hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]
      _ = scaledApproxPotential G W d a (traj 0) - scaledApproxPotential G W d a (traj T) :=
        Finset.sum_range_sub' (fun t ↦ scaledApproxPotential G W d a (traj t)) T
    have hmin_T : approxRatio W d * minApproxPotential G d a ≤
        scaledApproxPotential G W d a (traj T) := by
      rw [scaledApproxPotential_apply]
      exact mul_le_mul_of_nonneg_left (minApproxPotential_le (htraj.mem_profiles T)) hρ_pos.le
    rw [htraj.2.1] at hsum; exact (le_div_iff₀ hδ_pos).mpr (by linarith)
  have hne : {t : ℕ |
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
        (traj t)}.Nonempty := by
    by_contra hempty
    let B := (scaledApproxPotential G W d a S₀ - approxRatio W d * minApproxPotential G d a) /
      (ε * minPosCoeff d a)
    have hle := hlin_of_not (⌊B⌋₊ + 1) (fun t _ ht ↦ hempty ⟨t, ht⟩)
    have hlt : B < ((⌊B⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one B
    linarith
  have hΦmin_nn : 0 ≤ approxRatio W d * minApproxPotential G d a := mul_nonneg hρ_pos.le
    ((div_pos (minPosCoeff_pos hL) hρ_pos).le.trans
      (div_approxRatio_le_minApproxPotential hS hw hL))
  have hS₀_ub : scaledApproxPotential G W d a S₀ ≤
      approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G := by
    rw [scaledApproxPotential_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((approxPotential_le_socialCost hw hL S₀).trans
        (socialCost_le_card_mul_maxPlayerCost htraj.1)) hρ_pos.le
  exact ⟨hne, Nat.sInf_mem hne,
    hlin_of_not _ fun t ht hp ↦ absurd (Nat.sInf_le hp) (not_le_of_gt ht),
    div_le_div_of_nonneg_right (by linarith) hδ_pos.le⟩

/-- Direct linear runtime bound and equilibrium guarantee for `refinedRuntime` and
`maxRefinedRuntime` across all feasible initial profiles. -/
theorem refinedRuntime_equilibrium_and_linear_bound [Finite E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ S₀ ∈ Set.pi Set.univ G.strategies,
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
        (refinedDynamicSeq G W d ε S₀ (refinedRuntime G W d ε S₀)) ∧
      (refinedRuntime G W d ε S₀ : ℝ) ≤
        (approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G) / (ε * minPosCoeff d a)) ∧
      (maxRefinedRuntime G W d ε : ℝ) ≤
        (approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G) / (ε * minPosCoeff d a) := by
  cases nonempty_fintype E
  refine refinedRuntime_bound_of_stoppingTime hS (zero_le_one.trans hw.one_le_upper) hε1
    fun S₀ traj htraj ↦ ?_
  have hlin := refinedStoppingTime_equilibrium_and_linear_bound hS hw hL hε0 hε1 htraj
  exact ⟨hlin.2.1, hlin.2.2.1.trans hlin.2.2.2⟩

end DirectTermination

/-! ### Unilateral Deviation Bounds and General $\rho$-Approximate Potential Dynamics -/

section DeviationAndGeneralPotentials

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]

/-- Shared-strategy unilateral deviation bound: when `u` and `u_t` evaluate the same resource
subset `s_star` against `S`,
$c_u(s_{u_t}^*, S_{-u}) \le (1 + W)^{d + 1} c_{u_t}(s_{u_t}^*, S_{-u_t})$. -/
theorem playerCost_update_le_one_add_pow_mul {G : WeightedCongestionGame ι E} {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (S : ι → Finset E) (u u_t : ι) (s_star : Finset E) :
    G.playerCost u (Function.update S u s_star) ≤
      (1 + W) ^ (d + 1) * G.playerCost u_t (Function.update S u_t s_star) := by
  let S_u := Function.update S u s_star
  let S_ut := Function.update S u_t s_star
  have h1W_ge : 1 ≤ 1 + W := by linarith [hw.one_le_upper]
  have hedge : ∀ e ∈ s_star,
      G.latency e (G.load S_u e) ≤ (1 + W) ^ d * G.latency e (G.load S_ut e) := by
    intro e he
    have he_ut : e ∈ S_ut u_t := by simpa only [S_ut, Function.update_self] using he
    have hx_ge : 1 ≤ G.load S_ut e :=
      (hw.one_le_weight u_t).trans (G.weight_le_load_of_mem hw.weight_nonneg he_ut)
    have hx_nn : 0 ≤ G.load S_ut e := zero_le_one.trans hx_ge
    have hy_nn : 0 ≤ G.load S_u e := G.load_nonneg hw.weight_nonneg S_u e
    have hload_le : G.load S_u e ≤ (1 + W) * G.load S_ut e := by
      have hadd := G.load_update_le_add_weight (S := S) hw.weight_nonneg u u_t he
      nlinarith [hw.weight_le u, hw.one_le_upper]
    rw [hL.latency_eq e hy_nn, hL.latency_eq e hx_nn, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : G.load S_u e ^ k ≤ (1 + W) ^ d * G.load S_ut e ^ k :=
      (pow_le_pow_left₀ hy_nn hload_le k).trans ((mul_pow _ _ _).le.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1W_ge hkd) (pow_nonneg hx_nn k)))
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hpow (hL.coeff_nonneg e hk)
  have hsum_le : ∑ e ∈ s_star, G.latency e (G.load S_u e) ≤
      (1 + W) ^ d * ∑ e ∈ s_star, G.latency e (G.load S_ut e) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hedge
  have hwu_le : G.weight u ≤ (1 + W) * G.weight u_t := by
    nlinarith [hw.weight_le u, hw.one_le_weight u_t, hw.one_le_upper]
  rw [G.playerCost_apply, G.playerCost_apply]
  change G.weight u * ∑ e ∈ (Function.update S u s_star) u, G.latency e (G.load S_u e) ≤
    (1 + W) ^ (d + 1) *
      (G.weight u_t * ∑ e ∈ (Function.update S u_t s_star) u_t, G.latency e (G.load S_ut e))
  rw [Function.update_self, Function.update_self]
  refine (mul_le_mul hwu_le hsum_le
    (Finset.sum_nonneg fun e _ ↦ hL.latency_nonneg e (G.load_nonneg hw.weight_nonneg S_u e))
    (mul_nonneg (zero_le_one.trans h1W_ge) (hw.weight_nonneg u_t))).trans ?_
  rw [pow_succ']; ring_nf; rfl

/-- Heterogeneous-strategy unilateral deviation bound: for any player `u`, resource subset `s'`,
and feasible strategy `s_star ∈ G.strategies u_t`,
$c_u(s'_u, S_{-u}) \le \varpi \cdot c_{u_t}(s_{u_t}^*, S_{-u_t})$. -/
theorem playerCost_update_le_approxVarpi_mul [Nonempty ι] [Fintype E]
    {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (S : ι → Finset E) (u u_t : ι) (s' : Finset E) {s_star : Finset E}
    (hs_star : s_star ∈ G.strategies u_t) :
    G.playerCost u (Function.update S u s') ≤
      approxVarpi (Fintype.card ι) (Fintype.card E) d A W *
        G.playerCost u_t (Function.update S u_t s_star) := by
  let S_u := Function.update S u s'
  let S_ut := Function.update S u_t s_star
  obtain ⟨e', he'⟩ := hS.strategy_nonempty hs_star
  obtain ⟨k', hk', ha_pos⟩ := hL.exists_pos_coeff e'
  have he'_ut : e' ∈ S_ut u_t := by simpa only [S_ut, Function.update_self] using he'
  have hload : 1 ≤ G.load S_ut e' :=
    (hw.one_le_weight u_t).trans (G.weight_le_load_of_mem hw.weight_nonneg he'_ut)
  have ha_le : a e' k' ≤ G.playerCost u_t S_ut := by
    have h1 : a e' k' ≤ a e' k' * G.load S_ut e' ^ k' := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hload) ha_pos.le
    have h2 : a e' k' * G.load S_ut e' ^ k' ≤ G.latency e' (G.load S_ut e') := by
      rw [hL.latency_eq e' (zero_le_one.trans hload)]
      exact Finset.single_le_sum
        (fun k hk ↦ mul_nonneg (hL.coeff_nonneg e' hk) (pow_nonneg (zero_le_one.trans hload) k)) hk'
    have h3 : G.latency e' (G.load S_ut e') ≤ G.playerCost u_t S_ut := by
      rw [G.playerCost_apply]
      refine (Finset.single_le_sum (fun e _ ↦
        hL.latency_nonneg e (G.load_nonneg hw.weight_nonneg S_ut e)) he'_ut).trans ?_
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw.one_le_weight u_t)
        (Finset.sum_nonneg fun e _ ↦ hL.latency_nonneg e (G.load_nonneg hw.weight_nonneg S_ut e))
    linarith
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hNW1 : 1 ≤ (Fintype.card ι : ℝ) * W := by nlinarith [hw.one_le_upper]
  have hedge_ub : ∀ e : E, G.latency e (G.load S_u e) ≤
      ((1 + d : ℕ) : ℝ) * A * (Fintype.card ι : ℝ) ^ d * W ^ d * a e' k' := by
    intro e
    have hx_nn : 0 ≤ G.load S_u e := G.load_nonneg hw.weight_nonneg S_u e
    have hx_ub : G.load S_u e ≤ (Fintype.card ι : ℝ) * W :=
      (G.load_le_sum_weight hw.weight_nonneg S_u e).trans
        ((Finset.sum_le_sum fun v _ ↦ hw.weight_le v).trans
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
    rw [hL.latency_eq e hx_nn]
    calc
      ∑ k ∈ Finset.range (d + 1), a e k * G.load S_u e ^ k
          ≤ ∑ _k ∈ Finset.range (d + 1), (A * a e' k') * ((Fintype.card ι : ℝ) * W) ^ d :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul (hL.coeff_le_mul_of_pos hk' hk ha_pos)
              ((pow_le_pow_left₀ hx_nn hx_ub k).trans
                (pow_le_pow_right₀ hNW1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
              (pow_nonneg hx_nn k) (mul_pos hL.ratio_pos ha_pos).le
      _ = ((1 + d : ℕ) : ℝ) * A * (Fintype.card ι : ℝ) ^ d * W ^ d * a e' k' := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.add_comm d 1, mul_pow]
            ring
  have hW_nn : 0 ≤ W := zero_le_one.trans hw.one_le_upper
  have hA_pos : 0 < A := hL.ratio_pos
  have hB_nn : 0 ≤ ((1 + d : ℕ) : ℝ) * A * (Fintype.card ι : ℝ) ^ d * W ^ d * a e' k' :=
    by positivity
  have hcard_le : (s'.card : ℝ) ≤ (Fintype.card E : ℝ) := by exact_mod_cast Finset.card_le_univ s'
  have hcost_u_ub : G.playerCost u S_u ≤
      approxVarpi (Fintype.card ι) (Fintype.card E) d A W * a e' k' := by
    rw [G.playerCost_apply]
    change G.weight u * ∑ e ∈ (Function.update S u s') u, G.latency e (G.load S_u e) ≤ _
    rw [Function.update_self]
    refine (mul_le_mul (hw.weight_le u) (Finset.sum_le_sum fun e _ ↦ hedge_ub e)
      (Finset.sum_nonneg fun e _ ↦ hL.latency_nonneg e (G.load_nonneg hw.weight_nonneg S_u e))
      hW_nn).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hB_nn) hW_nn).trans ?_
    rw [approxVarpi_def, pow_succ]; ring_nf; rfl
  exact hcost_u_ub.trans (mul_le_mul_of_nonneg_left ha_le (by rw [approxVarpi_def]; positivity))

end DeviationAndGeneralPotentials

end Papers.arxiv_2208_11309

end
