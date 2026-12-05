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

public import Papers.arxiv_2208_11309.PsiPotentials
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# $\hat{\Psi}$-Game Best-Response Dynamics and Direct Termination

This module formalizes the $\frac{1}{1-\epsilon}$ best-response dynamic on the $\hat{\Psi}$-game
$\hat{\Gamma}$ of a polynomial weighted congestion game $\Gamma$ and proves its potential-decrement
properties and direct finite-time termination bound from Section 3.1 of Ren, Wu, Xu, and Yang
(`arXiv:2208.11309v1`). Logarithmic convergence bounds for symmetric and general strategy sets are
proved in `PsiConvergence.lean`.

## Source Correspondence

- `psi_move_cost_reduction_rate` — $\rho$-move cost-reduction rate.
- `psiActivePlayers`, `IsPsiOptimalMove`, `IsPsiDynamicTrajectory`, `psiDynamicStep`,
  `psiDynamicSeq`, `psiStoppingTime`, `psiRuntime`, `maxPsiRuntime` — Algorithm 1 and runtimes
  $T_\epsilon(S^{(0)})$, $T_\epsilon$.
- `psiPotential_step_decrement`, `psiPotential_traj_decrement_of_not_equilibrium`,
  `not_equilibrium_of_lt_psiStoppingTime`, `psiStoppingTime_le_direct_bound`,
  `psiRuntime_le_direct_bound`, `maxPsiRuntime_le_direct_bound` — Eq. (3.5) and Theorem 2.
- `exists_max_psiPlayerCost_ge_social_and_potential`, `psiPotential_step_decrement_of_max_player` —
  Eq. (3.6) and Section 3.1.2 maximum-cost player case.

## Axioms & Assumptions

All declarations in this module are defined and proved under standard Lean axioms.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2208_11309

open GameTheory

/-! ### Section 3.1.1: $\rho$-Moves and the $\frac{1}{1-\epsilon}$ Best-Response Dynamic -/

private lemma update_mem_profiles {ι E : Type*} [DecidableEq ι] {G : WeightedCongestionGame ι E}
    {S : ι → Finset E} (hS : S ∈ Set.pi Set.univ G.strategies) {u : ι} {s' : Finset E}
    (hs' : s' ∈ G.strategies u) : Function.update S u s' ∈ Set.pi Set.univ G.strategies := by
  intro v _; by_cases hvu : v = u
  · subst hvu; simpa only [Function.update_self] using hs'
  · simpa only [Function.update_of_ne hvu] using hS v trivial

section AlgorithmAndTrajectories

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]

/-- For `0 < ρ` and positive current $\hat{\Psi}$-cost, `s'` is a $\rho$-move for `u` from `S` iff
`s' ∈ G.strategies u` and unilateral deviation to `s'` reduces cost at rate `> 1 - 1 / ρ`. -/
theorem psi_move_cost_reduction_rate (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (u : ι) (S : ι → Finset E) (s' : Finset E)
    (hc : 0 < psiPlayerCost G d a u S) :
    IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) ρ u S s' ↔ s' ∈ G.strategies u ∧
      1 - 1 / ρ < (psiPlayerCost G d a u S - psiPlayerCost G d a u (Function.update S u s')) /
        psiPlayerCost G d a u S := by
  rw [isApproxCostMoveOn_iff]; refine and_congr_right fun _ ↦ ?_
  have h1 : (1 - 1 / ρ) * psiPlayerCost G d a u S =
      psiPlayerCost G d a u S - psiPlayerCost G d a u S / ρ := by ring
  rw [lt_div_iff₀ hc, h1, sub_lt_sub_iff_left, lt_div_iff₀ hρ, mul_comm]

/-- Active player set $\mathcal{N}_t^*$ possessing a $\frac{1}{1-\epsilon}$-move at profile `S`. -/
def psiActivePlayers (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ)
    (S : ι → Finset E) : Set ι :=
  {u : ι | ∃ s', IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u S s'}

/-- Definitional unfolding of `psiActivePlayers`. -/
theorem psiActivePlayers_def (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ)
    (S : ι → Finset E) : psiActivePlayers G d a ε S =
      {u : ι | ∃ s', IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u S s'} :=
  by rfl

/-- Membership characterization for `psiActivePlayers`. -/
@[simp, grind =]
theorem mem_psiActivePlayers_iff {G : WeightedCongestionGame ι E} {d : ℕ} {a : E → ℕ → ℝ} {ε : ℝ}
    {S : ι → Finset E} {u : ι} : u ∈ psiActivePlayers G d a ε S ↔
      ∃ s', IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u S s' := by rfl

/-- Given a $\hat{\Psi}$-cost best response `s_star` for `u` against `S` and `ε < 1`, player `u`
belongs to `psiActivePlayers` if and only if `s_star` is a $\frac{1}{1-\epsilon}$-move. -/
theorem mem_psiActivePlayers_iff_of_isCostBestResponseOn {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {ε : ℝ} {S : ι → Finset E} {u : ι} {s_star : Finset E}
    (hbr : IsCostBestResponseOn G.strategies (psiPlayerCost G d a) u S s_star) (hε : ε < 1) :
    u ∈ psiActivePlayers G d a ε S ↔ (1 / (1 - ε)) *
      psiPlayerCost G d a u (Function.update S u s_star) < psiPlayerCost G d a u S :=
  exists_isApproxCostMoveOn_iff_of_isCostBestResponseOn hbr (div_nonneg zero_le_one (by linarith))

/-- On a feasible profile `S`, `psiActivePlayers` is nonempty iff `S` is not a
$\frac{1}{1-\epsilon}$-approximate pure Nash equilibrium of the $\hat{\Psi}$-game. -/
theorem psiActivePlayers_nonempty_iff_not_equilibrium {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {ε : ℝ} {S : ι → Finset E} (hS : S ∈ Set.pi Set.univ G.strategies) :
    (psiActivePlayers G d a ε S).Nonempty ↔
      ¬ IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) S := by
  rw [isApproxCostNashEquilibriumOn_iff_not_exists_isApproxCostMoveOn hS]
  exact ⟨fun ⟨u, s', hs'⟩ hno ↦ hno ⟨u, s', hs'⟩, fun h ↦ by push Not at h; exact h⟩

/-- Valid player-strategy pair `(u_t, s_star)` selected at `S` by the $\hat{\Psi}$-dynamic. -/
def IsPsiOptimalMove (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ)
    (S : ι → Finset E) (u_t : ι) (s_star : Finset E) : Prop :=
  IsCostBestResponseOn G.strategies (psiPlayerCost G d a) u_t S s_star ∧
    IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u_t S s_star ∧
    ∀ u s', IsCostBestResponseOn G.strategies (psiPlayerCost G d a) u S s' →
      IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u S s' →
      psiPlayerCost G d a u S - psiPlayerCost G d a u (Function.update S u s') ≤
        psiPlayerCost G d a u_t S - psiPlayerCost G d a u_t (Function.update S u_t s_star)

/-- Definitional unfolding of `IsPsiOptimalMove`. -/
theorem isPsiOptimalMove_def (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ)
    (S : ι → Finset E) (u_t : ι) (s_star : Finset E) : IsPsiOptimalMove G d a ε S u_t s_star =
      (IsCostBestResponseOn G.strategies (psiPlayerCost G d a) u_t S s_star ∧
        IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u_t S s_star ∧
        ∀ u s', IsCostBestResponseOn G.strategies (psiPlayerCost G d a) u S s' →
          IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u S s' →
          psiPlayerCost G d a u S - psiPlayerCost G d a u (Function.update S u s') ≤
            psiPlayerCost G d a u_t S - psiPlayerCost G d a u_t (Function.update S u_t s_star)) :=
  by rfl

/-- Logical characterization of `IsPsiOptimalMove`. -/
@[simp, grind =]
theorem isPsiOptimalMove_iff {G : WeightedCongestionGame ι E} {d : ℕ} {a : E → ℕ → ℝ} {ε : ℝ}
    {S : ι → Finset E} {u_t : ι} {s_star : Finset E} : IsPsiOptimalMove G d a ε S u_t s_star ↔
      IsCostBestResponseOn G.strategies (psiPlayerCost G d a) u_t S s_star ∧
        IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u_t S s_star ∧
        ∀ u s', IsCostBestResponseOn G.strategies (psiPlayerCost G d a) u S s' →
          IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u S s' →
          psiPlayerCost G d a u S - psiPlayerCost G d a u (Function.update S u s') ≤
            psiPlayerCost G d a u_t S - psiPlayerCost G d a u_t (Function.update S u_t s_star) :=
  by rfl

private lemma move_cost_reduction_gt {G : WeightedCongestionGame ι E} {d : ℕ} {a : E → ℕ → ℝ}
    {ε : ℝ} (hε : ε < 1) {S : ι → Finset E} {u : ι} {s' : Finset E}
    (hm : IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u S s') :
    psiPlayerCost G d a u (Function.update S u s') < (1 - ε) * psiPlayerCost G d a u S ∧
      ε * psiPlayerCost G d a u S <
        psiPlayerCost G d a u S - psiPlayerCost G d a u (Function.update S u s') := by
  have hlt := hm.lt; rw [one_div_mul_eq_div, div_lt_iff₀ (sub_pos.mpr hε), mul_comm] at hlt
  exact ⟨hlt, by linarith⟩

private lemma isPsiOptimalMove_cost_sub_le_of_move [Finite E] {G : WeightedCongestionGame ι E}
    (hS : NonemptyStrategies G) {d : ℕ} {a : E → ℕ → ℝ} {ε : ℝ} (hε : ε < 1) {S : ι → Finset E}
    {u_t : ι} {s_star : Finset E} (hopt : IsPsiOptimalMove G d a ε S u_t s_star) {u : ι}
    {s' : Finset E}
    (hm : IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u S s') :
    psiPlayerCost G d a u S - psiPlayerCost G d a u (Function.update S u s') ≤
      psiPlayerCost G d a u_t S - psiPlayerCost G d a u_t (Function.update S u_t s_star) := by
  cases nonempty_fintype E
  obtain ⟨su, hbr⟩ := exists_isCostBestResponseOn_of_finite (psiPlayerCost G d a) S
    (Set.toFinite (G.strategies u)) (hS.strategies_nonempty u)
  have hmu := isApproxCostMoveOn_iff.mpr ⟨hbr.mem, (mul_le_mul_of_nonneg_left (hbr.le hm.mem)
    (div_nonneg zero_le_one (sub_pos.mpr hε).le)).trans_lt hm.lt⟩
  linarith [hbr.le hm.mem, hopt.2.2 u su hbr hmu]

/-- Every non-equilibrium feasible profile `S` admits `(u_t, s_star)` satisfying `IsPsiOptimalMove`.
-/
theorem exists_isPsiOptimalMove [Finite E] {G : WeightedCongestionGame ι E}
    (hS : NonemptyStrategies G) {d : ℕ} {a : E → ℕ → ℝ} {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies)
    (hne : ¬ IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) S) :
    ∃ u_t s_star, IsPsiOptimalMove G d a ε S u_t s_star := by
  classical
  cases nonempty_fintype E
  have hex : ∀ u : ι, ∃ y, IsCostBestResponseOn G.strategies (psiPlayerCost G d a) u S y :=
    fun u ↦ exists_isCostBestResponseOn_of_finite (psiPlayerCost G d a) S
      (Set.toFinite (G.strategies u)) (hS.strategies_nonempty u)
  let br : ι → Finset E := fun u ↦ (hex u).choose
  have hbr : ∀ u : ι, IsCostBestResponseOn G.strategies (psiPlayerCost G d a) u S (br u) :=
    fun u ↦ (hex u).choose_spec
  obtain ⟨u₀, hu₀⟩ := (psiActivePlayers_nonempty_iff_not_equilibrium hmem).mpr hne
  let Aset : Finset ι := Finset.univ.filter fun u ↦
    IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u S (br u)
  have hu₀_mem : u₀ ∈ Aset := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, isApproxCostMoveOn_iff.mpr
    ⟨(hbr u₀).mem, (mem_psiActivePlayers_iff_of_isCostBestResponseOn (hbr u₀) hε.2).mp hu₀⟩⟩
  obtain ⟨u_t, hut_mem, hut_max⟩ := Finset.exists_max_image Aset
    (fun u ↦ psiPlayerCost G d a u S - psiPlayerCost G d a u (Function.update S u (br u)))
    ⟨u₀, hu₀_mem⟩
  refine ⟨u_t, br u_t, hbr u_t, (Finset.mem_filter.mp hut_mem).2, fun u s' hbr' hm' ↦ ?_⟩
  have heq := le_antisymm (hbr'.le (hbr u).mem) ((hbr u).le hbr'.mem)
  exact heq ▸ hut_max u (Finset.mem_filter.mpr
    ⟨Finset.mem_univ u, isApproxCostMoveOn_iff.mpr ⟨(hbr u).mem, heq ▸ hm'.lt⟩⟩)

/-- Valid execution trajectory `traj` of the $\frac{1}{1-\epsilon}$ best-response dynamic on the
$\hat{\Psi}$-game starting from feasible profile `S₀` under arbitrary tie-breaking. -/
def IsPsiDynamicTrajectory (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ)
    (S₀ : ι → Finset E) (traj : ℕ → ι → Finset E) : Prop :=
  S₀ ∈ Set.pi Set.univ G.strategies ∧ traj 0 = S₀ ∧ ∀ t : ℕ,
    (IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) (traj t) →
        traj (t + 1) = traj t) ∧
      (¬ IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) (traj t) →
        ∃ u_t s_star, IsPsiOptimalMove G d a ε (traj t) u_t s_star ∧
          traj (t + 1) = Function.update (traj t) u_t s_star)

/-- Definitional unfolding of `IsPsiDynamicTrajectory`. -/
theorem isPsiDynamicTrajectory_def (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ)
    (S₀ : ι → Finset E) (traj : ℕ → ι → Finset E) : IsPsiDynamicTrajectory G d a ε S₀ traj =
      (S₀ ∈ Set.pi Set.univ G.strategies ∧ traj 0 = S₀ ∧ ∀ t : ℕ,
        (IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) (traj t) →
            traj (t + 1) = traj t) ∧
          (¬ IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
              (traj t) → ∃ u_t s_star, IsPsiOptimalMove G d a ε (traj t) u_t s_star ∧
            traj (t + 1) = Function.update (traj t) u_t s_star)) := by rfl

/-- Logical characterization of `IsPsiDynamicTrajectory`. -/
@[simp, grind =]
theorem isPsiDynamicTrajectory_iff {G : WeightedCongestionGame ι E} {d : ℕ} {a : E → ℕ → ℝ} {ε : ℝ}
    {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E} : IsPsiDynamicTrajectory G d a ε S₀ traj ↔
      S₀ ∈ Set.pi Set.univ G.strategies ∧ traj 0 = S₀ ∧ ∀ t : ℕ,
        (IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) (traj t) →
            traj (t + 1) = traj t) ∧
          (¬ IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
              (traj t) → ∃ u_t s_star, IsPsiOptimalMove G d a ε (traj t) u_t s_star ∧
            traj (t + 1) = Function.update (traj t) u_t s_star) := by rfl

/-- Every state along any `IsPsiDynamicTrajectory` is a feasible strategy profile. -/
theorem IsPsiDynamicTrajectory.mem_profiles {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {ε : ℝ} {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E}
    (htraj : IsPsiDynamicTrajectory G d a ε S₀ traj) (t : ℕ) :
    traj t ∈ Set.pi Set.univ G.strategies := by
  induction t with
  | zero => exact htraj.2.1 ▸ htraj.1
  | succ t ih =>
    by_cases heq :
        IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) (traj t)
    · exact (htraj.2.2 t).1 heq ▸ ih
    · obtain ⟨u_t, s_star, hopt, hstep⟩ := (htraj.2.2 t).2 heq
      exact hstep ▸ update_mem_profiles ih hopt.1.mem

/-- Canonical deterministic single-step transition of the $\hat{\Psi}$-game best-response dynamic.
-/
noncomputable def psiDynamicStep (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ)
    (S : ι → Finset E) : ι → Finset E := by
  classical
  exact if h : ∃ p : ι × Finset E, IsPsiOptimalMove G d a ε S p.1 p.2 then
    Function.update S h.choose.1 h.choose.2 else S

/-- Definitional unfolding of `psiDynamicStep`. -/
theorem psiDynamicStep_def (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ)
    (S : ι → Finset E) : psiDynamicStep G d a ε S =
      @dite _ (∃ p : ι × Finset E, IsPsiOptimalMove G d a ε S p.1 p.2) (Classical.propDecidable _)
        (fun h ↦ Function.update S h.choose.1 h.choose.2) (fun _ ↦ S) := by rfl

/-- Canonical deterministic trajectory `(psiDynamicStep G d a ε)^[t] S₀` generated from `S₀`. -/
noncomputable def psiDynamicSeq (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ)
    (S₀ : ι → Finset E) (t : ℕ) : ι → Finset E := (psiDynamicStep G d a ε)^[t] S₀

/-- Definitional unfolding of `psiDynamicSeq`. -/
theorem psiDynamicSeq_def (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ)
    (S₀ : ι → Finset E) (t : ℕ) : psiDynamicSeq G d a ε S₀ t = (psiDynamicStep G d a ε)^[t] S₀ :=
  by rfl

/-- Initial state of `psiDynamicSeq` at `t = 0`. -/
@[simp, grind =]
theorem psiDynamicSeq_zero (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ)
    (S₀ : ι → Finset E) : psiDynamicSeq G d a ε S₀ 0 = S₀ := by rfl

/-- One-step recurrence of `psiDynamicSeq` at `t + 1`. -/
@[simp, grind =]
theorem psiDynamicSeq_succ (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ)
    (S₀ : ι → Finset E) (t : ℕ) :
    psiDynamicSeq G d a ε S₀ (t + 1) = psiDynamicStep G d a ε (psiDynamicSeq G d a ε S₀ t) :=
  Function.iterate_succ_apply' (psiDynamicStep G d a ε) t S₀

/-- Under `NonemptyStrategies` and `ε ∈ (0, 1)`, `psiDynamicSeq` from any feasible `S₀` satisfies
`IsPsiDynamicTrajectory`. -/
theorem isPsiDynamicTrajectory_psiDynamicSeq [Finite E] {G : WeightedCongestionGame ι E}
    (hS : NonemptyStrategies G) {d : ℕ} {a : E → ℕ → ℝ} {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {S₀ : ι → Finset E} (hS₀ : S₀ ∈ Set.pi Set.univ G.strategies) :
    IsPsiDynamicTrajectory G d a ε S₀ (psiDynamicSeq G d a ε S₀) := by
  have hmem : ∀ t : ℕ, psiDynamicSeq G d a ε S₀ t ∈ Set.pi Set.univ G.strategies := fun t ↦ by
    induction t with
    | zero => exact hS₀
    | succ t ih =>
      rw [psiDynamicSeq_succ, psiDynamicStep_def]; split_ifs with h
      · exact update_mem_profiles ih h.choose_spec.1.mem
      · exact ih
  refine ⟨hS₀, rfl, fun t ↦ ⟨fun heq ↦ ?_, fun hne ↦ ?_⟩⟩
  · rw [psiDynamicSeq_succ, psiDynamicStep_def]; split_ifs with h
    · exact False.elim (not_lt_of_ge (heq.le h.choose_spec.2.1.mem) h.choose_spec.2.1.lt)
    · rfl
  · obtain ⟨u_t, s_star, hopt⟩ := exists_isPsiOptimalMove hS hε (hmem t) hne
    have hex : ∃ p : ι × Finset E,
        IsPsiOptimalMove G d a ε (psiDynamicSeq G d a ε S₀ t) p.1 p.2 := ⟨(u_t, s_star), hopt⟩
    exact ⟨hex.choose.1, hex.choose.2, hex.choose_spec, by
      rw [psiDynamicSeq_succ, psiDynamicStep_def, dite_eq_left_of_eq_true (eq_true hex)]⟩

/-- Stopping time at which `traj` first reaches a $\frac{1}{1-\epsilon}$-approximate pure Nash
equilibrium of the $\hat{\Psi}$-game. -/
noncomputable def psiStoppingTime (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ)
    (traj : ℕ → ι → Finset E) : ℕ :=
  sInf {t | IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) (traj t)}

/-- Definitional unfolding of `psiStoppingTime`. -/
theorem psiStoppingTime_def (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ)
    (traj : ℕ → ι → Finset E) : psiStoppingTime G d a ε traj = sInf {t : ℕ |
      IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) (traj t)} := by
  rfl

/-- Runtime $T_\epsilon(S^{(0)})$ of the canonical $\frac{1}{1-\epsilon}$ best-response dynamic. -/
noncomputable def psiRuntime (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ)
    (S₀ : ι → Finset E) : ℕ := psiStoppingTime G d a ε (psiDynamicSeq G d a ε S₀)

/-- Definitional unfolding of `psiRuntime`. -/
theorem psiRuntime_def (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ)
    (S₀ : ι → Finset E) :
    psiRuntime G d a ε S₀ = psiStoppingTime G d a ε (psiDynamicSeq G d a ε S₀) := by rfl

/-- Worst-case runtime $T_\epsilon := \sup_{S^{(0)} \in \prod_u \Sigma_u} T_\epsilon(S^{(0)})$. -/
noncomputable def maxPsiRuntime (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ) :
    ℕ := sSup (psiRuntime G d a ε '' Set.pi Set.univ G.strategies)

/-- Definitional unfolding of `maxPsiRuntime`. -/
theorem maxPsiRuntime_def (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (ε : ℝ) :
    maxPsiRuntime G d a ε = sSup (psiRuntime G d a ε '' Set.pi Set.univ G.strategies) := by rfl

end AlgorithmAndTrajectories

/-! ### Section 3.1.2: Potential Decrement, Direct Runtime Bound, and Convergence Helpers -/

section DirectBoundAndHelpers

variable {ι E : Type*} {G : WeightedCongestionGame ι E} {W A ε : ℝ} {d : ℕ} {a : E → ℕ → ℝ}

private lemma nonempty_resource_of_nonemptyStrategies [Nonempty ι] (hS : NonemptyStrategies G) :
    Nonempty E := by
  obtain ⟨u₀⟩ := ‹Nonempty ι›; obtain ⟨s₀, hs₀⟩ := hS.strategies_nonempty u₀
  obtain ⟨e₀, _⟩ := hS.strategy_nonempty hs₀; exact ⟨e₀⟩

private lemma psiPotential_nonneg [Fintype ι] [Fintype E] (hw : WeightCondition G W)
    (hL : LatencyCondition G d a A) (S : ι → Finset E) : 0 ≤ psiPotential G d a S := by
  rw [psiPotential_apply]; exact Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun k hk ↦
    mul_nonneg (div_nonneg (hL.coeff_nonneg e hk) (Nat.cast_add_one_pos k).le)
      (psiFunc_nonneg (k + 1) (G.userWeights_nonneg hw.weight_nonneg S e))

private lemma psiSocialCost_le_card_mul_maxPsiPlayerCost [Fintype ι] [Finite E] (d : ℕ)
    (a : E → ℕ → ℝ) {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies) :
    psiSocialCost G d a S ≤ (Fintype.card ι : ℝ) * maxPsiPlayerCost G d a := by
  rw [psiSocialCost_apply]; exact (Finset.sum_le_sum fun u _ ↦ le_maxPsiPlayerCost hmem u).trans
    (by simp)

private lemma maxPsiRuntime_le_of_psiRuntime_le [Fintype ι] [DecidableEq ι] [Finite E]
    (hS : NonemptyStrategies G) {B : ℝ} (hB : ∀ S₀ ∈ Set.pi Set.univ G.strategies,
      IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
        IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
        (psiRuntime G d a ε S₀ : ℝ) ≤ B) :
    (maxPsiRuntime G d a ε : ℝ) ≤ B ∧ ∀ S₀ ∈ Set.pi Set.univ G.strategies,
      psiRuntime G d a ε S₀ ≤ maxPsiRuntime G d a ε ∧
        IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
        IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) := by
  have hfin := (profiles_finite G).image (psiRuntime G d a ε)
  have hne := hS.profiles_nonempty.image (psiRuntime G d a ε)
  obtain ⟨S_max, hS_max, heq_max⟩ := hfin.mem_toFinset.mp
    (Finset.max'_mem hfin.toFinset (hfin.toFinset_nonempty.mpr hne))
  have hmax_eq : maxPsiRuntime G d a ε = psiRuntime G d a ε S_max := by
    rw [maxPsiRuntime_def]; exact (le_antisymm
      (csSup_le hne fun x hx ↦ Finset.le_max' _ x (hfin.mem_toFinset.mpr hx))
      (heq_max ▸ le_csSup hfin.bddAbove ⟨S_max, hS_max, rfl⟩)).trans heq_max.symm
  exact ⟨hmax_eq ▸ (hB S_max hS_max).2.2, fun S₀ hS₀ ↦
    ⟨le_csSup hfin.bddAbove ⟨S₀, hS₀, rfl⟩, (hB S₀ hS₀).1, (hB S₀ hS₀).2.1⟩⟩

/-- Every $\frac{1}{1-\epsilon}$-move `(u_t, s_star)` from feasible `S` decreases `psiPotential` by
`u_t`'s unilateral cost drop `> ε * psiPlayerCost G d a u_t S ≥ ε * minPosCoeff d a > 0`. -/
theorem psiPotential_step_decrement [Fintype ι] [DecidableEq ι] [Fintype E] [Nonempty E]
    (hS : NonemptyStrategies G) (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (hε : ε ∈ Set.Ioo 0 1) {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies)
    {u_t : ι} {s_star : Finset E}
    (hm : IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u_t S s_star) :
    psiPotential G d a S - psiPotential G d a (Function.update S u_t s_star) =
        psiPlayerCost G d a u_t S - psiPlayerCost G d a u_t (Function.update S u_t s_star) ∧
      ε * psiPlayerCost G d a u_t S <
        psiPotential G d a S - psiPotential G d a (Function.update S u_t s_star) ∧
      ε * minPosCoeff d a ≤ ε * psiPlayerCost G d a u_t S ∧ 0 < ε * minPosCoeff d a := by
  have heq : psiPotential G d a S - psiPotential G d a (Function.update S u_t s_star) =
      psiPlayerCost G d a u_t S - psiPlayerCost G d a u_t (Function.update S u_t s_star) := by
    linarith [isExactPotential_psiPotential G d a S u_t s_star]
  exact ⟨heq, heq ▸ (move_cost_reduction_gt hε.2 hm).2,
    mul_le_mul_of_nonneg_left (minPosCoeff_le_psiPlayerCost hS hw hL u_t hmem) hε.1.le,
    mul_pos hε.1 (minPosCoeff_pos hL)⟩

/-- Along any `IsPsiDynamicTrajectory`, at every non-equilibrium step `t`, the potential decrement
is at most `psiPotential G d a S₀` and exceeds `ε * minPosCoeff d a > 0`. -/
theorem psiPotential_traj_decrement_of_not_equilibrium [Fintype ι] [DecidableEq ι] [Fintype E]
    [Nonempty E] (hS : NonemptyStrategies G) (hw : WeightCondition G W)
    (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1) {S₀ : ι → Finset E}
    {traj : ℕ → ι → Finset E} (htraj : IsPsiDynamicTrajectory G d a ε S₀ traj) {t : ℕ}
    (hne :
      ¬ IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) (traj t)) :
    ∃ u_t s_star, IsPsiOptimalMove G d a ε (traj t) u_t s_star ∧
      traj (t + 1) = Function.update (traj t) u_t s_star ∧
      psiPotential G d a (traj t) - psiPotential G d a (traj (t + 1)) ≤ psiPotential G d a S₀ ∧
      psiPotential G d a (traj t) - psiPotential G d a (traj (t + 1)) =
        psiPlayerCost G d a u_t (traj t) - psiPlayerCost G d a u_t (traj (t + 1)) ∧
      ε * psiPlayerCost G d a u_t (traj t) <
        psiPotential G d a (traj t) - psiPotential G d a (traj (t + 1)) ∧
      ε * minPosCoeff d a ≤ ε * psiPlayerCost G d a u_t (traj t) ∧ 0 < ε * minPosCoeff d a := by
  have hle_init : ∀ m : ℕ, psiPotential G d a (traj m) ≤ psiPotential G d a S₀ := fun m ↦ by
    induction m with
    | zero => exact htraj.2.1 ▸ le_rfl
    | succ k ih =>
      by_cases heq :
          IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) (traj k)
      · rw [(htraj.2.2 k).1 heq]; exact ih
      · obtain ⟨u_k, s_k, hopt_k, hupd_k⟩ := (htraj.2.2 k).2 heq
        refine (?_ : psiPotential G d a (traj (k + 1)) ≤ psiPotential G d a (traj k)).trans ih
        rw [hupd_k]; linarith [isExactPotential_psiPotential G d a (traj k) u_k s_k,
          (move_cost_reduction_gt hε.2 hopt_k.2.1).2,
          mul_nonneg hε.1.le (psiPlayerCost_nonneg hw hL u_k (traj k))]
  obtain ⟨u_t, s_star, hopt, hupd⟩ := (htraj.2.2 t).2 hne
  obtain ⟨heq_sub, hgt, hmin_le, hpos⟩ :=
    psiPotential_step_decrement hS hw hL hε (htraj.mem_profiles t) hopt.2.1
  refine ⟨u_t, s_star, hopt, hupd, ?_, hupd ▸ heq_sub, hupd ▸ hgt, hmin_le, hpos⟩
  linarith [hle_init t, psiPotential_nonneg hw hL (traj (t + 1))]

private lemma stopping_set_nonempty_and_not_eq_before [Fintype ι] [DecidableEq ι] [Fintype E]
    [Nonempty E] (hS : NonemptyStrategies G) (hw : WeightCondition G W)
    (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1) {S₀ : ι → Finset E}
    {traj : ℕ → ι → Finset E} (htraj : IsPsiDynamicTrajectory G d a ε S₀ traj) :
    IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
        (traj (psiStoppingTime G d a ε traj)) ∧
      (∀ t < psiStoppingTime G d a ε traj,
        ¬ IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
          (traj t)) ∧
      (psiStoppingTime G d a ε traj : ℝ) ≤
        (psiPotential G d a S₀ - minPsiPotential G d a) / (ε * minPosCoeff d a) := by
  have hδ : 0 < ε * minPosCoeff d a := mul_pos hε.1 (minPosCoeff_pos hL)
  have htel : ∀ K : ℕ,
      ∑ t ∈ Finset.range K, (psiPotential G d a (traj t) - psiPotential G d a (traj (t + 1))) =
        psiPotential G d a (traj 0) - psiPotential G d a (traj K) := fun K ↦ by
    induction K with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hbound : ∀ K : ℕ, (∀ t < K, ¬ IsApproxCostNashEquilibriumOn G.strategies
      (psiPlayerCost G d a) (1 / (1 - ε)) (traj t)) →
      (K : ℝ) ≤ (psiPotential G d a S₀ - minPsiPotential G d a) / (ε * minPosCoeff d a) := by
    intro K hK; rw [le_div_iff₀ hδ]
    calc
      (K : ℝ) * (ε * minPosCoeff d a) = ∑ _t ∈ Finset.range K, (ε * minPosCoeff d a) := by simp
      _ ≤ ∑ t ∈ Finset.range K,
            (psiPotential G d a (traj t) - psiPotential G d a (traj (t + 1))) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          obtain ⟨_, _, _, _, -, -, hgt, hmin_le, -⟩ :=
            psiPotential_traj_decrement_of_not_equilibrium hS hw hL hε htraj
              (hK t (Finset.mem_range.mp ht))
          linarith
      _ = psiPotential G d a S₀ - psiPotential G d a (traj K) := by rw [htel, htraj.2.1]
      _ ≤ psiPotential G d a S₀ - minPsiPotential G d a :=
          sub_le_sub_left (minPsiPotential_le (htraj.mem_profiles K)) _
  let EqSet : Set ℕ :=
    {t | IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) (traj t)}
  have hne : EqSet.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    let B := (psiPotential G d a S₀ - minPsiPotential G d a) / (ε * minPosCoeff d a)
    let K : ℕ := Nat.floor (max B 0) + 1
    have hK_le : (K : ℝ) ≤ B := hbound K fun t _ ht ↦ by
      have : t ∈ EqSet := ht; rw [hemp] at this; exact this
    have hgt : max B 0 < (K : ℝ) := by
      dsimp [K]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (max B 0)
    linarith [le_max_left B 0]
  have hlt_not : ∀ t < psiStoppingTime G d a ε traj, t ∉ EqSet := fun t ht hm ↦
    not_lt_of_ge (Nat.sInf_le hm) (psiStoppingTime_def G d a ε traj ▸ ht)
  exact ⟨psiStoppingTime_def G d a ε traj ▸ Nat.sInf_mem hne, hlt_not,
    hbound (psiStoppingTime G d a ε traj) hlt_not⟩

/-- Any valid trajectory `traj` reaches a $\frac{1}{1-\epsilon}$-approximate pure Nash equilibrium
of the $\hat{\Psi}$-game (and a $\frac{d!}{1-\epsilon}$-approximate pure Nash equilibrium of `G`)
within `(psiPotential G d a S₀ - minPsiPotential G d a) / (ε * minPosCoeff d a) ≤
(N * maxPsiPlayerCost G d a) / (ε * minPosCoeff d a)` iterations. -/
theorem psiStoppingTime_le_direct_bound [Fintype ι] [DecidableEq ι] [Fintype E] [Nonempty E]
    (hS : NonemptyStrategies G) (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (hε : ε ∈ Set.Ioo 0 1) {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E}
    (htraj : IsPsiDynamicTrajectory G d a ε S₀ traj) :
    IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
        (traj (psiStoppingTime G d a ε traj)) ∧
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
        (traj (psiStoppingTime G d a ε traj)) ∧
      (psiStoppingTime G d a ε traj : ℝ) ≤
        (psiPotential G d a S₀ - minPsiPotential G d a) / (ε * minPosCoeff d a) ∧
      (psiPotential G d a S₀ - minPsiPotential G d a) / (ε * minPosCoeff d a) ≤
        ((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) / (ε * minPosCoeff d a) := by
  obtain ⟨heq_psi, -, hstop_le⟩ := stopping_set_nonempty_and_not_eq_before hS hw hL hε htraj
  obtain ⟨S_min, -, hmin_eq⟩ := exists_eq_minPsiPotential hS d a
  have hnum_le : psiPotential G d a S₀ - minPsiPotential G d a ≤
      (Fintype.card ι : ℝ) * maxPsiPlayerCost G d a := by
    linarith [hmin_eq ▸ psiPotential_nonneg hw hL S_min, psiPotential_le_psiSocialCost hw hL S₀,
      psiSocialCost_le_card_mul_maxPsiPlayerCost d a htraj.1]
  exact ⟨heq_psi, isApproxCostNashEquilibriumOn_of_psiGame hw hL hε heq_psi, hstop_le,
    div_le_div_of_nonneg_right hnum_le (mul_pos hε.1 (minPosCoeff_pos hL)).le⟩

/-- Direct iteration upper bound and equilibrium attainment for `psiRuntime G d a ε S₀`. -/
theorem psiRuntime_le_direct_bound [Fintype ι] [DecidableEq ι] [Fintype E] [Nonempty E]
    (hS : NonemptyStrategies G) (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (hε : ε ∈ Set.Ioo 0 1) {S₀ : ι → Finset E} (hS₀ : S₀ ∈ Set.pi Set.univ G.strategies) :
    IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
        (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
        (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
      (psiRuntime G d a ε S₀ : ℝ) ≤
        (psiPotential G d a S₀ - minPsiPotential G d a) / (ε * minPosCoeff d a) ∧
      (psiPotential G d a S₀ - minPsiPotential G d a) / (ε * minPosCoeff d a) ≤
        ((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) / (ε * minPosCoeff d a) :=
  psiStoppingTime_le_direct_bound hS hw hL hε (isPsiDynamicTrajectory_psiDynamicSeq hS hε hS₀)

/-- Direct worst-case runtime bound `(maxPsiRuntime G d a ε : ℝ) ≤
(N * maxPsiPlayerCost G d a) / (ε * minPosCoeff d a)` and equilibrium attainment. -/
theorem maxPsiRuntime_le_direct_bound [Fintype ι] [DecidableEq ι] [Finite E] [Nonempty E]
    (hS : NonemptyStrategies G) (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (hε : ε ∈ Set.Ioo 0 1) :
    (maxPsiRuntime G d a ε : ℝ) ≤
        ((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) / (ε * minPosCoeff d a) ∧
      ∀ S₀ ∈ Set.pi Set.univ G.strategies, psiRuntime G d a ε S₀ ≤ maxPsiRuntime G d a ε ∧
        IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
        IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) := by
  cases nonempty_fintype E
  refine maxPsiRuntime_le_of_psiRuntime_le hS fun S₀ hS₀ ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := psiRuntime_le_direct_bound hS hw hL hε hS₀
  exact ⟨h1, h2, h3.trans h4⟩

/-- For any profile `S`, there exists a player `m` attaining maximum $\hat{\Psi}$-cost with
`(1 / N) * psiPotential G d a S ≤ (1 / N) * psiSocialCost G d a S ≤ psiPlayerCost G d a m S`. -/
theorem exists_max_psiPlayerCost_ge_social_and_potential [Fintype ι] [Nonempty ι] [Fintype E]
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (S : ι → Finset E) :
    ∃ m : ι, (∀ u : ι, psiPlayerCost G d a u S ≤ psiPlayerCost G d a m S) ∧
      (1 / (Fintype.card ι : ℝ)) * psiSocialCost G d a S ≤ psiPlayerCost G d a m S ∧
      (1 / (Fintype.card ι : ℝ)) * psiPotential G d a S ≤
        (1 / (Fintype.card ι : ℝ)) * psiSocialCost G d a S := by
  obtain ⟨m, -, hm_max⟩ := Finset.exists_max_image Finset.univ (fun u ↦ psiPlayerCost G d a u S)
    Finset.univ_nonempty
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hsoc_le : psiSocialCost G d a S ≤ (Fintype.card ι : ℝ) * psiPlayerCost G d a m S := by
    rw [psiSocialCost_apply]
    exact (Finset.sum_le_sum fun u _ ↦ hm_max u (Finset.mem_univ u)).trans (by simp)
  exact ⟨m, fun u ↦ hm_max u (Finset.mem_univ u),
    by rwa [one_div_mul_eq_div, div_le_iff₀ hN_pos, mul_comm],
    mul_le_mul_of_nonneg_left (psiPotential_le_psiSocialCost hw hL S) (by positivity)⟩

/-- Whenever a player `u_t` with maximum $\hat{\Psi}$-cost at `S` performs a
$\frac{1}{1-\epsilon}$-move `s_star`, `psiPotential` decreases by more than
`(ε / N) * psiPotential G d a S`. -/
theorem psiPotential_step_decrement_of_max_player [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype E] (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1)
    {S : ι → Finset E} {u_t : ι} {s_star : Finset E}
    (hmax : ∀ u : ι, psiPlayerCost G d a u S ≤ psiPlayerCost G d a u_t S)
    (hm : IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u_t S s_star) :
    (ε / (Fintype.card ι : ℝ)) * psiPotential G d a S <
      psiPotential G d a S - psiPotential G d a (Function.update S u_t s_star) := by
  obtain ⟨m, -, hm_soc, hpot_soc⟩ := exists_max_psiPlayerCost_ge_social_and_potential hw hL S
  have h1 : (ε / (Fintype.card ι : ℝ)) * psiPotential G d a S ≤ ε * psiPlayerCost G d a u_t S :=
    (by ring : (ε / (Fintype.card ι : ℝ)) * psiPotential G d a S =
      ε * ((1 / (Fintype.card ι : ℝ)) * psiPotential G d a S)) ▸
      mul_le_mul_of_nonneg_left ((hpot_soc.trans hm_soc).trans (hmax m)) hε.1.le
  linarith [h1, (move_cost_reduction_gt hε.2 hm).2,
    isExactPotential_psiPotential G d a S u_t s_star]

/-- Before `psiStoppingTime G d a ε traj`, `traj t` is not a $\frac{1}{1-\epsilon}$-approximate
pure Nash equilibrium of the $\hat{\Psi}$-game. -/
theorem not_equilibrium_of_lt_psiStoppingTime [Fintype ι] [DecidableEq ι]
    {traj : ℕ → ι → Finset E} {t : ℕ} (ht : t < psiStoppingTime G d a ε traj) :
    ¬ IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) (traj t) :=
  fun hm ↦ not_lt_of_ge (Nat.sInf_le hm) (psiStoppingTime_def G d a ε traj ▸ ht)

end DirectBoundAndHelpers

end Papers.arxiv_2208_11309

end
