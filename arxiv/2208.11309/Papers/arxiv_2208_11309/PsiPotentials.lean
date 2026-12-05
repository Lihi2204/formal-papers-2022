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

public import Papers.arxiv_2208_11309.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# $\hat{\Psi}$-Game Cost Bounds, Equilibrium Transfer, and Exact Potential

This module proves all structural cost and exact-potential results from Section 2.2 of Ren, Wu,
Xu, and Yang (`arXiv:2208.11309v1`): degree-$1$ coincidence of $\hat{\Gamma}$ and $\Gamma$, player
cost sandwich bounds, approximate-equilibrium transfer between $\hat{\Gamma}$ and $\Gamma$, exact
potentiality of $\hat{\Phi}$ and $d!$-approximate pure Nash equilibrium existence, lower/upper
bounds on $\hat{\Phi}$, and the parametric upper bound on $N \cdot \hat{c}_{\max}$.

## Source Correspondence

- `psiResourceCost_eq_latency_of_deg_one`, `psiPlayerCost_eq_playerCost_of_deg_one`,
  `psiSocialCost_eq_socialCost_of_deg_one` — Section 2.2 prose (`d = 1` coincidence).
- `playerCost_le_psiPlayerCost`, `psiPlayerCost_le_factorial_mul_playerCost`,
  `psiPlayerCost_bounds` — Lemma 2.
- `minPosCoeff_le_playerCost`, `minPosCoeff_le_psiPlayerCost` — Eq. (3.4).
- `isApproxCostNashEquilibriumOn_of_psiGame_ratio`, `isApproxCostNashEquilibriumOn_of_psiGame` —
  Section 1.1 prose and Lemma 3.
- `isExactPotential_psiPotential`, `isExactPotentialOn_psiPotential`,
  `exists_psiGame_equilibrium_and_factorial_equilibrium` — Theorem 1.
- `psiSocialCost_eq_sum_load_mul_psiResourceCost`, `psiPotential_le_psiSocialCost`,
  `minPosCoeff_le_psiPotential`, `minPosCoeff_le_minPsiPotential`,
  `psiPotential_bounds_of_one_le_minPosCoeff`, `card_mul_maxPsiPlayerCost_le_param_bound` —
  Lemma 4 and Eq. (2.7).

## Axioms & Assumptions

All declarations in this module are proved unconditionally under standard Lean axioms.

## Formalization Notes

Lemma 4 states $1 \le \hat{\Phi}(S) \le \hat{C}(S)$ without
normalizing $a_{\min}^+ \ge 1$; under Conditions 1–2 alone, the sharp unconditional lower bound is
$a_{\min}^+ \le \hat{\Phi}(S)$ (`minPosCoeff_le_psiPotential`), specializing to
$1 \le \hat{\Phi}(S)$ when $1 \le a_{\min}^+$ (`psiPotential_bounds_of_one_le_minPosCoeff`). See
`Counterexamples.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_11309

open GameTheory

/-! ### Section 2.2: $\hat{\Psi}$-Game Cost Comparisons, Exact Potential, and Bounds -/

section PsiGameResults

variable {ι E : Type*}

/-- At degree `d = 1`, `psiResourceCost G 1 a S e` coincides with `G.latency e (G.load S e)`. -/
theorem psiResourceCost_eq_latency_of_deg_one [Fintype ι] {G : WeightedCongestionGame ι E}
    {W A : ℝ} {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G 1 a A)
    (S : ι → Finset E) (e : E) :
    psiResourceCost G 1 a S e = G.latency e (G.load S e) := by
  have hload_nn : 0 ≤ G.load S e := G.load_nonneg hw.weight_nonneg S e
  rw [psiResourceCost_apply, hL.latency_eq e hload_nn, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one, psiFunc_zero, psiFunc_one, ← G.load_def]
  ring

/-- At degree `d = 1`, `psiPlayerCost G 1 a u S` coincides with `G.playerCost u S`. -/
theorem psiPlayerCost_eq_playerCost_of_deg_one [Fintype ι] {G : WeightedCongestionGame ι E}
    {W A : ℝ} {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G 1 a A)
    (u : ι) (S : ι → Finset E) :
    psiPlayerCost G 1 a u S = G.playerCost u S := by
  rw [psiPlayerCost_apply, G.playerCost_apply]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ psiResourceCost_eq_latency_of_deg_one hw hL S e

/-- At degree `d = 1`, `psiSocialCost G 1 a S` coincides with `G.socialCost S`. -/
theorem psiSocialCost_eq_socialCost_of_deg_one [Fintype ι] {G : WeightedCongestionGame ι E}
    {W A : ℝ} {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G 1 a A)
    (S : ι → Finset E) :
    psiSocialCost G 1 a S = G.socialCost S := by
  rw [psiSocialCost_apply, G.socialCost_apply]
  exact Finset.sum_congr rfl fun u _ ↦ psiPlayerCost_eq_playerCost_of_deg_one hw hL u S

/-- Nonnegativity of `psiResourceCost` under `WeightCondition` and `LatencyCondition`. -/
theorem psiResourceCost_nonneg [Fintype ι] {G : WeightedCongestionGame ι E} {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (S : ι → Finset E) (e : E) :
    0 ≤ psiResourceCost G d a S e := by
  rw [psiResourceCost_apply]
  exact Finset.sum_nonneg fun k hk ↦ mul_nonneg (hL.coeff_nonneg e hk)
    (psiFunc_nonneg k (G.userWeights_nonneg hw.weight_nonneg S e))

/-- Nonnegativity of `psiPlayerCost` under `WeightCondition` and `LatencyCondition`. -/
theorem psiPlayerCost_nonneg [Fintype ι] {G : WeightedCongestionGame ι E} {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (u : ι) (S : ι → Finset E) :
    0 ≤ psiPlayerCost G d a u S := by
  rw [psiPlayerCost_apply]
  exact mul_nonneg (hw.weight_nonneg u)
    (Finset.sum_nonneg fun e _ ↦ psiResourceCost_nonneg hw hL S e)

/-- Lower bound `G.playerCost u S ≤ psiPlayerCost G d a u S` for any player `u` and profile `S`. -/
theorem playerCost_le_psiPlayerCost [Fintype ι] {G : WeightedCongestionGame ι E} {W A : ℝ}
    {d : ℕ} {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (u : ι) (S : ι → Finset E) :
    G.playerCost u S ≤ psiPlayerCost G d a u S := by
  rw [G.playerCost_apply, psiPlayerCost_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) (hw.weight_nonneg u)
  rw [hL.latency_eq e (G.load_nonneg hw.weight_nonneg S e), psiResourceCost_apply]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [G.load_def]
  exact mul_le_mul_of_nonneg_left
    (sum_pow_le_psiFunc k (G.userWeights_nonneg hw.weight_nonneg S e))
    (hL.coeff_nonneg e hk)

/-- Upper bound `psiPlayerCost G d a u S ≤ d! * G.playerCost u S` for any player `u` and profile
`S`. -/
theorem psiPlayerCost_le_factorial_mul_playerCost [Fintype ι] {G : WeightedCongestionGame ι E}
    {W A : ℝ} {d : ℕ} {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (u : ι) (S : ι → Finset E) :
    psiPlayerCost G d a u S ≤ (Nat.factorial d : ℝ) * G.playerCost u S := by
  rw [psiPlayerCost_apply, G.playerCost_apply, mul_left_comm (Nat.factorial d : ℝ) (G.weight u),
    Finset.mul_sum (S u) _ (Nat.factorial d : ℝ)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) (hw.weight_nonneg u)
  rw [psiResourceCost_apply, hL.latency_eq e (G.load_nonneg hw.weight_nonneg S e), Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac : (Nat.factorial k : ℝ) ≤ (Nat.factorial d : ℝ) := by
    exact_mod_cast Nat.factorial_le hkd
  have hpsi := psiFunc_le_factorial_mul_sum_pow k (G.userWeights_nonneg hw.weight_nonneg S e)
  rw [← G.load_def] at hpsi
  have hpow_nn : 0 ≤ G.load S e ^ k := pow_nonneg (G.load_nonneg hw.weight_nonneg S e) k
  have hstep : psiFunc k (G.userWeights S e) ≤ (Nat.factorial d : ℝ) * G.load S e ^ k :=
    hpsi.trans (mul_le_mul_of_nonneg_right hfac hpow_nn)
  calc
    a e k * psiFunc k (G.userWeights S e)
        ≤ a e k * ((Nat.factorial d : ℝ) * G.load S e ^ k) :=
          mul_le_mul_of_nonneg_left hstep (hL.coeff_nonneg e hk)
    _ = (Nat.factorial d : ℝ) * (a e k * G.load S e ^ k) := by ring

/-- Two-sided player cost comparison
`G.playerCost u S ≤ psiPlayerCost G d a u S ≤ d! * G.playerCost u S`. -/
theorem psiPlayerCost_bounds [Fintype ι] {G : WeightedCongestionGame ι E} {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (u : ι) (S : ι → Finset E) :
    G.playerCost u S ≤ psiPlayerCost G d a u S ∧
      psiPlayerCost G d a u S ≤ (Nat.factorial d : ℝ) * G.playerCost u S :=
  ⟨playerCost_le_psiPlayerCost hw hL u S, psiPlayerCost_le_factorial_mul_playerCost hw hL u S⟩

/-- Strict lower bound `minPosCoeff d a ≤ G.playerCost u S` on any feasible profile `S`. -/
theorem minPosCoeff_le_playerCost [Fintype ι] [Finite E] {G : WeightedCongestionGame ι E}
    (hS : NonemptyStrategies G) {W A : ℝ} {d : ℕ} {a : E → ℕ → ℝ}
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (u : ι)
    {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies) :
    minPosCoeff d a ≤ G.playerCost u S := by
  obtain ⟨e₀, he₀⟩ := hS.strategy_nonempty (hmem u trivial)
  obtain ⟨k₀, hk₀, hpos₀⟩ := hL.exists_pos_coeff e₀
  have hload_ge : 1 ≤ G.load S e₀ :=
    (hw.one_le_weight u).trans (G.weight_le_load_of_mem hw.weight_nonneg he₀)
  have hpow_ge : 1 ≤ G.load S e₀ ^ k₀ := one_le_pow₀ hload_ge
  have hterm : minPosCoeff d a ≤ a e₀ k₀ * G.load S e₀ ^ k₀ := by
    calc
      minPosCoeff d a ≤ a e₀ k₀ := minPosCoeff_le_of_pos d a hk₀ hpos₀
      _ = a e₀ k₀ * 1 := (mul_one _).symm
      _ ≤ a e₀ k₀ * G.load S e₀ ^ k₀ := mul_le_mul_of_nonneg_left hpow_ge hpos₀.le
  have hlat : a e₀ k₀ * G.load S e₀ ^ k₀ ≤ G.latency e₀ (G.load S e₀) := by
    rw [hL.latency_eq e₀ (zero_le_one.trans hload_ge)]
    exact Finset.single_le_sum
      (fun k hk ↦ mul_nonneg (hL.coeff_nonneg e₀ hk) (pow_nonneg (zero_le_one.trans hload_ge) k))
      hk₀
  have hsum_ge : G.latency e₀ (G.load S e₀) ≤ ∑ e ∈ S u, G.latency e (G.load S e) :=
    Finset.single_le_sum
      (fun e _ ↦ hL.latency_nonneg e (G.load_nonneg hw.weight_nonneg S e)) he₀
  have hcost_ge : ∑ e ∈ S u, G.latency e (G.load S e) ≤ G.playerCost u S := by
    rw [G.playerCost_apply]
    simpa [one_mul] using mul_le_mul_of_nonneg_right (hw.one_le_weight u)
      (Finset.sum_nonneg fun e _ ↦ hL.latency_nonneg e (G.load_nonneg hw.weight_nonneg S e))
  linarith

/-- Lower bound `minPosCoeff d a ≤ psiPlayerCost G d a u S` on any feasible profile `S`. -/
theorem minPosCoeff_le_psiPlayerCost [Fintype ι] [Finite E] {G : WeightedCongestionGame ι E}
    (hS : NonemptyStrategies G) {W A : ℝ} {d : ℕ} {a : E → ℕ → ℝ}
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (u : ι)
    {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies) :
    minPosCoeff d a ≤ psiPlayerCost G d a u S :=
  (minPosCoeff_le_playerCost hS hw hL u hmem).trans (playerCost_le_psiPlayerCost hw hL u S)

/-- Any $\rho$-approximate pure Nash equilibrium of the $\hat{\Psi}$-game ($\rho \ge 0$) is a
$(d! \cdot \rho)$-approximate pure Nash equilibrium of `G`. -/
theorem isApproxCostNashEquilibriumOn_of_psiGame_ratio [Fintype ι] [DecidableEq ι]
    {G : WeightedCongestionGame ι E} {W A ρ : ℝ} {d : ℕ} {a : E → ℕ → ℝ}
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hρ : 0 ≤ ρ) {S : ι → Finset E}
    (heq : IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) ρ S) :
    IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((Nat.factorial d : ℝ) * ρ) S := by
  rw [isApproxCostNashEquilibriumOn_iff]
  refine ⟨heq.mem, fun u s' hs' ↦ ?_⟩
  calc
    G.playerCost u S ≤ psiPlayerCost G d a u S := playerCost_le_psiPlayerCost hw hL u S
    _ ≤ ρ * psiPlayerCost G d a u (Function.update S u s') := heq.le hs'
    _ ≤ ρ * ((Nat.factorial d : ℝ) * G.playerCost u (Function.update S u s')) :=
        mul_le_mul_of_nonneg_left
          (psiPlayerCost_le_factorial_mul_playerCost hw hL u (Function.update S u s')) hρ
    _ = ((Nat.factorial d : ℝ) * ρ) * G.playerCost u (Function.update S u s') := by ring

/-- Any $\frac{1}{1-\epsilon}$-approximate pure Nash equilibrium of the $\hat{\Psi}$-game
($\epsilon \in (0, 1)$) is a $\frac{d!}{1-\epsilon}$-approximate pure Nash equilibrium of `G`. -/
theorem isApproxCostNashEquilibriumOn_of_psiGame [Fintype ι] [DecidableEq ι]
    {G : WeightedCongestionGame ι E} {W A ε : ℝ} {d : ℕ} {a : E → ℕ → ℝ}
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1)
    {S : ι → Finset E}
    (heq : IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) S) :
    IsApproxCostNashEquilibriumOn G.strategies G.playerCost
      ((Nat.factorial d : ℝ) / (1 - ε)) S := by
  have hρ : 0 ≤ 1 / (1 - ε) := by
    have : 0 < 1 - ε := sub_pos.mpr hε.2
    positivity
  rw [div_eq_mul_one_div (Nat.factorial d : ℝ) (1 - ε)]
  exact isApproxCostNashEquilibriumOn_of_psiGame_ratio hw hL hρ heq

/-- Ambient exact potential property of `psiPotential` for `psiPlayerCost`:
$\hat{c}_u(s'_u, S_{-u}) - \hat{c}_u(S) = \hat{\Phi}(s'_u, S_{-u}) - \hat{\Phi}(S)$. -/
theorem isExactPotential_psiPotential [Fintype ι] [DecidableEq ι] [Fintype E]
    (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) :
    IsExactPotential (psiPlayerCost G d a) (psiPotential G d a) := by
  classical
  intro S u s'
  let S' := Function.update S u s'
  have hS'u : S' u = s' := Function.update_self u s' S
  have hcost_S' : psiPlayerCost G d a u S' =
      ∑ e : E, if e ∈ s' then G.weight u * psiResourceCost G d a S' e else 0 := by
    rw [psiPlayerCost_apply, hS'u, Finset.mul_sum, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcost_S : psiPlayerCost G d a u S =
      ∑ e : E, if e ∈ S u then G.weight u * psiResourceCost G d a S e else 0 := by
    rw [psiPlayerCost_apply, Finset.mul_sum, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hcost_S', hcost_S, psiPotential_apply, psiPotential_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hu : e ∈ S u <;> by_cases hs' : e ∈ s'
  · have hM : G.userWeights S' e = G.userWeights S e :=
      G.userWeights_update_of_mem_of_mem hu hs'
    simp only [hs', hu, ↓reduceIte]
    change G.weight u * psiResourceCost G d a S' e - G.weight u * psiResourceCost G d a S e =
      (∑ k ∈ Finset.range (d + 1), (a e k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S' e)) -
        ∑ k ∈ Finset.range (d + 1), (a e k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S e)
    rw [psiResourceCost_apply, psiResourceCost_apply, hM, sub_self, sub_self]
  · have hM : G.weight u ::ₘ G.userWeights S' e = G.userWeights S e :=
      G.userWeights_update_of_mem_of_notMem hu hs'
    simp only [hs', hu, ↓reduceIte, zero_sub]
    change -(G.weight u * psiResourceCost G d a S e) =
      (∑ k ∈ Finset.range (d + 1), (a e k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S' e)) -
        ∑ k ∈ Finset.range (d + 1), (a e k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S e)
    rw [psiResourceCost_apply, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hrec := psiFunc_cons_sub hk1 (G.userWeights S' e) (G.weight u)
    rw [hM, Nat.add_sub_cancel] at hrec
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hsub : psiFunc (k + 1) (G.userWeights S' e) - psiFunc (k + 1) (G.userWeights S e) =
        -(((k : ℝ) + 1) * G.weight u * psiFunc k (G.userWeights S e)) := by
      rw [Nat.cast_add, Nat.cast_one] at hrec
      linarith
    calc
      -(G.weight u * (a e k * psiFunc k (G.userWeights S e)))
          = (a e k / ((k : ℝ) + 1)) *
              (-(((k : ℝ) + 1) * G.weight u * psiFunc k (G.userWeights S e))) := by
            field_simp
      _ = (a e k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S' e) -
            (a e k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S e) := by
            rw [← mul_sub, hsub]
  · have hM : G.userWeights S' e = G.weight u ::ₘ G.userWeights S e :=
      G.userWeights_update_of_notMem_of_mem hu hs'
    simp only [hs', hu, ↓reduceIte, sub_zero]
    change G.weight u * psiResourceCost G d a S' e =
      (∑ k ∈ Finset.range (d + 1), (a e k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S' e)) -
        ∑ k ∈ Finset.range (d + 1), (a e k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S e)
    rw [psiResourceCost_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hrec := psiFunc_cons_sub hk1 (G.userWeights S e) (G.weight u)
    rw [← hM, Nat.add_sub_cancel] at hrec
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one] at hrec
    calc
      G.weight u * (a e k * psiFunc k (G.userWeights S' e))
          = (a e k / ((k : ℝ) + 1)) *
              (((k : ℝ) + 1) * G.weight u * psiFunc k (G.userWeights S' e)) := by
            field_simp
      _ = (a e k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S' e) -
            (a e k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S e) := by
            rw [← mul_sub, hrec]
  · have hM : G.userWeights S' e = G.userWeights S e :=
      G.userWeights_update_of_notMem_of_notMem hu hs'
    simp only [hs', hu, ↓reduceIte, sub_self]
    change 0 =
      (∑ k ∈ Finset.range (d + 1), (a e k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S' e)) -
        ∑ k ∈ Finset.range (d + 1), (a e k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S e)
    rw [hM, sub_self]

/-- Constrained exact potential property of `psiPotential` on `G.strategies`. -/
theorem isExactPotentialOn_psiPotential [Fintype ι] [DecidableEq ι] [Fintype E]
    (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) :
    IsExactPotentialOn G.strategies (psiPlayerCost G d a) (psiPotential G d a) :=
  (isExactPotential_psiPotential G d a).isExactPotentialOn G.strategies

/-- Every weighted congestion game fulfilling Conditions 1–2 and `NonemptyStrategies` possesses an
exact pure Nash equilibrium of its $\hat{\Psi}$-game, which is simultaneously a $d!$-approximate
pure Nash equilibrium of `G`. -/
theorem exists_psiGame_equilibrium_and_factorial_equilibrium [Fintype ι] [DecidableEq ι]
    [Finite E] {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A) :
    ∃ S, IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) 1 S ∧
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost (Nat.factorial d : ℝ) S := by
  cases nonempty_fintype E
  have hpot : IsApproxCostPotentialOn G.strategies (psiPlayerCost G d a) 1
      (psiPotential G d a) :=
    isApproxCostPotentialOn_of_isExactPotentialOn (isExactPotentialOn_psiPotential G d a)
  obtain ⟨S, hSeq, -⟩ :=
    exists_isApproxCostNashEquilibriumOn_of_isApproxCostPotentialOn_finite
      (profiles_finite G) hS.profiles_nonempty hpot
  refine ⟨S, hSeq, ?_⟩
  simpa [mul_one] using isApproxCostNashEquilibriumOn_of_psiGame_ratio hw hL zero_le_one hSeq

/-- Resource-wise decomposition of `psiSocialCost`:
$\hat{C}(S) = \sum_{e \in E} \mathrm{load}_S(e) \cdot \hat{c}_e(S)$. -/
theorem psiSocialCost_eq_sum_load_mul_psiResourceCost [Fintype ι] [Fintype E]
    (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (S : ι → Finset E) :
    psiSocialCost G d a S = ∑ e : E, G.load S e * psiResourceCost G d a S e := by
  classical
  rw [psiSocialCost_apply]
  calc
    ∑ u : ι, psiPlayerCost G d a u S
        = ∑ u : ι, ∑ e ∈ S u, G.weight u * psiResourceCost G d a S e :=
          Finset.sum_congr rfl fun u _ ↦ by rw [psiPlayerCost_apply, Finset.mul_sum]
    _ = ∑ u : ι, ∑ e : E, if e ∈ S u then G.weight u * psiResourceCost G d a S e else 0 :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ e : E, ∑ u : ι, if e ∈ S u then G.weight u * psiResourceCost G d a S e else 0 :=
          Finset.sum_comm
    _ = ∑ e : E, G.load S e * psiResourceCost G d a S e :=
          Finset.sum_congr rfl fun e _ ↦ by
            rw [G.load_eq_sum_users, Finset.sum_mul, ← Finset.sum_filter]
            exact Finset.sum_congr (by ext u; simp [WeightedCongestionGame.mem_users]) fun _ _ ↦ rfl

/-- Unconditional upper bound $\hat{\Phi}(S) \le \hat{C}(S)$ for every profile `S`. -/
theorem psiPotential_le_psiSocialCost [Fintype ι] [Fintype E] {G : WeightedCongestionGame ι E}
    {W A : ℝ} {d : ℕ} {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (S : ι → Finset E) :
    psiPotential G d a S ≤ psiSocialCost G d a S := by
  rw [psiPotential_apply, psiSocialCost_eq_sum_load_mul_psiResourceCost]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [psiResourceCost_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hstep := psiFunc_le_mul_psiFunc_one_pred (by omega : 1 ≤ k + 1)
    (G.userWeights_nonneg hw.weight_nonneg S e)
  rw [Nat.add_sub_cancel, psiFunc_one, ← G.load_def, Nat.cast_add, Nat.cast_one] at hstep
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiv : psiFunc (k + 1) (G.userWeights S e) / ((k : ℝ) + 1) ≤
      G.load S e * psiFunc k (G.userWeights S e) := by
    rw [div_le_iff₀ hk_pos]
    linarith
  calc
    (a e k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S e)
        = a e k * (psiFunc (k + 1) (G.userWeights S e) / ((k : ℝ) + 1)) := by ring
    _ ≤ a e k * (G.load S e * psiFunc k (G.userWeights S e)) :=
        mul_le_mul_of_nonneg_left hdiv (hL.coeff_nonneg e hk)
    _ = G.load S e * (a e k * psiFunc k (G.userWeights S e)) := by ring

/-- Sharp unconditional lower bound $a_{\min}^+ \le \hat{\Phi}(S)$ on any feasible profile `S`. -/
theorem minPosCoeff_le_psiPotential [Fintype ι] [Nonempty ι] [Fintype E]
    {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies) :
    minPosCoeff d a ≤ psiPotential G d a S := by
  obtain ⟨u₀⟩ := ‹Nonempty ι›
  obtain ⟨e₀, he₀⟩ := hS.strategy_nonempty (hmem u₀ trivial)
  obtain ⟨k₀, hk₀, hpos₀⟩ := hL.exists_pos_coeff e₀
  have hpsi_ge : (Nat.factorial (k₀ + 1) : ℝ) ≤ psiFunc (k₀ + 1) (G.userWeights S e₀) :=
    psiFunc_ge_factorial_of_exists_ge_one (k₀ + 1) (G.userWeights_nonneg hw.weight_nonneg S e₀)
      ⟨G.weight u₀, G.weight_mem_userWeights_of_mem he₀, hw.one_le_weight u₀⟩
  have hk0_fac : ((k₀ : ℝ) + 1) ≤ (Nat.factorial (k₀ + 1) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ (Nat.factorial k₀ : ℝ) := by exact_mod_cast Nat.factorial_pos k₀
    nlinarith
  have hterm_ge : minPosCoeff d a ≤
      (a e₀ k₀ / ((k₀ : ℝ) + 1)) * psiFunc (k₀ + 1) (G.userWeights S e₀) := by
    have hk_pos : (0 : ℝ) < (k₀ : ℝ) + 1 := by positivity
    have hdiv_ge : 1 ≤ psiFunc (k₀ + 1) (G.userWeights S e₀) / ((k₀ : ℝ) + 1) :=
      (one_le_div hk_pos).mpr (hk0_fac.trans hpsi_ge)
    calc
      minPosCoeff d a ≤ a e₀ k₀ := minPosCoeff_le_of_pos d a hk₀ hpos₀
      _ = a e₀ k₀ * 1 := (mul_one _).symm
      _ ≤ a e₀ k₀ * (psiFunc (k₀ + 1) (G.userWeights S e₀) / ((k₀ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hdiv_ge hpos₀.le
      _ = (a e₀ k₀ / ((k₀ : ℝ) + 1)) * psiFunc (k₀ + 1) (G.userWeights S e₀) := by ring
  have hk_sum : (a e₀ k₀ / ((k₀ : ℝ) + 1)) * psiFunc (k₀ + 1) (G.userWeights S e₀) ≤
      ∑ k ∈ Finset.range (d + 1),
        (a e₀ k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S e₀) :=
    Finset.single_le_sum
      (f := fun k ↦ (a e₀ k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S e₀))
      (fun k hk ↦ mul_nonneg (div_nonneg (hL.coeff_nonneg e₀ hk) (Nat.cast_add_one_pos k).le)
        (psiFunc_nonneg (k + 1) (G.userWeights_nonneg hw.weight_nonneg S e₀))) hk₀
  have he_sum :
      (∑ k ∈ Finset.range (d + 1),
        (a e₀ k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S e₀)) ≤
      psiPotential G d a S := by
    rw [psiPotential_apply]
    exact Finset.single_le_sum
      (fun e _ ↦ Finset.sum_nonneg fun k hk ↦
        mul_nonneg (div_nonneg (hL.coeff_nonneg e hk) (Nat.cast_add_one_pos k).le)
          (psiFunc_nonneg (k + 1) (G.userWeights_nonneg hw.weight_nonneg S e)))
      (Finset.mem_univ e₀)
  linarith

/-- Lower bound `minPosCoeff d a ≤ minPsiPotential G d a` over feasible profiles. -/
theorem minPosCoeff_le_minPsiPotential [Fintype ι] [Nonempty ι] [Fintype E]
    {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A) :
    minPosCoeff d a ≤ minPsiPotential G d a := by
  obtain ⟨S, hmem, heq⟩ := exists_eq_minPsiPotential hS d a
  exact heq ▸ minPosCoeff_le_psiPotential hS hw hL hmem

/-- Normalized two-sided potential bounds $1 \le \hat{\Phi}(S) \le \hat{C}(S)$ when
`1 ≤ minPosCoeff d a`. -/
theorem psiPotential_bounds_of_one_le_minPosCoeff [Fintype ι] [Nonempty ι] [Fintype E]
    {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (hnorm : 1 ≤ minPosCoeff d a) {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies) :
    1 ≤ psiPotential G d a S ∧ psiPotential G d a S ≤ psiSocialCost G d a S :=
  ⟨hnorm.trans (minPosCoeff_le_psiPotential hS hw hL hmem),
    psiPotential_le_psiSocialCost hw hL S⟩

/-- Parametric upper bound
$N \cdot \hat{c}_{\max} \le N^{d+1} W^{d+1} E (d+1)! a_{\max}$ on $\hat{\Psi}$-game player costs. -/
theorem card_mul_maxPsiPlayerCost_le_param_bound [Fintype ι] [Nonempty ι] [Fintype E]
    [Nonempty E] {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A) :
    (Fintype.card ι : ℝ) * maxPsiPlayerCost G d a ≤
      (Fintype.card ι : ℝ) ^ (d + 1) * W ^ (d + 1) * (Fintype.card E : ℝ) *
        (Nat.factorial (d + 1) : ℝ) * maxCoeff d a := by
  have hN_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hNW_ge : 1 ≤ (Fintype.card ι : ℝ) * W := by nlinarith [hw.one_le_upper]
  have hmax_le : maxPsiPlayerCost G d a ≤
      (Fintype.card ι : ℝ) ^ d * W ^ (d + 1) * (Fintype.card E : ℝ) *
        (Nat.factorial (d + 1) : ℝ) * maxCoeff d a := by
    obtain ⟨S₀, hS₀⟩ := hS.profiles_nonempty
    obtain ⟨u₀⟩ := ‹Nonempty ι›
    rw [maxPsiPlayerCost_def]
    refine csSup_le ⟨psiPlayerCost G d a u₀ S₀, S₀, hS₀, u₀, rfl⟩ ?_
    rintro x ⟨S, hmem, u, rfl⟩
    have hload_le : ∀ e : E, G.load S e ≤ (Fintype.card ι : ℝ) * W := by
      intro e
      calc
        G.load S e ≤ ∑ v : ι, G.weight v := G.load_le_sum_weight hw.weight_nonneg S e
        _ ≤ ∑ _v : ι, W := Finset.sum_le_sum fun v _ ↦ hw.weight_le v
        _ = (Fintype.card ι : ℝ) * W := by simp
    have hedge_le : ∀ e : E, psiResourceCost G d a S e ≤
        (Nat.factorial (d + 1) : ℝ) * ((Fintype.card ι : ℝ) ^ d * W ^ d) * maxCoeff d a := by
      intro e
      rw [psiResourceCost_apply]
      calc
        ∑ k ∈ Finset.range (d + 1), a e k * psiFunc k (G.userWeights S e)
            ≤ ∑ _k ∈ Finset.range (d + 1),
                maxCoeff d a * ((Nat.factorial d : ℝ) * ((Fintype.card ι : ℝ) * W) ^ d) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hpsi_le : psiFunc k (G.userWeights S e) ≤
                  (Nat.factorial d : ℝ) * ((Fintype.card ι : ℝ) * W) ^ d := by
                have h1 := psiFunc_le_factorial_mul_sum_pow k
                  (G.userWeights_nonneg hw.weight_nonneg S e)
                rw [← G.load_def] at h1
                have hfac : (Nat.factorial k : ℝ) ≤ (Nat.factorial d : ℝ) := by
                  exact_mod_cast Nat.factorial_le hkd
                have hpow1 : G.load S e ^ k ≤ ((Fintype.card ι : ℝ) * W) ^ k :=
                  pow_le_pow_left₀ (G.load_nonneg hw.weight_nonneg S e) (hload_le e) k
                have hpow2 : ((Fintype.card ι : ℝ) * W) ^ k ≤ ((Fintype.card ι : ℝ) * W) ^ d :=
                  pow_le_pow_right₀ hNW_ge hkd
                calc
                  psiFunc k (G.userWeights S e) ≤ (Nat.factorial k : ℝ) * G.load S e ^ k := h1
                  _ ≤ (Nat.factorial d : ℝ) * ((Fintype.card ι : ℝ) * W) ^ d :=
                      mul_le_mul hfac (hpow1.trans hpow2)
                        (pow_nonneg (G.load_nonneg hw.weight_nonneg S e) k) (Nat.cast_nonneg _)
              exact mul_le_mul (le_maxCoeff d a e hk) hpsi_le
                (psiFunc_nonneg k (G.userWeights_nonneg hw.weight_nonneg S e))
                (maxCoeff_pos hL).le
        _ = (Nat.factorial (d + 1) : ℝ) * ((Fintype.card ι : ℝ) ^ d * W ^ d) * maxCoeff d a := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.factorial_succ,
                Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
              ring
    have hcard_le : ((S u).card : ℝ) ≤ (Fintype.card E : ℝ) := by
      exact_mod_cast Finset.card_le_univ (S u)
    have hB_nn : 0 ≤ (Nat.factorial (d + 1) : ℝ) * ((Fintype.card ι : ℝ) ^ d * W ^ d) *
        maxCoeff d a := by
      have hW_nn : 0 ≤ W := zero_le_one.trans hw.one_le_upper
      exact mul_nonneg (by positivity) (maxCoeff_pos hL).le
    rw [psiPlayerCost_apply]
    calc
      G.weight u * ∑ e ∈ S u, psiResourceCost G d a S e
          ≤ W * ∑ _e ∈ S u,
              ((Nat.factorial (d + 1) : ℝ) * ((Fintype.card ι : ℝ) ^ d * W ^ d) *
                maxCoeff d a) :=
            mul_le_mul (hw.weight_le u) (Finset.sum_le_sum fun e _ ↦ hedge_le e)
              (Finset.sum_nonneg fun e _ ↦ psiResourceCost_nonneg hw hL S e)
              (zero_le_one.trans hw.one_le_upper)
      _ = W * (((S u).card : ℝ) *
            ((Nat.factorial (d + 1) : ℝ) * ((Fintype.card ι : ℝ) ^ d * W ^ d) *
              maxCoeff d a)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ W * ((Fintype.card E : ℝ) *
            ((Nat.factorial (d + 1) : ℝ) * ((Fintype.card ι : ℝ) ^ d * W ^ d) *
              maxCoeff d a)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hB_nn)
              (zero_le_one.trans hw.one_le_upper)
      _ = (Fintype.card ι : ℝ) ^ d * W ^ (d + 1) * (Fintype.card E : ℝ) *
            (Nat.factorial (d + 1) : ℝ) * maxCoeff d a := by
            rw [pow_succ]
            ring
  calc
    (Fintype.card ι : ℝ) * maxPsiPlayerCost G d a
        ≤ (Fintype.card ι : ℝ) *
            ((Fintype.card ι : ℝ) ^ d * W ^ (d + 1) * (Fintype.card E : ℝ) *
              (Nat.factorial (d + 1) : ℝ) * maxCoeff d a) :=
          mul_le_mul_of_nonneg_left hmax_le (Nat.cast_nonneg _)
    _ = (Fintype.card ι : ℝ) ^ (d + 1) * W ^ (d + 1) * (Fintype.card E : ℝ) *
          (Nat.factorial (d + 1) : ℝ) * maxCoeff d a := by
          rw [pow_succ']
          ring

end PsiGameResults

end Papers.arxiv_2208_11309

end
