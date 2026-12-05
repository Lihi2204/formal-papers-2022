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

public import Papers.arxiv_2208_11309.PsiConvergence
public import Papers.arxiv_2208_11309.RefinedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples and Intended-Domain Non-Vacuity

Concrete weighted congestion games verifying the three statement discrepancies in Ren, Wu, Xu, and
Yang (`arXiv:2208.11309v1`), together with strictly weighted quadratic ($d = 2$) symmetric and
heterogeneous congestion games instantiating all main theorems with positive stopping times.

## Source Correspondence

- `unnormalizedPsiGame`, `unnormalizedPsiCoeff`, `unnormalizedPsiGame_conditions`,
  `psiPotential_unnormalizedPsiGame_split`, `psiPotential_unnormalizedPsiGame_split_lt_one`,
  `maxPsiPlayerCost_unnormalizedPsiGame_le`,
  `log_card_mul_maxPsiPlayerCost_unnormalizedPsiGame_neg`,
  `log_card_mul_maxPlayerCost_unnormalizedPsiGame_neg` — Lemma 4, Theorems 3–6.
- `unscaledApproxGame`, `unscaledApproxCoeff`, `unscaledApproxGame_conditions`,
  `isRefinedOptimalMove_unscaledApproxGame_iff`, `approxPotential_sub_unscaledApproxGame`,
  `playerCost_sub_approxRatio_unscaledApproxGame`,
  `approxPotential_sub_lt_playerCost_sub_unscaledApproxGame`,
  `not_isApproxCostPotentialOn_approxPotential_unscaledApproxGame` — Definition 3, Eq. (2.8),
  Eq. (3.11), and Lemma 8.
- `lemma9TypoGame`, `lemma9TypoCoeff`, `lemma9TypoGame_conditions`,
  `isRefinedOptimalMove_lemma9TypoGame_iff`, `refinedRuntime_lemma9TypoGame_pos`,
  `playerCost_sub_lt_psiPlayerCost_lemma9TypoGame`,
  `approxPotential_sub_lt_psiPlayerCost_lemma9TypoGame`,
  `scaledApproxPotential_sub_lt_psiPlayerCost_lemma9TypoGame` — Lemma 9 (line 1012) vs.
  Appendix A.4 (line 1360) and Theorem 6.
- `quadraticGameCoeff`, `quadraticSymGame`, `quadraticHeteroGame`, `quadraticSymGame_conditions`,
  `quadraticHeteroGame_conditions`, `quadraticSymGame_runtimes_pos`,
  `quadraticHeteroGame_runtimes_pos`, `quadraticGames_exists_psi_and_factorial_equilibria`,
  `quadraticSymGame_psiDynamic_convergence`, `quadraticHeteroGame_psiDynamic_convergence`,
  `quadraticSymGame_refinedDynamic_convergence`, `quadraticHeteroGame_refinedDynamic_convergence` —
  intended-domain joint non-vacuity for Theorems 1–6.

## Axioms & Assumptions

All declarations in this module are defined and proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_11309

open GameTheory

/-! ### Internal Evaluation and Stopping-Time Helpers -/

private lemma fin2_load_eq {E : Type*} [DecidableEq E] (G : WeightedCongestionGame (Fin 2) E)
    (S : Fin 2 → Finset E) (e : E) :
    G.load S e = (if e ∈ S 0 then G.weight 0 else 0) + (if e ∈ S 1 then G.weight 1 else 0) := by
  rw [G.load_eq_sum_users,
    show ∑ u ∈ G.users S e, G.weight u = ∑ u : Fin 2, if e ∈ S u then G.weight u else 0 by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl,
    Fin.sum_univ_two]

private lemma fin2_userWeights_singleton {E : Type*} (G : WeightedCongestionGame (Fin 2) E)
    {S : Fin 2 → Finset E} {e : E} {u : Fin 2} (hu : ∀ v, e ∈ S v ↔ v = u) :
    G.userWeights S e = {G.weight u} := by
  have husers : G.users S e = {u} := by ext v; simp [hu v]
  rw [G.userWeights_def, husers]; rfl

private lemma nonemptyStrategies_of_sym_fin2 {G : WeightedCongestionGame (Fin 2) (Fin 2)}
    (hs : G.strategies = fun _ ↦ {{0}, {1}}) : NonemptyStrategies G := by
  rw [nonemptyStrategies_iff, hs]; refine ⟨fun _ ↦ ⟨{0}, by simp⟩, fun _ s hmem ↦ ?_⟩
  rcases (by simpa using hmem : s = {0} ∨ s = {1}) with rfl | rfl <;> simp

private lemma weight_one_two_props {E : Type*} {G : WeightedCongestionGame (Fin 2) E}
    (hw : G.weight = ![1, 2]) : WeightCondition G 2 ∧ ¬ G.IsUnweighted := by
  refine ⟨weightCondition_iff.mpr ⟨by norm_num, fun u ↦ by fin_cases u <;> norm_num [hw]⟩, ?_⟩
  rw [WeightedCongestionGame.isUnweighted_iff]; intro h; have h01 := h 0 1; norm_num [hw] at h01

private lemma minPosCoeff_eq_of_witness {ι E : Type*} [Finite E] [Nonempty E]
    {G : WeightedCongestionGame ι E} {d : ℕ} {a : E → ℕ → ℝ} {A c : ℝ}
    (hL : LatencyCondition G d a A) {e₀ : E} {k₀ : ℕ} (hk₀ : k₀ ∈ Finset.range (d + 1))
    (hc_pos : 0 < c) (heq₀ : a e₀ k₀ = c)
    (hle : ∀ e : E, ∀ k ∈ Finset.range (d + 1), 0 < a e k → c ≤ a e k) : minPosCoeff d a = c := by
  refine le_antisymm (heq₀ ▸ minPosCoeff_le_of_pos d a hk₀ (heq₀ ▸ hc_pos)) ?_
  obtain ⟨e, k, hk, hmin, hpos⟩ := exists_eq_minPosCoeff hL; exact hmin ▸ hle e k hk hpos

private lemma latencyCondition_of_zero_one {ι E : Type*} {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} (hd : 1 ≤ d) (hzo : ∀ e k, a e k = 0 ∨ a e k = 1)
    (hlat : ∀ e x, 0 ≤ x → G.latency e x = ∑ k ∈ Finset.range (d + 1), a e k * x ^ k)
    (hsum : ∀ e, 0 < ∑ k ∈ Finset.range (d + 1), a e k) : LatencyCondition G d a 1 := by
  rw [latencyCondition_iff]
  refine ⟨hd, zero_lt_one, hlat, fun e k _ ↦ by rcases hzo e k with h | h <;> linarith, hsum, ?_⟩
  intro e e' k _ k' _ hpos
  rw [show a e k = 1 from by rcases hzo e k with h | h <;> linarith, div_one]
  rcases hzo e' k' with h | h <;> linarith

private lemma isRefinedOptimalMove_fin2_iff {E : Type*} {G : WeightedCongestionGame (Fin 2) E}
    {W ε : ℝ} {d : ℕ} {S₀ : Fin 2 → Finset E} {s₁ : Finset E}
    (hstrat0 : G.strategies 0 = {S₀ 0, s₁})
    (hlt0 : G.playerCost 0 (Function.update S₀ 0 s₁) < G.playerCost 0 S₀)
    (hm0 : (approxRatio W d / (1 - ε)) * G.playerCost 0 (Function.update S₀ 0 s₁) <
      G.playerCost 0 S₀)
    (hno1 : ∀ s' ∈ G.strategies 1,
      G.playerCost 1 S₀ ≤ (approxRatio W d / (1 - ε)) * G.playerCost 1 (Function.update S₀ 1 s'))
    (u_t : Fin 2) (s_star : Finset E) :
    (u_t = 0 ∧ s_star = s₁) ↔ IsRefinedOptimalMove G W d ε S₀ u_t s_star := by
  have hbr0 : IsCostBestResponseOn G.strategies G.playerCost 0 S₀ s₁ := by
    rw [isCostBestResponseOn_iff, hstrat0]; refine ⟨by simp, fun z hz ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hz with rfl | hz1
    exacts [(Function.update_eq_self 0 S₀).symm ▸ hlt0.le, Set.mem_singleton_iff.mp hz1 ▸ le_rfl]
  have huniq0 (s' : Finset E) (hbr : IsCostBestResponseOn G.strategies G.playerCost 0 S₀ s') :
      s' = s₁ := by
    rcases Set.mem_insert_iff.mp (hstrat0 ▸ hbr.mem) with rfl | hs1
    · have hle := hbr.le (hstrat0 ▸ by simp : s₁ ∈ G.strategies 0)
      rw [Function.update_eq_self] at hle; linarith
    · exact Set.mem_singleton_iff.mp hs1
  refine ⟨?_, fun hopt ↦ ?_⟩
  · rintro ⟨rfl, rfl⟩; rw [isRefinedOptimalMove_iff]
    refine ⟨hbr0, isApproxCostMoveOn_iff.mpr ⟨hstrat0 ▸ by simp, hm0⟩, fun u s' hbr hmove ↦ ?_⟩
    rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl
    · rw [huniq0 s' hbr]
    · obtain ⟨hs', _⟩ := isApproxCostMoveOn_iff.mp hmove; linarith [hno1 s' hs']
  · obtain ⟨hbr, hmove, -⟩ := isRefinedOptimalMove_iff.mp hopt
    rcases Fin.exists_fin_two.mp ⟨u_t, rfl⟩ with rfl | rfl
    · exact ⟨rfl, huniq0 s_star hbr⟩
    · obtain ⟨hs', _⟩ := isApproxCostMoveOn_iff.mp hmove; linarith [hno1 s_star hs']

private lemma psiRuntime_pos_of_move {ι E : Type*} [Fintype ι] [DecidableEq ι] [Finite E]
    [Nonempty E] {G : WeightedCongestionGame ι E} {W A ε : ℝ} {d : ℕ} {a : E → ℕ → ℝ}
    (hS : NonemptyStrategies G) (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (hε : ε ∈ Set.Ioo 0 1) {S₀ : ι → Finset E} (hS₀ : S₀ ∈ Set.pi Set.univ G.strategies)
    {u : ι} {s' : Finset E}
    (hm : IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u S₀ s') :
    0 < psiRuntime G d a ε S₀ := by
  cases nonempty_fintype E
  by_contra! hle; have heq := (psiRuntime_le_direct_bound hS hw hL hε hS₀).1
  rw [Nat.eq_zero_of_le_zero hle, psiDynamicSeq_zero] at heq; exact not_lt_of_ge (heq.le hm.mem)
    hm.lt

private lemma refinedRuntime_pos_of_move {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Finite E] {G : WeightedCongestionGame ι E} {W A ε : ℝ} {d : ℕ} {a : E → ℕ → ℝ}
    (hS : NonemptyStrategies G) (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (hε0 : 0 < ε) (hε1 : ε < 1) {S₀ : ι → Finset E} (hS₀ : S₀ ∈ Set.pi Set.univ G.strategies)
    {u : ι} {s' : Finset E}
    (hm : IsApproxCostMoveOn G.strategies G.playerCost (approxRatio W d / (1 - ε)) u S₀ s') :
    0 < refinedRuntime G W d ε S₀ := by
  by_contra! hle
  have heq := ((refinedRuntime_equilibrium_and_linear_bound hS hw hL hε0 hε1).1 S₀ hS₀).1
  rw [Nat.eq_zero_of_le_zero hle, refinedDynamicSeq_zero] at heq
  exact not_lt_of_ge (heq.le hm.mem) hm.lt

/-! ### Section 1: Coefficient-Scale Normalization Counterexample (`unnormalizedPsiGame`) -/

/-- Two-player, two-resource game with `![1, 2]` weights, `{{0}, {1}}`, and `(1 / 16) * x`. -/
noncomputable def unnormalizedPsiGame : WeightedCongestionGame (Fin 2) (Fin 2) :=
  { strategies := fun _ ↦ {{0}, {1}}, weight := ![1, 2], latency := fun _ x ↦ (1 / 16) * x }

/-- Degree-`1` polynomial latency coefficients `1 / 16` at degree `1` and `0` elsewhere. -/
noncomputable def unnormalizedPsiCoeff : Fin 2 → ℕ → ℝ := fun _ k ↦ if k = 1 then 1 / 16 else 0

/-- Model, symmetry, strict-weightedness, and `minPosCoeff = 1 / 16` on `unnormalizedPsiGame`. -/
theorem unnormalizedPsiGame_conditions :
    NonemptyStrategies unnormalizedPsiGame ∧ WeightCondition unnormalizedPsiGame 2 ∧
      LatencyCondition unnormalizedPsiGame 1 unnormalizedPsiCoeff 1 ∧
      minPosCoeff 1 unnormalizedPsiCoeff = 1 / 16 ∧
      (∀ u v : Fin 2, unnormalizedPsiGame.strategies u = unnormalizedPsiGame.strategies v) ∧
      ¬ unnormalizedPsiGame.IsUnweighted := by
  have hL : LatencyCondition unnormalizedPsiGame 1 unnormalizedPsiCoeff 1 := by
    rw [latencyCondition_iff]
    refine ⟨le_rfl, zero_lt_one, fun e x _ ↦ by simp [unnormalizedPsiGame, unnormalizedPsiCoeff],
      fun e k _ ↦ by by_cases hk : k = 1 <;> norm_num [unnormalizedPsiCoeff, hk],
      fun e ↦ by simp [unnormalizedPsiCoeff], fun e e' k _ k' _ hpos ↦ ?_⟩
    have hk1 : k = 1 := by by_contra hk; norm_num [unnormalizedPsiCoeff, hk] at hpos
    by_cases hk' : k' = 1 <;> norm_num [unnormalizedPsiCoeff, hk1, hk']
  exact ⟨nonemptyStrategies_of_sym_fin2 rfl, (weight_one_two_props rfl).1, hL,
    minPosCoeff_eq_of_witness hL (e₀ := 0) (k₀ := 1) (by decide) (by norm_num)
      (by norm_num [unnormalizedPsiCoeff]) fun e k _ hpos ↦ by
        by_cases hk : k = 1 <;>
          [norm_num [unnormalizedPsiCoeff, hk]; norm_num [unnormalizedPsiCoeff, hk] at hpos],
    fun _ _ ↦ rfl, (weight_one_two_props rfl).2⟩

/-- At `![{0}, {1}]`, `psiPotential` on `unnormalizedPsiGame` equals `5 / 16`. -/
theorem psiPotential_unnormalizedPsiGame_split :
    psiPotential unnormalizedPsiGame 1 unnormalizedPsiCoeff ![{0}, {1}] = 5 / 16 := by
  rw [psiPotential_apply, Fin.sum_univ_two, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one,
    fin2_userWeights_singleton unnormalizedPsiGame (S := ![{0}, {1}]) (e := 0) (u := 0)
      fun v ↦ by fin_cases v <;> decide,
    fin2_userWeights_singleton unnormalizedPsiGame (S := ![{0}, {1}]) (e := 1) (u := 1)
      fun v ↦ by fin_cases v <;> decide]
  dsimp [unnormalizedPsiGame]; rw [psiFunc_singleton, psiFunc_singleton]
  norm_num [unnormalizedPsiCoeff, Nat.factorial]

/-- Without `1 ≤ minPosCoeff d a`, `psiPotential` on `![{0}, {1}]` is strictly less than `1`. -/
theorem psiPotential_unnormalizedPsiGame_split_lt_one :
    psiPotential unnormalizedPsiGame 1 unnormalizedPsiCoeff ![{0}, {1}] < 1 := by
  rw [psiPotential_unnormalizedPsiGame_split]; norm_num

/-- The maximum $\hat{\Psi}$-game player cost on `unnormalizedPsiGame` is at most `3 / 8`. -/
theorem maxPsiPlayerCost_unnormalizedPsiGame_le :
    maxPsiPlayerCost unnormalizedPsiGame 1 unnormalizedPsiCoeff ≤ 3 / 8 := by
  obtain ⟨hS, hw, hL, -, -, -⟩ := unnormalizedPsiGame_conditions
  obtain ⟨S₀, hS₀⟩ := hS.profiles_nonempty; rw [maxPsiPlayerCost_def]
  refine csSup_le ⟨_, S₀, hS₀, 0, rfl⟩ fun x ⟨S, hmem, u, hx⟩ ↦ ?_
  rw [hx, psiPlayerCost_eq_playerCost_of_deg_one hw hL]
  obtain ⟨e, he⟩ : ∃ e : Fin 2, S u = {e} := by
    rcases (by simpa [unnormalizedPsiGame] using hmem u trivial : S u = {0} ∨ S u = {1}) with
      h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  have hl : unnormalizedPsiGame.load S e ≤ 3 :=
    (unnormalizedPsiGame.load_le_sum_weight hw.weight_nonneg S e).trans
      (by rw [Fin.sum_univ_two]; norm_num [unnormalizedPsiGame])
  have := unnormalizedPsiGame.load_nonneg hw.weight_nonneg S e
  have := hw.weight_le u; have := hw.weight_nonneg u
  rw [WeightedCongestionGame.playerCost_apply, he, Finset.sum_singleton]
  change unnormalizedPsiGame.weight u * ((1 / 16) * unnormalizedPsiGame.load S e) ≤ 3 / 8; nlinarith

/-- On `unnormalizedPsiGame`, `Real.log (N * maxPsiPlayerCost)` is strictly negative. -/
theorem log_card_mul_maxPsiPlayerCost_unnormalizedPsiGame_neg :
    Real.log ((Fintype.card (Fin 2) : ℝ) *
      maxPsiPlayerCost unnormalizedPsiGame 1 unnormalizedPsiCoeff) < 0 := by
  obtain ⟨hS, hw, hL, -, -, -⟩ := unnormalizedPsiGame_conditions
  obtain ⟨S₀, hS₀⟩ := hS.profiles_nonempty
  have : 0 < maxPsiPlayerCost unnormalizedPsiGame 1 unnormalizedPsiCoeff :=
    (minPosCoeff_pos hL).trans_le
      ((minPosCoeff_le_psiPlayerCost hS hw hL 0 hS₀).trans (le_maxPsiPlayerCost hS₀ 0))
  exact Real.log_neg (by norm_num; linarith)
    (by norm_num; linarith [maxPsiPlayerCost_unnormalizedPsiGame_le])

/-- On `unnormalizedPsiGame`, `Real.log (N * maxPlayerCost)` is also strictly negative. -/
theorem log_card_mul_maxPlayerCost_unnormalizedPsiGame_neg :
    Real.log ((Fintype.card (Fin 2) : ℝ) * maxPlayerCost unnormalizedPsiGame) < 0 := by
  obtain ⟨hS, hw, hL, -, -, -⟩ := unnormalizedPsiGame_conditions
  have heq : maxPlayerCost unnormalizedPsiGame =
      maxPsiPlayerCost unnormalizedPsiGame 1 unnormalizedPsiCoeff := by
    rw [maxPlayerCost_def, maxPsiPlayerCost_def]
    congr 1; ext x
    refine exists_congr fun S ↦ and_congr_right fun _ ↦ exists_congr fun u ↦ ?_
    rw [psiPlayerCost_eq_playerCost_of_deg_one hw hL u S]
  rw [heq]
  exact log_card_mul_maxPsiPlayerCost_unnormalizedPsiGame_neg

/-! ### Section 2: Unscaled Approximate Potential Counterexample (`unscaledApproxGame`) -/

/-- Two-player game with weights `![2, 1]`, `{{0}, {1}}`, latency `x` on `0` and `1` on `1`. -/
def unscaledApproxGame : WeightedCongestionGame (Fin 2) (Fin 2) :=
  { strategies := fun _ ↦ {{0}, {1}}, weight := ![2, 1]
    latency := fun e x ↦ if e = 0 then x else 1 }

/-- Degree-`1` polynomial latency coefficients `a 0 1 = 1`, `a 1 0 = 1`, and `0` elsewhere. -/
def unscaledApproxCoeff : Fin 2 → ℕ → ℝ :=
  fun e k ↦ if e = 0 then (if k = 1 then 1 else 0) else (if k = 0 then 1 else 0)

private lemma unscaledApproxCoeff_zo (e : Fin 2) (k : ℕ) :
    unscaledApproxCoeff e k = 0 ∨ unscaledApproxCoeff e k = 1 := by
  dsimp [unscaledApproxCoeff]; split_ifs <;> simp

/-- Joint model, symmetry, strict-weightedness, and `minPosCoeff = 1` on `unscaledApproxGame`. -/
theorem unscaledApproxGame_conditions :
    NonemptyStrategies unscaledApproxGame ∧ WeightCondition unscaledApproxGame 2 ∧
      LatencyCondition unscaledApproxGame 1 unscaledApproxCoeff 1 ∧
      minPosCoeff 1 unscaledApproxCoeff = 1 ∧
      (∀ u v : Fin 2, unscaledApproxGame.strategies u = unscaledApproxGame.strategies v) ∧
      ¬ unscaledApproxGame.IsUnweighted := by
  have hL : LatencyCondition unscaledApproxGame 1 unscaledApproxCoeff 1 :=
    latencyCondition_of_zero_one le_rfl unscaledApproxCoeff_zo
      (fun e _ _ ↦ by fin_cases e <;> simp [unscaledApproxGame, unscaledApproxCoeff])
      (fun e ↦ by fin_cases e <;> simp [unscaledApproxCoeff])
  have hmin : minPosCoeff 1 unscaledApproxCoeff = 1 :=
    minPosCoeff_eq_of_witness hL (e₀ := 0) (k₀ := 1) (by decide) zero_lt_one
      (by norm_num [unscaledApproxCoeff]) fun e k _ _ ↦ by
        rcases unscaledApproxCoeff_zo e k with h | h <;> linarith
  refine ⟨nonemptyStrategies_of_sym_fin2 rfl,
    weightCondition_iff.mpr ⟨by norm_num, fun u ↦ by fin_cases u <;> norm_num [unscaledApproxGame]⟩,
    hL, hmin, fun _ _ ↦ rfl, ?_⟩
  rw [WeightedCongestionGame.isUnweighted_iff]; intro h
  have h01 := h 0 1; norm_num [unscaledApproxGame] at h01

private lemma playerCost_unscaledApproxGame_0 :
    unscaledApproxGame.playerCost 0 ![{0}, {1}] = 4 ∧
      unscaledApproxGame.playerCost 0 (Function.update ![{0}, {1}] 0 {1}) = 2 := by
  refine ⟨?_, ?_⟩ <;> rw [WeightedCongestionGame.playerCost_apply]
  · simp only [Matrix.cons_val_zero, Finset.sum_singleton, fin2_load_eq]
    norm_num [unscaledApproxGame]
  · rw [Function.update_self, Finset.sum_singleton, fin2_load_eq]; norm_num [unscaledApproxGame]

/-- From `![{0}, {1}]` at `W = 2`, `d = 1`, `ε = 1 / 5`, `(0, {1})` is the unique optimal move. -/
theorem isRefinedOptimalMove_unscaledApproxGame_iff (u_t : Fin 2) (s_star : Finset (Fin 2)) :
    (u_t = 0 ∧ s_star = {1}) ↔
      IsRefinedOptimalMove unscaledApproxGame 2 1 (1 / 5) ![{0}, {1}] u_t s_star := by
  obtain ⟨hc0, hc0'⟩ := playerCost_unscaledApproxGame_0
  have hρ : approxRatio 2 1 = 4 / 3 := by rw [approxRatio_def]; norm_num
  refine isRefinedOptimalMove_fin2_iff rfl (by linarith) (by rw [hρ, hc0, hc0']; norm_num) ?_
    u_t s_star
  intro s' hs'
  have hc1 : unscaledApproxGame.playerCost 1 ![{0}, {1}] = 1 := by
    rw [WeightedCongestionGame.playerCost_apply]; simp only [Matrix.cons_val_one,
      Matrix.cons_val_zero, Finset.sum_singleton, fin2_load_eq]; norm_num [unscaledApproxGame]
  rw [hc1, hρ]
  rcases (by simpa [unscaledApproxGame] using hs' : s' = {0} ∨ s' = {1}) with rfl | rfl
  · rw [WeightedCongestionGame.playerCost_apply, Function.update_self, Finset.sum_singleton,
      fin2_load_eq]; norm_num [unscaledApproxGame]
  · rw [show Function.update (![{0}, {1}] : Fin 2 → Finset (Fin 2)) 1 {1} = ![{0}, {1}] by
      ext v; fin_cases v <;> rfl, hc1]; norm_num

/-- Along `(0, {1})` from `![{0}, {1}]` on `unscaledApproxGame`, `approxPotential` drops by `1`. -/
theorem approxPotential_sub_unscaledApproxGame :
    approxPotential unscaledApproxGame 1 unscaledApproxCoeff ![{0}, {1}] -
      approxPotential unscaledApproxGame 1 unscaledApproxCoeff
        (Function.update ![{0}, {1}] 0 {1}) = 1 := by
  rw [approxPotential_apply, approxPotential_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [approxEdgePotential_apply, show Finset.Icc 1 1 = {1} by decide,
    Finset.sum_singleton, fin2_load_eq]; norm_num [unscaledApproxGame, unscaledApproxCoeff]

/-- On `unscaledApproxGame` along `(0, {1})`, the scaled cost decrement equals `4 / 3`. -/
theorem playerCost_sub_approxRatio_unscaledApproxGame :
    unscaledApproxGame.playerCost 0 ![{0}, {1}] -
      approxRatio 2 1 *
        unscaledApproxGame.playerCost 0 (Function.update ![{0}, {1}] 0 {1}) = 4 / 3 := by
  rw [playerCost_unscaledApproxGame_0.1, playerCost_unscaledApproxGame_0.2, approxRatio_def]
  norm_num

/-- Unscaled `approxPotential` drops strictly less than the scaled cost reduction here. -/
theorem approxPotential_sub_lt_playerCost_sub_unscaledApproxGame :
    approxPotential unscaledApproxGame 1 unscaledApproxCoeff ![{0}, {1}] -
      approxPotential unscaledApproxGame 1 unscaledApproxCoeff
        (Function.update ![{0}, {1}] 0 {1}) <
    unscaledApproxGame.playerCost 0 ![{0}, {1}] -
      approxRatio 2 1 * unscaledApproxGame.playerCost 0 (Function.update ![{0}, {1}] 0 {1}) := by
  rw [approxPotential_sub_unscaledApproxGame, playerCost_sub_approxRatio_unscaledApproxGame]
  norm_num

/-- `approxPotential` is not an `approxRatio 2 1` approximate potential on `unscaledApproxGame`. -/
theorem not_isApproxCostPotentialOn_approxPotential_unscaledApproxGame :
    ¬ IsApproxCostPotentialOn unscaledApproxGame.strategies unscaledApproxGame.playerCost
      (approxRatio 2 1) (approxPotential unscaledApproxGame 1 unscaledApproxCoeff) := by
  rw [isApproxCostPotentialOn_iff]; intro hpot
  linarith [hpot ![{0}, {1}] (fun u _ ↦ by fin_cases u <;> simp [unscaledApproxGame]) 0 {1}
    (by simp [unscaledApproxGame]), approxPotential_sub_lt_playerCost_sub_unscaledApproxGame]

/-! ### Section 3: Heterogeneous Cost-Comparison Counterexample (`lemma9TypoGame`) -/

/-- Two-player, five-resource game with `![1, 2]` weights, `x ^ 12` on `0`, and `1` on `1..4`. -/
def lemma9TypoGame : WeightedCongestionGame (Fin 2) (Fin 5) :=
  { strategies := fun u ↦ if u = 0 then {{1, 2, 3, 4}, {1}} else {{0}}
    weight := ![1, 2], latency := fun e x ↦ if e = 0 then x ^ 12 else 1 }

/-- Degree-`12` polynomial latency coefficients `a 0 12 = 1`, `a e 0 = 1` (`e ≠ 0`), else `0`. -/
def lemma9TypoCoeff : Fin 5 → ℕ → ℝ :=
  fun e k ↦ if e = 0 then (if k = 12 then 1 else 0) else (if k = 0 then 1 else 0)

private lemma lemma9TypoCoeff_zo (e : Fin 5) (k : ℕ) :
    lemma9TypoCoeff e k = 0 ∨ lemma9TypoCoeff e k = 1 := by
  dsimp [lemma9TypoCoeff]; split_ifs <;> simp

/-- Joint model, strict-weightedness, and `minPosCoeff = maxCoeffRatio = 1` on `lemma9TypoGame`. -/
theorem lemma9TypoGame_conditions :
    NonemptyStrategies lemma9TypoGame ∧ WeightCondition lemma9TypoGame 2 ∧
      LatencyCondition lemma9TypoGame 12 lemma9TypoCoeff 1 ∧
      minPosCoeff 12 lemma9TypoCoeff = 1 ∧ maxCoeffRatio 12 lemma9TypoCoeff = 1 ∧
      ¬ lemma9TypoGame.IsUnweighted := by
  have hS : NonemptyStrategies lemma9TypoGame := by
    rw [nonemptyStrategies_iff]
    refine ⟨fun u ↦ by fin_cases u <;> simp [lemma9TypoGame], fun u s hs ↦ ?_⟩; fin_cases u
    · rcases (by simpa [lemma9TypoGame] using hs : s = {1, 2, 3, 4} ∨ s = {1}) with
        rfl | rfl <;> simp
    · rw [show s = {0} by simpa [lemma9TypoGame] using hs]; simp
  have hL : LatencyCondition lemma9TypoGame 12 lemma9TypoCoeff 1 :=
    latencyCondition_of_zero_one (by decide) lemma9TypoCoeff_zo
      (fun e _ _ ↦ by by_cases he : e = 0 <;> simp [lemma9TypoGame, lemma9TypoCoeff, he, ite_mul])
      (fun e ↦ by by_cases he : e = 0 <;> simp [lemma9TypoCoeff, he, Finset.sum_ite_eq'])
  exact ⟨hS, (weight_one_two_props rfl).1, hL,
    minPosCoeff_eq_of_witness hL (e₀ := 0) (k₀ := 12) (by decide) zero_lt_one
      (by norm_num [lemma9TypoCoeff]) fun e k _ _ ↦ by
        rcases lemma9TypoCoeff_zo e k with h | h <;> linarith,
    le_antisymm (maxCoeffRatio_bounds hL).2 (maxCoeffRatio_bounds hL).1,
    (weight_one_two_props rfl).2⟩

private lemma playerCost_lemma9TypoGame_0 :
    lemma9TypoGame.playerCost 0 ![{1, 2, 3, 4}, {0}] = 4 ∧
      lemma9TypoGame.playerCost 0 (Function.update ![{1, 2, 3, 4}, {0}] 0 {1}) = 1 := by
  constructor
  · rw [WeightedCongestionGame.playerCost_apply]; simp only [Matrix.cons_val_zero]
    rw [Finset.sum_congr rfl fun e (he : e ∈ ({1, 2, 3, 4} : Finset (Fin 5))) ↦ show
        lemma9TypoGame.latency e (lemma9TypoGame.load ![{1, 2, 3, 4}, {0}] e) = 1 from by
          have he0 : e ≠ 0 := fun h ↦ by subst h; revert he; decide
          simp [lemma9TypoGame, he0],
      Finset.sum_const, nsmul_eq_mul, show ({1, 2, 3, 4} : Finset (Fin 5)).card = 4 by decide]
    norm_num [lemma9TypoGame]
  · rw [WeightedCongestionGame.playerCost_apply, Function.update_self, Finset.sum_singleton]
    norm_num [lemma9TypoGame]

/-- From `![{1, 2, 3, 4}, {0}]` at `W = 2`, `d = 12`, `ε = 1 / 17`, `(0, {1})` is unique optimal. -/
theorem isRefinedOptimalMove_lemma9TypoGame_iff (u_t : Fin 2) (s_star : Finset (Fin 5)) :
    (u_t = 0 ∧ s_star = {1}) ↔
      IsRefinedOptimalMove lemma9TypoGame 2 12 (1 / 17) ![{1, 2, 3, 4}, {0}] u_t s_star := by
  obtain ⟨-, hw, hL, -, -, -⟩ := lemma9TypoGame_conditions
  have hρ : approxRatio 2 12 = 52 / 17 := by rw [approxRatio_def]; norm_num
  refine isRefinedOptimalMove_fin2_iff rfl (by linarith [playerCost_lemma9TypoGame_0])
    (by rw [hρ, playerCost_lemma9TypoGame_0.1, playerCost_lemma9TypoGame_0.2]; norm_num)
    ?_ u_t s_star
  intro s' hs'; obtain rfl : s' = {0} := by simpa [lemma9TypoGame] using hs'
  have hc1_nn :=
    lemma9TypoGame.playerCost_nonneg hw.weight_nonneg hL.latency_nonneg 1 ![{1, 2, 3, 4}, {0}]
  rw [show Function.update (![{1, 2, 3, 4}, {0}] : Fin 2 → Finset (Fin 5)) 1 {0} =
    ![{1, 2, 3, 4}, {0}] by ext v; fin_cases v <;> rfl, hρ]; linarith

/-- Starting from `![{1, 2, 3, 4}, {0}]` at `ε = 1 / 17`, `refinedRuntime` is strictly positive. -/
theorem refinedRuntime_lemma9TypoGame_pos :
    0 < refinedRuntime lemma9TypoGame 2 12 (1 / 17) ![{1, 2, 3, 4}, {0}] := by
  obtain ⟨hS, hw, hL, -, -, -⟩ := lemma9TypoGame_conditions
  have hS₀ : (![{1, 2, 3, 4}, {0}] : Fin 2 → Finset (Fin 5)) ∈
      Set.pi Set.univ lemma9TypoGame.strategies :=
    fun u _ ↦ by fin_cases u <;> simp [lemma9TypoGame]
  have hm := ((isRefinedOptimalMove_lemma9TypoGame_iff 0 {1}).mp ⟨rfl, rfl⟩)
  exact refinedRuntime_pos_of_move hS hw hL (by norm_num) (by norm_num) hS₀
    (isRefinedOptimalMove_iff.mp hm).2.1

private lemma approxPotential_sub_lemma9TypoGame :
    approxPotential lemma9TypoGame 12 lemma9TypoCoeff ![{1, 2, 3, 4}, {0}] -
      approxPotential lemma9TypoGame 12 lemma9TypoCoeff
        (Function.update ![{1, 2, 3, 4}, {0}] 0 {1}) = 3 := by
  let S₀ : Fin 2 → Finset (Fin 5) := ![{1, 2, 3, 4}, {0}]
  have hedge (e : Fin 5) (he : e ≠ 0) (x : ℝ) : approxEdgePotential 12 lemma9TypoCoeff e x = x := by
    rw [approxEdgePotential_apply, Finset.sum_eq_zero fun k hk ↦ by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [lemma9TypoCoeff, he, hk0]]
    simp [lemma9TypoCoeff, he]
  have hlv (e : Fin 5) (h1 : e ∈ S₀ 0) (h2 : e ∉ ({1} : Finset (Fin 5))) :
      lemma9TypoGame.load (Function.update S₀ 0 {1}) e = lemma9TypoGame.load S₀ e - 1 :=
    lemma9TypoGame.load_update_of_mem_of_notMem h1 h2
  rw [approxPotential_apply, approxPotential_apply, ← Finset.sum_sub_distrib, Fin.sum_univ_five,
    lemma9TypoGame.load_update_of_notMem_of_notMem (S := S₀) (u := 0) (s' := {1}) (e := 0)
      (by decide) (by decide), sub_self,
    hedge 1 (by decide), hedge 1 (by decide), lemma9TypoGame.load_update_of_mem_of_mem (S := S₀)
      (u := 0) (s' := {1}) (e := 1) (by decide) (by decide), sub_self,
    hedge 2 (by decide), hedge 2 (by decide), hlv 2 (by decide) (by decide),
    hedge 3 (by decide), hedge 3 (by decide), hlv 3 (by decide) (by decide),
    hedge 4 (by decide), hedge 4 (by decide), hlv 4 (by decide) (by decide)]; ring

private lemma psiPlayerCost_1_lemma9TypoGame :
    psiPlayerCost lemma9TypoGame 12 lemma9TypoCoeff 1 ![{1, 2, 3, 4}, {0}] =
      ((12 : ℕ).factorial : ℝ) * 2 ^ 13 := by
  have hw0 : lemma9TypoGame.userWeights ![{1, 2, 3, 4}, {0}] 0 = {2} :=
    fin2_userWeights_singleton lemma9TypoGame (S := ![{1, 2, 3, 4}, {0}]) (e := 0) (u := 1)
      fun v ↦ by fin_cases v <;> decide
  rw [psiPlayerCost_apply]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
    Finset.sum_singleton, psiResourceCost_apply]; rw [hw0]
  rw [show ∑ k ∈ Finset.range 13, lemma9TypoCoeff 0 k * psiFunc k {2} = psiFunc 12 {2} by
      simp [lemma9TypoCoeff, ite_mul, Finset.sum_ite_eq'], psiFunc_singleton]
  have hw1 : lemma9TypoGame.weight 1 = 2 := rfl; rw [hw1]; ring

/-- Scaled cost decrement on `lemma9TypoGame` is strictly below `((1/17)/approxVarpi)*hat c_1`. -/
theorem playerCost_sub_lt_psiPlayerCost_lemma9TypoGame :
    lemma9TypoGame.playerCost 0 ![{1, 2, 3, 4}, {0}] -
      approxRatio 2 12 * lemma9TypoGame.playerCost 0 (Function.update ![{1, 2, 3, 4}, {0}] 0 {1}) <
    ((1 / 17) / approxVarpi 2 5 12 1 2) *
      psiPlayerCost lemma9TypoGame 12 lemma9TypoCoeff 1 ![{1, 2, 3, 4}, {0}] := by
  rw [playerCost_lemma9TypoGame_0.1, playerCost_lemma9TypoGame_0.2, approxRatio_def,
    approxVarpi_def, psiPlayerCost_1_lemma9TypoGame]; norm_num [Nat.factorial]

/-- Unscaled `approxPotential` decrement on `lemma9TypoGame` is strictly below `hat c_1` bound. -/
theorem approxPotential_sub_lt_psiPlayerCost_lemma9TypoGame :
    approxPotential lemma9TypoGame 12 lemma9TypoCoeff ![{1, 2, 3, 4}, {0}] -
      approxPotential lemma9TypoGame 12 lemma9TypoCoeff
        (Function.update ![{1, 2, 3, 4}, {0}] 0 {1}) <
    ((1 / 17) / approxVarpi 2 5 12 1 2) *
      psiPlayerCost lemma9TypoGame 12 lemma9TypoCoeff 1 ![{1, 2, 3, 4}, {0}] := by
  rw [approxPotential_sub_lemma9TypoGame, approxVarpi_def, psiPlayerCost_1_lemma9TypoGame]
  norm_num [Nat.factorial]

/-- `scaledApproxPotential` decrement on `lemma9TypoGame` is strictly below the `hat c_1` bound. -/
theorem scaledApproxPotential_sub_lt_psiPlayerCost_lemma9TypoGame :
    scaledApproxPotential lemma9TypoGame 2 12 lemma9TypoCoeff ![{1, 2, 3, 4}, {0}] -
      scaledApproxPotential lemma9TypoGame 2 12 lemma9TypoCoeff
        (Function.update ![{1, 2, 3, 4}, {0}] 0 {1}) <
    ((1 / 17) / approxVarpi 2 5 12 1 2) *
      psiPlayerCost lemma9TypoGame 12 lemma9TypoCoeff 1 ![{1, 2, 3, 4}, {0}] := by
  rw [scaledApproxPotential_apply, scaledApproxPotential_apply, ← mul_sub,
    approxPotential_sub_lemma9TypoGame, approxRatio_def, approxVarpi_def,
    psiPlayerCost_1_lemma9TypoGame]; norm_num [Nat.factorial]

/-! ### Section 4: Intended-Domain Quadratic Joint Non-Vacuity (`d = 2`) -/

/-- Degree-`2` polynomial latency coefficients `a 0 2 = 4`, `a 1 2 = 1`, and `0` for `k ≠ 2`. -/
def quadraticGameCoeff : Fin 2 → ℕ → ℝ := fun e k ↦ if k = 2 then (if e = 0 then 4 else 1) else 0

/-- Symmetric-strategy strictly weighted quadratic congestion game (`d = 2`, `W = 2`, `A = 4`). -/
def quadraticSymGame : WeightedCongestionGame (Fin 2) (Fin 2) :=
  { strategies := fun _ ↦ {{0}, {1}}, weight := ![1, 2]
    latency := fun e x ↦ if e = 0 then 4 * x ^ 2 else x ^ 2 }

/-- Heterogeneous-strategy strictly weighted quadratic game (`d = 2`, `W = 2`, `A = 4`). -/
def quadraticHeteroGame : WeightedCongestionGame (Fin 2) (Fin 2) :=
  { strategies := fun u ↦ if u = 0 then {{0}} else {{0}, {1}}, weight := ![1, 2]
    latency := fun e x ↦ if e = 0 then 4 * x ^ 2 else x ^ 2 }

private lemma latencyCondition_of_quadratic_latency {G : WeightedCongestionGame (Fin 2) (Fin 2)}
    (hlat : G.latency = fun e x ↦ if e = 0 then 4 * x ^ 2 else x ^ 2) :
    LatencyCondition G 2 quadraticGameCoeff 4 := by
  rw [latencyCondition_iff, hlat]
  refine ⟨by decide, by norm_num, fun e x _ ↦ by fin_cases e <;> simp [quadraticGameCoeff],
    fun e k _ ↦ by fin_cases e <;> by_cases hk : k = 2 <;> norm_num [quadraticGameCoeff, hk],
    fun e ↦ by fin_cases e <;> simp [quadraticGameCoeff], fun e e' k _ k' _ hpos ↦ ?_⟩
  have hk2 : k = 2 := by by_contra hk; norm_num [quadraticGameCoeff, hk] at hpos
  have ha_ge : 1 ≤ quadraticGameCoeff e k := by fin_cases e <;> norm_num [quadraticGameCoeff, hk2]
  have ha'_le : quadraticGameCoeff e' k' ≤ 4 := by
    fin_cases e' <;> by_cases hk'' : k' = 2 <;> norm_num [quadraticGameCoeff, hk'']
  exact (div_le_iff₀ hpos).mpr (by nlinarith)

private lemma minPosCoeff_quadraticGameCoeff : minPosCoeff 2 quadraticGameCoeff = 1 := by
  refine minPosCoeff_eq_of_witness (latencyCondition_of_quadratic_latency (G := quadraticSymGame)
    rfl) (e₀ := 1) (k₀ := 2) (by decide) zero_lt_one (by norm_num [quadraticGameCoeff])
    fun e k _ hpos ↦ by
      by_cases hk : k = 2 <;> [fin_cases e <;> norm_num [quadraticGameCoeff, hk];
        norm_num [quadraticGameCoeff, hk] at hpos]

/-- Joint model, symmetry, strict-weightedness, and normalization on `quadraticSymGame`. -/
theorem quadraticSymGame_conditions :
    NonemptyStrategies quadraticSymGame ∧ WeightCondition quadraticSymGame 2 ∧
      LatencyCondition quadraticSymGame 2 quadraticGameCoeff 4 ∧
      (∀ u v : Fin 2, quadraticSymGame.strategies u = quadraticSymGame.strategies v) ∧
      ¬ quadraticSymGame.IsUnweighted ∧ 1 ≤ minPosCoeff 2 quadraticGameCoeff :=
  ⟨nonemptyStrategies_of_sym_fin2 rfl, (weight_one_two_props rfl).1,
    latencyCondition_of_quadratic_latency rfl, fun _ _ ↦ rfl, (weight_one_two_props rfl).2,
    minPosCoeff_quadraticGameCoeff.ge⟩

/-- Joint model, heterogeneity, strict-weightedness, and normalization on `quadraticHeteroGame`. -/
theorem quadraticHeteroGame_conditions :
    NonemptyStrategies quadraticHeteroGame ∧ WeightCondition quadraticHeteroGame 2 ∧
      LatencyCondition quadraticHeteroGame 2 quadraticGameCoeff 4 ∧
      quadraticHeteroGame.strategies 0 ≠ quadraticHeteroGame.strategies 1 ∧
      ¬ quadraticHeteroGame.IsUnweighted ∧ 1 ≤ minPosCoeff 2 quadraticGameCoeff := by
  refine ⟨?_, (weight_one_two_props rfl).1, latencyCondition_of_quadratic_latency rfl, ?_,
    (weight_one_two_props rfl).2, minPosCoeff_quadraticGameCoeff.ge⟩
  · rw [nonemptyStrategies_iff]
    refine ⟨fun u ↦ by fin_cases u <;> simp [quadraticHeteroGame], fun u s hs ↦ ?_⟩; fin_cases u
    · rw [show s = {0} by simpa [quadraticHeteroGame] using hs]; simp
    · rcases (by simpa [quadraticHeteroGame] using hs : s = {0} ∨ s = {1}) with rfl | rfl <;> simp
  · intro heq; have hm : ({1} : Finset (Fin 2)) ∈ quadraticHeteroGame.strategies 1 := by
      simp [quadraticHeteroGame]
    rw [← heq] at hm; simp [quadraticHeteroGame] at hm

private lemma quadratic_runtimes_pos_of {G : WeightedCongestionGame (Fin 2) (Fin 2)}
    (hw_eq : G.weight = ![1, 2])
    (hlat_eq : G.latency = fun e x ↦ if e = 0 then 4 * x ^ 2 else x ^ 2)
    (hS : NonemptyStrategies G) (hw : WeightCondition G 2)
    (hL : LatencyCondition G 2 quadraticGameCoeff 4)
    (hS₀ : (![{0}, {0}] : Fin 2 → Finset (Fin 2)) ∈ Set.pi Set.univ G.strategies)
    (hs1 : ({1} : Finset (Fin 2)) ∈ G.strategies 1) :
    0 < psiRuntime G 2 quadraticGameCoeff (1 / 2) ![{0}, {0}] ∧
      0 < refinedRuntime G 2 2 (1 / 2) ![{0}, {0}] := by
  have hc0 : G.playerCost 1 ![{0}, {0}] = 72 := by
    rw [WeightedCongestionGame.playerCost_apply]; simp only [Matrix.cons_val_one,
      Matrix.cons_val_zero, Finset.sum_singleton, fin2_load_eq, hw_eq, hlat_eq]; norm_num
  have hc1 : G.playerCost 1 (Function.update ![{0}, {0}] 1 {1}) = 8 := by
    rw [WeightedCongestionGame.playerCost_apply, Function.update_self, Finset.sum_singleton,
      fin2_load_eq, hw_eq, hlat_eq]; norm_num
  have := hc0 ▸ playerCost_le_psiPlayerCost hw hL 1 ![{0}, {0}]
  have hpsi1 : psiPlayerCost G 2 quadraticGameCoeff 1 (Function.update ![{0}, {0}] 1 {1}) ≤ 16 := by
    have hle :=
      psiPlayerCost_le_factorial_mul_playerCost hw hL 1 (Function.update ![{0}, {0}] 1 {1})
    rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num [Nat.factorial], hc1] at hle; linarith
  exact ⟨psiRuntime_pos_of_move hS hw hL ⟨by norm_num, by norm_num⟩ hS₀
      (isApproxCostMoveOn_iff.mpr ⟨hs1, by linarith⟩),
    refinedRuntime_pos_of_move hS hw hL (by norm_num) (by norm_num) hS₀
      (isApproxCostMoveOn_iff.mpr ⟨hs1, by rw [hc0, hc1, approxRatio_def]; norm_num⟩)⟩

/-- From `![{0}, {0}]` at `ε = 1 / 2`, both stopping times on `quadraticSymGame` are positive. -/
theorem quadraticSymGame_runtimes_pos :
    0 < psiRuntime quadraticSymGame 2 quadraticGameCoeff (1 / 2) ![{0}, {0}] ∧
      0 < refinedRuntime quadraticSymGame 2 2 (1 / 2) ![{0}, {0}] :=
  quadratic_runtimes_pos_of rfl rfl quadraticSymGame_conditions.1 quadraticSymGame_conditions.2.1
    quadraticSymGame_conditions.2.2.1 (fun u _ ↦ by fin_cases u <;> simp [quadraticSymGame])
    (by simp [quadraticSymGame])

/-- From `![{0}, {0}]` at `ε = 1 / 2`, both stopping times on `quadraticHeteroGame` are positive. -/
theorem quadraticHeteroGame_runtimes_pos :
    0 < psiRuntime quadraticHeteroGame 2 quadraticGameCoeff (1 / 2) ![{0}, {0}] ∧
      0 < refinedRuntime quadraticHeteroGame 2 2 (1 / 2) ![{0}, {0}] :=
  quadratic_runtimes_pos_of rfl rfl quadraticHeteroGame_conditions.1
    quadraticHeteroGame_conditions.2.1 quadraticHeteroGame_conditions.2.2.1
    (fun u _ ↦ by fin_cases u <;> simp [quadraticHeteroGame]) (by simp [quadraticHeteroGame])

/-- End-to-end equilibrium existence on both `quadraticSymGame` and `quadraticHeteroGame`. -/
theorem quadraticGames_exists_psi_and_factorial_equilibria :
    (∃ S, IsApproxCostNashEquilibriumOn quadraticSymGame.strategies
        (psiPlayerCost quadraticSymGame 2 quadraticGameCoeff) 1 S ∧
      IsApproxCostNashEquilibriumOn quadraticSymGame.strategies
        quadraticSymGame.playerCost ((2 : ℕ).factorial : ℝ) S) ∧
    (∃ S, IsApproxCostNashEquilibriumOn quadraticHeteroGame.strategies
        (psiPlayerCost quadraticHeteroGame 2 quadraticGameCoeff) 1 S ∧
      IsApproxCostNashEquilibriumOn quadraticHeteroGame.strategies
        quadraticHeteroGame.playerCost ((2 : ℕ).factorial : ℝ) S) :=
  ⟨exists_psiGame_equilibrium_and_factorial_equilibrium quadraticSymGame_conditions.1
      quadraticSymGame_conditions.2.1 quadraticSymGame_conditions.2.2.1,
    exists_psiGame_equilibrium_and_factorial_equilibrium quadraticHeteroGame_conditions.1
      quadraticHeteroGame_conditions.2.1 quadraticHeteroGame_conditions.2.2.1⟩

/-- End-to-end symmetric $\hat{\Psi}$-dynamic convergence on `quadraticSymGame` at `ε = 1 / 2`. -/
theorem quadraticSymGame_psiDynamic_convergence :
    0 < psiRuntime quadraticSymGame 2 quadraticGameCoeff (1 / 2) ![{0}, {0}] ∧
      psiRuntime quadraticSymGame 2 quadraticGameCoeff (1 / 2) ![{0}, {0}] ≤
        maxPsiRuntime quadraticSymGame 2 quadraticGameCoeff (1 / 2) ∧
      (maxPsiRuntime quadraticSymGame 2 quadraticGameCoeff (1 / 2) : ℝ) ≤
        ((Fintype.card (Fin 2) : ℝ) * maxPsiPlayerCost quadraticSymGame 2 quadraticGameCoeff) /
          ((1 / 2) * minPosCoeff 2 quadraticGameCoeff) ∧
      (maxPsiRuntime quadraticSymGame 2 quadraticGameCoeff (1 / 2) : ℝ) ≤
        (((Fintype.card (Fin 2) : ℝ) * (2 + ((2 : ℕ).factorial : ℝ) * 2 ^ 3)) / (1 / 2)) *
          Real.log ((Fintype.card (Fin 2) : ℝ) *
            maxPsiPlayerCost quadraticSymGame 2 quadraticGameCoeff) ∧
      IsApproxCostNashEquilibriumOn quadraticSymGame.strategies
        (psiPlayerCost quadraticSymGame 2 quadraticGameCoeff) (1 / (1 - 1 / 2))
        (psiDynamicSeq quadraticSymGame 2 quadraticGameCoeff (1 / 2) ![{0}, {0}]
          (psiRuntime quadraticSymGame 2 quadraticGameCoeff (1 / 2) ![{0}, {0}])) ∧
      IsApproxCostNashEquilibriumOn quadraticSymGame.strategies quadraticSymGame.playerCost
        (((2 : ℕ).factorial : ℝ) / (1 - 1 / 2))
        (psiDynamicSeq quadraticSymGame 2 quadraticGameCoeff (1 / 2) ![{0}, {0}]
          (psiRuntime quadraticSymGame 2 quadraticGameCoeff (1 / 2) ![{0}, {0}])) := by
  obtain ⟨hS, hw, hL, hSym, -, hnorm⟩ := quadraticSymGame_conditions
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  obtain ⟨hsym, hall⟩ := maxPsiRuntime_le_sym_bound_of_one_le_minPosCoeff hS hw hL hnorm hε hSym
  obtain ⟨hle, hp, hg⟩ := hall ![{0}, {0}] (fun u _ ↦ by fin_cases u <;> simp [quadraticSymGame])
  exact ⟨quadraticSymGame_runtimes_pos.1, hle,
    (maxPsiRuntime_le_direct_bound hS hw hL hε).1, hsym, hp, hg⟩

/-- End-to-end general $\hat{\Psi}$-dynamic convergence on `quadraticHeteroGame` at `ε = 1 / 2`. -/
theorem quadraticHeteroGame_psiDynamic_convergence :
    0 < psiRuntime quadraticHeteroGame 2 quadraticGameCoeff (1 / 2) ![{0}, {0}] ∧
      psiRuntime quadraticHeteroGame 2 quadraticGameCoeff (1 / 2) ![{0}, {0}] ≤
        maxPsiRuntime quadraticHeteroGame 2 quadraticGameCoeff (1 / 2) ∧
      (maxPsiRuntime quadraticHeteroGame 2 quadraticGameCoeff (1 / 2) : ℝ) ≤
        ((Fintype.card (Fin 2) : ℝ) * maxPsiPlayerCost quadraticHeteroGame 2 quadraticGameCoeff) /
          ((1 / 2) * minPosCoeff 2 quadraticGameCoeff) ∧
      (maxPsiRuntime quadraticHeteroGame 2 quadraticGameCoeff (1 / 2) : ℝ) ≤
        (((Fintype.card (Fin 2) : ℝ) * psiMu 2 2 2 4 2) / (1 / 2)) *
          Real.log ((Fintype.card (Fin 2) : ℝ) *
            maxPsiPlayerCost quadraticHeteroGame 2 quadraticGameCoeff) ∧
      IsApproxCostNashEquilibriumOn quadraticHeteroGame.strategies
        (psiPlayerCost quadraticHeteroGame 2 quadraticGameCoeff) (1 / (1 - 1 / 2))
        (psiDynamicSeq quadraticHeteroGame 2 quadraticGameCoeff (1 / 2) ![{0}, {0}]
          (psiRuntime quadraticHeteroGame 2 quadraticGameCoeff (1 / 2) ![{0}, {0}])) ∧
      IsApproxCostNashEquilibriumOn quadraticHeteroGame.strategies quadraticHeteroGame.playerCost
        (((2 : ℕ).factorial : ℝ) / (1 - 1 / 2))
        (psiDynamicSeq quadraticHeteroGame 2 quadraticGameCoeff (1 / 2) ![{0}, {0}]
          (psiRuntime quadraticHeteroGame 2 quadraticGameCoeff (1 / 2) ![{0}, {0}])) := by
  obtain ⟨hS, hw, hL, -, -, hnorm⟩ := quadraticHeteroGame_conditions
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  obtain ⟨hasym, hall⟩ := maxPsiRuntime_le_asym_bound_of_one_le_minPosCoeff hS hw hL hnorm hε
  obtain ⟨hle, hp, hg⟩ := hall ![{0}, {0}] (fun u _ ↦ by fin_cases u <;> simp [quadraticHeteroGame])
  exact ⟨quadraticHeteroGame_runtimes_pos.1, hle,
    (maxPsiRuntime_le_direct_bound hS hw hL hε).1, hasym, hp, hg⟩

/-- End-to-end symmetric refined-dynamic convergence on `quadraticSymGame` at `ε = 1 / 2`. -/
theorem quadraticSymGame_refinedDynamic_convergence :
    0 < refinedRuntime quadraticSymGame 2 2 (1 / 2) ![{0}, {0}] ∧
      refinedRuntime quadraticSymGame 2 2 (1 / 2) ![{0}, {0}] ≤
        maxRefinedRuntime quadraticSymGame 2 2 (1 / 2) ∧
      (maxRefinedRuntime quadraticSymGame 2 2 (1 / 2) : ℝ) ≤
        (((Fintype.card (Fin 2) : ℝ) * approxRatio 2 2 * (1 + 2) ^ 3) / (1 / 2)) *
          Real.log (approxRatio 2 2 * (Fintype.card (Fin 2) : ℝ) * maxPlayerCost quadraticSymGame) ∧
      IsApproxCostNashEquilibriumOn quadraticSymGame.strategies quadraticSymGame.playerCost
        (approxRatio 2 2 / (1 - 1 / 2))
        (refinedDynamicSeq quadraticSymGame 2 2 (1 / 2) ![{0}, {0}]
          (refinedRuntime quadraticSymGame 2 2 (1 / 2) ![{0}, {0}])) := by
  obtain ⟨hS, hw, hL, hSym, -, hnorm⟩ := quadraticSymGame_conditions
  have hS₀ : (![{0}, {0}] : Fin 2 → Finset (Fin 2)) ∈ Set.pi Set.univ quadraticSymGame.strategies :=
    fun u _ ↦ by fin_cases u <;> simp [quadraticSymGame]
  obtain ⟨hall, -, hmax_norm⟩ :=
    refinedRuntime_symmetric_log_bound hS hSym hw hL (ε := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨quadraticSymGame_runtimes_pos.2, refinedRuntime_le_maxRefinedRuntime hS₀, hmax_norm hnorm,
    (hall ![{0}, {0}] hS₀).1⟩

/-- End-to-end general refined-dynamic convergence on `quadraticHeteroGame` at `ε = 1 / 2`. -/
theorem quadraticHeteroGame_refinedDynamic_convergence :
    0 < refinedRuntime quadraticHeteroGame 2 2 (1 / 2) ![{0}, {0}] ∧
      refinedRuntime quadraticHeteroGame 2 2 (1 / 2) ![{0}, {0}] ≤
        maxRefinedRuntime quadraticHeteroGame 2 2 (1 / 2) ∧
      (maxRefinedRuntime quadraticHeteroGame 2 2 (1 / 2) : ℝ) ≤
        (((Fintype.card (Fin 2) : ℝ) * approxRatio 2 2 * approxVarpi 2 2 2 4 2) / (1 / 2)) *
          Real.log (approxRatio 2 2 * (Fintype.card (Fin 2) : ℝ) *
            maxPlayerCost quadraticHeteroGame) ∧
      IsApproxCostNashEquilibriumOn quadraticHeteroGame.strategies quadraticHeteroGame.playerCost
        (approxRatio 2 2 / (1 - 1 / 2))
        (refinedDynamicSeq quadraticHeteroGame 2 2 (1 / 2) ![{0}, {0}]
          (refinedRuntime quadraticHeteroGame 2 2 (1 / 2) ![{0}, {0}])) := by
  obtain ⟨hS, hw, hL, -, -, hnorm⟩ := quadraticHeteroGame_conditions
  have hS₀ : (![{0}, {0}] : Fin 2 → Finset (Fin 2)) ∈
      Set.pi Set.univ quadraticHeteroGame.strategies :=
    fun u _ ↦ by fin_cases u <;> simp [quadraticHeteroGame]
  obtain ⟨hall, -, hmax_norm⟩ :=
    refinedRuntime_general_log_bound hS hw hL (ε := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨quadraticHeteroGame_runtimes_pos.2, refinedRuntime_le_maxRefinedRuntime hS₀,
    hmax_norm hnorm, (hall ![{0}, {0}] hS₀).1⟩

/-- End-to-end instantiation of Section 2.3 general $\rho'$-equilibrium existence and Section 4
general-$\rho$ dynamic convergence bounds on `quadraticSymGame` and `quadraticHeteroGame`. -/
theorem quadraticGames_generalRefined_and_approx_witness :
    (IsApproxCostPotentialOn quadraticSymGame.strategies quadraticSymGame.playerCost
        (approxRatio 2 2)
          (fun S ↦ approxRatio 2 2 * approxPotential quadraticSymGame 2 quadraticGameCoeff S) ∧
      ∃ S, IsApproxCostNashEquilibriumOn quadraticSymGame.strategies quadraticSymGame.playerCost
        (approxRatio 2 2) S) ∧
    (IsApproxCostNashEquilibriumOn quadraticSymGame.strategies quadraticSymGame.playerCost
        (approxRatio 2 2 / (1 - 1 / 2))
        (refinedDynamicSeq quadraticSymGame 2 2 (1 / 2) ![{0}, {0}]
          (generalRefinedStoppingTime quadraticSymGame (approxRatio 2 2) (1 / 2)
            (refinedDynamicSeq quadraticSymGame 2 2 (1 / 2) ![{0}, {0}]))) ∧
      (generalRefinedStoppingTime quadraticSymGame (approxRatio 2 2) (1 / 2)
          (refinedDynamicSeq quadraticSymGame 2 2 (1 / 2) ![{0}, {0}]) : ℝ) ≤
        (((Fintype.card (Fin 2) : ℝ) * approxRatio 2 2 * (1 + 2) ^ 3) / (1 / 2)) *
          Real.log (scaledApproxPotential quadraticSymGame 2 2 quadraticGameCoeff ![{0}, {0}] /
            minPosCoeff 2 quadraticGameCoeff)) ∧
    (IsApproxCostNashEquilibriumOn quadraticHeteroGame.strategies quadraticHeteroGame.playerCost
        (approxRatio 2 2 / (1 - 1 / 2))
        (refinedDynamicSeq quadraticHeteroGame 2 2 (1 / 2) ![{0}, {0}]
          (generalRefinedStoppingTime quadraticHeteroGame (approxRatio 2 2) (1 / 2)
            (refinedDynamicSeq quadraticHeteroGame 2 2 (1 / 2) ![{0}, {0}]))) ∧
      (generalRefinedStoppingTime quadraticHeteroGame (approxRatio 2 2) (1 / 2)
          (refinedDynamicSeq quadraticHeteroGame 2 2 (1 / 2) ![{0}, {0}]) : ℝ) ≤
        (((Fintype.card (Fin 2) : ℝ) * approxRatio 2 2 * approxVarpi 2 2 2 4 2) / (1 / 2)) *
          Real.log (scaledApproxPotential quadraticHeteroGame 2 2 quadraticGameCoeff ![{0}, {0}] /
            minPosCoeff 2 quadraticGameCoeff)) := by
  obtain ⟨hS_sym, hw_sym, hL_sym, hSym, -, -⟩ := quadraticSymGame_conditions
  obtain ⟨hS_het, hw_het, hL_het, -, -, -⟩ := quadraticHeteroGame_conditions
  have hρ1 : 1 ≤ approxRatio 2 2 := (approxRatio_bounds hw_sym.one_le_upper hL_sym.one_le_deg).1
  have hρ_pos : 0 < approxRatio 2 2 := zero_lt_one.trans_le hρ1
  have hmin_pos : 0 < minPosCoeff 2 quadraticGameCoeff := minPosCoeff_pos hL_sym
  have hS₀_sym : (![{0}, {0}] : Fin 2 → Finset (Fin 2)) ∈
      Set.pi Set.univ quadraticSymGame.strategies :=
    fun u _ ↦ by fin_cases u <;> simp [quadraticSymGame]
  have hS₀_het : (![{0}, {0}] : Fin 2 → Finset (Fin 2)) ∈
      Set.pi Set.univ quadraticHeteroGame.strategies :=
    fun u _ ↦ by fin_cases u <;> simp [quadraticHeteroGame]
  have htraj_sym : IsGeneralRefinedTrajectory quadraticSymGame (approxRatio 2 2) (1 / 2)
      ![{0}, {0}] (refinedDynamicSeq quadraticSymGame 2 2 (1 / 2) ![{0}, {0}]) := by
    obtain ⟨h1, h2, h3⟩ := isRefinedDynamicTrajectory_iff.mp
      (isRefinedDynamicTrajectory_refinedDynamicSeq hS_sym (W := 2) (by norm_num) 2
        (ε := 1 / 2) (by norm_num) hS₀_sym)
    exact isGeneralRefinedTrajectory_iff.mpr ⟨h1, h2, fun t ↦ ⟨(h3 t).1, fun hn ↦
      let ⟨u_t, s_star, ho, hu⟩ := (h3 t).2 hn
      ⟨u_t, s_star, isGeneralRefinedOptimalMove_iff.mpr (isRefinedOptimalMove_iff.mp ho), hu⟩⟩⟩
  have htraj_het : IsGeneralRefinedTrajectory quadraticHeteroGame (approxRatio 2 2) (1 / 2)
      ![{0}, {0}] (refinedDynamicSeq quadraticHeteroGame 2 2 (1 / 2) ![{0}, {0}]) := by
    obtain ⟨h1, h2, h3⟩ := isRefinedDynamicTrajectory_iff.mp
      (isRefinedDynamicTrajectory_refinedDynamicSeq hS_het (W := 2) (by norm_num) 2
        (ε := 1 / 2) (by norm_num) hS₀_het)
    exact isGeneralRefinedTrajectory_iff.mpr ⟨h1, h2, fun t ↦ ⟨(h3 t).1, fun hn ↦
      let ⟨u_t, s_star, ho, hu⟩ := (h3 t).2 hn
      ⟨u_t, s_star, isGeneralRefinedOptimalMove_iff.mpr (isRefinedOptimalMove_iff.mp ho), hu⟩⟩⟩
  have hb_sym : ∀ S ∈ Set.pi Set.univ quadraticSymGame.strategies,
      minPosCoeff 2 quadraticGameCoeff ≤
        scaledApproxPotential quadraticSymGame 2 2 quadraticGameCoeff S ∧
      scaledApproxPotential quadraticSymGame 2 2 quadraticGameCoeff S ≤
        approxRatio 2 2 * quadraticSymGame.socialCost S := fun S hmem ↦
    ⟨minPosCoeff_le_scaledApproxPotential hS_sym hw_sym hL_sym hmem,
      scaledApproxPotential_apply quadraticSymGame 2 2 quadraticGameCoeff S ▸
        mul_le_mul_of_nonneg_left (approxPotential_le_socialCost hw_sym hL_sym S) hρ_pos.le⟩
  have hb_het : ∀ S ∈ Set.pi Set.univ quadraticHeteroGame.strategies,
      minPosCoeff 2 quadraticGameCoeff ≤
        scaledApproxPotential quadraticHeteroGame 2 2 quadraticGameCoeff S ∧
      scaledApproxPotential quadraticHeteroGame 2 2 quadraticGameCoeff S ≤
        approxRatio 2 2 * quadraticHeteroGame.socialCost S := fun S hmem ↦
    ⟨minPosCoeff_le_scaledApproxPotential hS_het hw_het hL_het hmem,
      scaledApproxPotential_apply quadraticHeteroGame 2 2 quadraticGameCoeff S ▸
        mul_le_mul_of_nonneg_left (approxPotential_le_socialCost hw_het hL_het S) hρ_pos.le⟩
  exact ⟨exists_approxNashEquilibriumOn_of_ge_approxRatio hS_sym hw_sym hL_sym le_rfl,
    generalRefinedStoppingTime_symmetric_log_bound hSym hw_sym hL_sym hρ1
      (isApproxCostPotentialOn_scaledApproxPotential hw_sym hL_sym) hmin_pos hb_sym
      (by norm_num) (by norm_num) htraj_sym,
    generalRefinedStoppingTime_general_log_bound hS_het hw_het hL_het hρ1
      (isApproxCostPotentialOn_scaledApproxPotential hw_het hL_het) hmin_pos hb_het
      (by norm_num) (by norm_num) htraj_het⟩

end Papers.arxiv_2208_11309

end
