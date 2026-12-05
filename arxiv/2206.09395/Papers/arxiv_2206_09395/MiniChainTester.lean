module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "On The Memory Complexity of Uniformity Testing", arXiv:2206.09395 (v1),
   https://arxiv.org/abs/2206.09395. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_09395.CollisionBias
public import Papers.arxiv_2206_09395.RunsBound
import Mathlib.Tactic

/-!
# Warm-Up Collision Machine and Concatenated $(2n + 1)$-Mini-Chain Tester

Section 4 and Section 4.1 (automaton construction and state budgets) of Berg, Ordentlich, and
Shayevitz (*On The Memory Complexity of Uniformity Testing*, `arXiv:2206.09395v1`) under standard
Lean axioms: the warm-up collision tester, $(2n + 1)$-mini-chain state budgets, an explicit
counterexample at $\varepsilon = 4 / 5$ to eq. (16), and `miniChainTester`.

## Main declarations

- `Papers.«arxiv-2206.09395».collisionMachineStates`, `collisionRunsErrorProb_lt_delta`,
  `collisionRunsDecideH1Prob_lt_delta`, `collisionMachineStates_le`: warm-up collision tester.
- `Papers.«arxiv-2206.09395».firstMiniChainStates`, `subErrorProb`, `pairMiniChainStates`,
  `totalMiniChainStates`, `totalMiniChainStates_le_eq14`, `totalMiniChainStates_le_eq15`,
  `totalMiniChainStates_le_eq16`, `totalMiniChainStates_le_eq16_of_le_one`,
  `totalMiniChainStates_gt_eq16_counterexample`: state counts, upper bounds, and counterexample.
- `Papers.«arxiv-2206.09395».MiniChainState`, `miniChainStateEquivFin`, `miniChainStep`,
  `miniChainDecide`, `IsMiniChainAbs`, `exists_isMiniChainAbs_iterate_step0`, `miniChainTester`.

## Source correspondence

Source file: `uniformity.tex` (`arXiv:2206.09395v1`):
- Section 4 (lines 148–217): `collisionMachineStates_le`.
- Section 4.1, Figure 2 (`\label{fig:mini_chain}`), eqs. (11)–(16) (lines 219–274):
  `totalMiniChainStates_le_eq16`, `totalMiniChainStates_le_eq16_of_le_one`, `miniChainTester`.
-/

public section

open Finset ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2206_09395

/-! ### 1. Warm-Up Pairwise Collision Tester -/

/-- Under i.i.d. draws from $p$, $\sum_{i=1}^n p_i p_i = \mathrm{collisionProb}(p)$. -/
theorem sum_mul_self_eq_collisionProb {n : ℕ} (p : Fin n → ℝ) :
    ∑ i : Fin n, p i * p i = collisionProb p := by
  rw [collisionProb_def]; exact Finset.sum_congr rfl fun i _ ↦ (sq (p i)).symm
/-- Double-sum identity $\sum_{i, j} \mathbf{1}_{\{i = j\}} p_i p_j = \mathrm{collisionProb}(p)$. -/
theorem sum_prod_eq_indicator_eq_collisionProb {n : ℕ} (p : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then p i * p j else 0) = collisionProb p := by
  simp [sum_mul_self_eq_collisionProb]
/-- For any probability distribution $p$ on $\mathrm{Fin}\,n$, each coordinate has $p_i \le 1$. -/
private theorem isProbDist_apply_le_one {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) (i : Fin n) :
    p i ≤ 1 := by
  rw [← hp.sum_eq_one]; exact Finset.single_le_sum (fun j _ ↦ hp.nonneg j) (Finset.mem_univ i)
/-- For any probability distribution $p$ on $\mathrm{Fin}\,n$, $\mathrm{collisionProb}(p) \le 1$. -/
theorem collisionProb_le_one {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) :
    collisionProb p ≤ 1 := by
  rw [collisionProb_def, ← hp.sum_eq_one]
  exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hp.nonneg i, isProbDist_apply_le_one hp i]
/-- State count $N_{\mathrm{coll}}(n, \varepsilon, \delta)$ of the warm-up collision tester. -/
noncomputable def collisionMachineStates (n : ℕ) (ε δ : ℝ) : ℕ :=
  n * runsStateCount δ ((1 + ε ^ 2) / (n : ℝ)) ((n : ℝ) / ε ^ 2)
theorem collisionMachineStates_def (n : ℕ) (ε δ : ℝ) :
    collisionMachineStates n ε δ =
      n * runsStateCount δ ((1 + ε ^ 2) / (n : ℝ)) ((n : ℝ) / ε ^ 2) := by rfl
private theorem collision_params_valid {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε_sq : 2 * ε ^ 2 ≤ 1 + ε ^ 2) (hn : 1 + 2 * ε ^ 2 ≤ (n : ℝ)) :
    let p_coll := (1 + ε ^ 2) / (n : ℝ); let K_coll := (n : ℝ) / ε ^ 2
    0 < (n : ℝ) ∧ 0 < K_coll ∧ 2 / K_coll ≤ p_coll ∧ p_coll ≤ 1 - 1 / K_coll ∧
      p_coll - 1 / K_coll = 1 / (n : ℝ) := by
  intro p_coll K_coll
  have hn_pos : 0 < (n : ℝ) := by linarith [sq_pos_of_pos hε0]
  have h1K : 1 / K_coll = ε ^ 2 / (n : ℝ) := by dsimp [K_coll]; rw [one_div_div]
  refine ⟨hn_pos, div_pos hn_pos (sq_pos_of_pos hε0), ?_, ?_,
    by dsimp [p_coll]; rw [h1K, ← sub_div]; ring⟩
  · dsimp [p_coll]; rw [div_eq_mul_one_div, h1K, mul_div_assoc']
    exact div_le_div_of_nonneg_right hε_sq hn_pos.le
  · dsimp [p_coll]; rw [h1K, le_sub_iff_add_le, ← add_div, div_le_one hn_pos]; linarith
/-- For valid warm-up parameters and $0 < \delta < 1 / 2$, collision-runs error is $< \delta$. -/
theorem collisionRunsErrorProb_lt_delta {n : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε_sq : 2 * ε ^ 2 ≤ 1 + ε ^ 2) (hn : 1 + 2 * ε ^ 2 ≤ (n : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let p_coll := (1 + ε ^ 2) / (n : ℝ); let K_coll := (n : ℝ) / ε ^ 2
    runsErrorProb (runsStateCount δ p_coll K_coll) p_coll (p_coll - 1 / K_coll) < δ := by
  intro p_coll K_coll
  rcases collision_params_valid hε0 hε_sq hn with ⟨_, hK, hp_low, hp_high, _⟩
  exact runsErrorProb_lt_of_runsStateCount hK hp_low hp_high hδ0 hδ1
/-- For any $p \in \mathrm{altHypothesisSet}\ n\ \varepsilon$, the collision-runs machine falsely
decides uniformity with probability at most $\delta / 2 < \delta$. -/
theorem collisionRunsDecideH1Prob_lt_delta {n : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε_sq : 2 * ε ^ 2 ≤ 1 + ε ^ 2) (hn : 1 + 2 * ε ^ 2 ≤ (n : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {p : Fin n → ℝ} (hp : p ∈ altHypothesisSet n ε) :
    let p_coll := (1 + ε ^ 2) / (n : ℝ); let K_coll := (n : ℝ) / ε ^ 2
    let N_coll := runsStateCount δ p_coll K_coll
    runsDecideH1Prob N_coll p_coll (1 / (n : ℝ)) (collisionProb p) ≤ δ / 2 ∧
      runsDecideH1Prob N_coll p_coll (1 / (n : ℝ)) (collisionProb p) < δ := by
  intro p_coll K_coll N_coll
  rcases collision_params_valid hε0 hε_sq hn with ⟨hn_pos, hK, hp_low, hp_high, hq_eq⟩
  have : NeZero n := ⟨by intro h0; simp [h0] at hn_pos⟩
  rcases mem_altHypothesisSet_iff.mp hp with ⟨hp_prob, htv⟩
  have hle : runsDecideH1Prob N_coll p_coll (1 / (n : ℝ)) (collisionProb p) ≤ δ / 2 := by
    rw [← hq_eq]
    exact runsDecideH1Prob_le_half_delta_of_le_one hK hp_low hp_high hδ0 hδ1
      (collisionProb_gt_of_tvDistVec_gt hp_prob hε0.le htv).le (collisionProb_le_one hp_prob)
  exact ⟨hle, hle.trans_lt (half_lt_self hδ0)⟩
/-- Upper bound on the state count $N_{\mathrm{coll}}(n, \varepsilon, \delta)$ of the warm-up
collision machine. -/
theorem collisionMachineStates_le {n : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε_sq : 2 * ε ^ 2 ≤ 1 + ε ^ 2) (hn : 1 + 2 * ε ^ 2 ≤ (n : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (collisionMachineStates n ε δ : ℝ) ≤
      4 * (n : ℝ) + (6 * (n : ℝ) ^ 2 / ε ^ 2) *
        Real.log (2 * (n : ℝ) / (δ * (1 - (1 + ε ^ 2) / (n : ℝ)))) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
  rcases collision_params_valid hε0 hε_sq hn with ⟨hn_pos, hK, hp_low, _, hq_eq⟩
  set p_coll := (1 + ε ^ 2) / (n : ℝ); set K_coll := (n : ℝ) / ε ^ 2
  have hp_pos : 0 < p_coll := lt_of_lt_of_le (div_pos zero_lt_two hK) hp_low
  have hp1 : 0 < 1 - p_coll := by dsimp [p_coll]; rw [sub_pos, div_lt_one hn_pos]; linarith
  have hdiv_arg :
      2 / (δ * (p_coll - 1 / K_coll) * (1 - p_coll)) = 2 * (n : ℝ) / (δ * (1 - p_coll)) := by
    rw [hq_eq]; field_simp [hn_pos.ne', hδ0.ne', hp1.ne']
  have h1_lt : 1 < 2 * (n : ℝ) / (δ * (1 - p_coll)) := by
    rw [one_lt_div (mul_pos hδ0 hp1)]
    have : δ * (1 - p_coll) ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδ0.le; linarith
  have hlog_pos := Real.log_pos h1_lt
  have hceil :
      (⌈K_coll * (6 * Real.log (2 / (δ * (p_coll - 1 / K_coll) * (1 - p_coll))))⌉₊ : ℝ) ≤
        K_coll * (6 * Real.log (2 * (n : ℝ) / (δ * (1 - p_coll)))) + 1 := by
    rw [hdiv_arg]; exact (Nat.ceil_lt_add_one (by positivity)).le
  rw [collisionMachineStates_def, runsStateCount_def]; push_cast
  exact (mul_le_mul_of_nonneg_left (show
    3 + (⌈K_coll * (6 * Real.log (2 / (δ * (p_coll - 1 / K_coll) * (1 - p_coll))))⌉₊ : ℝ) ≤
      4 + K_coll * (6 * Real.log (2 * (n : ℝ) / (δ * (1 - p_coll)))) by linarith [hceil])
    hn_pos.le).trans_eq (by dsimp [K_coll]; ring)

/-! ### 2. Mini-Chain Parameters, State Count Bounds, and Counterexample -/

/-- State count $N_1 = N(\delta / 2, \frac{1}{2n}, 4n)$ of the first mini-chain $\mathcal{S}_1$. -/
noncomputable def firstMiniChainStates (n : ℕ) (δ : ℝ) : ℕ :=
  runsStateCount (δ / 2) (1 / (2 * (n : ℝ))) (4 * (n : ℝ))
theorem firstMiniChainStates_def (n : ℕ) (δ : ℝ) :
    firstMiniChainStates n δ = runsStateCount (δ / 2) (1 / (2 * (n : ℝ))) (4 * (n : ℝ)) := by rfl
/-- `firstMiniChainStates n δ` is always at least $3$. -/
theorem three_le_firstMiniChainStates (n : ℕ) (δ : ℝ) : 3 ≤ firstMiniChainStates n δ := by
  rw [firstMiniChainStates_def, runsStateCount_def]; exact Nat.le_add_right 3 _
/-- `firstMiniChainStates n δ` is nonzero for all `n` and `δ`. -/
instance instNeZeroFirstMiniChainStates (n : ℕ) (δ : ℝ) : NeZero (firstMiniChainStates n δ) :=
  ⟨by have := three_le_firstMiniChainStates n δ; omega⟩
/-- Closed-form expression for $N_1 = \mathrm{firstMiniChainStates}\ n\ \delta$. -/
theorem firstMiniChainStates_eq_paper_formula {n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ) :
    firstMiniChainStates n δ =
      3 + ⌈6 * (4 * (n : ℝ)) *
        Real.log (4 * (4 * (n : ℝ)) / (δ * (1 - 1 / (2 * (n : ℝ)))))⌉₊ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [firstMiniChainStates_def, runsStateCount_def]; congr 2
  have harg :
      2 / (δ / 2 * (1 / (2 * (n : ℝ)) - 1 / (4 * (n : ℝ))) * (1 - 1 / (2 * (n : ℝ)))) =
        4 * (4 * (n : ℝ)) / (δ * (1 - 1 / (2 * (n : ℝ)))) := by
    field_simp [hn_pos.ne', hδ.ne']; ring
  rw [harg]; ring
/-- Validity of the threshold parameters $(p, K) = (\frac{1}{2n}, 4n)$ for $n \ge 1$. -/
theorem firstMiniChain_params_valid {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) < 4 * (n : ℝ) ∧ 2 / (4 * (n : ℝ)) ≤ 1 / (2 * (n : ℝ)) ∧
      1 / (2 * (n : ℝ)) ≤ 1 - 1 / (4 * (n : ℝ)) ∧
      1 / (2 * (n : ℝ)) - 1 / (4 * (n : ℝ)) = 1 / (4 * (n : ℝ)) := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hK : (0 : ℝ) < 4 * (n : ℝ) := by linarith
  refine ⟨hK, le_of_eq (by ring), ?_, by ring⟩
  rw [le_sub_iff_add_le, show 1 / (2 * (n : ℝ)) + 1 / (4 * (n : ℝ)) = 3 / (4 * (n : ℝ)) by ring,
    div_le_one hK]; linarith
/-- For $n \ge 1$ and $0 < \delta < 1$, $\mathcal{S}_1$ has at least $4$ states. -/
theorem four_le_firstMiniChainStates {n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    4 ≤ firstMiniChainStates n δ := by
  rcases firstMiniChain_params_valid hn with ⟨hK, hp_low, hp_high, _⟩
  exact four_le_runsStateCount hK hp_low hp_high (half_pos hδ0) (by linarith)
/-- Per-mini-chain error budget $\mathsf{P_e} = \frac{\delta / 2}{2n}$. -/
noncomputable def subErrorProb (n : ℕ) (δ : ℝ) : ℝ := (δ / 2) / (2 * (n : ℝ))
theorem subErrorProb_def (n : ℕ) (δ : ℝ) : subErrorProb n δ = (δ / 2) / (2 * (n : ℝ)) := by rfl
/-- Equivalent form $\mathsf{P_e} = \frac{\delta}{4n}$. -/
theorem subErrorProb_eq_div_four_mul (n : ℕ) (δ : ℝ) :
    subErrorProb n δ = δ / (4 * (n : ℝ)) := by rw [subErrorProb_def]; ring
/-- For $n \ge 1$ and $\delta > 0$, `subErrorProb n δ > 0`. -/
theorem subErrorProb_pos {n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ) : 0 < subErrorProb n δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); rw [subErrorProb_def]; positivity
/-- For $\delta \ge 0$, `subErrorProb n δ ≥ 0`. -/
theorem subErrorProb_nonneg {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ subErrorProb n δ := by
  rw [subErrorProb_def]; positivity
/-- For $n \ge 1$ and $\delta < 2$, `subErrorProb n δ < 1 / 2`. -/
theorem subErrorProb_lt_half {n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ : δ < 2) :
    subErrorProb n δ < 1 / 2 := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [subErrorProb_eq_div_four_mul, div_lt_iff₀ (by linarith)]; linarith
/-- For $n \ge 1$ and $\delta > 0$, `subErrorProb n δ < δ`. -/
theorem subErrorProb_lt_delta {n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ) :
    subErrorProb n δ < δ := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [subErrorProb_eq_div_four_mul, div_lt_iff₀ (by linarith)]; nlinarith
/-- State count $N_j$ of each pairwise mini-chain $\mathcal{S}_j$. -/
noncomputable def pairMiniChainStates (n : ℕ) (ε δ : ℝ) : ℕ :=
  runsStateCount (subErrorProb n δ) (1 / 2 + tildeEps ε) (2 / tildeEps ε)
theorem pairMiniChainStates_def (n : ℕ) (ε δ : ℝ) :
    pairMiniChainStates n ε δ =
      runsStateCount (subErrorProb n δ) (1 / 2 + tildeEps ε) (2 / tildeEps ε) := by rfl
/-- `pairMiniChainStates n ε δ` is always at least $3$. -/
theorem three_le_pairMiniChainStates (n : ℕ) (ε δ : ℝ) : 3 ≤ pairMiniChainStates n ε δ := by
  rw [pairMiniChainStates_def, runsStateCount_def]; exact Nat.le_add_right 3 _
/-- `pairMiniChainStates n ε δ` is nonzero for all `n`, `ε`, and `δ`. -/
instance instNeZeroPairMiniChainStates (n : ℕ) (ε δ : ℝ) : NeZero (pairMiniChainStates n ε δ) :=
  ⟨by have := three_le_pairMiniChainStates n ε δ; omega⟩
/-- Closed-form expression for $N_j = \mathrm{pairMiniChainStates}\ n\ \varepsilon\ \delta$. -/
theorem pairMiniChainStates_eq_paper_formula {n : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε) (hδ : 0 < δ) :
    pairMiniChainStates n ε δ =
      3 + ⌈(12 / tildeEps ε) *
        Real.log (4 / (subErrorProb n δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε)))⌉₊ := by
  have ht := tildeEps_pos hε; have hpe := subErrorProb_pos hn hδ
  rw [pairMiniChainStates_def, runsStateCount_def]; congr 2
  have h1 : (2 / tildeEps ε) *
      (6 * Real.log (2 / (subErrorProb n δ *
        (1 / 2 + tildeEps ε - 1 / (2 / tildeEps ε)) * (1 - (1 / 2 + tildeEps ε))))) =
      (12 / tildeEps ε) * Real.log (2 / (subErrorProb n δ *
        (1 / 2 + tildeEps ε - 1 / (2 / tildeEps ε)) * (1 - (1 / 2 + tildeEps ε)))) := by ring
  rw [h1]; congr 2
  have hsub1 : 1 / 2 + tildeEps ε - 1 / (2 / tildeEps ε) = (1 + tildeEps ε) / 2 := by
    rw [one_div_div]; ring
  rw [hsub1, show 1 - (1 / 2 + tildeEps ε) = 1 / 2 - tildeEps ε by ring]
  field_simp [hpe.ne', ht.ne']; ring
/-- Validity of $(p, K) = (\frac{1}{2} + \tilde{\varepsilon}, \frac{2}{\tilde{\varepsilon}})$. -/
theorem pairMiniChain_params_valid {ε : ℝ} (hε : 0 < ε) :
    0 < 2 / tildeEps ε ∧ 2 / (2 / tildeEps ε) ≤ 1 / 2 + tildeEps ε ∧
      1 / 2 + tildeEps ε ≤ 1 - 1 / (2 / tildeEps ε) ∧
      1 / 2 + tildeEps ε - 1 / (2 / tildeEps ε) = 1 / 2 + tildeEps ε / 2 := by
  have ht_pos := tildeEps_pos hε; have ht_lt := tildeEps_lt_quarter hε.le
  refine ⟨div_pos zero_lt_two ht_pos, ?_, by rw [one_div_div]; linarith, by rw [one_div_div]; ring⟩
  have : 2 / (2 / tildeEps ε) = tildeEps ε := by field_simp [ht_pos.ne']
  linarith
/-- For $n \ge 1$, $\varepsilon > 0$, and $0 < \delta < 1$, each $\mathcal{S}_j$ has $\ge 4$
states. -/
theorem four_le_pairMiniChainStates {n : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    4 ≤ pairMiniChainStates n ε δ := by
  rcases pairMiniChain_params_valid hε with ⟨hK, hp_low, hp_high, _⟩
  exact four_le_runsStateCount hK hp_low hp_high
    (subErrorProb_pos hn hδ0) (subErrorProb_lt_half hn (hδ1.trans one_lt_two))
/-- Total state count $S = N_1 + 2n \cdot N_2$ of the $(2n + 1)$-mini-chain uniformity tester. -/
noncomputable def totalMiniChainStates (n : ℕ) (ε δ : ℝ) : ℕ :=
  firstMiniChainStates n δ + 2 * n * pairMiniChainStates n ε δ
theorem totalMiniChainStates_def (n : ℕ) (ε δ : ℝ) :
    totalMiniChainStates n ε δ =
      firstMiniChainStates n δ + 2 * n * pairMiniChainStates n ε δ := by rfl
/-- `totalMiniChainStates n ε δ` is always at least $3$. -/
theorem three_le_totalMiniChainStates (n : ℕ) (ε δ : ℝ) : 3 ≤ totalMiniChainStates n ε δ := by
  rw [totalMiniChainStates_def]; have := three_le_firstMiniChainStates n δ; omega
/-- `totalMiniChainStates n ε δ` is nonzero for all `n`, `ε`, and `δ`. -/
instance instNeZeroTotalMiniChainStates (n : ℕ) (ε δ : ℝ) : NeZero (totalMiniChainStates n ε δ) :=
  ⟨by have := three_le_totalMiniChainStates n ε δ; omega⟩
private theorem miniChain_denom_bounds {n : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) :
    1 / 2 ≤ 1 - 1 / (2 * (n : ℝ)) ∧ 1 - 1 / (2 * (n : ℝ)) ≤ 1 ∧
      (2 / 5 : ℝ) ≤ (1 + tildeEps ε) * (1 / 2 - tildeEps ε) ∧
      (1 + tildeEps ε) * (1 / 2 - tildeEps ε) ≤ 1 / 2 ∧
      0 < δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε) ∧
      δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε) ≤ δ * (1 / 2) := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht_pos := tildeEps_pos hε0; have ht_le := tildeEps_le_twelfth hε0.le hε1
  have h1m : 1 / 2 ≤ 1 - 1 / (2 * (n : ℝ)) := by
    have := one_div_le_one_div_of_le zero_lt_two (by linarith : (2 : ℝ) ≤ 2 * (n : ℝ)); linarith
  have h1m_le : 1 - 1 / (2 * (n : ℝ)) ≤ 1 := by linarith [show 0 ≤ 1 / (2 * (n : ℝ)) by positivity]
  have hprod_ge : (2 / 5 : ℝ) ≤ (1 + tildeEps ε) * (1 / 2 - tildeEps ε) := by nlinarith
  have hprod_le : (1 + tildeEps ε) * (1 / 2 - tildeEps ε) ≤ 1 / 2 := by
    nlinarith [sq_nonneg (tildeEps ε)]
  have hden_eq : δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε) =
      δ * ((1 + tildeEps ε) * (1 / 2 - tildeEps ε)) := by ring
  refine ⟨h1m, h1m_le, hprod_ge, hprod_le, by rw [hden_eq]; exact mul_pos hδ0 (by linarith),
    by rw [hden_eq]; exact mul_le_mul_of_nonneg_left hprod_le hδ0.le⟩
/-- Two-logarithm upper bound on the total mini-chain state count $S$. -/
theorem totalMiniChainStates_le_eq14 {n : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (totalMiniChainStates n ε δ : ℝ) ≤
      4 * (2 * (n : ℝ) + 1) +
        24 * (n : ℝ) * Real.log (4 * (4 * (n : ℝ)) / (δ * (1 - 1 / (2 * (n : ℝ))))) +
        (24 * (n : ℝ) / tildeEps ε) *
          Real.log (4 * (4 * (n : ℝ)) / (δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε))) := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have ht_pos := tildeEps_pos hε0
  rcases miniChain_denom_bounds hn hε0 hε1 hδ0 with ⟨h1m, h1m_le, _, _, hden_pos, hden_le_half⟩
  have hlog1_arg : 1 < 4 * (4 * (n : ℝ)) / (δ * (1 - 1 / (2 * (n : ℝ)))) := by
    rw [one_lt_div (mul_pos hδ0 (by linarith))]
    linarith [mul_le_mul_of_nonneg_left h1m_le hδ0.le]
  have hX1_nonneg := mul_nonneg (by positivity : 0 ≤ 6 * (4 * (n : ℝ))) (Real.log_pos hlog1_arg).le
  have hN1_le : (firstMiniChainStates n δ : ℝ) ≤
      4 + 24 * (n : ℝ) * Real.log (4 * (4 * (n : ℝ)) / (δ * (1 - 1 / (2 * (n : ℝ))))) := by
    rw [firstMiniChainStates_eq_paper_formula hn hδ0]; push_cast
    linarith [(Nat.ceil_lt_add_one hX1_nonneg).le]
  have hpe_arg : 4 / (subErrorProb n δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε)) =
      4 * (4 * (n : ℝ)) / (δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε)) := by
    rw [subErrorProb_eq_div_four_mul]; field_simp [hn_pos.ne', hδ0.ne']
  have hlog2_arg : 1 < 4 * (4 * (n : ℝ)) / (δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε)) := by
    rw [one_lt_div hden_pos]; linarith
  have hX2_nonneg := mul_nonneg (by positivity : 0 ≤ 12 / tildeEps ε) (Real.log_pos hlog2_arg).le
  have hN2_le : (pairMiniChainStates n ε δ : ℝ) ≤
      4 + (12 / tildeEps ε) *
        Real.log (4 * (4 * (n : ℝ)) / (δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε))) := by
    rw [pairMiniChainStates_eq_paper_formula hn hε0 hδ0, hpe_arg]; push_cast
    linarith [(Nat.ceil_lt_add_one hX2_nonneg).le]
  rw [totalMiniChainStates_def]; push_cast
  have h2n_N2 := mul_le_mul_of_nonneg_left hN2_le (by positivity : 0 ≤ 2 * (n : ℝ))
  have hring : 2 * (n : ℝ) * (4 + (12 / tildeEps ε) *
      Real.log (4 * (4 * (n : ℝ)) / (δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε)))) =
    8 * (n : ℝ) + (24 * (n : ℝ) / tildeEps ε) *
      Real.log (4 * (4 * (n : ℝ)) / (δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε))) := by ring
  linarith
/-- Combined single-logarithm upper bound on the total mini-chain state count $S$. -/
theorem totalMiniChainStates_le_eq15 {n : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (totalMiniChainStates n ε δ : ℝ) ≤
      4 * (2 * (n : ℝ) + 1) +
        24 * (n : ℝ) * (1 + 1 / tildeEps ε) *
          Real.log (16 * (n : ℝ) / (δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε))) := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases miniChain_denom_bounds hn hε0 hε1 hδ0 with ⟨h1m, _, _, _, hden_pos, hden_le_half⟩
  have hden_le := hden_le_half.trans (mul_le_mul_of_nonneg_left h1m hδ0.le)
  have hlog_mono := Real.log_le_log (div_pos (by positivity) (mul_pos hδ0 (by linarith)))
    (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 16 * (n : ℝ)) hden_pos hden_le)
  have h14 := totalMiniChainStates_le_eq14 hn hε0 hε1 hδ0 hδ1
  rw [show 4 * (4 * (n : ℝ)) = 16 * (n : ℝ) by ring] at h14
  have h24 := mul_le_mul_of_nonneg_left hlog_mono (by positivity : 0 ≤ 24 * (n : ℝ))
  have hexpand : 24 * (n : ℝ) * (1 + 1 / tildeEps ε) *
        Real.log (16 * (n : ℝ) / (δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε))) =
      24 * (n : ℝ) * Real.log (16 * (n : ℝ) / (δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε))) +
        (24 * (n : ℝ) / tildeEps ε) *
          Real.log (16 * (n : ℝ) / (δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε))) := by ring
  linarith
private theorem totalMiniChainStates_log_eq16_le {n : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    0 ≤ Real.log (16 * (n : ℝ) / (δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε))) ∧
      Real.log (16 * (n : ℝ) / (δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε))) ≤
        Real.log (40 * (n : ℝ) / δ) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases miniChain_denom_bounds hn hε0 hε1 hδ0 with ⟨_, _, hprod_ge, _, hden_pos, hden_le_half⟩
  refine ⟨Real.log_nonneg ((one_le_div hden_pos).mpr (by linarith)),
    Real.log_le_log (div_pos (by positivity) hden_pos) ?_⟩
  rw [div_le_div_iff₀ hden_pos hδ0]
  have h1 : (16 : ℝ) * δ ≤ 40 * (δ * (1 + tildeEps ε) * (1 / 2 - tildeEps ε)) := by
    have hmul := mul_le_mul_of_nonneg_left
      (show (16 : ℝ) ≤ 40 * ((1 + tildeEps ε) * (1 / 2 - tildeEps ε)) by linarith) hδ0.le
    linarith
  nlinarith
/-- Explicit $O((n / \varepsilon) \log(n / \delta))$ upper bound on $S$ for all $1 \le n$,
$0 < \varepsilon \le 1$, and $0 < \delta < 1 / 2$. -/
theorem totalMiniChainStates_le_eq16_of_le_one {n : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (totalMiniChainStates n ε δ : ℝ) ≤
      12 * (n : ℝ) + (13 * 24 * (n : ℝ) / ε) * Real.log (40 * (n : ℝ) / δ) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases totalMiniChainStates_log_eq16_le hn hε0 hε1 hδ0 hδ1 with ⟨hlog16_nonneg, hlog_le⟩
  have hcoeff_le : 1 + 1 / tildeEps ε ≤ 13 / ε := by
    rw [tildeEps_def, one_div_div, one_add_div hε0.ne']
    exact div_le_div_of_nonneg_right (by linarith) hε0.le
  have h15 := totalMiniChainStates_le_eq15 hn hε0 hε1 hδ0 hδ1
  have hA : 24 * (n : ℝ) * (1 + 1 / tildeEps ε) ≤ 13 * 24 * (n : ℝ) / ε :=
    (mul_le_mul_of_nonneg_left hcoeff_le (by positivity)).trans_eq (by ring)
  have hterm2 := (mul_le_mul_of_nonneg_right hA hlog16_nonneg).trans
    (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  linarith
/-- Explicit $O((n / \varepsilon) \log(n / \delta))$ upper bound on $S$ with constants $(9, 240)$
valid for $4 \le n$, $0 < \varepsilon \le 2 / 5$, and $0 < \delta < 1 / 2$. -/
theorem totalMiniChainStates_le_eq16 {n : ℕ} {ε δ : ℝ}
    (hn : 4 ≤ n) (hε0 : 0 < ε) (hε : ε ≤ 2 / 5) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (totalMiniChainStates n ε δ : ℝ) ≤
      9 * (n : ℝ) + (10 * 24 * (n : ℝ) / ε) * Real.log (40 * (n : ℝ) / δ) := by
  have hn1 : 1 ≤ n := by omega
  have hε1 : ε ≤ 1 := hε.trans (by norm_num)
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases totalMiniChainStates_log_eq16_le hn1 hε0 hε1 hδ0 hδ1 with ⟨hlog16_nonneg, hlog_le⟩
  have hcoeff_le : 1 + 1 / tildeEps ε ≤ 10 / ε := by
    rw [tildeEps_def, one_div_div, one_add_div hε0.ne']
    exact div_le_div_of_nonneg_right (by linarith) hε0.le
  have h15 := totalMiniChainStates_le_eq15 hn1 hε0 hε1 hδ0 hδ1
  have hA : 24 * (n : ℝ) * (1 + 1 / tildeEps ε) ≤ 10 * 24 * (n : ℝ) / ε :=
    (mul_le_mul_of_nonneg_left hcoeff_le (by positivity)).trans_eq (by ring)
  have hterm2 := (mul_le_mul_of_nonneg_right hA hlog16_nonneg).trans
    (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  linarith
/-- At $n = 10$, $\varepsilon = 4 / 5 \in (0, 1)$, and $\delta = 1 / 1000 \in (0, 1 / 2)$,
`totalMiniChainStates 10 (4 / 5) (1 / 1000)` strictly exceeds
$9n + \frac{10 \cdot 24 n}{\varepsilon} \log \frac{40n}{\delta}$. -/
theorem totalMiniChainStates_gt_eq16_counterexample :
    9 * (10 : ℝ) + (10 * 24 * (10 : ℝ) / (4 / 5 : ℝ)) *
        Real.log (40 * (10 : ℝ) / (1 / 1000 : ℝ)) <
      (totalMiniChainStates 10 (4 / 5) (1 / 1000) : ℝ) := by
  set L : ℝ := Real.log (40 * (10 : ℝ) / (1 / 1000 : ℝ))
  have hL_eq : 40 * (10 : ℝ) / (1 / 1000 : ℝ) = 400000 := by norm_num
  have hexp_third : Real.exp (1 / 3) ≤ 3 / 2 := by
    have h1 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3)) := by linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    have h2 : Real.exp (1 / 3) * Real.exp (-(1 / 3)) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 3)]
  have hexp1 : Real.exp 1 ≤ 27 / 8 := by
    rw [show (1 : ℝ) = ((3 : ℕ) : ℝ) * (1 / 3) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp_third 3).trans (by norm_num)
  have hexp10 : Real.exp 10 ≤ 400000 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 10).trans (by norm_num)
  have hL_ge : 10 ≤ L := by
    rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos 10) (by rw [hL_eq]; exact hexp10)
  have hlog_diff : L - 1 ≤ Real.log (3136000 / 9) := by
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog_le := Real.log_le_log (by norm_num)
      (show (400000 : ℝ) ≤ (3136000 / 9) * Real.exp 1 by linarith)
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at hlog_le
    dsimp [L]; rw [hL_eq]; linarith
  have ht : tildeEps (4 / 5) = 1 / 14 := by rw [tildeEps_def]; norm_num
  have hpe : subErrorProb 10 (1 / 1000) = 1 / 40000 := by
    rw [subErrorProb_eq_div_four_mul]; push_cast; norm_num
  have hN2_ge : 3 + 168 * (L - 1) ≤ (pairMiniChainStates 10 (4 / 5) (1 / 1000) : ℝ) := by
    rw [pairMiniChainStates_def, runsStateCount_def, ht, hpe]; push_cast
    have harg : (2 / ((1 / 40000 : ℝ) * (1 / 2 + 1 / 14 - 1 / (2 / (1 / 14))) *
        (1 - (1 / 2 + 1 / 14)))) = 3136000 / 9 := by norm_num
    rw [harg, show (2 / (1 / 14 : ℝ)) * (6 * Real.log (3136000 / 9)) =
        168 * Real.log (3136000 / 9) by ring]
    linarith [Nat.le_ceil (168 * Real.log (3136000 / 9))]
  have hN1_ge : (3 : ℝ) ≤ (firstMiniChainStates 10 (1 / 1000) : ℝ) := by
    exact_mod_cast three_le_firstMiniChainStates 10 (1 / 1000)
  have hrhs : 9 * (10 : ℝ) + (10 * 24 * (10 : ℝ) / (4 / 5 : ℝ)) * L = 90 + 3000 * L := by norm_num
  rw [hrhs, totalMiniChainStates_def]; push_cast; linarith

/-! ### 3. Explicit Concatenated $(2n + 1)$-Mini-Chain Machine -/

/-- Structured state space of the $(2n + 1)$-mini-chain uniformity tester. -/
inductive MiniChainState (n : ℕ) (ε δ : ℝ) : Type
  | chain1 (s : Fin (firstMiniChainStates n δ)) : MiniChainState n ε δ
  | pairChain (j : Fin (2 * n)) (s : Fin (pairMiniChainStates n ε δ)) : MiniChainState n ε δ
/-- Equivalence between `MiniChainState n ε δ` and the disjoint union of mini-chain states. -/
noncomputable def miniChainStateEquivSum (n : ℕ) (ε δ : ℝ) :
    MiniChainState n ε δ ≃
      Fin (firstMiniChainStates n δ) ⊕ (Fin (2 * n) × Fin (pairMiniChainStates n ε δ)) where
  toFun | .chain1 s => Sum.inl s | .pairChain j s => Sum.inr (j, s)
  invFun | Sum.inl s => .chain1 s | Sum.inr (j, s) => .pairChain j s
  left_inv st := by cases st <;> rfl
  right_inv x := by rcases x with s | ⟨j, s⟩ <;> rfl
/-- Explicit equivalence between `MiniChainState n ε δ` and `Fin (totalMiniChainStates n ε δ)`. -/
noncomputable def miniChainStateEquivFin (n : ℕ) (ε δ : ℝ) :
    MiniChainState n ε δ ≃ Fin (totalMiniChainStates n ε δ) :=
  (miniChainStateEquivSum n ε δ).trans
    ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)
/-- Decidable equality on `MiniChainState n ε δ` induced by `miniChainStateEquivFin`. -/
noncomputable instance instDecidableEqMiniChainState (n : ℕ) (ε δ : ℝ) :
    DecidableEq (MiniChainState n ε δ) := (miniChainStateEquivFin n ε δ).decidableEq
/-- `Fintype` instance on `MiniChainState n ε δ` induced by `miniChainStateEquivFin`. -/
noncomputable instance instFintypeMiniChainState (n : ℕ) (ε δ : ℝ) :
    Fintype (MiniChainState n ε δ) :=
  Fintype.ofEquiv (Fin (totalMiniChainStates n ε δ)) (miniChainStateEquivFin n ε δ).symm
/-- The cardinality of `MiniChainState n ε δ` equals `totalMiniChainStates n ε δ`. -/
@[simp] theorem card_miniChainState (n : ℕ) (ε δ : ℝ) :
    Fintype.card (MiniChainState n ε δ) = totalMiniChainStates n ε δ := by
  rw [Fintype.card_congr (miniChainStateEquivFin n ε δ), Fintype.card_fin]
/-- 1-indexed initial state of $\mathcal{S}_1$. -/
noncomputable def sInit1 (n : ℕ) (δ : ℝ) : ℕ :=
  runsStartState (firstMiniChainStates n δ) (1 / (2 * (n : ℝ))) (1 / (4 * (n : ℝ)))
theorem sInit1_def (n : ℕ) (δ : ℝ) : sInit1 n δ =
    runsStartState (firstMiniChainStates n δ) (1 / (2 * (n : ℝ))) (1 / (4 * (n : ℝ))) := by rfl
/-- 1-indexed initial state of each pairwise $\mathcal{S}_j$. -/
noncomputable def sInit2 (n : ℕ) (ε δ : ℝ) : ℕ :=
  runsStartState (pairMiniChainStates n ε δ) (1 / 2 + tildeEps ε) (1 / 2 + tildeEps ε / 2)
theorem sInit2_def (n : ℕ) (ε δ : ℝ) :
    sInit2 n ε δ = runsStartState (pairMiniChainStates n ε δ)
      (1 / 2 + tildeEps ε) (1 / 2 + tildeEps ε / 2) := by rfl
/-- Parameter and start-state bounds for $\mathcal{S}_1$ when $n \ge 1$ and $0 < \delta < 1$. -/
theorem firstMiniChain_runs_params {n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (0 : ℝ) < 1 / (2 * (n : ℝ)) ∧ 1 / (2 * (n : ℝ)) < 1 ∧
      (0 : ℝ) < 1 / (4 * (n : ℝ)) ∧ 1 / (4 * (n : ℝ)) < 1 ∧
      4 ≤ firstMiniChainStates n δ ∧ 2 ≤ sInit1 n δ ∧
      sInit1 n δ ≤ firstMiniChainStates n δ - 1 := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
  have hp1 : 1 / (2 * (n : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hq0 : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
  have hq1 : 1 / (4 * (n : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hN1 := four_le_firstMiniChainStates hn hδ0 hδ1
  exact ⟨hp0, hp1, hq0, hq1, hN1, two_le_runsStartState _ _ _,
    runsStartState_le_sub_one hp0 hp1 hq0 hq1 hN1⟩
/-- Parameter and start-state bounds for $\mathcal{S}_j$ ($n \ge 1$, $\varepsilon > 0$,
$0 < \delta < 1$). -/
theorem pairMiniChain_runs_params {n : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < 1 / 2 + tildeEps ε ∧ 1 / 2 + tildeEps ε < 1 ∧
      0 < 1 / 2 + tildeEps ε / 2 ∧ 1 / 2 + tildeEps ε / 2 < 1 ∧
      4 ≤ pairMiniChainStates n ε δ ∧ 2 ≤ sInit2 n ε δ ∧
      sInit2 n ε δ ≤ pairMiniChainStates n ε δ - 1 := by
  have ht_pos := tildeEps_pos hε; have ht_lt := tildeEps_lt_quarter hε.le
  have hp0 : 0 < 1 / 2 + tildeEps ε := by linarith
  have hp1 : 1 / 2 + tildeEps ε < 1 := by linarith
  have hq0 : 0 < 1 / 2 + tildeEps ε / 2 := by linarith
  have hq1 : 1 / 2 + tildeEps ε / 2 < 1 := by linarith
  have hN2 := four_le_pairMiniChainStates hn hε hδ0 hδ1
  exact ⟨hp0, hp1, hq0, hq1, hN2, two_le_runsStartState _ _ _,
    runsStartState_le_sub_one hp0 hp1 hq0 hq1 hN2⟩
/-- 0-indexed initial state in `Fin (firstMiniChainStates n δ)` of $\mathcal{S}_1$. -/
noncomputable def firstMiniChainStartFin (n : ℕ) (δ : ℝ) : Fin (firstMiniChainStates n δ) :=
  let N₁ := firstMiniChainStates n δ
  ⟨min (sInit1 n δ - 1) (N₁ - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos N₁) Nat.zero_lt_one)⟩
/-- For $n \ge 1$ and $0 < \delta < 1$, `(firstMiniChainStartFin n δ).val + 1 = sInit1 n δ`. -/
theorem firstMiniChainStartFin_val_add_one {n : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (firstMiniChainStartFin n δ).val + 1 = sInit1 n δ := by
  rcases firstMiniChain_runs_params hn hδ0 hδ1 with ⟨_, _, _, _, _, hs1, hs2⟩
  dsimp [firstMiniChainStartFin]; omega
/-- 0-indexed initial state in `Fin (pairMiniChainStates n ε δ)` of each $\mathcal{S}_j$. -/
noncomputable def pairMiniChainStartFin (n : ℕ) (ε δ : ℝ) : Fin (pairMiniChainStates n ε δ) :=
  let N₂ := pairMiniChainStates n ε δ
  ⟨min (sInit2 n ε δ - 1) (N₂ - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos N₂) Nat.zero_lt_one)⟩
/-- For $n \ge 1$, $\varepsilon > 0$, $0 < \delta < 1$, `(pairMiniChainStartFin n ε δ).val + 1` is
`sInit2 n ε δ`. -/
theorem pairMiniChainStartFin_val_add_one {n : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (pairMiniChainStartFin n ε δ).val + 1 = sInit2 n ε δ := by
  rcases pairMiniChain_runs_params hn hε hδ0 hδ1 with ⟨_, _, _, _, _, hs1, hs2⟩
  dsimp [pairMiniChainStartFin]; omega
/-- Initial state of the $(2n + 1)$-mini-chain machine. -/
noncomputable def miniChainInit (n : ℕ) (ε δ : ℝ) : MiniChainState n ε δ :=
  .chain1 (firstMiniChainStartFin n δ)
@[simp] theorem miniChainInit_eq (n : ℕ) (ε δ : ℝ) :
    miniChainInit n ε δ = .chain1 (firstMiniChainStartFin n δ) := by rfl
/-- Partner symbol $i' \in \mathrm{Fin}\,n$ compared against symbol $0$ in pairwise mini-chains. -/
def pairPartner {n : ℕ} [NeZero n] (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨min 1 (n - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
    (Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one)⟩ else i
/-- For any nonzero index $i \neq 0$, `pairPartner i = i`. -/
@[simp] theorem pairPartner_of_ne_zero {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0) :
    pairPartner i = i := by simp [pairPartner, hi]
/-- Whenever $n \ge 2$, `pairPartner i ≠ 0` for every $i \in \mathrm{Fin}\,n$. -/
theorem pairPartner_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : pairPartner i ≠ 0 := by
  dsimp [pairPartner]; split_ifs with h0
  · intro h; have h1 : min 1 (n - 1) = 0 := congrArg Fin.val h; omega
  · exact fun h ↦ h0 (congrArg Fin.val h)
/-- Bit fed to `runsStepNat` in pairwise mini-chain $j \in \mathrm{Fin}\,(2n)$. -/
def pairChainBit {n : ℕ} [NeZero n] (j : Fin (2 * n)) (m : Fin n) : Bool :=
  if j.val % 2 = 0 then (m == 0) else (m == pairPartner ⟨j.val / 2, by omega⟩)
theorem pairChainBit_def {n : ℕ} [NeZero n] (j : Fin (2 * n)) (m : Fin n) : pairChainBit j m =
    if j.val % 2 = 0 then (m == 0) else (m == pairPartner ⟨j.val / 2, by omega⟩) := by rfl
/-- Deterministic state transition function of the $(2n + 1)$-mini-chain uniformity tester. -/
noncomputable def miniChainStep (n : ℕ) [NeZero n] (ε δ : ℝ)
    (st : MiniChainState n ε δ) (m : Fin n) : MiniChainState n ε δ :=
  match st with
  | .chain1 s =>
    let N₁ := firstMiniChainStates n δ
    let x' := runsStepNat N₁ (sInit1 n δ) (s.val + 1) (m == 0)
    if N₁ ≤ x' then .pairChain ⟨0, by have := NeZero.pos n; omega⟩ (pairMiniChainStartFin n ε δ)
    else .chain1 ⟨min (x' - 1) (N₁ - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos N₁) Nat.zero_lt_one)⟩
  | .pairChain j s =>
    let i : Fin n := pairPartner ⟨j.val / 2, by omega⟩
    if m = 0 ∨ m = i then
      let N₂ := pairMiniChainStates n ε δ
      let x' := runsStepNat N₂ (sInit2 n ε δ) (s.val + 1) (pairChainBit j m)
      if x' ≤ 1 then
        if h : j.val + 1 < 2 * n then .pairChain ⟨j.val + 1, h⟩ (pairMiniChainStartFin n ε δ)
        else .pairChain j ⟨0, NeZero.pos N₂⟩
      else .pairChain j ⟨min (x' - 1) (N₂ - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos N₂) Nat.zero_lt_one)⟩
    else .pairChain j s
@[simp] theorem miniChainStep_chain1 (n : ℕ) [NeZero n] (ε δ : ℝ)
    (s : Fin (firstMiniChainStates n δ)) (m : Fin n) :
    miniChainStep n ε δ (.chain1 s) m =
      let N₁ := firstMiniChainStates n δ
      let x' := runsStepNat N₁ (sInit1 n δ) (s.val + 1) (m == 0)
      if N₁ ≤ x' then .pairChain ⟨0, by have := NeZero.pos n; omega⟩ (pairMiniChainStartFin n ε δ)
      else .chain1 ⟨min (x' - 1) (N₁ - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
        (Nat.sub_lt (NeZero.pos N₁) Nat.zero_lt_one)⟩ := by rfl
@[simp] theorem miniChainStep_pairChain (n : ℕ) [NeZero n] (ε δ : ℝ)
    (j : Fin (2 * n)) (s : Fin (pairMiniChainStates n ε δ)) (m : Fin n) :
    miniChainStep n ε δ (.pairChain j s) m =
      let i : Fin n := pairPartner ⟨j.val / 2, by omega⟩
      if m = 0 ∨ m = i then
        let N₂ := pairMiniChainStates n ε δ
        let x' := runsStepNat N₂ (sInit2 n ε δ) (s.val + 1) (pairChainBit j m)
        if x' ≤ 1 then
          if h : j.val + 1 < 2 * n then .pairChain ⟨j.val + 1, h⟩ (pairMiniChainStartFin n ε δ)
          else .pairChain j ⟨0, NeZero.pos N₂⟩
        else .pairChain j ⟨min (x' - 1) (N₂ - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
          (Nat.sub_lt (NeZero.pos N₂) Nat.zero_lt_one)⟩
      else .pairChain j s := by rfl
/-- Binary decision rule of the $(2n + 1)$-mini-chain tester on `MiniChainState n ε δ`. -/
def miniChainDecide (n : ℕ) (ε δ : ℝ) (st : MiniChainState n ε δ) : Bool :=
  match st with
  | .chain1 _ => true
  | .pairChain j s => !(decide (j.val + 1 = 2 * n) && decide (s.val = 0))
@[simp] theorem miniChainDecide_chain1 (n : ℕ) (ε δ : ℝ) (s : Fin (firstMiniChainStates n δ)) :
    miniChainDecide n ε δ (.chain1 s) = true := by rfl
@[simp] theorem miniChainDecide_pairChain (n : ℕ) (ε δ : ℝ)
    (j : Fin (2 * n)) (s : Fin (pairMiniChainStates n ε δ)) :
    miniChainDecide n ε δ (.pairChain j s) =
      !(decide (j.val + 1 = 2 * n) && decide (s.val = 0)) := by rfl
/-- At `s = 0` of $\mathcal{S}_1$, `miniChainStep` absorbs and outputs `true`. -/
theorem miniChainStep_chain1_absorb_H1 (n : ℕ) [NeZero n] (ε δ : ℝ) (m : Fin n) :
    let z : Fin (firstMiniChainStates n δ) := ⟨0, NeZero.pos _⟩
    miniChainStep n ε δ (.chain1 z) m = .chain1 z ∧
      miniChainDecide n ε δ (.chain1 z) = true := by
  intro z
  have hN1 := three_le_firstMiniChainStates n δ; have hz : z.val + 1 = 1 := rfl
  refine ⟨?_, rfl⟩; dsimp [miniChainStep]; split_ifs with h
  · exfalso; rw [hz, runsStepNat_one] at h; omega
  · congr 1; ext; dsimp [z]; rw [runsStepNat_one]; omega
/-- When `m ∉ {0, pairPartner ⟨j.val / 2, ...⟩}`, `miniChainStep` self-loops at `.pairChain j s`. -/
theorem miniChainStep_pairChain_self_loop (n : ℕ) [NeZero n] (ε δ : ℝ)
    (j : Fin (2 * n)) (s : Fin (pairMiniChainStates n ε δ)) (m : Fin n)
    (hm0 : m ≠ 0) (hmi : m ≠ pairPartner ⟨j.val / 2, by omega⟩) :
    miniChainStep n ε δ (.pairChain j s) m = .pairChain j s := by
  simp [miniChainStep, not_or.mpr ⟨hm0, hmi⟩]
/-- At `s = N₂ - 1` of $\mathcal{S}_{j+2}$, `miniChainStep` absorbs in `true`. -/
theorem miniChainStep_pairChain_absorb_H1 (n : ℕ) [NeZero n] (ε δ : ℝ)
    (j : Fin (2 * n)) (m : Fin n) :
    let N₂ := pairMiniChainStates n ε δ
    let top : Fin N₂ := ⟨N₂ - 1, Nat.sub_lt (NeZero.pos N₂) Nat.zero_lt_one⟩
    miniChainStep n ε δ (.pairChain j top) m = .pairChain j top ∧
      miniChainDecide n ε δ (.pairChain j top) = true := by
  intro N₂ top
  have hN2 : 3 ≤ N₂ := three_le_pairMiniChainStates n ε δ
  have hval : top.val + 1 = N₂ := by dsimp [top]; omega
  refine ⟨?_, by dsimp [miniChainDecide, top]; simp [show N₂ - 1 ≠ 0 by omega]⟩
  dsimp [miniChainStep]; split_ifs with hm h1
  · exfalso; rw [hval, runsStepNat_self_of_two_le (by omega)] at h1; omega
  · exfalso; rw [hval, runsStepNat_self_of_two_le (by omega)] at h1; omega
  · congr 1; ext; rw [Fin.val_mk, hval, runsStepNat_self_of_two_le (by omega)]; dsimp [top]; omega
  · rfl
/-- At `s = 0` of $\mathcal{S}_{2n+1}$ (`j.val + 1 = 2 * n`), `miniChainStep` absorbs in `false`. -/
theorem miniChainStep_pairChain_final_absorb_H0 (n : ℕ) [NeZero n] (ε δ : ℝ)
    (j : Fin (2 * n)) (hj : j.val + 1 = 2 * n) (m : Fin n) :
    let z : Fin (pairMiniChainStates n ε δ) := ⟨0, NeZero.pos _⟩
    miniChainStep n ε δ (.pairChain j z) m = .pairChain j z ∧
      miniChainDecide n ε δ (.pairChain j z) = false := by
  intro z
  have hnot_lt : ¬ j.val + 1 < 2 * n := by omega
  have hz : z.val + 1 = 1 := rfl
  refine ⟨?_, by simp [miniChainDecide, z, hj]⟩
  dsimp [miniChainStep]; split_ifs with hm h1
  · rfl
  · exfalso; rw [hz, runsStepNat_one] at h1; omega
  · rfl
/-- Predicate characterizing the absorbing states of `MiniChainState n ε δ`. -/
def IsMiniChainAbs (n : ℕ) (ε δ : ℝ) : MiniChainState n ε δ → Prop
  | .chain1 s => s.val = 0
  | .pairChain j s => s.val = pairMiniChainStates n ε δ - 1 ∨ (j.val + 1 = 2 * n ∧ s.val = 0)
@[simp] theorem isMiniChainAbs_chain1_iff (n : ℕ) (ε δ : ℝ) (s : Fin (firstMiniChainStates n δ)) :
    IsMiniChainAbs n ε δ (.chain1 s) ↔ s.val = 0 := by rfl
@[simp] theorem isMiniChainAbs_pairChain_iff (n : ℕ) (ε δ : ℝ)
    (j : Fin (2 * n)) (s : Fin (pairMiniChainStates n ε δ)) :
    IsMiniChainAbs n ε δ (.pairChain j s) ↔
      s.val = pairMiniChainStates n ε δ - 1 ∨ (j.val + 1 = 2 * n ∧ s.val = 0) := by rfl
/-- Every absorbing state in `IsMiniChainAbs n ε δ` is a fixed point of `miniChainStep`. -/
theorem isMiniChainAbs_step (n : ℕ) [NeZero n] (ε δ : ℝ)
    {st : MiniChainState n ε δ} (hst : IsMiniChainAbs n ε δ st) (m : Fin n) :
    miniChainStep n ε δ st m = st := by
  match st with
  | .chain1 s =>
    rcases (Fin.ext hst : s = ⟨0, NeZero.pos _⟩) with rfl
    exact (miniChainStep_chain1_absorb_H1 n ε δ m).1
  | .pairChain j s =>
    rcases hst with htop | ⟨hj, h0⟩
    · rcases (Fin.ext htop : s = ⟨_, Nat.sub_lt (NeZero.pos _) Nat.zero_lt_one⟩) with rfl
      exact (miniChainStep_pairChain_absorb_H1 n ε δ j m).1
    · rcases (Fin.ext h0 : s = ⟨0, NeZero.pos _⟩) with rfl
      exact (miniChainStep_pairChain_final_absorb_H0 n ε δ j hj m).1
private noncomputable def zeroRank (n : ℕ) (ε δ : ℝ) : MiniChainState n ε δ → ℕ
  | .chain1 s =>
    (2 * n + 1) * (pairMiniChainStates n ε δ + 1) + (firstMiniChainStates n δ - s.val)
  | .pairChain j s =>
    (2 * n - j.val) * (pairMiniChainStates n ε δ + 1) +
      if j.val % 2 = 0 then pairMiniChainStates n ε δ - s.val else s.val + 1
private theorem zeroRank_le (n : ℕ) (ε δ : ℝ) (st : MiniChainState n ε δ) :
    zeroRank n ε δ st ≤
      (2 * n + 1) * (pairMiniChainStates n ε δ + 1) + firstMiniChainStates n δ := by
  match st with
  | .chain1 s => dsimp [zeroRank]; omega
  | .pairChain j s =>
    dsimp [zeroRank]
    have hs : (if j.val % 2 = 0 then pairMiniChainStates n ε δ - s.val else s.val + 1) ≤
        pairMiniChainStates n ε δ := by split_ifs <;> omega
    linarith [Nat.mul_le_mul_right (pairMiniChainStates n ε δ + 1) (Nat.sub_le (2 * n) j.val)]
private theorem zeroRank_step0_lt {n : ℕ} [NeZero n] {ε δ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {st : MiniChainState n ε δ} (hst : ¬ IsMiniChainAbs n ε δ st) :
    zeroRank n ε δ (miniChainStep n ε δ st 0) < zeroRank n ε δ st := by
  have hn1 : 1 ≤ n := by omega
  match st with
  | .chain1 s =>
    dsimp [IsMiniChainAbs] at hst
    rcases firstMiniChain_runs_params hn1 hδ0 hδ1 with ⟨_, _, _, _, hN1, _, hs2⟩
    dsimp [miniChainStep]; simp only [beq_self_eq_true]; split_ifs with hge
    · dsimp [zeroRank]; rw [Nat.succ_mul (2 * n)]
      have hsub := Nat.sub_le (pairMiniChainStates n ε δ) (pairMiniChainStartFin n ε δ).val; omega
    · dsimp [zeroRank]
      have hltN : s.val + 1 < firstMiniChainStates n δ := by
        by_contra hnot
        have hEq : s.val + 1 = firstMiniChainStates n δ := by have := s.isLt; omega
        rw [hEq, runsStepNat_self_of_two_le (by omega)] at hge; exact hge le_rfl
      have hgt := runsStepNat_true_gt hs2 (by omega : 1 < s.val + 1) hltN; omega
  | .pairChain j s =>
    dsimp [IsMiniChainAbs] at hst; push Not at hst; rcases hst with ⟨hne_top, hnot_final⟩
    rcases pairMiniChain_runs_params hn1 hε hδ0 hδ1 with ⟨_, _, _, _, hN2, hs1, hs2⟩
    have hltN : s.val + 1 < pairMiniChainStates n ε δ := by have := s.isLt; omega
    simp only [miniChainStep_pairChain, true_or, ↓reduceIte]; split_ifs with hle1 hlt
    · dsimp [zeroRank]
      have h1 : (if (j.val + 1) % 2 = 0 then
          pairMiniChainStates n ε δ - (pairMiniChainStartFin n ε δ).val
          else (pairMiniChainStartFin n ε δ).val + 1) ≤ pairMiniChainStates n ε δ := by
        have := (pairMiniChainStartFin n ε δ).isLt; split_ifs <;> omega
      have h2 : 1 ≤ (if j.val % 2 = 0 then pairMiniChainStates n ε δ - s.val else s.val + 1) := by
        have := s.isLt; split_ifs <;> omega
      have h3 : (2 * n - (j.val + 1)) * (pairMiniChainStates n ε δ + 1) +
          (pairMiniChainStates n ε δ + 1) =
          (2 * n - j.val) * (pairMiniChainStates n ε δ + 1) := by
        rw [show 2 * n - j.val = (2 * n - (j.val + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    · have hj_eq : j.val + 1 = 2 * n := by omega
      have hs_ne0 := hnot_final hj_eq
      dsimp [zeroRank]; simp only [show j.val % 2 ≠ 0 by omega, ↓reduceIte]; omega
    · by_cases hj : j.val % 2 = 0
      · have hbit : pairChainBit j 0 = true := by simp [pairChainBit, hj]
        have hs_ne0 : s.val ≠ 0 := by intro h0; apply hle1; rw [hbit, h0]; simp
        have hgt := runsStepNat_true_gt hs2 (by omega : 1 < s.val + 1) hltN
        rw [← hbit] at hgt; dsimp [zeroRank]; simp only [hj, ↓reduceIte]; omega
      · let idx : Fin n := ⟨j.val / 2, by omega⟩
        have h0_ne : ((0 : Fin n) == pairPartner idx) = false :=
          beq_false_of_ne (pairPartner_ne_zero hn idx).symm
        have hbit : pairChainBit j 0 = false := by
          dsimp [pairChainBit]; simp only [hj, ↓reduceIte]; exact h0_ne
        have hs_ne0 : s.val ≠ 0 := by intro h0; apply hle1; rw [hbit, h0]; simp
        have hlt_self := runsStepNat_false_lt_self hs1 (by omega : 1 < s.val + 1) hltN
        rw [← hbit] at hlt_self; dsimp [zeroRank]; simp only [hj, ↓reduceIte]; omega
private theorem isMiniChainAbs_iterate_of_rank {n : ℕ} [NeZero n] {ε δ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ (k : ℕ) (st : MiniChainState n ε δ), zeroRank n ε δ st ≤ k →
      IsMiniChainAbs n ε δ ((fun x ↦ miniChainStep n ε δ x 0)^[k] st)
  | 0, st, hk => by
    dsimp; by_contra hnot; have hlt := zeroRank_step0_lt hn hε hδ0 hδ1 hnot; omega
  | k + 1, st, hk => by
    by_cases habs : IsMiniChainAbs n ε δ st
    · rw [Function.iterate_fixed (isMiniChainAbs_step n ε δ habs 0)]; exact habs
    · rw [Function.iterate_succ_apply]
      exact isMiniChainAbs_iterate_of_rank hn hε hδ0 hδ1 k (miniChainStep n ε δ st 0)
        (by have := zeroRank_step0_lt hn hε hδ0 hδ1 habs; omega)
/-- For $n \ge 2$, $\varepsilon > 0$, $0 < \delta < 1$, iterating `fun x ↦ miniChainStep n ε δ x 0`
for a uniform step bound $K$ reaches `IsMiniChainAbs n ε δ` from every state. -/
theorem exists_isMiniChainAbs_iterate_step0 {n : ℕ} [NeZero n] {ε δ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ K : ℕ, ∀ st : MiniChainState n ε δ,
      IsMiniChainAbs n ε δ ((fun x ↦ miniChainStep n ε δ x 0)^[K] st) :=
  ⟨(2 * n + 1) * (pairMiniChainStates n ε δ + 1) + firstMiniChainStates n δ, fun st ↦
    isMiniChainAbs_iterate_of_rank hn hε hδ0 hδ1 _ st (zeroRank_le n ε δ st)⟩
/-- Explicit deterministic $(2n + 1)$-mini-chain tester on `Fin (totalMiniChainStates n ε δ)`. -/
noncomputable def miniChainTester (n : ℕ) [NeZero n] (ε δ : ℝ) :
    DetUniformityTester (totalMiniChainStates n ε δ) n where
  sInit := miniChainStateEquivFin n ε δ (miniChainInit n ε δ)
  step s m :=
    miniChainStateEquivFin n ε δ (miniChainStep n ε δ ((miniChainStateEquivFin n ε δ).symm s) m)
  decide s := miniChainDecide n ε δ ((miniChainStateEquivFin n ε δ).symm s)
theorem miniChainTester_def (n : ℕ) [NeZero n] (ε δ : ℝ) : miniChainTester n ε δ =
    { sInit := miniChainStateEquivFin n ε δ (miniChainInit n ε δ)
      step := fun s m ↦ miniChainStateEquivFin n ε δ
        (miniChainStep n ε δ ((miniChainStateEquivFin n ε δ).symm s) m)
      decide := fun s ↦ miniChainDecide n ε δ ((miniChainStateEquivFin n ε δ).symm s) } := by rfl
@[simp] theorem miniChainTester_sInit (n : ℕ) [NeZero n] (ε δ : ℝ) :
    (miniChainTester n ε δ).sInit = miniChainStateEquivFin n ε δ (miniChainInit n ε δ) := by rfl
@[simp] theorem miniChainTester_step (n : ℕ) [NeZero n] (ε δ : ℝ)
    (s : Fin (totalMiniChainStates n ε δ)) (m : Fin n) :
    (miniChainTester n ε δ).step s m = miniChainStateEquivFin n ε δ
      (miniChainStep n ε δ ((miniChainStateEquivFin n ε δ).symm s) m) := by rfl
@[simp] theorem miniChainTester_decide (n : ℕ) [NeZero n] (ε δ : ℝ)
    (s : Fin (totalMiniChainStates n ε δ)) :
    (miniChainTester n ε δ).decide s =
      miniChainDecide n ε δ ((miniChainStateEquivFin n ε δ).symm s) := by rfl

end Papers.arxiv_2206_09395
