module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Aleandri, Vito Fragnelli, Stefano
   Moretti, "Lexicographic Ranking based on Minimal Winning Coalitions", arXiv:2207.07302 (v2),
   https://arxiv.org/abs/2207.07302. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07302.Desirability
public import Papers.arxiv_2207_07302.Section2Examples

/-!
# Duality and the Criticality-Based Ranking

This module formalizes Section 5 of Michele Aleandri, Vito Fragnelli, and
Stefano Moretti, *Lexicographic Ranking based on Minimal Winning Coalitions*
(`arXiv:2207.07302v2`), building on `Papers.arxiv_2207_07302.Desirability` and
`Papers.arxiv_2207_07302.Section2Examples` while reusing
`GameTheory.Coalition.SimpleGame.IsBlocking`, `blockingCoalitions`, `minBlockingCoalitions`,
`dual`, and dual desirability invariance from
`PaperLib.Optimization.GameTheory.SimpleGameCoalitions`:

- **Player-containing minimal blocking coalitions and blocking size profiles**
  (`SimpleGame.minBlockingCoalitionsOf`, `SimpleGame.blockingSizeCount`, `SimpleGame.thetaStar`,
  `main.tex`, lines 630–631).
- **Criticality-based ranking solution** (Definition 3 `\label{def:critbased}`,
  `criticalitySolution`, `criticalitySymm`, `criticalityAsymm`, `main.tex`, lines 638–644) and
  the Section 5 example on `example1Game` (`minBlockingCoalitions_example1Game`,
  `mem_minBlockingCoalitions_example1Game_012`, `thetaStar_example1Game`,
  `criticalityRanking_example1Game`, `main.tex`, lines 648–664).
- **Dual coalition-size profiles and Proposition 3** (`\label{prop:coinc}`, `main.tex`,
  lines 670–681: `SimpleGame.sizeCount_dual`, `SimpleGame.blockingSizeCount_dual`,
  `SimpleGame.theta_dual`, `SimpleGame.thetaStar_dual`, `lrmSolution_eq_criticalitySolution_dual`,
  `criticalitySolution_eq_lrmSolution_dual`), and Proposition 4 (`\label{desdual}`, `main.tex`,
  lines 693–702: `desirable_dual_iff`, `strictlyDesirable_dual_iff`).
- **Coincidence and self-duality of $R_{\boldsymbol{l}}^v$ and $R_{\boldsymbol{c}}^v$ under total
  desirability and on weighted majority games** (Section 5 Corollary, `main.tex`, lines 704–706:
  `lrmSolution_eq_criticalitySolution_of_total`, `lrmSolution_selfDual_of_total`,
  `criticalitySolution_selfDual_of_total`,
  `lrmSolution_eq_criticalitySolution_of_isWeightedMajority`,
  `lrmSolution_selfDual_of_isWeightedMajority`,
  `criticalitySolution_selfDual_of_isWeightedMajority`, and Example 11 `\label{ex:weightcoinc}`,
  `main.tex`, lines 719–740: `minBlockingCoalitions_example4Game`, `thetaStar_example4Game`,
  `criticalityRanking_example4Game`).
-/

namespace Papers.arxiv_2207_07302

open Finset

public section

/-! ### 1. Blocking size profiles and the criticality-based ranking solution $R_{\boldsymbol{c}}$ -/

section BlockingProfiles

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The set of minimal blocking coalitions containing player `i`:
$\mathcal{B}^v_{\min}(i) = \{B \in \mathcal{B}^v_{\min} : i \in B\}$
(`main.tex`, lines 630–631). -/
noncomputable def SimpleGame.minBlockingCoalitionsOf (v : SimpleGame N) (i : N) :
    Finset (Finset N) :=
  v.minBlockingCoalitions.filter fun B ↦ i ∈ B

/-- Definitional expansion of `SimpleGame.minBlockingCoalitionsOf`. -/
theorem SimpleGame.minBlockingCoalitionsOf_def (v : SimpleGame N) (i : N) :
    v.minBlockingCoalitionsOf i = v.minBlockingCoalitions.filter fun B ↦ i ∈ B := by
  rfl

/-- Membership in `SimpleGame.minBlockingCoalitionsOf`. -/
@[simp, grind =]
theorem SimpleGame.mem_minBlockingCoalitionsOf {v : SimpleGame N} {i : N} {B : Finset N} :
    B ∈ v.minBlockingCoalitionsOf i ↔ B ∈ v.minBlockingCoalitions ∧ i ∈ B := by
  rw [SimpleGame.minBlockingCoalitionsOf_def, mem_filter]

/-- The number $i^*_k = |\{B \in \mathcal{B}^v_{\min} : i \in B, |B| = k\}|$ of minimal blocking
coalitions of cardinality `k` containing player `i`
(`main.tex`, line 631). -/
noncomputable def SimpleGame.blockingSizeCount (v : SimpleGame N) (i : N) (k : ℕ) : ℕ :=
  ((v.minBlockingCoalitionsOf i).filter fun B ↦ B.card = k).card

/-- Definitional expansion of `SimpleGame.blockingSizeCount`. -/
theorem SimpleGame.blockingSizeCount_def (v : SimpleGame N) (i : N) (k : ℕ) :
    v.blockingSizeCount i k =
      ((v.minBlockingCoalitionsOf i).filter fun B ↦ B.card = k).card := by
  rfl

/-- Equivalent filtration for `SimpleGame.blockingSizeCount` directly over
`v.minBlockingCoalitions`. -/
theorem SimpleGame.blockingSizeCount_eq_card_filter (v : SimpleGame N) (i : N) (k : ℕ) :
    v.blockingSizeCount i k =
      (v.minBlockingCoalitions.filter fun B ↦ i ∈ B ∧ B.card = k).card := by
  simp only [SimpleGame.blockingSizeCount_def, SimpleGame.minBlockingCoalitionsOf_def,
    filter_filter]

/-- The $n$-dimensional minimal blocking coalition size profile vector
$\theta^*_v(i) = (i^*_1, \dots, i^*_n)$ associated to player `i` in `v`, indexed over
`m : Fin (Fintype.card N)` with component `m` equal to `v.blockingSizeCount i (m.val + 1)`
(`main.tex`, line 631). -/
noncomputable def SimpleGame.thetaStar (v : SimpleGame N) (i : N)
    (m : Fin (Fintype.card N)) : ℕ :=
  v.blockingSizeCount i (m.val + 1)

/-- Definitional expansion of `SimpleGame.thetaStar`. -/
theorem SimpleGame.thetaStar_def (v : SimpleGame N) (i : N) :
    v.thetaStar i = fun m : Fin (Fintype.card N) ↦ v.blockingSizeCount i (m.val + 1) := by
  rfl

/-- Evaluation of `v.thetaStar i m`. -/
@[simp, grind =]
theorem SimpleGame.thetaStar_apply (v : SimpleGame N) (i : N) (m : Fin (Fintype.card N)) :
    v.thetaStar i m = v.blockingSizeCount i (m.val + 1) := by
  rfl

end BlockingProfiles

section CriticalityRanking

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Definition 3 (`\label{def:critbased}`, `main.tex`,
lines 638–644): The criticality-based ranking solution
$R_{\boldsymbol{c}} : \mathcal{SG}^N \to \mathcal{T}^N$, defined by
$i \, R_{\boldsymbol{c}}^v \, j \iff \theta^*_v(i) \ge_L \theta^*_v(j)$. -/
noncomputable def criticalitySolution : RankingSolution N :=
  fun v ↦ totalPreorderOfOrder (fun i ↦ toLex (v.thetaStar i))

/-- Definitional expansion of `criticalitySolution`. -/
theorem criticalitySolution_def :
    (criticalitySolution : RankingSolution N) =
      fun v ↦ totalPreorderOfOrder (fun i ↦ toLex (v.thetaStar i)) := by
  rfl

/-- The symmetric part $I_{\boldsymbol{c}}^v$ of the criticality-based ranking solution
$R_{\boldsymbol{c}}^v$ (`main.tex`, line 643). -/
def criticalitySymm (v : SimpleGame N) (i j : N) : Prop :=
  (criticalitySolution v).Indiff i j

/-- The asymmetric part $P_{\boldsymbol{c}}^v$ of the criticality-based ranking solution
$R_{\boldsymbol{c}}^v$ (`main.tex`, line 643). -/
def criticalityAsymm (v : SimpleGame N) (i j : N) : Prop :=
  (criticalitySolution v).Strict i j

/-- Definitional expansion of `criticalitySymm`. -/
theorem criticalitySymm_def (v : SimpleGame N) (i j : N) :
    criticalitySymm v i j = (criticalitySolution v).Indiff i j := by
  rfl

/-- Definitional expansion of `criticalityAsymm`. -/
theorem criticalityAsymm_def (v : SimpleGame N) (i j : N) :
    criticalityAsymm v i j = (criticalitySolution v).Strict i j := by
  rfl

/-- Evaluation of `criticalitySolution v i j` in terms of `lexGe`. -/
@[simp, grind =]
theorem criticalitySolution_apply (v : SimpleGame N) (i j : N) :
    criticalitySolution v i j ↔ lexGe (v.thetaStar i) (v.thetaStar j) := by
  rw [criticalitySolution_def, totalPreorderOfOrder_apply, lexGe_def]

/-- Characterization of the symmetric part $I_{\boldsymbol{c}}^v$:
$i \, I_{\boldsymbol{c}}^v \, j \iff \theta^*_v(i) = \theta^*_v(j)$. -/
@[simp, grind =]
theorem criticalitySymm_iff (v : SimpleGame N) (i j : N) :
    criticalitySymm v i j ↔ v.thetaStar i = v.thetaStar j := by
  rw [criticalitySymm_def, criticalitySolution_def, indiff_totalPreorderOfOrder,
    EmbeddingLike.apply_eq_iff_eq]

/-- Characterization of the asymmetric part $P_{\boldsymbol{c}}^v$:
$i \, P_{\boldsymbol{c}}^v \, j \iff \theta^*_v(i) >_L \theta^*_v(j)$. -/
@[simp, grind =]
theorem criticalityAsymm_iff (v : SimpleGame N) (i j : N) :
    criticalityAsymm v i j ↔ lexGt (v.thetaStar i) (v.thetaStar j) := by
  rw [criticalityAsymm_def, criticalitySolution_def, strict_totalPreorderOfOrder, lexGt_def]
  exact Iff.rfl

end CriticalityRanking

/-! ### 2. Dual coalition profiles, Proposition 3, and Corollary 1 -/

section DualityTheorems

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- For every player `i` and coalition size `k`,
`SimpleGame.sizeCount v.dual i k = v.blockingSizeCount i k`. -/
@[simp]
theorem SimpleGame.sizeCount_dual (v : SimpleGame N) (i : N) (k : ℕ) :
    SimpleGame.sizeCount v.dual i k = v.blockingSizeCount i k := by
  rw [SimpleGame.sizeCount_eq_card_filter,
    GameTheory.Coalition.SimpleGame.minWinningCoalitions_dual,
    SimpleGame.blockingSizeCount_eq_card_filter]

/-- For every player `i` and coalition size `k`,
`SimpleGame.blockingSizeCount v.dual i k = v.sizeCount i k`. -/
@[simp]
theorem SimpleGame.blockingSizeCount_dual (v : SimpleGame N) (i : N) (k : ℕ) :
    SimpleGame.blockingSizeCount v.dual i k = v.sizeCount i k := by
  rw [← SimpleGame.sizeCount_dual, GameTheory.Coalition.SimpleGame.dual_dual]

/-- The minimal winning coalition profile of $v^*$ equals the minimal blocking coalition profile of
$v$: $\theta_{v^*} = \theta^*_v$. -/
@[simp]
theorem SimpleGame.theta_dual (v : SimpleGame N) (i : N) :
    SimpleGame.theta v.dual i = v.thetaStar i := by
  ext m
  rw [SimpleGame.theta_apply, SimpleGame.thetaStar_apply, SimpleGame.sizeCount_dual]

/-- The minimal winning coalition profile of $v$ equals the minimal blocking coalition profile of
$v^*$: $\theta_v = \theta^*_{v^*}$ (`main.tex`, line 680). -/
@[simp]
theorem SimpleGame.thetaStar_dual (v : SimpleGame N) (i : N) :
    SimpleGame.thetaStar v.dual i = v.theta i := by
  rw [← SimpleGame.theta_dual, GameTheory.Coalition.SimpleGame.dual_dual]

/-- Proposition 3 (`\label{prop:coinc}`, `main.tex`, lines 670–681):
For any simple game $(N, v)$, the LRM solution coincides with the criticality-based ranking of the
dual game: $R_{\boldsymbol{l}}^v = R_{\boldsymbol{c}}^{v^*}$. -/
theorem lrmSolution_eq_criticalitySolution_dual (v : SimpleGame N) :
    lrmSolution v = criticalitySolution v.dual := by
  rw [GameTheory.WeakOrderPref.ext_rel_iff]
  intro i j
  rw [lrmSolution_apply, criticalitySolution_apply, SimpleGame.thetaStar_dual,
    SimpleGame.thetaStar_dual]

/-- Dual form of Proposition 3: for any simple game $(N, v)$,
$R_{\boldsymbol{c}}^v = R_{\boldsymbol{l}}^{v^*}$. -/
theorem criticalitySolution_eq_lrmSolution_dual (v : SimpleGame N) :
    criticalitySolution v = lrmSolution v.dual := by
  rw [lrmSolution_eq_criticalitySolution_dual, GameTheory.Coalition.SimpleGame.dual_dual]

/-- Proposition 4 (`\label{desdual}`, `main.tex`, lines 693–702):
passing to the dual game preserves Isbell desirability, $i \succeq^{v^*} j \iff i \succeq^v j$. -/
theorem desirable_dual_iff (v : SimpleGame N) (i j : N) :
    v.dual.Desirable i j ↔ v.Desirable i j :=
  GameTheory.Coalition.SimpleGame.desirable_dual_iff v i j

/-- Proposition 4 (`\label{desdual}`, `main.tex`, lines 693–702):
passing to the dual game preserves strict desirability, $i \succ^{v^*} j \iff i \succ^v j$. -/
theorem strictlyDesirable_dual_iff (v : SimpleGame N) (i j : N) :
    v.dual.StrictlyDesirable i j ↔ v.StrictlyDesirable i j :=
  GameTheory.Coalition.SimpleGame.strictlyDesirable_dual_iff v i j

/-- Section 5 Corollary (`main.tex`, lines 704–706): if $(N, v)$ is
a simple game such that the desirability relation $\succeq^v$ is total, then the LRM solution and
the criticality-based ranking coincide: $R_{\boldsymbol{l}}^v = R_{\boldsymbol{c}}^v$. -/
theorem lrmSolution_eq_criticalitySolution_of_total {v : SimpleGame N}
    (htot : ∀ i j, v.Desirable i j ∨ v.Desirable j i) :
    lrmSolution v = criticalitySolution v := by
  have htot_dual : ∀ i j, v.dual.Desirable i j ∨ v.dual.Desirable j i := fun i j ↦ by
    rw [desirable_dual_iff, desirable_dual_iff]
    exact htot i j
  rw [GameTheory.WeakOrderPref.ext_rel_iff]
  intro i j
  rw [criticalitySolution_eq_lrmSolution_dual,
    lrmSolution_iff_desirable_of_total htot,
    lrmSolution_iff_desirable_of_total htot_dual,
    desirable_dual_iff]

/-- Section 5 Corollary (`main.tex`, lines 704–706): if $(N, v)$ is
a simple game such that the desirability relation $\succeq^v$ is total, then the LRM solution is
self-dual: $R_{\boldsymbol{l}}^{v^*} = R_{\boldsymbol{l}}^v$. -/
theorem lrmSolution_selfDual_of_total {v : SimpleGame N}
    (htot : ∀ i j, v.Desirable i j ∨ v.Desirable j i) :
    lrmSolution v.dual = lrmSolution v := by
  rw [← criticalitySolution_eq_lrmSolution_dual, lrmSolution_eq_criticalitySolution_of_total htot]

/-- Section 5 Corollary (`main.tex`, lines 704–706): if $(N, v)$ is
a simple game such that the desirability relation $\succeq^v$ is total, then the criticality-based
ranking is self-dual: $R_{\boldsymbol{c}}^{v^*} = R_{\boldsymbol{c}}^v$. -/
theorem criticalitySolution_selfDual_of_total {v : SimpleGame N}
    (htot : ∀ i j, v.Desirable i j ∨ v.Desirable j i) :
    criticalitySolution v.dual = criticalitySolution v := by
  rw [← lrmSolution_eq_criticalitySolution_dual, lrmSolution_eq_criticalitySolution_of_total htot]

/-- On any weighted majority game $(N, v)$, the LRM solution and the criticality-based ranking
coincide: $R_{\boldsymbol{l}}^v = R_{\boldsymbol{c}}^v$
(`main.tex`, lines 704–706, 738). -/
theorem lrmSolution_eq_criticalitySolution_of_isWeightedMajority {v : SimpleGame N}
    (hwm : v.IsWeightedMajority) :
    lrmSolution v = criticalitySolution v := by
  obtain ⟨w, q, h⟩ := SimpleGame.isWeightedMajority_iff.mp hwm
  exact lrmSolution_eq_criticalitySolution_of_total
    (v.total_desirable_of_isWeightedMajorityGame h)

/-- On any weighted majority game $(N, v)$, the LRM solution is self-dual:
$R_{\boldsymbol{l}}^{v^*} = R_{\boldsymbol{l}}^v$
(`main.tex`, lines 704–706, 738). -/
theorem lrmSolution_selfDual_of_isWeightedMajority {v : SimpleGame N}
    (hwm : v.IsWeightedMajority) :
    lrmSolution v.dual = lrmSolution v := by
  obtain ⟨w, q, h⟩ := SimpleGame.isWeightedMajority_iff.mp hwm
  exact lrmSolution_selfDual_of_total (v.total_desirable_of_isWeightedMajorityGame h)

/-- On any weighted majority game $(N, v)$, the criticality-based ranking is self-dual:
$R_{\boldsymbol{c}}^{v^*} = R_{\boldsymbol{c}}^v$
(`main.tex`, lines 704–706, 738). -/
theorem criticalitySolution_selfDual_of_isWeightedMajority {v : SimpleGame N}
    (hwm : v.IsWeightedMajority) :
    criticalitySolution v.dual = criticalitySolution v := by
  obtain ⟨w, q, h⟩ := SimpleGame.isWeightedMajority_iff.mp hwm
  exact criticalitySolution_selfDual_of_total (v.total_desirable_of_isWeightedMajorityGame h)

end DualityTheorems

/-! ### 3. Section 5 examples (Examples 10 and 11) -/

section Section5Examples

/-- In the first Section 5 example (`main.tex`, lines 648–652),
for the simple game $(N, v)$ of Example 1 (`example1Game`), the minimal blocking coalitions are
$\mathcal{B}^v_{\min} = \{\{1, 4\}, \{1, 2, 3\}, \{1, 3, 5\}, \{2, 3, 4\}, \{2, 3, 5\}\}$. -/
theorem minBlockingCoalitions_example1Game :
    example1Game.minBlockingCoalitions =
      {{0, 3}, {0, 1, 2}, {0, 2, 4}, {1, 2, 3}, {1, 2, 4}} := by
  ext B
  rw [GameTheory.Coalition.SimpleGame.mem_minBlockingCoalitions]
  simp only [GameTheory.Coalition.SimpleGame.isBlocking_iff, mem_example1Game_winning_iff]
  revert B
  decide

/-- Membership of $\{1, 2, 3\}$ (`{0, 1, 2}`) in the minimal blocking coalitions of `example1Game`
(`main.tex`, lines 648–652). -/
theorem mem_minBlockingCoalitions_example1Game_012 :
    ({0, 1, 2} : Finset (Fin 5)) ∈ example1Game.minBlockingCoalitions := by
  rw [minBlockingCoalitions_example1Game]
  decide

/-- The minimal blocking coalition size profiles $\theta^*_v(i)$ for `example1Game`
(`main.tex`, lines 653–658):
$\theta^*_v(1) = (0, 1, 2, 0, 0)$, $\theta^*_v(2) = (0, 0, 3, 0, 0)$,
$\theta^*_v(3) = (0, 0, 4, 0, 0)$, $\theta^*_v(4) = (0, 1, 1, 0, 0)$, and
$\theta^*_v(5) = (0, 0, 2, 0, 0)$. -/
theorem thetaStar_example1Game (m : Fin 5) :
    example1Game.blockingSizeCount 0 (m.val + 1) = (![0, 1, 2, 0, 0] : Fin 5 → ℕ) m ∧
    example1Game.blockingSizeCount 1 (m.val + 1) = (![0, 0, 3, 0, 0] : Fin 5 → ℕ) m ∧
    example1Game.blockingSizeCount 2 (m.val + 1) = (![0, 0, 4, 0, 0] : Fin 5 → ℕ) m ∧
    example1Game.blockingSizeCount 3 (m.val + 1) = (![0, 1, 1, 0, 0] : Fin 5 → ℕ) m ∧
    example1Game.blockingSizeCount 4 (m.val + 1) = (![0, 0, 2, 0, 0] : Fin 5 → ℕ) m := by
  simp only [SimpleGame.blockingSizeCount_eq_card_filter, minBlockingCoalitions_example1Game]
  revert m
  decide

/-- The criticality-based ranking on `example1Game` satisfies the strict ordering
$1 \, P_{\boldsymbol{c}}^v \, 4 \, P_{\boldsymbol{c}}^v \, 3 \, P_{\boldsymbol{c}}^v \, 2 \,
P_{\boldsymbol{c}}^v \, 5$ (`main.tex`, lines 659–662). -/
theorem criticalityRanking_example1Game :
    criticalityAsymm example1Game 0 3 ∧
    criticalityAsymm example1Game 3 2 ∧
    criticalityAsymm example1Game 2 1 ∧
    criticalityAsymm example1Game 1 4 := by
  simp only [criticalityAsymm_iff, lexGt_iff, SimpleGame.thetaStar_apply]
  have hm (t : Fin (Fintype.card (Fin 5))) : t.val < 5 :=
    Nat.lt_of_lt_of_eq t.isLt (Fintype.card_fin 5)
  refine ⟨⟨⟨2, by simp⟩, fun t ht ↦ ?_, ?_⟩,
    ⟨⟨1, by simp⟩, fun t ht ↦ ?_, ?_⟩,
    ⟨⟨2, by simp⟩, fun t ht ↦ ?_, ?_⟩,
    ⟨⟨2, by simp⟩, fun t ht ↦ ?_, ?_⟩⟩
  · rw [(thetaStar_example1Game ⟨t.val, hm t⟩).1,
      (thetaStar_example1Game ⟨t.val, hm t⟩).2.2.2.1]
    rcases (by change t.val < 2 at ht; omega : t.val = 0 ∨ t.val = 1) with h | h <;> simp [h]
  · rw [(thetaStar_example1Game ⟨2, by omega⟩).1,
      (thetaStar_example1Game ⟨2, by omega⟩).2.2.2.1]; decide
  · rw [(thetaStar_example1Game ⟨t.val, hm t⟩).2.2.2.1,
      (thetaStar_example1Game ⟨t.val, hm t⟩).2.2.1]
    have h : t.val = 0 := by change t.val < 1 at ht; omega
    simp [h]
  · rw [(thetaStar_example1Game ⟨1, by omega⟩).2.2.2.1,
      (thetaStar_example1Game ⟨1, by omega⟩).2.2.1]; decide
  · rw [(thetaStar_example1Game ⟨t.val, hm t⟩).2.2.1,
      (thetaStar_example1Game ⟨t.val, hm t⟩).2.1]
    rcases (by change t.val < 2 at ht; omega : t.val = 0 ∨ t.val = 1) with h | h <;> simp [h]
  · rw [(thetaStar_example1Game ⟨2, by omega⟩).2.2.1,
      (thetaStar_example1Game ⟨2, by omega⟩).2.1]; decide
  · rw [(thetaStar_example1Game ⟨t.val, hm t⟩).2.1,
      (thetaStar_example1Game ⟨t.val, hm t⟩).2.2.2.2]
    rcases (by change t.val < 2 at ht; omega : t.val = 0 ∨ t.val = 1) with h | h <;> simp [h]
  · rw [(thetaStar_example1Game ⟨2, by omega⟩).2.1,
      (thetaStar_example1Game ⟨2, by omega⟩).2.2.2.2]; decide

/-- In Example 11 (`\label{ex:weightcoinc}`, `main.tex`,
lines 719–726), for the weighted majority game `example4Game`, the minimal blocking coalitions are
$\mathcal{B}^v_{\min} = \{\{1\}, \{2, 3, 4\}, \{2, 3, 5\}, \{2, 4, 5\}\}$. -/
theorem minBlockingCoalitions_example4Game :
    example4Game.minBlockingCoalitions = {{0}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}} := by
  ext B
  rw [GameTheory.Coalition.SimpleGame.mem_minBlockingCoalitions]
  simp only [GameTheory.Coalition.SimpleGame.isBlocking_iff, mem_example4Game_winning_iff]
  revert B
  decide

/-- In Example 11 (`\label{ex:weightcoinc}`, `main.tex`,
lines 727–732), the minimal blocking coalition size profiles $\theta^*_v(i)$ for `example4Game`
are: $\theta^*_v(1) = (1, 0, 0, 0, 0)$, $\theta^*_v(2) = (0, 0, 3, 0, 0)$, and
$\theta^*_v(3) = \theta^*_v(4) = \theta^*_v(5) = (0, 0, 2, 0, 0)$. -/
theorem thetaStar_example4Game (m : Fin 5) :
    example4Game.blockingSizeCount 0 (m.val + 1) = (![1, 0, 0, 0, 0] : Fin 5 → ℕ) m ∧
    example4Game.blockingSizeCount 1 (m.val + 1) = (![0, 0, 3, 0, 0] : Fin 5 → ℕ) m ∧
    example4Game.blockingSizeCount 2 (m.val + 1) = (![0, 0, 2, 0, 0] : Fin 5 → ℕ) m ∧
    example4Game.blockingSizeCount 3 (m.val + 1) = (![0, 0, 2, 0, 0] : Fin 5 → ℕ) m ∧
    example4Game.blockingSizeCount 4 (m.val + 1) = (![0, 0, 2, 0, 0] : Fin 5 → ℕ) m := by
  simp only [SimpleGame.blockingSizeCount_eq_card_filter, minBlockingCoalitions_example4Game]
  revert m
  decide

/-- In Example 11 (`\label{ex:weightcoinc}`, `main.tex`,
lines 733–738), $1 \, P_{\boldsymbol{c}}^v \, 2 \, P_{\boldsymbol{c}}^v \, 3 \,
I_{\boldsymbol{c}}^v \, 4 \, I_{\boldsymbol{c}}^v \, 5$, and $R_{\boldsymbol{l}}^v =
R_{\boldsymbol{c}}^v$ on `example4Game`. -/
theorem criticalityRanking_example4Game :
    lrmSolution example4Game = criticalitySolution example4Game ∧
    criticalityAsymm example4Game 0 1 ∧
    criticalityAsymm example4Game 1 2 ∧
    criticalitySymm example4Game 2 3 ∧
    criticalitySymm example4Game 3 4 := by
  have heq : lrmSolution example4Game = criticalitySolution example4Game :=
    lrmSolution_eq_criticalitySolution_of_isWeightedMajority
      (SimpleGame.isWeightedMajority_iff.mpr ⟨_, _, isWeightedMajorityGame_example4Game⟩)
  rcases lrm_eq_desirable_example4Game with ⟨h01, h12, h23, h34, _⟩
  rw [lrmAsymm_def] at h01 h12
  rw [lrmSymm_def] at h23 h34
  refine ⟨heq, ?_, ?_, ?_, ?_⟩
  · rw [criticalityAsymm_def, ← heq]; exact h01
  · rw [criticalityAsymm_def, ← heq]; exact h12
  · rw [criticalitySymm_def, ← heq]; exact h23
  · rw [criticalitySymm_def, ← heq]; exact h34

end Section5Examples

end

end Papers.arxiv_2207_07302
