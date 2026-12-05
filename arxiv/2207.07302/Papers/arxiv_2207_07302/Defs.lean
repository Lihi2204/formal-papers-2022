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

public import PaperLib.Optimization.GameTheory.SimpleGame
public import PaperLib.Optimization.GameTheory.SimpleGameCoalitions
public import PaperLib.Optimization.GameTheory.SocialChoice
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Antichain
public import Mathlib.Order.PiLex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Simple Games, Ranking Solutions, and the LRM Solution

This module formalizes the core definitions from Section 2 and Section 3 of Michele Aleandri,
Vito Fragnelli, and Stefano Moretti,
*Lexicographic Ranking based on Minimal Winning Coalitions* (`arXiv:2207.07302v2`), reusing
canonical simple games (`GameTheory.Coalition.SimpleGame`), coalition operators
(`Finset.minCoalitions`), and total preorders (`GameTheory.WeakOrderPref`) from `PaperLib`:

- **Simple games and inclusion-minimal coalitions** (`SimpleGame`, `minCoalitions`).
- **Weighted majority games** (`SimpleGame.IsWeightedMajorityGame`, `SimpleGame.IsWeightedMajority`,
  `SimpleGame.weightedMajorityGame`, `SimpleGame.eq_ofWeightedMajority_of_isWeightedMajorityGame`).
- **Total preorders, lexicographic vector order, and ranking solutions** (`TotalPreorder`,
  `totalPreorderOfOrder`, `lexGe`, `lexGt`, `RankingSolution`, `rankingOfPowerIndex`).
- **Coalition-size profile vector and LRM** (`SimpleGame.sizeCount`, `SimpleGame.theta`,
  `lrmSolution`, `lrmSymm`, `lrmAsymm`, Definition 1 `\label{def:LRM}`).
-/

namespace Papers.arxiv_2207_07302

open Finset

/-- The inclusion-minimal operator $\mathrm{Min}\,\mathcal{F}$ on a finite family of coalitions
(`main.tex`, lines 239–242). -/
public abbrev minCoalitions {N : Type*} [DecidableEq N] := @Finset.minCoalitions N _

/-- A simple game `(N, v)` on a finite player type `N`, reusing
`GameTheory.Coalition.SimpleGame N` (`main.tex`,
lines 225–227). -/
public abbrev SimpleGame (N : Type*) [Fintype N] := GameTheory.Coalition.SimpleGame N

/-- A total preorder (ranking) on `N` ($\mathcal{T}^N$), reusing `GameTheory.WeakOrderPref N`
from `PaperLib.Optimization.GameTheory.SocialChoice` (`main.tex`,
lines 284–285). -/
public abbrev TotalPreorder (N : Type*) := GameTheory.WeakOrderPref N

/-- A ranking solution $R : \mathcal{SG}^N \to \mathcal{T}^N$ associates to every simple game
$v \in \mathcal{SG}^N$ a total preorder $R^v$ on $N$
(`main.tex`, lines 288–289). -/
public abbrev RankingSolution (N : Type*) [Fintype N] := SimpleGame N → TotalPreorder N

public section

/-! ### 1. Weighted majority games -/

section WeightedMajority

variable {N : Type*} [Fintype N]

/-- A simple game `(N, v)` is a weighted majority game with weight vector `w : N → ℝ` and quota
`q : ℝ` if `w_i ≥ 0` for all `i`, `q ≥ 0`, and a coalition `S ⊆ N` is winning if and only if
`∑ i ∈ S, w_i ≥ q` (`main.tex`, lines 243–245). -/
def SimpleGame.IsWeightedMajorityGame (v : SimpleGame N) (w : N → ℝ) (q : ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ 0 ≤ q ∧ ∀ S : Finset N, S ∈ v.winning ↔ q ≤ ∑ i ∈ S, w i

/-- Definitional expansion of `SimpleGame.IsWeightedMajorityGame`. -/
theorem SimpleGame.isWeightedMajorityGame_def (v : SimpleGame N) (w : N → ℝ) (q : ℝ) :
    v.IsWeightedMajorityGame w q =
      ((∀ i, 0 ≤ w i) ∧ 0 ≤ q ∧ ∀ S : Finset N, S ∈ v.winning ↔ q ≤ ∑ i ∈ S, w i) := by
  rfl

/-- Logical characterization of `SimpleGame.IsWeightedMajorityGame`. -/
@[simp, grind =]
theorem SimpleGame.isWeightedMajorityGame_iff {v : SimpleGame N} {w : N → ℝ} {q : ℝ} :
    v.IsWeightedMajorityGame w q ↔
      (∀ i, 0 ≤ w i) ∧ 0 ≤ q ∧ ∀ S : Finset N, S ∈ v.winning ↔ q ≤ ∑ i ∈ S, w i := by
  rw [SimpleGame.isWeightedMajorityGame_def]

/-- A simple game is a weighted majority game if there exist non-negative weights `w` and a
non-negative quota `q` representing it (`main.tex`, lines 243–245). -/
def SimpleGame.IsWeightedMajority (v : SimpleGame N) : Prop :=
  ∃ (w : N → ℝ) (q : ℝ), v.IsWeightedMajorityGame w q

/-- Definitional expansion of `SimpleGame.IsWeightedMajority`. -/
theorem SimpleGame.isWeightedMajority_def (v : SimpleGame N) :
    v.IsWeightedMajority = ∃ (w : N → ℝ) (q : ℝ), v.IsWeightedMajorityGame w q := by
  rfl

/-- Logical characterization of `SimpleGame.IsWeightedMajority`. -/
theorem SimpleGame.isWeightedMajority_iff {v : SimpleGame N} :
    v.IsWeightedMajority ↔ ∃ (w : N → ℝ) (q : ℝ), v.IsWeightedMajorityGame w q := by
  rw [SimpleGame.isWeightedMajority_def]

/-- Construction of a weighted majority simple game from non-negative weights `w : N → ℝ` and a
positive quota `q > 0` satisfied by the grand coalition `q ≤ ∑ i, w i`. -/
def SimpleGame.weightedMajorityGame (w : N → ℝ) (q : ℝ) (hw : ∀ i, 0 ≤ w i) (hq : 0 < q)
    (huniv : q ≤ ∑ i : N, w i) : SimpleGame N :=
  GameTheory.Coalition.SimpleGame.ofWeightedMajority q w hq hw huniv

/-- Definitional expansion of `SimpleGame.weightedMajorityGame`. -/
theorem SimpleGame.weightedMajorityGame_def (w : N → ℝ) (q : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hq : 0 < q) (huniv : q ≤ ∑ i : N, w i) :
    SimpleGame.weightedMajorityGame w q hw hq huniv =
      GameTheory.Coalition.SimpleGame.ofWeightedMajority q w hq hw huniv := by
  rfl

/-- Membership in the winning coalitions of `SimpleGame.weightedMajorityGame`. -/
@[simp, grind =]
theorem SimpleGame.mem_weightedMajorityGame_iff {w : N → ℝ} {q : ℝ}
    {hw : ∀ i, 0 ≤ w i} {hq : 0 < q} {huniv : q ≤ ∑ i : N, w i} {S : Finset N} :
    S ∈ (SimpleGame.weightedMajorityGame w q hw hq huniv).winning ↔ q ≤ ∑ i ∈ S, w i := by
  rw [SimpleGame.weightedMajorityGame_def,
    GameTheory.Coalition.SimpleGame.mem_ofWeightedMajority_iff]

/-- Every weighted majority game `(v, w, q)` has strictly positive quota `0 < q`, satisfies
`q ≤ ∑ i, w i`, and equals `GameTheory.Coalition.SimpleGame.ofWeightedMajority q w hq hw huniv`. -/
theorem SimpleGame.eq_ofWeightedMajority_of_isWeightedMajorityGame
    {v : SimpleGame N} {w : N → ℝ} {q : ℝ} (hwm : v.IsWeightedMajorityGame w q) :
    ∃ (hq : 0 < q) (huniv : q ≤ ∑ i, w i),
      v = GameTheory.Coalition.SimpleGame.ofWeightedMajority q w hq
        (SimpleGame.isWeightedMajorityGame_iff.mp hwm).1 huniv := by
  rcases SimpleGame.isWeightedMajorityGame_iff.mp hwm with ⟨hw, _, hS⟩
  have hq : 0 < q := by
    by_contra hle
    rw [not_lt] at hle
    have h0 : q ≤ ∑ i ∈ (∅ : Finset N), w i := by rw [Finset.sum_empty]; exact hle
    exact v.empty_notMem ((hS ∅).mpr h0)
  have huniv : q ≤ ∑ i, w i := (hS Finset.univ).mp v.univ_mem
  refine ⟨hq, huniv, GameTheory.Coalition.SimpleGame.ext_winning fun S ↦ ?_⟩
  rw [hS S, GameTheory.Coalition.SimpleGame.mem_ofWeightedMajority_iff]

end WeightedMajority

/-! ### 2. Total preorders, lexicographic vector order, and ranking solutions -/

/-- Two total preorders coincide if and only if their asymmetric (`Strict`) and symmetric
(`Indiff`) parts coincide. -/
theorem totalPreorder_ext_strict_indiff {N : Type*} {R₁ R₂ : TotalPreorder N}
    (hP : ∀ i j, R₁.Strict i j ↔ R₂.Strict i j)
    (hI : ∀ i j, R₁.Indiff i j ↔ R₂.Indiff i j) : R₁ = R₂ := by
  rw [GameTheory.WeakOrderPref.ext_rel_iff]
  intro i j
  rw [R₁.rel_iff_strict_or_indiff, R₂.rel_iff_strict_or_indiff, hP, hI]

/-- Pulling back a linear order `α` along any score map `f : N → α` produces a total preorder on `N`
with `i R j ↔ f j ≤ f i`. -/
def totalPreorderOfOrder {N α : Type*} [LinearOrder α] (f : N → α) : TotalPreorder N where
  rel i j := f j ≤ f i
  isPreferenceRel := Order.isPreferenceRel_iff.mpr
    ⟨fun i j ↦ le_total (f j) (f i), fun _ _ _ h1 h2 ↦ le_trans h2 h1⟩

/-- Evaluation of `totalPreorderOfOrder`. -/
@[simp]
theorem totalPreorderOfOrder_apply {N α : Type*} [LinearOrder α] (f : N → α) (i j : N) :
    totalPreorderOfOrder f i j ↔ f j ≤ f i :=
  Iff.rfl

/-- Symmetric part (`Indiff`) of `totalPreorderOfOrder f`: `f i = f j`. -/
theorem indiff_totalPreorderOfOrder {N α : Type*} [LinearOrder α] (f : N → α) (i j : N) :
    (totalPreorderOfOrder f).Indiff i j ↔ f i = f j := by
  simp only [GameTheory.WeakOrderPref.indiff_iff, totalPreorderOfOrder_apply, le_antisymm_iff,
    and_comm]

/-- Asymmetric part (`Strict`) of `totalPreorderOfOrder f`: `f j < f i`. -/
theorem strict_totalPreorderOfOrder {N α : Type*} [LinearOrder α] (f : N → α) (i j : N) :
    (totalPreorderOfOrder f).Strict i j ↔ f j < f i := by
  rw [GameTheory.WeakOrderPref.strict_iff, totalPreorderOfOrder_apply,
    totalPreorderOfOrder_apply, lt_iff_not_ge]
  exact and_iff_right_of_imp fun h ↦ le_of_not_ge h

/-- The lexicographic comparison $\mathbf{x} \ge_L \mathbf{y}$ on vectors `x y : Fin n → α`, defined
via Mathlib's `Lex (Fin n → α)` as `toLex y ≤ toLex x`
(`main.tex`, lines 285–286). -/
def lexGe {n : ℕ} {α : Type*} [LinearOrder α] (x y : Fin n → α) : Prop :=
  toLex y ≤ toLex x

/-- Definitional expansion of `lexGe`. -/
theorem lexGe_def {n : ℕ} {α : Type*} [LinearOrder α] (x y : Fin n → α) :
    lexGe x y = (toLex y ≤ toLex x) := by
  rfl

/-- The strict lexicographic comparison $\mathbf{x} >_L \mathbf{y}$ on vectors `x y : Fin n → α`,
defined via Mathlib's `Lex (Fin n → α)` as `toLex y < toLex x`. -/
def lexGt {n : ℕ} {α : Type*} [LinearOrder α] (x y : Fin n → α) : Prop :=
  toLex y < toLex x

/-- Definitional expansion of `lexGt`. -/
theorem lexGt_def {n : ℕ} {α : Type*} [LinearOrder α] (x y : Fin n → α) :
    lexGt x y = (toLex y < toLex x) := by
  rfl

/-- Explicit characterization of strict lexicographic comparison `lexGt x y`: there exists an index
`k` such that `x t = y t` for all `t < k` and `y k < x k`. -/
theorem lexGt_iff {n : ℕ} {α : Type*} [LinearOrder α] {x y : Fin n → α} :
    lexGt x y ↔ ∃ k : Fin n, (∀ t < k, x t = y t) ∧ y k < x k := by
  change Pi.Lex (· < ·) (· < ·) y x ↔ _
  simp only [Pi.Lex, eq_comm]

/-- Explicit characterization of $\mathbf{x} \ge_L \mathbf{y}$ matching the paper's formula
(`main.tex`, lines 285–286): either $\mathbf{x} = \mathbf{y}$ or
there exists $k$ such that $x_t = y_t$ for all $t < k$ and $x_k > y_k$. -/
theorem lexGe_iff {n : ℕ} {α : Type*} [LinearOrder α] {x y : Fin n → α} :
    lexGe x y ↔ x = y ∨ ∃ k : Fin n, (∀ t < k, x t = y t) ∧ y k < x k := by
  rw [lexGe, le_iff_eq_or_lt, EmbeddingLike.apply_eq_iff_eq, eq_comm]
  exact or_congr_right lexGt_iff

/-- The ranking solution $R_\phi$ underpinned by a real-valued power index
$\phi : \mathcal{SG}^N \to \mathbb{R}^N$: $i \, R^v_\phi \, j \iff \phi_i(v) \ge \phi_j(v)$
(`main.tex`, lines 291–292). -/
noncomputable def rankingOfPowerIndex {N : Type*} [Fintype N] (φ : SimpleGame N → N → ℝ) :
    RankingSolution N :=
  fun v ↦ totalPreorderOfOrder (φ v)

/-- Definitional expansion of `rankingOfPowerIndex`. -/
theorem rankingOfPowerIndex_def {N : Type*} [Fintype N] (φ : SimpleGame N → N → ℝ) :
    rankingOfPowerIndex φ = fun v ↦ totalPreorderOfOrder (φ v) := by
  rfl

/-- Evaluation of `rankingOfPowerIndex φ`. -/
@[simp]
theorem rankingOfPowerIndex_apply {N : Type*} [Fintype N] (φ : SimpleGame N → N → ℝ)
    (v : SimpleGame N) (i j : N) :
    rankingOfPowerIndex φ v i j ↔ φ v j ≤ φ v i := by
  rw [rankingOfPowerIndex_def, totalPreorderOfOrder_apply]

/-! ### 3. Coalition-size profile vector $\theta_v$ and the LRM solution $R_{\boldsymbol{l}}$ -/

section LRM

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The number $i_k = |\{S \in \mathcal{W}^v_{\min} : i \in S, |S| = k\}|$ of minimal winning
coalitions of cardinality `k` containing player `i`
(`main.tex`, line 300). -/
noncomputable def SimpleGame.sizeCount (v : SimpleGame N) (i : N) (k : ℕ) : ℕ :=
  ((v.minWinningCoalitionsOf i).filter fun S ↦ S.card = k).card

/-- Definitional expansion of `SimpleGame.sizeCount`. -/
theorem SimpleGame.sizeCount_def (v : SimpleGame N) (i : N) (k : ℕ) :
    v.sizeCount i k = ((v.minWinningCoalitionsOf i).filter fun S ↦ S.card = k).card := by
  rfl

/-- Equivalent filtration for `SimpleGame.sizeCount` directly over `v.minWinningCoalitions`. -/
theorem SimpleGame.sizeCount_eq_card_filter (v : SimpleGame N) (i : N) (k : ℕ) :
    v.sizeCount i k = (v.minWinningCoalitions.filter fun S ↦ i ∈ S ∧ S.card = k).card := by
  simp only [SimpleGame.sizeCount, GameTheory.Coalition.SimpleGame.minWinningCoalitionsOf_def,
    filter_filter]

/-- At size `k = 0`, `v.sizeCount i 0 = 0` because every minimal winning coalition is nonempty. -/
@[simp]
theorem SimpleGame.sizeCount_zero (v : SimpleGame N) (i : N) : v.sizeCount i 0 = 0 := by
  rw [SimpleGame.sizeCount_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
  intro S hS ⟨_, h0⟩
  exact (GameTheory.Coalition.SimpleGame.card_pos_of_mem_minWinningCoalitions hS).ne' h0

/-- For `k > Fintype.card N`, `v.sizeCount i k = 0`. -/
theorem SimpleGame.sizeCount_eq_zero_of_gt_card (v : SimpleGame N) (i : N) {k : ℕ}
    (hk : Fintype.card N < k) : v.sizeCount i k = 0 := by
  rw [SimpleGame.sizeCount_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
  intro S _ ⟨_, hcard⟩
  have hle : S.card ≤ Fintype.card N := S.card_le_univ
  omega

/-- The $n$-dimensional minimal winning coalition size profile vector
$\theta_v(i) = (i_1, \dots, i_n)$ associated to player `i` in `v`, indexed over
`m : Fin (Fintype.card N)` with component `m` equal to `v.sizeCount i (m.val + 1)`
(`main.tex`, line 300). -/
noncomputable def SimpleGame.theta (v : SimpleGame N) (i : N) (m : Fin (Fintype.card N)) : ℕ :=
  v.sizeCount i (m.val + 1)

/-- Definitional expansion of `SimpleGame.theta`. -/
theorem SimpleGame.theta_def (v : SimpleGame N) (i : N) :
    v.theta i = fun m : Fin (Fintype.card N) ↦ v.sizeCount i (m.val + 1) := by
  rfl

/-- Evaluation of `v.theta i m`. -/
@[simp, grind =]
theorem SimpleGame.theta_apply (v : SimpleGame N) (i : N) (m : Fin (Fintype.card N)) :
    v.theta i m = v.sizeCount i (m.val + 1) := by
  rfl

/-- Equality of profile vectors `v.theta i = v.theta j` is equivalent to equality of `v.sizeCount`
at all coalition sizes `k : ℕ`. -/
theorem SimpleGame.theta_eq_iff_forall_sizeCount (v : SimpleGame N) (i j : N) :
    v.theta i = v.theta j ↔ ∀ k : ℕ, v.sizeCount i k = v.sizeCount j k := by
  refine ⟨fun h k ↦ ?_, fun h ↦ funext fun m ↦ h (m.val + 1)⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [SimpleGame.sizeCount_zero]
  · by_cases hle : k ≤ Fintype.card N
    · have hm : k - 1 < Fintype.card N := by omega
      have h1 := congrFun h ⟨k - 1, hm⟩
      dsimp only [SimpleGame.theta] at h1
      rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)] at h1
    · rw [not_le] at hle
      rw [v.sizeCount_eq_zero_of_gt_card i hle, v.sizeCount_eq_zero_of_gt_card j hle]

/-- Definition 1 (`\label{def:LRM}`, `main.tex`, lines 303–309):
The Lexicographic Ranking based on Minimal winning coalitions (LRM) solution
$R_{\boldsymbol{l}} : \mathcal{SG}^N \to \mathcal{T}^N$, defined by
$i \, R_{\boldsymbol{l}}^v \, j \iff \theta_v(i) \ge_L \theta_v(j)$. -/
noncomputable def lrmSolution : RankingSolution N :=
  fun v ↦ totalPreorderOfOrder (fun i ↦ toLex (v.theta i))

/-- Definitional expansion of `lrmSolution`. -/
theorem lrmSolution_def :
    (lrmSolution : RankingSolution N) =
      fun v ↦ totalPreorderOfOrder (fun i ↦ toLex (v.theta i)) := by
  rfl

/-- The symmetric part $I_{\boldsymbol{l}}^v$ of the LRM solution $R_{\boldsymbol{l}}^v$
(`main.tex`, line 308). -/
def lrmSymm (v : SimpleGame N) (i j : N) : Prop :=
  (lrmSolution v).Indiff i j

/-- The asymmetric part $P_{\boldsymbol{l}}^v$ of the LRM solution $R_{\boldsymbol{l}}^v$
(`main.tex`, line 308). -/
def lrmAsymm (v : SimpleGame N) (i j : N) : Prop :=
  (lrmSolution v).Strict i j

/-- Definitional expansion of `lrmSymm`. -/
theorem lrmSymm_def (v : SimpleGame N) (i j : N) :
    lrmSymm v i j = (lrmSolution v).Indiff i j := by
  rfl

/-- Definitional expansion of `lrmAsymm`. -/
theorem lrmAsymm_def (v : SimpleGame N) (i j : N) :
    lrmAsymm v i j = (lrmSolution v).Strict i j := by
  rfl

/-- Evaluation of `lrmSolution v i j` in terms of `lexGe`. -/
@[simp, grind =]
theorem lrmSolution_apply (v : SimpleGame N) (i j : N) :
    lrmSolution v i j ↔ lexGe (v.theta i) (v.theta j) := by
  rw [lrmSolution_def, totalPreorderOfOrder_apply, lexGe_def]

/-- Characterization of the symmetric part $I_{\boldsymbol{l}}^v$:
$i \, I_{\boldsymbol{l}}^v \, j \iff \theta_v(i) = \theta_v(j)$. -/
@[simp, grind =]
theorem lrmSymm_iff (v : SimpleGame N) (i j : N) :
    lrmSymm v i j ↔ v.theta i = v.theta j := by
  simp only [lrmSymm, lrmSolution, indiff_totalPreorderOfOrder, EmbeddingLike.apply_eq_iff_eq]

/-- Characterization of the asymmetric part $P_{\boldsymbol{l}}^v$:
$i \, P_{\boldsymbol{l}}^v \, j \iff \theta_v(i) >_L \theta_v(j)$. -/
@[simp, grind =]
theorem lrmAsymm_iff (v : SimpleGame N) (i j : N) :
    lrmAsymm v i j ↔ lexGt (v.theta i) (v.theta j) :=
  strict_totalPreorderOfOrder (fun i ↦ toLex (v.theta i)) i j

end LRM

end

end Papers.arxiv_2207_07302
