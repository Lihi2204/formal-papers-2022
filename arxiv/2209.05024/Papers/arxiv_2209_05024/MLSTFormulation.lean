module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Carvalho, "QUBO formulations for
   NP-Hard spanning tree problems", arXiv:2209.05024 (v1), https://arxiv.org/abs/2209.05024.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05024.QuboIsing
public import Papers.arxiv_2209_05024.TreeCorrespondence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum and Maximum Leaf Spanning Tree QUBO Formulation and Sparsity (Section 5.3)

Formalizes the variable layout, iterated-logarithm slack counters, Hamiltonians, explicit QUBO
matrix representations, and `\mathcal{O}(|V|^3)` interaction sparsity bound of Section 5.3 of Ivan
Carvalho, *"QUBO formulations for NP-Hard spanning tree problems"* (`arXiv:2209.05024v1`):

1. Iterated-logarithm depth `D` reaching `M_D = 1` (`M_0 = |V| - 1`,
   `M_d = \lfloor \log_2(1 + M_{d-1}) \rfloor`), slack count `L = \sum_{d=1}^D (1 + M_d) \le 2 |V|`,
   and variable count `2 |V|^2 - |V| + L |V| - L`.
2. Both the literal paper counter `paperMlstCounter` (remainder weight `M_{d-1} + 1 - 2^{M_d}`)
   and the sharp repaired counter `mlstCounter` (remainder weight `M_{d-1} + 2 - 2^{M_d}`).
3. Explicit `Optimization.Qubo.quboObj` matrix/linear/constant forms for `mlstHamiltonian`,
   `maxLeafHamiltonian`, and `paperMlstHamiltonian`, plus the unconditional `16 |V|^3` bound on
   off-diagonal nonzero interactions.

## Main declarations

- `iterLogStep`, `iterLog2`, `mlstBitWidth`, `mlstDepth`, `mlstSlackPerPos`, `mlstSlackPerPos_le`.
- `MLSTVar`, `mlstVarEquiv`, `card_mlstVar`, `mlstPosX`, `mlstParY`, `mlstSlackZ`, `packMLSTVar`,
  `isBinaryVec_iff_mlst`.
- `paperMlstWeight`, `paperMlstCounter`, `mlstCounter`, `mlstBitSum`, `mlstCounterWeight`.
- `mlstTreeObj`, `mlstCounterPenaltyWith`, `mlstCounterPenalty`, `paperMlstCounterPenalty`,
  `mlstHamiltonianWith`, `mlstHamiltonian`, `maxLeafHamiltonian`, `paperMlstHamiltonian`,
  `paperMaxLeafHamiltonian`.
- `mlstQuboMatrixWith`, `mlstQuboLinearWith`, `mlstQuboConstWith`, `mlstQuboMatrix`,
  `mlstQuboLinear`, `mlstQuboConst`, `maxLeafQuboMatrix`, `maxLeafQuboLinear`, `maxLeafQuboConst`,
  `paperMlstQuboMatrix`, `paperMlstQuboLinear`, `paperMlstQuboConst`.
- `quboObj_mlstQuboMatrixWith_eq`, `quboObj_mlstQuboMatrix_eq`, `quboObj_maxLeafQuboMatrix_eq`,
  `quboObj_paperMlstQuboMatrix_eq`, `mlstInteracts`, `mlstQuboMatrix_interaction_card_le`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2209.05024v1`), Section 5.3
(`paper.tex:294-369`).

## Formalization Notes

- `paper.tex:309-311`: `paperMlstWeight` records the literal remainder `M_{d-1} + 1 - 2^{M_d}`
  (which vanishes when `M_{d-1} = 2^m - 1`), while `mlstCounterWeight` records the sharp repair
  `M_{d-1} + 2 - 2^{M_d} \ge 1`.
- `paper.tex:345`: `H_{Cst}^{(2)}` prints `|V|` as the upper index of `y`, interpreted consistently
  with `|V| - 1` as in `spanningStructuralPenalty`.
-/

public section

namespace Papers.arxiv_2209_05024

open scoped BigOperators
open PaperLib

section IteratedLog

private lemma add_one_lt_two_pow {x : ℕ} (hx : 2 ≤ x) : 1 + x < 2 ^ x := by
  induction x with
  | zero => omega
  | succ k ih =>
    rcases le_or_gt 2 k with hk | hk
    · have := ih hk; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ']; omega
    · have : k = 1 := by omega
      subst this; norm_num

private lemma two_mul_add_two_lt_two_pow_succ {k : ℕ} (hk : 2 ≤ k) : 2 * k + 2 < 2 ^ (k + 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases le_or_gt 2 m with hm | hm
    · have := ih hm; rw [pow_succ']; omega
    · have : m = 1 := by omega
      subst this; norm_num

private lemma log2_add_one_lt_self {x : ℕ} (hx : 2 ≤ x) : Nat.log2 (1 + x) < x :=
  (Nat.log2_lt (by omega)).mpr (add_one_lt_two_pow hx)

private lemma log2_add_one_le_half {x : ℕ} (hx : 4 ≤ x) : Nat.log2 (1 + x) ≤ x / 2 := by
  have hlt : 1 + x < 2 ^ (x / 2 + 1) := by
    have := two_mul_add_two_lt_two_pow_succ (by omega : 2 ≤ x / 2); omega
  have := (Nat.log2_lt (by omega)).mpr hlt; omega

/-- Iterated step sequence `x \mapsto \lfloor \log_2(1 + x) \rfloor` starting from `x`. -/
@[expose] def iterLogStep (x : ℕ) : ℕ → ℕ
  | 0 => x
  | d + 1 => Nat.log2 (1 + iterLogStep x d)

lemma iterLogStep_zero (x : ℕ) : iterLogStep x 0 = x := by rfl
lemma iterLogStep_succ (x d : ℕ) :
    iterLogStep x (d + 1) = Nat.log2 (1 + iterLogStep x d) := by rfl

lemma iterLogStep_succ_left (x d : ℕ) :
    iterLogStep x (d + 1) = iterLogStep (Nat.log2 (1 + x)) d := by
  induction d with | zero => rfl | succ d ih => rw [iterLogStep_succ, ih, iterLogStep_succ]

lemma one_le_iterLogStep {x : ℕ} (hx : 1 ≤ x) (d : ℕ) : 1 ≤ iterLogStep x d := by
  induction d with
  | zero => exact hx
  | succ d ih => rw [iterLogStep_succ]; exact (Nat.le_log2 (by omega)).mpr (by omega)

/-- Number of steps of `x \mapsto \lfloor \log_2(1 + x) \rfloor` until reaching `\le 1`. -/
def iterLog2 (x : ℕ) : ℕ :=
  if hx : x ≤ 1 then 0 else 1 + iterLog2 (Nat.log2 (1 + x))
termination_by x
decreasing_by exact log2_add_one_lt_self (by omega)

lemma iterLog2_of_le_one {x : ℕ} (hx : x ≤ 1) : iterLog2 x = 0 := by
  rw [iterLog2]; split_ifs; rfl

lemma iterLog2_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    iterLog2 x = 1 + iterLog2 (Nat.log2 (1 + x)) := by
  rw [iterLog2]; split_ifs with h <;> [omega; rfl]

private lemma iterLogStep_max_one_iterLog2 {x : ℕ} (hx : 1 ≤ x) :
    iterLogStep x (max 1 (iterLog2 x)) = 1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases le_or_gt x 1 with hx1 | hx2
    · have : x = 1 := by omega
      subst this; rw [iterLog2_of_le_one le_rfl]; decide
    · have hlog_lt := log2_add_one_lt_self hx2
      have hlog_ge : 1 ≤ Nat.log2 (1 + x) := (Nat.le_log2 (by omega)).mpr (by omega)
      rw [iterLog2_of_two_le hx2, max_eq_right (by omega), add_comm 1, iterLogStep_succ_left]
      rcases le_or_gt (Nat.log2 (1 + x)) 1 with h1 | h2
      · have h_eq : Nat.log2 (1 + x) = 1 := by omega
        rw [h_eq, iterLog2_of_le_one le_rfl, iterLogStep_zero]
      · have hpos : 1 ≤ iterLog2 (Nat.log2 (1 + x)) := by rw [iterLog2_of_two_le h2]; omega
        have hih := ih (Nat.log2 (1 + x)) hlog_lt hlog_ge; rwa [max_eq_right hpos] at hih

/-- Bit-width sequence `M_0 = n - 1`, `M_d = \lfloor \log_2(1 + M_{d-1}) \rfloor`
(`paper.tex:309`). -/
@[expose] def mlstBitWidth (n d : ℕ) : ℕ := iterLogStep (n - 1) d

lemma mlstBitWidth_def (n d : ℕ) : mlstBitWidth n d = iterLogStep (n - 1) d := by rfl
lemma mlstBitWidth_zero (n : ℕ) : mlstBitWidth n 0 = n - 1 := by rfl
lemma mlstBitWidth_succ (n d : ℕ) :
    mlstBitWidth n (d + 1) = Nat.log2 (1 + mlstBitWidth n d) := by rfl
lemma one_le_mlstBitWidth {n : ℕ} (hn : 2 ≤ n) (d : ℕ) : 1 ≤ mlstBitWidth n d :=
  one_le_iterLogStep (by omega) d

/-- Iterated-logarithm depth `D \ge 1` such that `M_D = 1` for all `n \ge 2`
(`paper.tex:305, 309`). -/
def mlstDepth (n : ℕ) : ℕ := max 1 (iterLog2 (n - 1))

lemma mlstDepth_def (n : ℕ) : mlstDepth n = max 1 (iterLog2 (n - 1)) := by rfl
lemma one_le_mlstDepth (n : ℕ) : 1 ≤ mlstDepth n := le_max_left 1 _
lemma mlstBitWidth_mlstDepth {n : ℕ} (hn : 2 ≤ n) : mlstBitWidth n (mlstDepth n) = 1 :=
  iterLogStep_max_one_iterLog2 (by omega)

/-- Number of slack variables `L = \sum_{d=1}^D (1 + M_d)` associated with one position
(`paper.tex:319`). -/
def mlstSlackPerPos (n : ℕ) : ℕ :=
  ∑ d : Fin (mlstDepth n), (1 + mlstBitWidth n (d.1 + 1))

lemma mlstSlackPerPos_def (n : ℕ) :
    mlstSlackPerPos n = ∑ d : Fin (mlstDepth n), (1 + mlstBitWidth n (d.1 + 1)) := by rfl

private lemma sum_iterLogStep_le (x : ℕ) (hx : 1 ≤ x) :
    (∑ d : Fin (max 1 (iterLog2 x)), (1 + iterLogStep x (d.1 + 1))) ≤ 2 * x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases le_or_gt x 3 with hx3 | hx4
    · rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl
      · rw [iterLog2_of_le_one (by omega)]; decide
      · rw [iterLog2_of_two_le (by omega), iterLog2_of_le_one (by decide)]; decide
      · rw [iterLog2_of_two_le (by omega), iterLog2_of_two_le (by decide),
          iterLog2_of_le_one (by decide)]; decide
    · have hlog_lt := log2_add_one_lt_self (by omega : 2 ≤ x)
      have hlog_half := log2_add_one_le_half hx4
      have hlog_ge2 : 2 ≤ Nat.log2 (1 + x) := (Nat.le_log2 (by omega)).mpr (by omega)
      have hiter_pos : 1 ≤ iterLog2 (Nat.log2 (1 + x)) := by
        rw [iterLog2_of_two_le hlog_ge2]; omega
      have hdepth : max 1 (iterLog2 x) = 1 + iterLog2 (Nat.log2 (1 + x)) := by
        rw [iterLog2_of_two_le (by omega : 2 ≤ x), max_eq_right (by omega)]
      have hrec := ih (Nat.log2 (1 + x)) hlog_lt (by omega)
      rw [max_eq_right hiter_pos] at hrec
      rw [hdepth, add_comm 1, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, zero_add]
      have htail :
          (∑ i : Fin (iterLog2 (Nat.log2 (1 + x))), (1 + iterLogStep x (i.1 + 1 + 1))) =
            ∑ i : Fin (iterLog2 (Nat.log2 (1 + x))),
              (1 + iterLogStep (Nat.log2 (1 + x)) (i.1 + 1)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [iterLogStep_succ_left]
      rw [htail]; change 1 + Nat.log2 (1 + x) + _ ≤ 2 * x; omega

/-- Linear bound `L \le 2 n` on slack variables per position for all `n \ge 2`, which drives the
unconditional `O(|V|^3)` interaction sparsity bound (`paper.tex:368`). -/
theorem mlstSlackPerPos_le {n : ℕ} (hn : 2 ≤ n) : mlstSlackPerPos n ≤ 2 * n := by
  rw [mlstSlackPerPos_def]; exact (sum_iterLogStep_le (n - 1) (by omega)).trans (by omega)

end IteratedLog

section VariablesAndCounters

/-- QUBO variables for Section 5.3 (`paper.tex:303-319`): position `x_{v, i}`, parent
`y_{v, j}`, and hierarchical degree-leaf slack variables `z_{d, i, j}`. -/
inductive MLSTVar (V : Type*) [Fintype V] where
  | pos (v : V) (i : Fin (Fintype.card V))
  | par (v : V) (j : Fin (Fintype.card V - 1))
  | slack (d : Fin (mlstDepth (Fintype.card V)))
      (i : Fin (Fintype.card V - 1))
      (j : Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1))
  deriving DecidableEq

/-- Equivalence unpacking `MLSTVar V` into a finite sum of product and sigma types. -/
@[expose]
def mlstVarEquiv (V : Type*) [Fintype V] :
    MLSTVar V ≃ (V × Fin (Fintype.card V)) ⊕ ((V × Fin (Fintype.card V - 1)) ⊕
      (Σ d : Fin (mlstDepth (Fintype.card V)),
        Fin (Fintype.card V - 1) × Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1))) where
  toFun
    | .pos v i => Sum.inl (v, i)
    | .par v j => Sum.inr (Sum.inl (v, j))
    | .slack d i j => Sum.inr (Sum.inr ⟨d, (i, j)⟩)
  invFun
    | Sum.inl (v, i) => .pos v i
    | Sum.inr (Sum.inl (v, j)) => .par v j
    | Sum.inr (Sum.inr ⟨d, (i, j)⟩) => .slack d i j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl

@[simp]
lemma mlstVarEquiv_pos {V : Type*} [Fintype V] (v : V) (i : Fin (Fintype.card V)) :
    mlstVarEquiv V (.pos v i) = Sum.inl (v, i) := rfl

@[simp]
lemma mlstVarEquiv_par {V : Type*} [Fintype V] (v : V) (j : Fin (Fintype.card V - 1)) :
    mlstVarEquiv V (.par v j) = Sum.inr (Sum.inl (v, j)) := rfl

@[simp]
lemma mlstVarEquiv_slack {V : Type*} [Fintype V]
    (d : Fin (mlstDepth (Fintype.card V))) (i : Fin (Fintype.card V - 1))
    (j : Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1)) :
    mlstVarEquiv V (.slack d i j) = Sum.inr (Sum.inr ⟨d, (i, j)⟩) := rfl

instance instFintypeMLSTVar (V : Type*) [Fintype V] : Fintype (MLSTVar V) :=
  Fintype.ofEquiv _ (mlstVarEquiv V).symm

/-- Exact variable count `2 |V|^2 - |V| + L |V| - L` (`paper.tex:319`). -/
theorem card_mlstVar (V : Type*) [Fintype V] [Nonempty V] :
    Fintype.card (MLSTVar V) = 2 * (Fintype.card V) ^ 2 - Fintype.card V +
      mlstSlackPerPos (Fintype.card V) * Fintype.card V - mlstSlackPerPos (Fintype.card V) := by
  set n := Fintype.card V; set L := mlstSlackPerPos n; have hn : 1 ≤ n := Fintype.card_pos
  rw [Fintype.card_congr (mlstVarEquiv V), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_fin]
  have hsigma :
      (∑ d : Fin (mlstDepth n),
          Fintype.card (Fin (n - 1) × Fin (mlstBitWidth n (d.1 + 1) + 1))) = (n - 1) * L := by
    simp only [Fintype.card_prod, Fintype.card_fin, ← Finset.mul_sum]
    dsimp only [L]
    rw [mlstSlackPerPos_def]
    exact congrArg ((n - 1) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hsigma]
  change n * n + (n * (n - 1) + (n - 1) * L) = 2 * n ^ 2 - n + L * n - L
  have h1 : n * n + n * (n - 1) + n = 2 * n ^ 2 := by
    cases n with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
  have h2 : (n - 1) * L = L * n - L := by rw [Nat.sub_mul, Nat.one_mul, mul_comm]
  have hL : L ≤ L * n := Nat.le_mul_of_pos_right L hn
  have h2n : n ≤ 2 * n ^ 2 := by have := Nat.le_mul_self n; omega
  omega

/-- Extract `x_{v, i}` matrix view from `u : MLSTVar V → ℝ`. -/
def mlstPosX {V : Type*} [Fintype V] (u : MLSTVar V → ℝ)
    (v : V) (i : Fin (Fintype.card V)) : ℝ := u (.pos v i)

/-- Extract `y_{v, j}` matrix view from `u : MLSTVar V → ℝ`. -/
def mlstParY {V : Type*} [Fintype V] (u : MLSTVar V → ℝ)
    (v : V) (j : Fin (Fintype.card V - 1)) : ℝ := u (.par v j)

/-- Extract `z_{d, i, j}` slack variables from `u : MLSTVar V → ℝ`. -/
def mlstSlackZ {V : Type*} [Fintype V] (u : MLSTVar V → ℝ)
    (d : Fin (mlstDepth (Fintype.card V))) (i : Fin (Fintype.card V - 1))
    (j : Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1)) : ℝ := u (.slack d i j)

@[simp] lemma mlstPosX_apply {V : Type*} [Fintype V] (u : MLSTVar V → ℝ) (v : V)
    (i : Fin (Fintype.card V)) : mlstPosX u v i = u (.pos v i) := by rfl
@[simp] lemma mlstParY_apply {V : Type*} [Fintype V] (u : MLSTVar V → ℝ) (v : V)
    (j : Fin (Fintype.card V - 1)) : mlstParY u v j = u (.par v j) := by rfl
@[simp] lemma mlstSlackZ_apply {V : Type*} [Fintype V] (u : MLSTVar V → ℝ)
    (d : Fin (mlstDepth (Fintype.card V))) (i : Fin (Fintype.card V - 1))
    (j : Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1)) :
    mlstSlackZ u d i j = u (.slack d i j) := by rfl

/-- Pack `(x, y, z)` into `MLSTVar V → ℝ`. -/
def packMLSTVar {V : Type*} [Fintype V]
    (x : V → Fin (Fintype.card V) → ℝ) (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (Fintype.card V - 1) → Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℝ) :
    MLSTVar V → ℝ
  | .pos v i => x v i | .par v j => y v j | .slack d i j => z d i j

@[simp] lemma mlstPosX_packMLSTVar {V : Type*} [Fintype V]
    (x : V → Fin (Fintype.card V) → ℝ) (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (Fintype.card V - 1) → Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℝ) :
    mlstPosX (packMLSTVar x y z) = x := by rfl
@[simp] lemma mlstParY_packMLSTVar {V : Type*} [Fintype V]
    (x : V → Fin (Fintype.card V) → ℝ) (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (Fintype.card V - 1) → Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℝ) :
    mlstParY (packMLSTVar x y z) = y := by rfl
@[simp] lemma mlstSlackZ_packMLSTVar {V : Type*} [Fintype V]
    (x : V → Fin (Fintype.card V) → ℝ) (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (Fintype.card V - 1) → Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℝ)
    (d : Fin (mlstDepth (Fintype.card V))) : mlstSlackZ (packMLSTVar x y z) d = z d := by rfl

lemma isBinaryVec_iff_mlst {V : Type*} [Fintype V] (u : MLSTVar V → ℝ) :
    UnitCommitment.IsBinaryVec u ↔ IsBinaryMatrix (mlstPosX u) ∧ IsBinaryMatrix (mlstParY u) ∧
      (∀ d i, UnitCommitment.IsBinaryVec (mlstSlackZ u d i)) := by
  rw [UnitCommitment.isBinaryVec_iff]
  refine ⟨fun hu ↦ ⟨fun v i ↦ hu (.pos v i), fun v j ↦ hu (.par v j),
    fun d i ↦ (UnitCommitment.isBinaryVec_iff _).mpr fun j ↦ hu (.slack d i j)⟩, ?_⟩
  rintro ⟨hx, hy, hz⟩ q
  cases q with
  | pos v i => exact hx v i
  | par v j => exact hy v j
  | slack d i j => exact (UnitCommitment.isBinaryVec_iff _).mp (hz d i) j

/-- Literal bit weight from `paper.tex:311`: remainder weight `M_{d-1} + 1 - 2^{M_d}`. -/
def paperMlstWeight (n : ℕ) (d : Fin (mlstDepth n))
    (j : Fin (mlstBitWidth n (d.1 + 1) + 1)) : ℕ :=
  if j.1 < mlstBitWidth n (d.1 + 1) then 2 ^ j.1
  else mlstBitWidth n d.1 + 1 - 2 ^ mlstBitWidth n (d.1 + 1)

lemma paperMlstWeight_def (n : ℕ) (d : Fin (mlstDepth n))
    (j : Fin (mlstBitWidth n (d.1 + 1) + 1)) :
    paperMlstWeight n d j = if j.1 < mlstBitWidth n (d.1 + 1) then 2 ^ j.1
      else mlstBitWidth n d.1 + 1 - 2 ^ mlstBitWidth n (d.1 + 1) := by rfl

/-- Literal degree/slack counter `\mathcal{Z}_{d,i}` from `paper.tex:311`. -/
def paperMlstCounter (n : ℕ) (d : Fin (mlstDepth n))
    (z : Fin (mlstBitWidth n (d.1 + 1) + 1) → ℝ) : ℝ :=
  ∑ j : Fin (mlstBitWidth n (d.1 + 1) + 1), (paperMlstWeight n d j : ℝ) * z j

lemma paperMlstCounter_def (n : ℕ) (d : Fin (mlstDepth n))
    (z : Fin (mlstBitWidth n (d.1 + 1) + 1) → ℝ) :
    paperMlstCounter n d z =
      ∑ j : Fin (mlstBitWidth n (d.1 + 1) + 1), (paperMlstWeight n d j : ℝ) * z j := by rfl

/-- Sharp repaired counter `\mathcal{Z}_{d,i}` using upper bound `B = 1 + M_{d-1}` (so
remainder weight is `M_{d-1} + 2 - 2^{M_d} \ge 1`, never vanishing). -/
def mlstCounter (n : ℕ) (d : Fin (mlstDepth n))
    (z : Fin (mlstBitWidth n (d.1 + 1) + 1) → ℝ) : ℝ :=
  boundedBinaryVal (1 + mlstBitWidth n d.1) z

lemma mlstCounter_def (n : ℕ) (d : Fin (mlstDepth n))
    (z : Fin (mlstBitWidth n (d.1 + 1) + 1) → ℝ) :
    mlstCounter n d z = boundedBinaryVal (1 + mlstBitWidth n d.1) z := by rfl

lemma mlstCounter_last_weight (n : ℕ) (d : Fin (mlstDepth n)) :
    boundedBinaryWeight (1 + mlstBitWidth n d.1) (Fin.last (mlstBitWidth n (d.1 + 1))) =
      mlstBitWidth n d.1 + 2 - 2 ^ mlstBitWidth n (d.1 + 1) := by
  have hlog : Nat.log2 (1 + mlstBitWidth n d.1) = mlstBitWidth n (d.1 + 1) := rfl
  change boundedBinaryWeight (1 + mlstBitWidth n d.1)
    (Fin.last (Nat.log2 (1 + mlstBitWidth n d.1))) = _
  rw [boundedBinaryWeight_def, Fin.val_last, hlog]
  simp only [lt_irrefl, ↓reduceIte]
  omega

/-- Active bit count `\mathcal{B}_{d,i} = \sum_{j=0}^{M_d} z_{d,i,j}` (`paper.tex:317`). -/
def mlstBitSum {m : ℕ} (z : Fin (m + 1) → ℝ) : ℝ := ∑ j : Fin (m + 1), z j

lemma mlstBitSum_def {m : ℕ} (z : Fin (m + 1) → ℝ) :
    mlstBitSum z = ∑ j : Fin (m + 1), z j := by rfl

end VariablesAndCounters

section HamiltoniansAndQubo

/-- Repaired bit weights `boundedBinaryWeight (1 + M_{d-1})` (`M_{d-1} + 2 - 2^{M_d}`
remainder). -/
def mlstCounterWeight (n : ℕ) (d : Fin (mlstDepth n))
    (j : Fin (mlstBitWidth n (d.1 + 1) + 1)) : ℕ :=
  boundedBinaryWeight (1 + mlstBitWidth n d.1) j

lemma mlstCounterWeight_def (n : ℕ) (d : Fin (mlstDepth n))
    (j : Fin (mlstBitWidth n (d.1 + 1) + 1)) :
    mlstCounterWeight n d j = boundedBinaryWeight (1 + mlstBitWidth n d.1) j := by rfl

/-- Index of the final slack layer `D - 1` (1-indexed `d = D`). -/
def mlstLastDepthIdx (n : ℕ) : Fin (mlstDepth n) :=
  ⟨mlstDepth n - 1, Nat.sub_lt (one_le_mlstDepth n) zero_lt_one⟩

lemma mlstLastDepthIdx_def (n : ℕ) :
    mlstLastDepthIdx n = ⟨mlstDepth n - 1, Nat.sub_lt (one_le_mlstDepth n) zero_lt_one⟩ := by rfl

lemma mlstLastDepthIdx_val_succ (n : ℕ) : (mlstLastDepthIdx n).1 + 1 = mlstDepth n := by
  have := one_le_mlstDepth n
  rw [mlstLastDepthIdx_def]
  change (mlstDepth n - 1) + 1 = mlstDepth n
  omega

/-- Index of the initial slack layer `0` (1-indexed `d = 1`). -/
def mlstFirstDepthIdx (n : ℕ) : Fin (mlstDepth n) := ⟨0, one_le_mlstDepth n⟩

lemma mlstFirstDepthIdx_def (n : ℕ) :
    mlstFirstDepthIdx n = ⟨0, one_le_mlstDepth n⟩ := by rfl

/-- Bit `z_{D, i, 0}` at position `i` (`paper.tex:328`). -/
def mlstFinalBit0 {V : Type*} [Fintype V] (u : MLSTVar V → ℝ)
    (i : Fin (Fintype.card V - 1)) : ℝ :=
  mlstSlackZ u (mlstLastDepthIdx (Fintype.card V)) i ⟨0, Nat.succ_pos _⟩

lemma mlstFinalBit0_def {V : Type*} [Fintype V] (u : MLSTVar V → ℝ)
    (i : Fin (Fintype.card V - 1)) :
    mlstFinalBit0 u i =
      mlstSlackZ u (mlstLastDepthIdx (Fintype.card V)) i ⟨0, Nat.succ_pos _⟩ := by rfl

/-- Bit `z_{D, i, 1}` at position `i` (`paper.tex:328`). -/
def mlstFinalBit1 {V : Type*} [Fintype V] (u : MLSTVar V → ℝ)
    (i : Fin (Fintype.card V - 1)) : ℝ :=
  if h : 1 ≤ mlstBitWidth (Fintype.card V) ((mlstLastDepthIdx (Fintype.card V)).1 + 1) then
    mlstSlackZ u (mlstLastDepthIdx (Fintype.card V)) i ⟨1, Nat.lt_succ_of_le h⟩
  else 0

lemma mlstFinalBit1_def {V : Type*} [Fintype V] (u : MLSTVar V → ℝ)
    (i : Fin (Fintype.card V - 1)) :
    mlstFinalBit1 u i =
      if h : 1 ≤ mlstBitWidth (Fintype.card V) ((mlstLastDepthIdx (Fintype.card V)).1 + 1) then
        mlstSlackZ u (mlstLastDepthIdx (Fintype.card V)) i ⟨1, Nat.lt_succ_of_le h⟩
      else 0 := by rfl

/-- Leaf-counting objective `H_{Tree}` (`paper.tex:328`). -/
def mlstTreeObj {V : Type*} [Fintype V] (lamB : ℝ) (u : MLSTVar V → ℝ) : ℝ :=
  lamB * (1 + ∑ i : Fin (Fintype.card V - 1), (1 - mlstFinalBit1 u i) * (1 - mlstFinalBit0 u i))

lemma mlstTreeObj_def {V : Type*} [Fintype V] (lamB : ℝ) (u : MLSTVar V → ℝ) :
    mlstTreeObj lamB u =
      lamB *
        (1 + ∑ i : Fin (Fintype.card V - 1), (1 - mlstFinalBit1 u i) * (1 - mlstFinalBit0 u i)) :=
  by rfl

/-- Generic counter value `\sum_j w_{d, j} z_{d, i, j}` parameterized by bit weights `w`. -/
def weightedSlackCounter {n : ℕ}
    (w : ∀ d : Fin (mlstDepth n), Fin (mlstBitWidth n (d.1 + 1) + 1) → ℕ)
    (d : Fin (mlstDepth n)) (z : Fin (mlstBitWidth n (d.1 + 1) + 1) → ℝ) : ℝ :=
  ∑ j : Fin (mlstBitWidth n (d.1 + 1) + 1), (w d j : ℝ) * z j

lemma weightedSlackCounter_def {n : ℕ}
    (w : ∀ d : Fin (mlstDepth n), Fin (mlstBitWidth n (d.1 + 1) + 1) → ℕ)
    (d : Fin (mlstDepth n)) (z : Fin (mlstBitWidth n (d.1 + 1) + 1) → ℝ) :
    weightedSlackCounter w d z =
      ∑ j : Fin (mlstBitWidth n (d.1 + 1) + 1), (w d j : ℝ) * z j := by rfl

lemma weightedSlackCounter_mlstCounterWeight (n : ℕ) (d : Fin (mlstDepth n))
    (z : Fin (mlstBitWidth n (d.1 + 1) + 1) → ℝ) :
    weightedSlackCounter (mlstCounterWeight n) d z = mlstCounter n d z := by rfl

lemma weightedSlackCounter_paperMlstWeight (n : ℕ) (d : Fin (mlstDepth n))
    (z : Fin (mlstBitWidth n (d.1 + 1) + 1) → ℝ) :
    weightedSlackCounter (paperMlstWeight n) d z = paperMlstCounter n d z := by rfl

/-- Parameterized hierarchical counter penalty `H_{Cst}^{(3)} / \lambda_A` (`paper.tex:351`). -/
def mlstCounterPenaltyWith {V : Type*} [Fintype V]
    (w : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℕ)
    (u : MLSTVar V → ℝ) : ℝ :=
  (∑ i : Fin (Fintype.card V - 1),
    (weightedSlackCounter w (mlstFirstDepthIdx (Fintype.card V))
        (mlstSlackZ u (mlstFirstDepthIdx (Fintype.card V)) i) +
      (if i.1 = 0 then (1 : ℝ) else 0) - ∑ v : V, mlstParY u v i) ^ 2) +
  ∑ d : Fin (mlstDepth (Fintype.card V)),
    if h : 1 ≤ d.1 then
      ∑ i : Fin (Fintype.card V - 1),
        (weightedSlackCounter w d (mlstSlackZ u d i) -
          mlstBitSum (mlstSlackZ u ⟨d.1 - 1, by omega⟩ i)) ^ 2
    else 0

lemma mlstCounterPenaltyWith_def {V : Type*} [Fintype V]
    (w : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℕ)
    (u : MLSTVar V → ℝ) :
    mlstCounterPenaltyWith w u =
      (∑ i : Fin (Fintype.card V - 1),
        (weightedSlackCounter w (mlstFirstDepthIdx (Fintype.card V))
            (mlstSlackZ u (mlstFirstDepthIdx (Fintype.card V)) i) +
          (if i.1 = 0 then (1 : ℝ) else 0) - ∑ v : V, mlstParY u v i) ^ 2) +
      ∑ d : Fin (mlstDepth (Fintype.card V)),
        if h : 1 ≤ d.1 then
          ∑ i : Fin (Fintype.card V - 1),
            (weightedSlackCounter w d (mlstSlackZ u d i) -
              mlstBitSum (mlstSlackZ u ⟨d.1 - 1, by omega⟩ i)) ^ 2
        else 0 := by rfl

/-- Repaired counter penalty `H_{Cst}^{(3)} / \lambda_A` with positive remainder weights. -/
def mlstCounterPenalty {V : Type*} [Fintype V] (u : MLSTVar V → ℝ) : ℝ :=
  mlstCounterPenaltyWith (mlstCounterWeight (Fintype.card V)) u

lemma mlstCounterPenalty_def {V : Type*} [Fintype V] (u : MLSTVar V → ℝ) :
    mlstCounterPenalty u =
      mlstCounterPenaltyWith (mlstCounterWeight (Fintype.card V)) u := by rfl

/-- Literal paper counter penalty `H_{Cst}^{(3)} / \lambda_A` (`paper.tex:311, 351`). -/
def paperMlstCounterPenalty {V : Type*} [Fintype V] (u : MLSTVar V → ℝ) : ℝ :=
  mlstCounterPenaltyWith (paperMlstWeight (Fintype.card V)) u

lemma paperMlstCounterPenalty_def {V : Type*} [Fintype V] (u : MLSTVar V → ℝ) :
    paperMlstCounterPenalty u =
      mlstCounterPenaltyWith (paperMlstWeight (Fintype.card V)) u := by rfl

/-- Generic MLST/MaxLeaf Hamiltonian parameterized by objective sign `sTree` and weights `w`. -/
def mlstHamiltonianWith {V : Type*} [Fintype V] (sTree : ℝ)
    (w : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) (u : MLSTVar V → ℝ) : ℝ :=
  sTree * mlstTreeObj lamB u +
    lamA * (nonEdgePenalty G (mlstPosX u) (mlstParY u) +
      spanningStructuralPenalty (mlstPosX u) (mlstParY u) + mlstCounterPenaltyWith w u)

lemma mlstHamiltonianWith_def {V : Type*} [Fintype V] (sTree : ℝ)
    (w : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) (u : MLSTVar V → ℝ) :
    mlstHamiltonianWith sTree w G lamA lamB u =
      sTree * mlstTreeObj lamB u +
        lamA * (nonEdgePenalty G (mlstPosX u) (mlstParY u) +
          spanningStructuralPenalty (mlstPosX u) (mlstParY u) + mlstCounterPenaltyWith w u) := by
  rfl

/-- Repaired Minimum Leaf Spanning Tree Hamiltonian (`paper.tex:357` with sharp remainder). -/
def mlstHamiltonian {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) (u : MLSTVar V → ℝ) : ℝ :=
  mlstHamiltonianWith 1 (mlstCounterWeight (Fintype.card V)) G lamA lamB u

lemma mlstHamiltonian_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) (u : MLSTVar V → ℝ) :
    mlstHamiltonian G lamA lamB u =
      mlstHamiltonianWith 1 (mlstCounterWeight (Fintype.card V)) G lamA lamB u := by rfl

/-- Repaired Maximum Leaf Spanning Tree Hamiltonian (`paper.tex:365` with sharp remainder). -/
def maxLeafHamiltonian {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) (u : MLSTVar V → ℝ) : ℝ :=
  mlstHamiltonianWith (-1) (mlstCounterWeight (Fintype.card V)) G lamA lamB u

lemma maxLeafHamiltonian_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) (u : MLSTVar V → ℝ) :
    maxLeafHamiltonian G lamA lamB u =
      mlstHamiltonianWith (-1) (mlstCounterWeight (Fintype.card V)) G lamA lamB u := by rfl

/-- Literal Minimum Leaf Spanning Tree Hamiltonian from `paper.tex:311, 357`. -/
def paperMlstHamiltonian {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) (u : MLSTVar V → ℝ) : ℝ :=
  mlstHamiltonianWith 1 (paperMlstWeight (Fintype.card V)) G lamA lamB u

lemma paperMlstHamiltonian_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) (u : MLSTVar V → ℝ) :
    paperMlstHamiltonian G lamA lamB u =
      mlstHamiltonianWith 1 (paperMlstWeight (Fintype.card V)) G lamA lamB u := by rfl

/-- Literal Maximum Leaf Spanning Tree Hamiltonian from `paper.tex:311, 365`. -/
def paperMaxLeafHamiltonian {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) (u : MLSTVar V → ℝ) : ℝ :=
  mlstHamiltonianWith (-1) (paperMlstWeight (Fintype.card V)) G lamA lamB u

lemma paperMaxLeafHamiltonian_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) (u : MLSTVar V → ℝ) :
    paperMaxLeafHamiltonian G lamA lamB u =
      mlstHamiltonianWith (-1) (paperMlstWeight (Fintype.card V)) G lamA lamB u := by rfl

private lemma quboObj_add {ι : Type*} [Fintype ι] (A₁ A₂ : Matrix ι ι ℝ) (b₁ b₂ : ι → ℝ)
    (c₁ c₂ : ℝ) (x : ι → ℝ) :
    Optimization.Qubo.quboObj (A₁ + A₂) (b₁ + b₂) (c₁ + c₂) x =
      Optimization.Qubo.quboObj A₁ b₁ c₁ x + Optimization.Qubo.quboObj A₂ b₂ c₂ x := by
  simp only [Optimization.Qubo.quboObj_eq_sum, Matrix.add_apply, Pi.add_apply]
  simp_rw [add_mul, Finset.sum_add_distrib]; ring

private lemma quboObj_smul {ι : Type*} [Fintype ι] (s : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (c : ℝ) (x : ι → ℝ) :
    Optimization.Qubo.quboObj (s • A) (s • b) (s * c) x =
      s * Optimization.Qubo.quboObj A b c x := by
  simp only [Optimization.Qubo.quboObj_eq_sum, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_add, Finset.mul_sum]; ring_nf

private lemma quboObj_sum {ι κ : Type*} [Fintype ι] (s : Finset κ) (A : κ → Matrix ι ι ℝ)
    (b : κ → ι → ℝ) (c : κ → ℝ) (x : ι → ℝ) :
    Optimization.Qubo.quboObj (∑ t ∈ s, A t) (∑ t ∈ s, b t) (∑ t ∈ s, c t) x =
      ∑ t ∈ s, Optimization.Qubo.quboObj (A t) (b t) (c t) x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      quboObj_add, ih]

private lemma quboObj_sum_zero {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (A : κ → Matrix ι ι ℝ) (x : ι → ℝ) :
    Optimization.Qubo.quboObj (∑ t ∈ s, A t) 0 0 x =
      ∑ t ∈ s, Optimization.Qubo.quboObj (A t) 0 0 x := by
  have hb : (0 : ι → ℝ) = ∑ _t ∈ s, (0 : ι → ℝ) := by simp only [Finset.sum_const_zero]
  have hc : (0 : ℝ) = ∑ _t ∈ s, (0 : ℝ) := by simp only [Finset.sum_const_zero]
  rw [hb, hc, quboObj_sum]
  simp only [Finset.sum_const_zero]

/-- Elementary single-entry QUBO matrix placing weight `c` at `(p₀, q₀)`. -/
@[expose]
def pairQuboMat {ι : Type*} [DecidableEq ι] (p₀ q₀ : ι) (c : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun p q ↦ if p = p₀ ∧ q = q₀ then c else 0

lemma pairQuboMat_def {ι : Type*} [DecidableEq ι] (p₀ q₀ : ι) (c : ℝ) :
    pairQuboMat p₀ q₀ c = Matrix.of fun p q ↦ if p = p₀ ∧ q = q₀ then c else 0 :=
  rfl

private lemma quboObj_pairQuboMat {ι : Type*} [Fintype ι] [DecidableEq ι] (p₀ q₀ : ι)
    (c : ℝ) (x : ι → ℝ) :
    Optimization.Qubo.quboObj (pairQuboMat p₀ q₀ c) 0 0 x = c * x p₀ * x q₀ := by
  rw [Optimization.Qubo.quboObj_eq_sum]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, pairQuboMat, Matrix.of_apply]
  rw [Finset.sum_eq_single p₀ _ (fun h ↦ absurd (Finset.mem_univ p₀) h),
    Finset.sum_eq_single q₀ _ (fun h ↦ absurd (Finset.mem_univ q₀) h)]
  · simp
  · intro q _ hq; simp [hq]
  · intro p _ hp; simp [hp]

/-- Off-diagonal QUBO quadratic matrix for `(C + \sum_p \alpha_p x_p)^2`. -/
@[expose]
def sqLinearQuboMat {ι : Type*} [DecidableEq ι] (α : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun p q ↦ if p ≠ q then α p * α q else 0

lemma sqLinearQuboMat_def {ι : Type*} [DecidableEq ι] (α : ι → ℝ) :
    sqLinearQuboMat α = Matrix.of fun p q ↦ if p ≠ q then α p * α q else 0 :=
  rfl

/-- Linear QUBO vector for `(C + \sum_p \alpha_p x_p)^2` on binary variables. -/
@[expose]
def sqLinearQuboLin {ι : Type*} (C : ℝ) (α : ι → ℝ) : ι → ℝ :=
  fun p ↦ 2 * C * α p + α p ^ 2

lemma sqLinearQuboLin_def {ι : Type*} (C : ℝ) (α : ι → ℝ) :
    sqLinearQuboLin C α = fun p ↦ 2 * C * α p + α p ^ 2 :=
  rfl

private lemma quboObj_sqLinear {ι : Type*} [Fintype ι] [DecidableEq ι] (C : ℝ) (α : ι → ℝ)
    {x : ι → ℝ} (hx : UnitCommitment.IsBinaryVec x) :
    Optimization.Qubo.quboObj (sqLinearQuboMat α) (sqLinearQuboLin C α) (C ^ 2) x =
      (C + ∑ p : ι, α p * x p) ^ 2 := by
  rw [Optimization.Qubo.quboObj_eq_sum]
  have hdiag : ∀ p : ι,
      (∑ q : ι, (if p ≠ q then α p * α q else 0) * x p * x q) +
        (2 * C * α p + α p ^ 2) * x p =
      (∑ q : ι, α p * x p * (α q * x q)) + 2 * C * (α p * x p) := by
    intro p
    have hxsq : x p * x p = x p := by simpa [sq] using hx.sq_eq p
    have hsplit : (∑ q : ι, α p * x p * (α q * x q)) =
        α p ^ 2 * x p + ∑ q : ι, (if p ≠ q then α p * α q else 0) * x p * x q := by
      have h1 : (∑ q : ι, α p * x p * (α q * x q)) =
          ∑ q : ι, ((if p = q then α p * α q * x p * x q else 0) +
            (if p ≠ q then α p * α q else 0) * x p * x q) :=
        Finset.sum_congr rfl fun q _ ↦ by by_cases hpq : p = q <;> simp [hpq] <;> ring
      rw [h1, Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_eq_single p _ (fun h ↦ absurd (Finset.mem_univ p) h)]
      · simp only [↓reduceIte]; calc
          α p * α p * x p * x p = α p * α p * (x p * x p) := by ring
          _ = α p ^ 2 * x p := by rw [hxsq]; ring
      · intro q _ hqp; simp [hqp.symm]
    rw [hsplit]; ring
  simp only [sqLinearQuboMat, sqLinearQuboLin, Matrix.of_apply, ← Finset.sum_add_distrib]
  simp_rw [hdiag, Finset.sum_add_distrib]
  have hsq : (∑ p : ι, ∑ q : ι, α p * x p * (α q * x q)) =
      (∑ p : ι, α p * x p) * (∑ q : ι, α q * x q) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsq, ← Finset.mul_sum]; ring

private lemma sum_piSingle_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (p₀ : ι) (c : ℝ)
    (u : ι → ℝ) : (∑ p : ι, (Pi.single p₀ c : ι → ℝ) p * u p) = c * u p₀ := by
  rw [Finset.sum_eq_single p₀ _ (fun h ↦ absurd (Finset.mem_univ p₀) h)]
  · simp
  · intro p _ hp; simp [hp]

private def permRowVec {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V) : MLSTVar V → ℝ :=
  -∑ i : Fin (Fintype.card V), Pi.single (.pos v₀ i) 1

private def permColVec {V : Type*} [Fintype V] [DecidableEq V]
    (i₀ : Fin (Fintype.card V)) : MLSTVar V → ℝ :=
  -∑ v : V, Pi.single (.pos v i₀) 1

private def parCountVec {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V) : MLSTVar V → ℝ :=
  (if h : 0 < Fintype.card V then -Pi.single (.pos v₀ ⟨0, h⟩) 1 else 0) -
    ∑ j : Fin (Fintype.card V - 1), Pi.single (.par v₀ j) 1

private def counterInitVec {V : Type*} [Fintype V] [DecidableEq V]
    (w : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℕ)
    (i₀ : Fin (Fintype.card V - 1)) : MLSTVar V → ℝ :=
  (∑ j : Fin (mlstBitWidth (Fintype.card V) ((mlstFirstDepthIdx (Fintype.card V)).1 + 1) + 1),
      Pi.single (.slack (mlstFirstDepthIdx (Fintype.card V)) i₀ j)
        (w (mlstFirstDepthIdx (Fintype.card V)) j : ℝ)) -
    ∑ v : V, Pi.single (.par v i₀) 1

private def counterStepVec {V : Type*} [Fintype V] [DecidableEq V]
    (w : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℕ)
    (d₀ : Fin (mlstDepth (Fintype.card V))) (hd₀ : 1 ≤ d₀.1)
    (i₀ : Fin (Fintype.card V - 1)) : MLSTVar V → ℝ :=
  (∑ j : Fin (mlstBitWidth (Fintype.card V) (d₀.1 + 1) + 1),
      Pi.single (.slack d₀ i₀ j) (w d₀ j : ℝ)) -
    ∑ k : Fin (mlstBitWidth (Fintype.card V) ((⟨d₀.1 - 1, by omega⟩ :
        Fin (mlstDepth (Fintype.card V))).1 + 1) + 1),
      Pi.single (.slack ⟨d₀.1 - 1, by omega⟩ i₀ k) 1

private lemma sum_permRowVec {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V)
    (u : MLSTVar V → ℝ) :
    (∑ p : MLSTVar V, permRowVec v₀ p * u p) = -∑ i : Fin (Fintype.card V), mlstPosX u v₀ i := by
  simp only [permRowVec, Pi.neg_apply, Finset.sum_apply, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_mul, Finset.sum_comm (s := Finset.univ), sum_piSingle_mul, one_mul, mlstPosX_apply]

private lemma sum_permColVec {V : Type*} [Fintype V] [DecidableEq V]
    (i₀ : Fin (Fintype.card V)) (u : MLSTVar V → ℝ) :
    (∑ p : MLSTVar V, permColVec i₀ p * u p) = -∑ v : V, mlstPosX u v i₀ := by
  simp only [permColVec, Pi.neg_apply, Finset.sum_apply, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_mul, Finset.sum_comm (s := Finset.univ), sum_piSingle_mul, one_mul, mlstPosX_apply]

private lemma sum_parCountVec {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V)
    (u : MLSTVar V → ℝ) :
    (∑ p : MLSTVar V, parCountVec v₀ p * u p) =
      -(if h : 0 < Fintype.card V then mlstPosX u v₀ ⟨0, h⟩ else 0) -
        ∑ j : Fin (Fintype.card V - 1), mlstParY u v₀ j := by
  simp only [parCountVec, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; congr 1
  · split_ifs <;> simp [sum_piSingle_mul, mlstPosX_apply]
  · simp [Finset.sum_mul, Finset.sum_comm (s := Finset.univ), sum_piSingle_mul, mlstParY_apply]

private lemma sum_counterInitVec {V : Type*} [Fintype V] [DecidableEq V]
    (w : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℕ)
    (i₀ : Fin (Fintype.card V - 1)) (u : MLSTVar V → ℝ) :
    (∑ p : MLSTVar V, counterInitVec w i₀ p * u p) =
      weightedSlackCounter w (mlstFirstDepthIdx (Fintype.card V))
        (mlstSlackZ u (mlstFirstDepthIdx (Fintype.card V)) i₀) - ∑ v : V, mlstParY u v i₀ := by
  simp only [counterInitVec, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm (f := fun p v ↦ (Pi.single (.par v i₀) (1 : ℝ) : MLSTVar V → ℝ) p * u p)]
  simp only [Finset.sum_comm (s := Finset.univ), sum_piSingle_mul, one_mul,
    weightedSlackCounter_def, mlstSlackZ_apply, mlstParY_apply]

private lemma sum_counterStepVec {V : Type*} [Fintype V] [DecidableEq V]
    (w : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℕ)
    (d₀ : Fin (mlstDepth (Fintype.card V))) (hd₀ : 1 ≤ d₀.1)
    (i₀ : Fin (Fintype.card V - 1)) (u : MLSTVar V → ℝ) :
    (∑ p : MLSTVar V, counterStepVec w d₀ hd₀ i₀ p * u p) =
      weightedSlackCounter w d₀ (mlstSlackZ u d₀ i₀) -
        mlstBitSum (mlstSlackZ u ⟨d₀.1 - 1, by omega⟩ i₀) := by
  simp only [counterStepVec, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_apply,
    Finset.sum_mul]
  have hs1 :
      (∑ p : MLSTVar V, ∑ j,
        (Pi.single (.slack d₀ i₀ j) (w d₀ j : ℝ) : MLSTVar V → ℝ) p * u p) =
      weightedSlackCounter w d₀ (mlstSlackZ u d₀ i₀) := by
    rw [Finset.sum_comm]
    simp only [sum_piSingle_mul, weightedSlackCounter_def, mlstSlackZ_apply]
  have hs2 :
      (∑ p : MLSTVar V, ∑ k,
        (Pi.single (.slack ⟨d₀.1 - 1, by omega⟩ i₀ k) (1 : ℝ) : MLSTVar V → ℝ) p * u p) =
      mlstBitSum (mlstSlackZ u ⟨d₀.1 - 1, by omega⟩ i₀) := by
    rw [Finset.sum_comm]
    simp only [sum_piSingle_mul, one_mul, mlstBitSum_def, mlstSlackZ_apply]
  rw [hs1, hs2]

private def treeQuboMat {V : Type*} [Fintype V] [DecidableEq V] (sTree lamB : ℝ) :
    Matrix (MLSTVar V) (MLSTVar V) ℝ :=
  if h1 : 1 ≤ mlstBitWidth (Fintype.card V) ((mlstLastDepthIdx (Fintype.card V)).1 + 1) then
    ∑ i : Fin (Fintype.card V - 1),
      pairQuboMat (.slack (mlstLastDepthIdx (Fintype.card V)) i ⟨1, Nat.lt_succ_of_le h1⟩)
        (.slack (mlstLastDepthIdx (Fintype.card V)) i ⟨0, Nat.succ_pos _⟩) (sTree * lamB)
  else 0

private def treeQuboLin {V : Type*} [Fintype V] [DecidableEq V] (sTree lamB : ℝ) :
    MLSTVar V → ℝ :=
  ∑ i : Fin (Fintype.card V - 1),
    -(sTree * lamB) • (Pi.single (.slack (mlstLastDepthIdx (Fintype.card V)) i
      ⟨0, Nat.succ_pos _⟩) 1 +
      if h1 : 1 ≤ mlstBitWidth (Fintype.card V) ((mlstLastDepthIdx (Fintype.card V)).1 + 1) then
        Pi.single (.slack (mlstLastDepthIdx (Fintype.card V)) i ⟨1, Nat.lt_succ_of_le h1⟩) 1
      else 0)

private def treeQuboConst {V : Type*} [Fintype V] (sTree lamB : ℝ) : ℝ :=
  sTree * lamB * (1 + (Fintype.card V - 1 : ℕ))

private def nonEdgeQuboMat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA : ℝ) : Matrix (MLSTVar V) (MLSTVar V) ℝ :=
  ∑ u : V, ∑ v : V, if ¬G.Adj u v then
    ∑ j : Fin (Fintype.card V - 1), pairQuboMat (.pos u ⟨j.1, by omega⟩) (.par v j) lamA
  else (0 : Matrix (MLSTVar V) (MLSTVar V) ℝ)

private def forwardQuboMat {V : Type*} [Fintype V] [DecidableEq V] (lamA : ℝ) :
    Matrix (MLSTVar V) (MLSTVar V) ℝ :=
  ∑ u : V, ∑ i : Fin (Fintype.card V), if 1 ≤ i.1 then
    ∑ j : Fin (Fintype.card V - 1),
      if i.1 ≤ j.1 then pairQuboMat (.pos u i) (.par u j) lamA
      else (0 : Matrix (MLSTVar V) (MLSTVar V) ℝ)
  else (0 : Matrix (MLSTVar V) (MLSTVar V) ℝ)

/-- Explicit QUBO quadratic matrix for `mlstHamiltonianWith sTree w G lamA lamB`. -/
def mlstQuboMatrixWith {V : Type*} [Fintype V] [DecidableEq V] (sTree : ℝ)
    (w : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) :
    Matrix (MLSTVar V) (MLSTVar V) ℝ :=
  treeQuboMat sTree lamB + nonEdgeQuboMat G lamA + forwardQuboMat lamA +
    lamA • ((∑ v : V, sqLinearQuboMat (permRowVec v)) +
      (∑ i : Fin (Fintype.card V), sqLinearQuboMat (permColVec i)) +
      (∑ v : V, sqLinearQuboMat (parCountVec v)) +
      (∑ i : Fin (Fintype.card V - 1), sqLinearQuboMat (counterInitVec w i)) +
      ∑ d : Fin (mlstDepth (Fintype.card V)),
        if hd : 1 ≤ d.1 then
          ∑ i : Fin (Fintype.card V - 1), sqLinearQuboMat (counterStepVec w d hd i)
        else (0 : Matrix (MLSTVar V) (MLSTVar V) ℝ))

/-- Explicit QUBO linear vector for `mlstHamiltonianWith sTree w G lamA lamB`. -/
def mlstQuboLinearWith {V : Type*} [Fintype V] [DecidableEq V] (sTree : ℝ)
    (w : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℕ)
    (lamA lamB : ℝ) : MLSTVar V → ℝ :=
  treeQuboLin sTree lamB +
    lamA • ((∑ v : V, sqLinearQuboLin 1 (permRowVec v)) +
      (∑ i : Fin (Fintype.card V), sqLinearQuboLin 1 (permColVec i)) +
      (∑ v : V, sqLinearQuboLin 1 (parCountVec v)) +
      (∑ i : Fin (Fintype.card V - 1),
        sqLinearQuboLin (if i.1 = 0 then 1 else 0) (counterInitVec w i)) +
      ∑ d : Fin (mlstDepth (Fintype.card V)),
        if hd : 1 ≤ d.1 then
          ∑ i : Fin (Fintype.card V - 1), sqLinearQuboLin 0 (counterStepVec w d hd i)
        else (0 : MLSTVar V → ℝ))

/-- Explicit QUBO constant offset for `mlstHamiltonianWith sTree w G lamA lamB`. -/
def mlstQuboConstWith {V : Type*} [Fintype V] (sTree lamA lamB : ℝ) : ℝ :=
  treeQuboConst (V := V) sTree lamB +
    lamA * ((Finset.univ.sum fun _ : V ↦ (1 : ℝ) ^ 2) +
      (Finset.univ.sum fun _ : Fin (Fintype.card V) ↦ (1 : ℝ) ^ 2) +
      (Finset.univ.sum fun _ : V ↦ (1 : ℝ) ^ 2) +
      (∑ i : Fin (Fintype.card V - 1), (if i.1 = 0 then (1 : ℝ) else 0) ^ 2) +
      ∑ d : Fin (mlstDepth (Fintype.card V)),
        if 1 ≤ d.1 then Finset.univ.sum fun _ : Fin (Fintype.card V - 1) ↦ (0 : ℝ) ^ 2 else 0)

/-- QUBO quadratic matrix for the repaired MLST formulation. -/
def mlstQuboMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) :
    Matrix (MLSTVar V) (MLSTVar V) ℝ :=
  mlstQuboMatrixWith 1 (mlstCounterWeight (Fintype.card V)) G lamA lamB

lemma mlstQuboMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) :
    mlstQuboMatrix G lamA lamB =
      mlstQuboMatrixWith 1 (mlstCounterWeight (Fintype.card V)) G lamA lamB := by rfl

/-- QUBO linear vector for the repaired MLST formulation. -/
def mlstQuboLinear {V : Type*} [Fintype V] [DecidableEq V] (lamA lamB : ℝ) :
    MLSTVar V → ℝ := mlstQuboLinearWith 1 (mlstCounterWeight (Fintype.card V)) lamA lamB

lemma mlstQuboLinear_def {V : Type*} [Fintype V] [DecidableEq V] (lamA lamB : ℝ) :
    mlstQuboLinear lamA lamB =
      mlstQuboLinearWith 1 (mlstCounterWeight (Fintype.card V)) lamA lamB := by rfl

/-- QUBO constant offset for the repaired MLST formulation. -/
def mlstQuboConst {V : Type*} [Fintype V] (lamA lamB : ℝ) : ℝ :=
  mlstQuboConstWith (V := V) 1 lamA lamB

lemma mlstQuboConst_def {V : Type*} [Fintype V] (lamA lamB : ℝ) :
    mlstQuboConst (V := V) lamA lamB = mlstQuboConstWith (V := V) 1 lamA lamB := by rfl

/-- QUBO quadratic matrix for the repaired Maximum Leaf Spanning Tree formulation. -/
def maxLeafQuboMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) :
    Matrix (MLSTVar V) (MLSTVar V) ℝ :=
  mlstQuboMatrixWith (-1) (mlstCounterWeight (Fintype.card V)) G lamA lamB

lemma maxLeafQuboMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) :
    maxLeafQuboMatrix G lamA lamB =
      mlstQuboMatrixWith (-1) (mlstCounterWeight (Fintype.card V)) G lamA lamB := by rfl

/-- QUBO linear vector for the repaired Maximum Leaf Spanning Tree formulation. -/
def maxLeafQuboLinear {V : Type*} [Fintype V] [DecidableEq V] (lamA lamB : ℝ) :
    MLSTVar V → ℝ := mlstQuboLinearWith (-1) (mlstCounterWeight (Fintype.card V)) lamA lamB

lemma maxLeafQuboLinear_def {V : Type*} [Fintype V] [DecidableEq V] (lamA lamB : ℝ) :
    maxLeafQuboLinear lamA lamB =
      mlstQuboLinearWith (-1) (mlstCounterWeight (Fintype.card V)) lamA lamB := by rfl

/-- QUBO constant offset for the repaired Maximum Leaf Spanning Tree formulation. -/
def maxLeafQuboConst {V : Type*} [Fintype V] (lamA lamB : ℝ) : ℝ :=
  mlstQuboConstWith (V := V) (-1) lamA lamB

lemma maxLeafQuboConst_def {V : Type*} [Fintype V] (lamA lamB : ℝ) :
    maxLeafQuboConst (V := V) lamA lamB = mlstQuboConstWith (V := V) (-1) lamA lamB := by rfl

/-- QUBO quadratic matrix for the literal `paper.tex:311` MLST formulation. -/
def paperMlstQuboMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) :
    Matrix (MLSTVar V) (MLSTVar V) ℝ :=
  mlstQuboMatrixWith 1 (paperMlstWeight (Fintype.card V)) G lamA lamB

lemma paperMlstQuboMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) :
    paperMlstQuboMatrix G lamA lamB =
      mlstQuboMatrixWith 1 (paperMlstWeight (Fintype.card V)) G lamA lamB := by rfl

/-- QUBO linear vector for the literal `paper.tex:311` MLST formulation. -/
def paperMlstQuboLinear {V : Type*} [Fintype V] [DecidableEq V] (lamA lamB : ℝ) :
    MLSTVar V → ℝ := mlstQuboLinearWith 1 (paperMlstWeight (Fintype.card V)) lamA lamB

lemma paperMlstQuboLinear_def {V : Type*} [Fintype V] [DecidableEq V] (lamA lamB : ℝ) :
    paperMlstQuboLinear lamA lamB =
      mlstQuboLinearWith 1 (paperMlstWeight (Fintype.card V)) lamA lamB := by rfl

/-- QUBO constant offset for the literal `paper.tex:311` MLST formulation. -/
def paperMlstQuboConst {V : Type*} [Fintype V] (lamA lamB : ℝ) : ℝ :=
  mlstQuboConstWith (V := V) 1 lamA lamB

lemma paperMlstQuboConst_def {V : Type*} [Fintype V] (lamA lamB : ℝ) :
    paperMlstQuboConst (V := V) lamA lamB = mlstQuboConstWith (V := V) 1 lamA lamB := by rfl

private lemma quboObj_treeQubo_eq {V : Type*} [Fintype V] [DecidableEq V]
    (sTree lamB : ℝ) (u : MLSTVar V → ℝ) :
    Optimization.Qubo.quboObj (treeQuboMat sTree lamB) (treeQuboLin sTree lamB)
        (treeQuboConst (V := V) sTree lamB) u = sTree * mlstTreeObj lamB u := by
  rw [Optimization.Qubo.quboObj_eq_sum]
  have hquad : (∑ p : MLSTVar V, ∑ q : MLSTVar V, treeQuboMat sTree lamB p q * u p * u q) =
      sTree * lamB * ∑ i : Fin (Fintype.card V - 1), mlstFinalBit1 u i * mlstFinalBit0 u i := by
    rw [treeQuboMat]; split_ifs with h1
    · have h := quboObj_sum_zero Finset.univ
        (fun i : Fin (Fintype.card V - 1) ↦
          pairQuboMat (.slack (mlstLastDepthIdx (Fintype.card V)) i ⟨1, Nat.lt_succ_of_le h1⟩)
            (.slack (mlstLastDepthIdx (Fintype.card V)) i ⟨0, Nat.succ_pos _⟩) (sTree * lamB)) u
      simp only [Optimization.Qubo.quboObj_eq_sum, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero] at h
      rw [h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpair := quboObj_pairQuboMat
        (.slack (mlstLastDepthIdx (Fintype.card V)) i ⟨1, Nat.lt_succ_of_le h1⟩)
        (.slack (mlstLastDepthIdx (Fintype.card V)) i ⟨0, Nat.succ_pos _⟩) (sTree * lamB) u
      simp only [Optimization.Qubo.quboObj_eq_sum, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero] at hpair
      rw [hpair, mlstFinalBit1_def, mlstFinalBit0_def]
      simp only [h1, ↓reduceDIte, mlstSlackZ_apply]
      ring
    · simp only [mlstFinalBit1_def, mlstFinalBit0_def, h1, ↓reduceDIte, zero_mul,
        Finset.sum_const_zero, mul_zero, Matrix.zero_apply]
  have hlin : (∑ p : MLSTVar V, treeQuboLin sTree lamB p * u p) =
      -(sTree * lamB) *
        ∑ i : Fin (Fintype.card V - 1), (mlstFinalBit1 u i + mlstFinalBit0 u i) := by
    simp only [treeQuboLin, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h1
    · simp only [mul_add, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        mul_assoc, ← Finset.mul_sum, sum_piSingle_mul, mlstFinalBit1_def, mlstFinalBit0_def,
        h1, ↓reduceDIte, mlstSlackZ_apply]
      ring
    · simp only [Pi.zero_apply, add_zero, mul_add, neg_mul, Finset.sum_neg_distrib,
        mul_assoc, ← Finset.mul_sum, sum_piSingle_mul, mlstFinalBit1_def, mlstFinalBit0_def,
        h1, ↓reduceDIte, mlstSlackZ_apply]
      ring
  rw [hquad, hlin, treeQuboConst, mlstTreeObj_def]
  have hsum :
      (∑ i : Fin (Fintype.card V - 1), (1 - mlstFinalBit1 u i) * (1 - mlstFinalBit0 u i)) =
        (Fintype.card V - 1 : ℕ) -
          (∑ i : Fin (Fintype.card V - 1), (mlstFinalBit1 u i + mlstFinalBit0 u i)) +
          ∑ i : Fin (Fintype.card V - 1), mlstFinalBit1 u i * mlstFinalBit0 u i := by
    have h1 : ∀ i : Fin (Fintype.card V - 1),
        (1 - mlstFinalBit1 u i) * (1 - mlstFinalBit0 u i) =
          1 - (mlstFinalBit1 u i + mlstFinalBit0 u i) + mlstFinalBit1 u i * mlstFinalBit0 u i :=
      fun _ ↦ by ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum]; ring

private lemma quboObj_nonEdge_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA : ℝ) (u : MLSTVar V → ℝ) :
    Optimization.Qubo.quboObj (nonEdgeQuboMat G lamA) 0 0 u =
      lamA * nonEdgePenalty G (mlstPosX u) (mlstParY u) := by
  rw [nonEdgeQuboMat, quboObj_sum_zero, nonEdgePenalty_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
  rw [quboObj_sum_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
  split_ifs with hG
  · simp only [Optimization.Qubo.quboObj_eq_sum, Matrix.zero_apply, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, mul_zero]
  · rw [quboObj_sum_zero, dirEdgeIndicator_def, Finset.mul_sum]
    simp_rw [quboObj_pairQuboMat]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mlstPosX_apply, mlstParY_apply, mul_assoc]

private lemma quboObj_forward_eq {V : Type*} [Fintype V] [DecidableEq V] (lamA : ℝ)
    (u : MLSTVar V → ℝ) :
    Optimization.Qubo.quboObj (forwardQuboMat lamA) 0 0 u =
      lamA * forwardParentPenalty (mlstPosX u) (mlstParY u) := by
  rw [forwardQuboMat, quboObj_sum_zero, forwardParentPenalty_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
  rw [quboObj_sum_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [quboObj_sum_zero]; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · rw [quboObj_pairQuboMat]; simp [mlstPosX_apply, mlstParY_apply, mul_assoc]
    · change Optimization.Qubo.quboObj (0 : Matrix (MLSTVar V) (MLSTVar V) ℝ) 0 0 u =
        lamA * (mlstPosX u v₀ i * 0)
      simp only [Optimization.Qubo.quboObj_eq_sum, Matrix.zero_apply, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, mul_zero]
  · change Optimization.Qubo.quboObj (0 : Matrix (MLSTVar V) (MLSTVar V) ℝ) 0 0 u = lamA * 0
    simp only [Optimization.Qubo.quboObj_eq_sum, Matrix.zero_apply, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, mul_zero]

/-- Exact QUBO representation of `mlstHamiltonianWith` on binary vectors. -/
theorem quboObj_mlstQuboMatrixWith_eq {V : Type*} [Fintype V] [DecidableEq V] (sTree : ℝ)
    (w : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) {u : MLSTVar V → ℝ}
    (hu : UnitCommitment.IsBinaryVec u) :
    Optimization.Qubo.quboObj (mlstQuboMatrixWith sTree w G lamA lamB)
        (mlstQuboLinearWith sTree w lamA lamB) (mlstQuboConstWith (V := V) sTree lamA lamB) u =
      mlstHamiltonianWith sTree w G lamA lamB u := by
  rw [mlstQuboMatrixWith, mlstQuboLinearWith, mlstQuboConstWith,
    show treeQuboLin sTree lamB = (treeQuboLin sTree lamB + 0) + 0 from by simp,
    show treeQuboConst (V := V) sTree lamB =
      (treeQuboConst (V := V) sTree lamB + 0) + 0 from by simp,
    quboObj_add, quboObj_add, quboObj_add, quboObj_smul,
    quboObj_treeQubo_eq, quboObj_nonEdge_eq, quboObj_forward_eq,
    quboObj_add, quboObj_add, quboObj_add, quboObj_add,
    quboObj_sum Finset.univ, quboObj_sum Finset.univ, quboObj_sum Finset.univ,
    quboObj_sum Finset.univ, quboObj_sum Finset.univ]
  simp_rw [quboObj_sqLinear _ _ hu, sum_permRowVec, sum_permColVec, sum_parCountVec,
    sum_counterInitVec]
  have hstep :
      (∑ d : Fin (mlstDepth (Fintype.card V)),
        Optimization.Qubo.quboObj
          (if hd : 1 ≤ d.1 then
            ∑ i : Fin (Fintype.card V - 1), sqLinearQuboMat (counterStepVec w d hd i) else 0)
          (if hd : 1 ≤ d.1 then
            ∑ i : Fin (Fintype.card V - 1), sqLinearQuboLin 0 (counterStepVec w d hd i) else 0)
          (if 1 ≤ d.1 then
            Finset.univ.sum fun _ : Fin (Fintype.card V - 1) ↦ (0 : ℝ) ^ 2 else 0) u) =
        ∑ d : Fin (mlstDepth (Fintype.card V)),
          if h : 1 ≤ d.1 then
            ∑ i : Fin (Fintype.card V - 1),
              (weightedSlackCounter w d (mlstSlackZ u d i) -
                mlstBitSum (mlstSlackZ u ⟨d.1 - 1, by omega⟩ i)) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with hd
    · rw [quboObj_sum Finset.univ]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [quboObj_sqLinear _ _ hu, sum_counterStepVec]; ring_nf
    · simp
  rw [hstep, mlstHamiltonianWith_def, spanningStructuralPenalty_def, permBijectionPenalty_def,
    parentCountPenaltySpanning_def, mlstCounterPenaltyWith_def]
  have h1 : ∀ v : V, (1 + -∑ i, mlstPosX u v i) ^ 2 = (1 - ∑ i, mlstPosX u v i) ^ 2 :=
    fun _ ↦ by ring
  have h2 : ∀ i : Fin (Fintype.card V),
      (1 + -∑ v, mlstPosX u v i) ^ 2 = (1 - ∑ v, mlstPosX u v i) ^ 2 := fun _ ↦ by ring
  have h3 : ∀ v : V, (1 + (-(if h : 0 < Fintype.card V then mlstPosX u v ⟨0, h⟩ else 0) -
        ∑ j, mlstParY u v j)) ^ 2 =
      (1 - (if h : 0 < Fintype.card V then mlstPosX u v ⟨0, h⟩ else 0) -
        ∑ j, mlstParY u v j) ^ 2 := fun _ ↦ by ring
  have h4 : ∀ i : Fin (Fintype.card V - 1),
      ((if i.1 = 0 then (1 : ℝ) else 0) +
        (weightedSlackCounter w (mlstFirstDepthIdx (Fintype.card V))
          (mlstSlackZ u (mlstFirstDepthIdx (Fintype.card V)) i) - ∑ v, mlstParY u v i)) ^ 2 =
      (weightedSlackCounter w (mlstFirstDepthIdx (Fintype.card V))
          (mlstSlackZ u (mlstFirstDepthIdx (Fintype.card V)) i) +
        (if i.1 = 0 then (1 : ℝ) else 0) - ∑ v, mlstParY u v i) ^ 2 := fun _ ↦ by ring
  simp_rw [h1, h2, h3, h4]; ring

/-- Exact QUBO representation of `mlstHamiltonian` on binary vectors. -/
theorem quboObj_mlstQuboMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) {u : MLSTVar V → ℝ}
    (hu : UnitCommitment.IsBinaryVec u) :
    Optimization.Qubo.quboObj (mlstQuboMatrix G lamA lamB) (mlstQuboLinear lamA lamB)
        (mlstQuboConst (V := V) lamA lamB) u = mlstHamiltonian G lamA lamB u :=
  quboObj_mlstQuboMatrixWith_eq 1 (mlstCounterWeight (Fintype.card V)) G lamA lamB hu

/-- Exact QUBO representation of `maxLeafHamiltonian` on binary vectors. -/
theorem quboObj_maxLeafQuboMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) {u : MLSTVar V → ℝ}
    (hu : UnitCommitment.IsBinaryVec u) :
    Optimization.Qubo.quboObj (maxLeafQuboMatrix G lamA lamB) (maxLeafQuboLinear lamA lamB)
        (maxLeafQuboConst (V := V) lamA lamB) u = maxLeafHamiltonian G lamA lamB u :=
  quboObj_mlstQuboMatrixWith_eq (-1) (mlstCounterWeight (Fintype.card V)) G lamA lamB hu

/-- Exact QUBO representation of `paperMlstHamiltonian` on binary vectors. -/
theorem quboObj_paperMlstQuboMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) {u : MLSTVar V → ℝ}
    (hu : UnitCommitment.IsBinaryVec u) :
    Optimization.Qubo.quboObj (paperMlstQuboMatrix G lamA lamB) (paperMlstQuboLinear lamA lamB)
        (paperMlstQuboConst (V := V) lamA lamB) u = paperMlstHamiltonian G lamA lamB u :=
  quboObj_mlstQuboMatrixWith_eq 1 (paperMlstWeight (Fintype.card V)) G lamA lamB hu

/-- Structural interaction support predicate for pairs `(p, q)` of MLST variables. -/
@[expose]
def mlstInteracts {V : Type*} [Fintype V] (p q : MLSTVar V) : Prop :=
  p ≠ q ∧
    match p, q with
    | .pos v₁ i₁, .pos v₂ i₂ => v₁ = v₂ ∨ i₁ = i₂
    | .pos u i, .par v j => u = v ∨ i.1 = j.1
    | .par v j, .pos u i => u = v ∨ i.1 = j.1
    | .par v₁ j₁, .par v₂ j₂ => v₁ = v₂ ∨ j₁ = j₂
    | .par _ j, .slack d i _ => d.1 = 0 ∧ i = j
    | .slack d i _, .par _ j => d.1 = 0 ∧ i = j
    | .slack _ i₁ _, .slack _ i₂ _ => i₁ = i₂
    | .pos _ _, .slack _ _ _ => False
    | .slack _ _ _, .pos _ _ => False

lemma mlstInteracts_def {V : Type*} [Fintype V] (p q : MLSTVar V) :
    mlstInteracts p q = (p ≠ q ∧
      match p, q with
      | .pos v₁ i₁, .pos v₂ i₂ => v₁ = v₂ ∨ i₁ = i₂
      | .pos u i, .par v j => u = v ∨ i.1 = j.1
      | .par v j, .pos u i => u = v ∨ i.1 = j.1
      | .par v₁ j₁, .par v₂ j₂ => v₁ = v₂ ∨ j₁ = j₂
      | .par _ j, .slack d i _ => d.1 = 0 ∧ i = j
      | .slack d i _, .par _ j => d.1 = 0 ∧ i = j
      | .slack _ i₁ _, .slack _ i₂ _ => i₁ = i₂
      | .pos _ _, .slack _ _ _ => False
      | .slack _ _ _, .pos _ _ => False) :=
  rfl

private instance instDecidableRelMlstInteracts {V : Type*} [Fintype V] [DecidableEq V] :
    DecidableRel (mlstInteracts (V := V)) := fun p q ↦ by
  cases p <;> cases q <;> dsimp only [mlstInteracts] <;> exact inferInstance

private lemma pairQuboMat_eq_zero_of_not_interacts {V : Type*} [Fintype V] [DecidableEq V]
    {a b p q : MLSTVar V} (c : ℝ) (hab : mlstInteracts a b) (hnot : ¬mlstInteracts p q) :
    pairQuboMat a b c p q = 0 := by
  simp only [pairQuboMat, Matrix.of_apply]; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; exact absurd hab hnot
  · rfl

private lemma sqLinearQuboMat_eq_zero_of_not_interacts {V : Type*} [Fintype V] [DecidableEq V]
    {α : MLSTVar V → ℝ} {p q : MLSTVar V}
    (hsup : ∀ a b, a ≠ b → α a ≠ 0 → α b ≠ 0 → mlstInteracts a b)
    (hnot : ¬mlstInteracts p q) : sqLinearQuboMat α p q = 0 := by
  by_contra h; simp only [sqLinearQuboMat, Matrix.of_apply] at h; split_ifs at h with hpq
  · exact hnot (hsup p q hpq (fun h0 ↦ h (by simp [h0])) (fun h0 ↦ h (by simp [h0])))
  · exact h rfl

private lemma sum_ite_slack_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {d d' : Fin (mlstDepth (Fintype.card V))} {i i' : Fin (Fintype.card V - 1)}
    {j' : Fin (mlstBitWidth (Fintype.card V) (d'.1 + 1) + 1)} (hdi : ¬(d' = d ∧ i' = i))
    (c : Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℝ) :
    (∑ k, if MLSTVar.slack d' i' j' = MLSTVar.slack d i k then c k else 0) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ by
    split_ifs with heq
    · injection heq with hd hi _; exact absurd ⟨hd, hi⟩ hdi
    · rfl

private lemma mlstQuboMatrixWith_support {V : Type*} [Fintype V] [DecidableEq V] (sTree : ℝ)
    (w : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) {p q : MLSTVar V}
    (hne : mlstQuboMatrixWith sTree w G lamA lamB p q ≠ 0) : mlstInteracts p q := by
  by_contra hnot
  have htree : treeQuboMat sTree lamB p q = 0 := by
    rw [treeQuboMat]; split_ifs with h1
    · simp only [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ pairQuboMat_eq_zero_of_not_interacts _
        ⟨fun heq ↦ by
          have hk := congrArg
            (fun x : MLSTVar V ↦ match x with | .slack _ _ k => k.1 | _ => 0) heq
          simp at hk, rfl⟩ hnot
    · rfl
  have hne_mat : nonEdgeQuboMat G lamA p q = 0 := by
    simp only [nonEdgeQuboMat, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hG : G.Adj u v
    · simp [hG]
    · simp only [hG, not_false_eq_true, ↓reduceIte, Matrix.sum_apply]
      exact Finset.sum_eq_zero fun j _ ↦ pairQuboMat_eq_zero_of_not_interacts _
        ⟨fun heq ↦ (by cases heq), Or.inr rfl⟩ hnot
  have hfw : forwardQuboMat lamA p q = 0 := by
    simp only [forwardQuboMat, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hi
    · simp only [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hij
      · exact pairQuboMat_eq_zero_of_not_interacts _
          ⟨fun heq ↦ (by cases heq), Or.inl rfl⟩ hnot
      · rfl
    · rfl
  have hpr : ∀ v : V, sqLinearQuboMat (permRowVec v) p q = 0 := fun v ↦
    sqLinearQuboMat_eq_zero_of_not_interacts (fun a b hab ha hb ↦ by
      have hs : ∀ x, permRowVec v x ≠ 0 → ∃ i, x = .pos v i := fun x hx ↦ by
        cases x with
        | pos v' i => by_cases hv : v' = v
                      · exact ⟨i, hv ▸ rfl⟩
                      · exfalso; apply hx; simp [permRowVec, hv]
        | par _ _ => simp [permRowVec] at hx
        | slack _ _ _ => simp [permRowVec] at hx
      rcases hs a ha with ⟨_, rfl⟩; rcases hs b hb with ⟨_, rfl⟩; exact ⟨hab, Or.inl rfl⟩) hnot
  have hpc : ∀ i : Fin (Fintype.card V), sqLinearQuboMat (permColVec i) p q = 0 := fun i ↦
    sqLinearQuboMat_eq_zero_of_not_interacts (fun a b hab ha hb ↦ by
      have hs : ∀ x, permColVec i x ≠ 0 → ∃ v, x = .pos v i := fun x hx ↦ by
        cases x with
        | pos v i' => by_cases hi : i' = i
                      · exact ⟨v, hi ▸ rfl⟩
                      · exfalso; apply hx; simp [permColVec, hi]
        | par _ _ => simp [permColVec] at hx
        | slack _ _ _ => simp [permColVec] at hx
      rcases hs a ha with ⟨_, rfl⟩; rcases hs b hb with ⟨_, rfl⟩; exact ⟨hab, Or.inr rfl⟩) hnot
  have hpa : ∀ v : V, sqLinearQuboMat (parCountVec v) p q = 0 := fun v ↦
    sqLinearQuboMat_eq_zero_of_not_interacts (fun a b hab ha hb ↦ by
      have hs : ∀ x, parCountVec v x ≠ 0 → (∃ i, x = .pos v i) ∨ (∃ j, x = .par v j) :=
        fun x hx ↦ by
          cases x with
        | pos v' i => by_cases hv : v' = v
                      · exact Or.inl ⟨i, hv ▸ rfl⟩
                      · exfalso; apply hx; simp only [parCountVec] at hx
                        split_ifs at hx <;> simp [hv] at hx
        | par v' j => by_cases hv : v' = v
                      · exact Or.inr ⟨j, hv ▸ rfl⟩
                      · exfalso; apply hx; simp only [parCountVec] at hx
                        split_ifs at hx <;> simp [hv] at hx
        | slack _ _ _ => exfalso; apply hx; simp only [parCountVec] at hx
                         split_ifs at hx <;> simp at hx
      rcases hs a ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases hs b hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨hab, Or.inl rfl⟩) hnot
  have hci : ∀ i : Fin (Fintype.card V - 1),
      sqLinearQuboMat (counterInitVec w i) p q = 0 := fun i ↦
    sqLinearQuboMat_eq_zero_of_not_interacts (fun a b hab ha hb ↦ by
      have hs : ∀ x, counterInitVec w i x ≠ 0 →
          (∃ v, x = .par v i) ∨ (∃ j, x = .slack (mlstFirstDepthIdx (Fintype.card V)) i j) :=
        fun x hx ↦ by
        cases x with
        | pos _ _ => simp [counterInitVec] at hx
        | par v j => by_cases hj : j = i
                     · exact Or.inl ⟨v, hj ▸ rfl⟩
                     · exfalso; apply hx; simp [counterInitVec, hj]
        | slack d i' j =>
          by_cases hdi : d = mlstFirstDepthIdx (Fintype.card V) ∧ i' = i
          · rcases hdi with ⟨rfl, rfl⟩; exact Or.inr ⟨j, rfl⟩
          · exfalso; apply hx
            simp only [counterInitVec, Pi.sub_apply, Finset.sum_apply, Pi.single_apply, sub_eq_zero]
            rw [sum_ite_slack_ne_zero hdi, Finset.sum_eq_zero fun _ _ ↦ by simp]
      rcases hs a ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases hs b hb with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨hab, Or.inr rfl⟩
      · exact ⟨hab, ⟨rfl, rfl⟩⟩
      · exact ⟨hab, ⟨rfl, rfl⟩⟩
      · exact ⟨hab, rfl⟩) hnot
  have hcs : ∀ d : Fin (mlstDepth (Fintype.card V)),
      (if hd : 1 ≤ d.1 then ∑ i : Fin (Fintype.card V - 1),
        sqLinearQuboMat (counterStepVec w d hd i) else 0) p q = 0 := fun d ↦ by
    split_ifs with hd
    · simp only [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦
        sqLinearQuboMat_eq_zero_of_not_interacts (fun a b hab ha hb ↦ ?_) hnot
      let dprev : Fin (mlstDepth (Fintype.card V)) := ⟨d.1 - 1, by omega⟩
      have hs : ∀ x, counterStepVec w d hd i x ≠ 0 →
          (∃ j, x = .slack d i j) ∨ (∃ k, x = .slack dprev i k) := fun x hx ↦ by
        cases x with
        | pos _ _ => simp [counterStepVec] at hx
        | par _ _ => simp [counterStepVec] at hx
        | slack d' i' j' =>
          by_cases h1 : d' = d ∧ i' = i
          · rcases h1 with ⟨rfl, rfl⟩; exact Or.inl ⟨j', rfl⟩
          · by_cases h2 : d' = dprev ∧ i' = i
            · rcases h2 with ⟨rfl, rfl⟩; exact Or.inr ⟨j', rfl⟩
            · exfalso; apply hx
              simp only [counterStepVec, Pi.sub_apply, Finset.sum_apply, Pi.single_apply,
                sub_eq_zero]
              rw [sum_ite_slack_ne_zero h1, sum_ite_slack_ne_zero h2]
      rcases hs a ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases hs b hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨hab, rfl⟩
    · rfl
  rw [mlstQuboMatrixWith] at hne
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply] at hne
  simp [htree, hne_mat, hfw, hpr, hpc, hpa, hci, hcs] at hne

private lemma card_union_seven {α : Type*} [DecidableEq α] (s₁ s₂ s₃ s₄ s₅ s₆ s₇ : Finset α) :
    (s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ s₅ ∪ s₆ ∪ s₇).card ≤
      s₁.card + s₂.card + s₃.card + s₄.card + s₅.card + s₆.card + s₇.card := by
  have u1 := Finset.card_union_le s₁ s₂; have u2 := Finset.card_union_le (s₁ ∪ s₂) s₃
  have u3 := Finset.card_union_le (s₁ ∪ s₂ ∪ s₃) s₄
  have u4 := Finset.card_union_le (s₁ ∪ s₂ ∪ s₃ ∪ s₄) s₅
  have u5 := Finset.card_union_le (s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ s₅) s₆
  have u6 := Finset.card_union_le (s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ s₅ ∪ s₆) s₇
  omega

/-- Unconditional `O(|V|^3)` interaction sparsity bound (`paper.tex:368`): at most
`16 |V|^3` off-diagonal matrix entries are nonzero for every finite graph with `2 \le |V|`. -/
theorem mlstQuboMatrix_interaction_card_le {V : Type*} [Fintype V] [DecidableEq V] (sTree : ℝ)
    (w : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamA lamB : ℝ) (hn : 2 ≤ Fintype.card V) :
    ((Finset.univ : Finset (MLSTVar V × MLSTVar V)).filter
        fun pq ↦ pq.1 ≠ pq.2 ∧ mlstQuboMatrixWith sTree w G lamA lamB pq.1 pq.2 ≠ 0).card ≤
      16 * (Fintype.card V) ^ 3 := by
  have hL : mlstSlackPerPos (Fintype.card V) ≤ 2 * Fintype.card V := mlstSlackPerPos_le hn
  have hsub :
      ((Finset.univ : Finset (MLSTVar V × MLSTVar V)).filter
          fun pq ↦ pq.1 ≠ pq.2 ∧ mlstQuboMatrixWith sTree w G lamA lamB pq.1 pq.2 ≠ 0) ⊆
        (Finset.univ.filter fun pq : MLSTVar V × MLSTVar V ↦ mlstInteracts pq.1 pq.2) := by
    intro pq hpq; rw [Finset.mem_filter] at hpq ⊢
    exact ⟨Finset.mem_univ pq, mlstQuboMatrixWith_support sTree w G lamA lamB hpq.2.2⟩
  refine (Finset.card_le_card hsub).trans ?_
  let fPP : (V × Fin (Fintype.card V) × Fin (Fintype.card V)) ⊕
      (V × V × Fin (Fintype.card V)) → MLSTVar V × MLSTVar V :=
    Sum.elim (fun x ↦ (.pos x.1 x.2.1, .pos x.1 x.2.2))
      (fun x ↦ (.pos x.1 x.2.2, .pos x.2.1 x.2.2))
  let fPY : (V × Fin (Fintype.card V) × Fin (Fintype.card V - 1)) ⊕
      (V × V × Fin (Fintype.card V - 1)) → MLSTVar V × MLSTVar V :=
    Sum.elim (fun x ↦ (.pos x.1 x.2.1, .par x.1 x.2.2))
      (fun x ↦ (.pos x.1 ⟨x.2.2.1, by omega⟩, .par x.2.1 x.2.2))
  let fYP : (V × Fin (Fintype.card V) × Fin (Fintype.card V - 1)) ⊕
      (V × V × Fin (Fintype.card V - 1)) → MLSTVar V × MLSTVar V :=
    Sum.elim (fun x ↦ (.par x.1 x.2.2, .pos x.1 x.2.1))
      (fun x ↦ (.par x.2.1 x.2.2, .pos x.1 ⟨x.2.2.1, by omega⟩))
  let fYY : (V × Fin (Fintype.card V - 1) × Fin (Fintype.card V - 1)) ⊕
      (V × V × Fin (Fintype.card V - 1)) → MLSTVar V × MLSTVar V :=
    Sum.elim (fun x ↦ (.par x.1 x.2.1, .par x.1 x.2.2))
      (fun x ↦ (.par x.1 x.2.2, .par x.2.1 x.2.2))
  let d0 := mlstFirstDepthIdx (Fintype.card V)
  let fYS : V × Fin (Fintype.card V - 1) ×
      Fin (mlstBitWidth (Fintype.card V) (d0.1 + 1) + 1) → MLSTVar V × MLSTVar V :=
    fun x ↦ (.par x.1 x.2.1, .slack d0 x.2.1 x.2.2)
  let fSY : V × Fin (Fintype.card V - 1) ×
      Fin (mlstBitWidth (Fintype.card V) (d0.1 + 1) + 1) → MLSTVar V × MLSTVar V :=
    fun x ↦ (.slack d0 x.2.1 x.2.2, .par x.1 x.2.1)
  let fSS : Fin (Fintype.card V - 1) ×
      (Σ d : Fin (mlstDepth (Fintype.card V)), Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1)) ×
      (Σ d : Fin (mlstDepth (Fintype.card V)), Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1)) →
      MLSTVar V × MLSTVar V := fun x ↦ (.slack x.2.1.1 x.1 x.2.1.2, .slack x.2.2.1 x.1 x.2.2.2)
  have hcover :
      (Finset.univ.filter fun pq : MLSTVar V × MLSTVar V ↦ mlstInteracts pq.1 pq.2) ⊆
        Finset.image fPP Finset.univ ∪ Finset.image fPY Finset.univ ∪
        Finset.image fYP Finset.univ ∪ Finset.image fYY Finset.univ ∪
        Finset.image fYS Finset.univ ∪ Finset.image fSY Finset.univ ∪
        Finset.image fSS Finset.univ := by
    rintro ⟨p, q⟩ hpq; rcases (Finset.mem_filter.mp hpq).2 with ⟨_, hint⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    cases p with
    | pos v₁ i₁ =>
      cases q with
      | pos v₂ i₂ =>
        rcases hint with rfl | rfl
        · left; left; left; left; left; left; exact ⟨Sum.inl (v₁, i₁, i₂), rfl⟩
        · left; left; left; left; left; left; exact ⟨Sum.inr (v₁, v₂, i₁), rfl⟩
      | par v₂ j₂ =>
        rcases hint with rfl | hij
        · left; left; left; left; left; right; exact ⟨Sum.inl (v₁, i₁, j₂), rfl⟩
        · have hi_eq : (⟨j₂.1, by omega⟩ : Fin (Fintype.card V)) = i₁ := Fin.ext hij.symm
          left; left; left; left; left; right; exact ⟨Sum.inr (v₁, v₂, j₂), by simp [fPY, hi_eq]⟩
      | slack _ _ _ => exact False.elim hint
    | par v₁ j₁ =>
      cases q with
      | pos v₂ i₂ =>
        rcases hint with rfl | hij
        · left; left; left; left; right; exact ⟨Sum.inl (v₂, i₂, j₁), rfl⟩
        · have hi_eq : (⟨j₁.1, by omega⟩ : Fin (Fintype.card V)) = i₂ := Fin.ext hij.symm
          left; left; left; left; right; exact ⟨Sum.inr (v₂, v₁, j₁), by simp [fYP, hi_eq]⟩
      | par v₂ j₂ =>
        rcases hint with rfl | rfl
        · left; left; left; right; exact ⟨Sum.inl (v₁, j₁, j₂), rfl⟩
        · left; left; left; right; exact ⟨Sum.inr (v₁, v₂, j₁), rfl⟩
      | slack d₂ i₂ k₂ =>
        rcases hint with ⟨hd0, rfl⟩; have hdeq : d₂ = d0 := Fin.ext hd0; subst hdeq
        left; left; right; exact ⟨(v₁, i₂, k₂), rfl⟩
    | slack d₁ i₁ k₁ =>
      cases q with
      | pos _ _ => exact False.elim hint
      | par v₂ j₂ =>
        rcases hint with ⟨hd0, rfl⟩; have hdeq : d₁ = d0 := Fin.ext hd0; subst hdeq
        left; right; exact ⟨(v₂, i₁, k₁), rfl⟩
      | slack d₂ i₂ k₂ => rcases hint with rfl; right; exact ⟨(i₁, ⟨d₁, k₁⟩, ⟨d₂, k₂⟩), rfl⟩
  have hbit :
      mlstBitWidth (Fintype.card V) (d0.1 + 1) + 1 ≤ mlstSlackPerPos (Fintype.card V) := by
    have hle := Finset.single_le_sum
      (f := fun d : Fin (mlstDepth (Fintype.card V)) ↦ 1 + mlstBitWidth (Fintype.card V) (d.1 + 1))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ d0)
    rw [← mlstSlackPerPos_def] at hle; omega
  have hsig :
      Fintype.card (Σ d : Fin (mlstDepth (Fintype.card V)),
        Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1)) =
        mlstSlackPerPos (Fintype.card V) := by
    simp only [Fintype.card_sigma, Fintype.card_fin, mlstSlackPerPos_def]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsub1 : Fintype.card V - 1 ≤ Fintype.card V := Nat.sub_le _ 1
  have h1 : (Finset.image fPP Finset.univ).card ≤ 2 * (Fintype.card V) ^ 3 :=
    Finset.card_image_le.trans (by
      simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      nlinarith)
  have h23 : (Finset.image fPY Finset.univ).card ≤ 2 * (Fintype.card V) ^ 3 ∧
      (Finset.image fYP Finset.univ).card ≤ 2 * (Fintype.card V) ^ 3 :=
    ⟨Finset.card_image_le.trans (by
      simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      nlinarith),
     Finset.card_image_le.trans (by
      simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      nlinarith)⟩
  have h4 : (Finset.image fYY Finset.univ).card ≤ 2 * (Fintype.card V) ^ 3 :=
    Finset.card_image_le.trans (by
      simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_left (Fintype.card V) (Nat.mul_le_mul hsub1 hsub1)
      have := Nat.mul_le_mul_left (Fintype.card V) (Nat.mul_le_mul_left (Fintype.card V) hsub1)
      have : Fintype.card V * (Fintype.card V * Fintype.card V) +
        Fintype.card V * (Fintype.card V * Fintype.card V) = 2 * (Fintype.card V) ^ 3 := by ring
      omega)
  have h56 : (Finset.image fYS Finset.univ).card ≤ 2 * (Fintype.card V) ^ 3 ∧
      (Finset.image fSY Finset.univ).card ≤ 2 * (Fintype.card V) ^ 3 :=
    ⟨Finset.card_image_le.trans (by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_left (Fintype.card V) (Nat.mul_le_mul hsub1 (hbit.trans hL))
      have : Fintype.card V * (Fintype.card V * (2 * Fintype.card V)) =
        2 * (Fintype.card V) ^ 3 := by ring
      omega),
     Finset.card_image_le.trans (by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_left (Fintype.card V) (Nat.mul_le_mul hsub1 (hbit.trans hL))
      have : Fintype.card V * (Fintype.card V * (2 * Fintype.card V)) =
        2 * (Fintype.card V) ^ 3 := by ring
      omega)⟩
  have h7 : (Finset.image fSS Finset.univ).card ≤ 4 * (Fintype.card V) ^ 3 :=
    Finset.card_image_le.trans (by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hsig]
      have := Nat.mul_le_mul hsub1 (Nat.mul_le_mul hL hL)
      have : Fintype.card V * (2 * Fintype.card V * (2 * Fintype.card V)) =
        4 * (Fintype.card V) ^ 3 := by ring
      omega)
  exact (Finset.card_le_card hcover).trans ((card_union_seven _ _ _ _ _ _ _).trans (by omega))

end HamiltoniansAndQubo

end Papers.arxiv_2209_05024
