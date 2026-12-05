module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Gotlib, Tali Kaufman, "List Agreement
   Expansion from Coboundary Expansion", arXiv:2210.15714, https://arxiv.org/abs/2210.15714.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.LocalTest
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2210_15714.Assignments
public import Papers.arxiv_2210_15714.Cochains
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query Lower Bounds Without the `2`-Differing Assumption

Formalizes Section 6.0 (`tests-fail`, simple cycles, coloring candidates `𝔽_γ^e` and
`𝔽_{γ, k}^o`, `main.tex:1528-1699`) and Appendix B
(`sec:lower-bound-on-the-number-of-queries`, `main.tex:2666-2714`) of *List Agreement Expansion
from Coboundary Expansion* by Roy Gotlib and Tali Kaufman (`arXiv:2210.15714`).

## Main definitions

* `AdaptiveQueryTree`, `AdaptiveQueryTree.QueryBound`, `RandomizedQueryTester`: adaptive
  randomized query testers over arbitrary query domains and answer alphabets, plus `faceOracle`,
  `sliceOracle`, and `compileSliceToFace` (Remark `main.tex:1753-1757`).
* `SimpleCycle`, `cycDist`, `cycDistCut`: simple cycles in the `1`-skeleton of a pure complex.
* `coloringCandidateEven`, `coloringCandidateOdd`: the `2`-assignments `𝔽_γ^e` and `𝔽_{γ, k}^o`
  (`main.tex:1558-1586`).
* `SkipsEdge`, `IsNonSkippingCycle`, `glueEdge`: skipping edges, `i`-non-skipping cycles, and
  edge gluing (`main.tex:1701-1719`).
* `IsOneCycle`, `IsOneBoundary`, `IsNontrivialOneHomology`: `ℤ/2ℤ` `1`-cycles, `1`-boundaries,
  and `1`-homology (`main.tex:1764-1790`).
* `wheel8`: the `2`-dimensional wheel complex on `9` vertices (`main.tex:1828-1852`).
* `appendixBadAssignment`: the non-agreeing `l`-assignment `𝓡` of Appendix B (`main.tex:2671`).

## Main results

* `tests_fail`: Lemma `tests-fail` (`main.tex:1536-1555`) for adaptive randomized testers (plus
  `tests_fail_localTest` for non-adaptive `Cslib.PCP.LocalTest` verifiers).
* `coloringCandidateEven_isAgreeing_iff`, `coloringCandidateOdd_isAgreeing_iff`: parity
  characterization of agreement (`main.tex:1673-1699`).
* `glueEdge_isAgreeing_iff_of_chordless` and `gluing_literal_false_with_chord`: Lemma
  `main.tex:1720-1730` for chordless (`1`-non-skipping) cycles, plus a `6`-cycle-with-chord
  counterexample showing that chorded gluing can fail to restore agreement.
* `cycle_lower_bound`: unconditional Lemma `lem:cycle-lower-bound` (`main.tex:1732-1752`) for all
  `i ≥ 1` and all `i`-non-skipping simple cycles `γ`, via minimal chordless subcycle extraction.
* `exists_chordless_cycle_in_homology`: Lemma `lem:homology-and-non-skipping`
  (`main.tex:1793-1815`) and Corollary `homology_lower_bound` (`main.tex:1816-1821`).
* `wheel8_rim_chordless_and_boundary`: Example `main.tex:1828-1852`.
* `appendixBadAssignment_not_agreeing`, `appendixBadAssignment_locallyIndistinguishable`, and
  `query_lower_bound_sub_one`: Appendix B (`main.tex:2680-2714`), proving an `(l - 1)`-query
  lower bound for testing `l`-agreement in the single-slice query model.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2210_15714

variable {V : Type*} {d : ℕ}

/-! ### Adaptive Query Testers and Lemma `tests-fail` (Section 6) -/

/-- A deterministic adaptive query tree making queries in `Q` to an oracle `Q → Γ` and returning
an output in `β`. -/
public inductive AdaptiveQueryTree (Q Γ β : Type*) where
  | leaf (out : β)
  | query (q : Q) (branch : Γ → AdaptiveQueryTree Q Γ β)

namespace AdaptiveQueryTree

variable {Q Γ β : Type*}

/-- Evaluate an adaptive query tree on an oracle `f : Q → Γ`. -/
@[expose] def eval : AdaptiveQueryTree Q Γ β → (Q → Γ) → β
  | leaf out, _ => out
  | query q branch, f => (branch (f q)).eval f

/-- The list of queries made by `t` on oracle `f`. -/
@[expose] def queryList : AdaptiveQueryTree Q Γ β → (Q → Γ) → List Q
  | leaf _, _ => []
  | query q branch, f => q :: (branch (f q)).queryList f

/-- The finite set of queries made by `t` on oracle `f`. -/
@[expose] def queries [DecidableEq Q] (t : AdaptiveQueryTree Q Γ β) (f : Q → Γ) : Finset Q :=
  (t.queryList f).toFinset

/-- Inductive bound certifying that every root-to-leaf path makes at most `p` queries. -/
public inductive QueryBound : AdaptiveQueryTree Q Γ β → ℕ → Prop where
  | leaf (out : β) (p : ℕ) : QueryBound (.leaf out) p
  | query (q : Q) (branch : Γ → AdaptiveQueryTree Q Γ β) (p : ℕ)
      (h : ∀ a : Γ, QueryBound (branch a) p) :
      QueryBound (.query q branch) (p + 1)

theorem length_queryList_le {t : AdaptiveQueryTree Q Γ β} {p : ℕ}
    (h : t.QueryBound p) (f : Q → Γ) : (t.queryList f).length ≤ p := by
  induction h with
  | leaf _ _ => simp [queryList]
  | query q branch _ _ ih =>
    simp only [queryList, List.length_cons]
    exact Nat.succ_le_succ (ih (f q))

theorem card_queries_le [DecidableEq Q] {t : AdaptiveQueryTree Q Γ β} {p : ℕ}
    (h : t.QueryBound p) (f : Q → Γ) : (t.queries f).card ≤ p :=
  (List.toFinset_card_le (t.queryList f)).trans (length_queryList_le h f)

theorem eval_eq_of_forall_mem_queryList (t : AdaptiveQueryTree Q Γ β) {f g : Q → Γ}
    (h : ∀ q ∈ t.queryList f, g q = f q) : t.eval g = t.eval f := by
  induction t with
  | leaf out => rfl
  | query q branch ih =>
    have hq : g q = f q := h q (by simp [queryList])
    simp only [eval, hq]
    exact ih (f q) fun q' hq' => h q' (List.mem_cons_of_mem q hq')

theorem eval_eq_of_forall_mem_queries [DecidableEq Q] (t : AdaptiveQueryTree Q Γ β) {f g : Q → Γ}
    (h : ∀ q ∈ t.queries f, g q = f q) : t.eval g = t.eval f :=
  t.eval_eq_of_forall_mem_queryList fun q hq => h q (List.mem_toFinset.mpr hq)

/-- Compile a single-slice adaptive tree querying `(σ, i)` into a face-query adaptive tree querying
only `σ` and extracting the `i`-th slice (Remark `main.tex:1753-1757`). -/
@[expose] def compileSliceToFace {l : ℕ} :
    AdaptiveQueryTree (Finset V × Fin l) (V → ZMod 2) β →
      AdaptiveQueryTree (Finset V) (Fin l → V → ZMod 2) β
  | leaf out => leaf out
  | query q branch => query q.1 fun faceAns => compileSliceToFace (branch (faceAns q.2))

theorem eval_compileSliceToFace {l : ℕ}
    (t : AdaptiveQueryTree (Finset V × Fin l) (V → ZMod 2) β)
    (faceAns : Finset V → Fin l → V → ZMod 2) :
    (t.compileSliceToFace).eval faceAns = t.eval (fun q => faceAns q.1 q.2) := by
  induction t with
  | leaf out => rfl
  | query q branch ih =>
    simp only [compileSliceToFace, eval]
    exact ih (faceAns q.1 q.2)

theorem queryBound_compileSliceToFace {l p : ℕ}
    {t : AdaptiveQueryTree (Finset V × Fin l) (V → ZMod 2) β}
    (h : t.QueryBound p) : t.compileSliceToFace.QueryBound p := by
  induction h with
  | leaf out p => exact QueryBound.leaf out p
  | query q branch p _ ih =>
    exact QueryBound.query q.1 _ p fun faceAns => ih (faceAns q.2)

end AdaptiveQueryTree

/-- A randomized adaptive `p`-query tester over randomness space `R`. -/
public structure RandomizedQueryTester (Q Γ R : Type*) (p : ℕ) where
  /-- Deterministic adaptive query tree selected for each random seed `r : R`. -/
  tree : R → AdaptiveQueryTree Q Γ Bool
  /-- Uniform upper bound of `p` queries along every root-to-leaf path. -/
  queryBound : ∀ r : R, (tree r).QueryBound p

namespace RandomizedQueryTester

variable {Q Γ R : Type*} {p : ℕ}

/-- Uniform acceptance probability over a finite randomness space `R`. -/
@[expose]
noncomputable def acceptProb [Fintype R] (T : RandomizedQueryTester Q Γ R p) (f : Q → Γ) : ℝ :=
  𝔼 r : R, if (T.tree r).eval f = true then (1 : ℝ) else 0

/-- Express `acceptProb` as the uniform expectation over randomness seeds `r : R`. -/
theorem acceptProb_eq_expect [Fintype R] (T : RandomizedQueryTester Q Γ R p) (f : Q → Γ) :
    T.acceptProb f = 𝔼 r : R, if (T.tree r).eval f = true then (1 : ℝ) else 0 := rfl

theorem acceptProb_eq_one_iff [Fintype R] [Nonempty R]
    (T : RandomizedQueryTester Q Γ R p) (f : Q → Γ) :
    T.acceptProb f = 1 ↔ ∀ r : R, (T.tree r).eval f = true := by
  classical
  unfold acceptProb
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  have hcard : (0 : ℝ) < (Fintype.card R : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_eq_one_iff_eq hcard.ne']
  constructor
  · intro hsum r
    by_contra hne
    have hlt : ∑ r' : R, (if (T.tree r').eval f = true then (1 : ℝ) else 0) <
        ∑ _r' : R, (1 : ℝ) := by
      refine Finset.sum_lt_sum (fun r' _ => by split_ifs <;> norm_num) ?_
      exact ⟨r, Finset.mem_univ r, by simp [hne]⟩
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hlt
    linarith
  · intro hall
    calc ∑ r : R, (if (T.tree r).eval f = true then (1 : ℝ) else 0)
        = ∑ _r : R, (1 : ℝ) := Finset.sum_congr rfl fun r _ => by simp [hall r]
      _ = (Fintype.card R : ℝ) := by simp

end RandomizedQueryTester

/-- Face-query oracle view of an `l`-assignment `F`: querying a face `σ` returns the restrictions
of all `l` local functions to `σ` (zero-padded outside `σ` so agreement on `σ` is equality). -/
@[expose]
def faceOracle [DecidableEq V] {l : ℕ} (F : ListAssignment V l) (σ : Finset V) :
    Fin l → V → ZMod 2 :=
  fun i v => if v ∈ σ then F σ i v else 0

/-- Evaluation of `faceOracle F σ` on slice `i` and vertex `v`. -/
theorem faceOracle_apply [DecidableEq V] {l : ℕ} (F : ListAssignment V l) (σ : Finset V)
    (i : Fin l) (v : V) :
    faceOracle F σ i v = if v ∈ σ then F σ i v else 0 := rfl

/-- Single-slice oracle view of an `l`-assignment `F`: querying `(σ, i)` returns `F σ i|_σ`. -/
@[expose]
def sliceOracle [DecidableEq V] {l : ℕ} (F : ListAssignment V l) (q : Finset V × Fin l) :
    V → ZMod 2 :=
  fun v => if v ∈ q.1 then F q.1 q.2 v else 0

/-- Lemma `tests-fail` (Section 6, `main.tex:1536-1555`):
if an oracle `f : Q → Γ` is `p`-locally indistinguishable from a property `P : (Q → Γ) → Prop`,
then every one-sided-error `p`-query adaptive randomized tester for `P` accepts `f` with
probability `1`. -/
theorem tests_fail {Q Γ R : Type*} [Fintype R] [Nonempty R] {p : ℕ}
    {P : (Q → Γ) → Prop} {f : Q → Γ}
    (hind : ∀ S : Finset Q, S.card ≤ p → ∃ g : Q → Γ, P g ∧ ∀ q ∈ S, g q = f q) :
    (∀ T : RandomizedQueryTester Q Γ R p,
      (∀ g : Q → Γ, P g → T.acceptProb g = 1) → T.acceptProb f = 1) ∧
    ¬ ∃ T : RandomizedQueryTester Q Γ R p,
      (∀ g : Q → Γ, P g → T.acceptProb g = 1) ∧ T.acceptProb f < 1 := by
  classical
  have h1 : ∀ T : RandomizedQueryTester Q Γ R p,
      (∀ g : Q → Γ, P g → T.acceptProb g = 1) → T.acceptProb f = 1 := by
    intro T hcomp
    rw [T.acceptProb_eq_one_iff]
    intro r
    have hcard : ((T.tree r).queries f).card ≤ p :=
      AdaptiveQueryTree.card_queries_le (T.queryBound r) f
    obtain ⟨g, hPg, hagree⟩ := hind ((T.tree r).queries f) hcard
    have heval := (T.tree r).eval_eq_of_forall_mem_queries hagree
    rw [← heval]
    exact (T.acceptProb_eq_one_iff g).mp (hcomp g hPg) r
  exact ⟨h1, fun ⟨T, hcomp, hlt⟩ => by linarith [h1 T hcomp]⟩

/-- Companion to Lemma `tests-fail` for upstream non-adaptive `Cslib.PCP.LocalTest` verifiers. -/
theorem tests_fail_localTest {Pos R Q Γ : Type*} [Fintype R] [Nonempty R]
    [Fintype Q] {p : ℕ} (hQ : Fintype.card Q ≤ p)
    {P : (Pos → Γ) → Prop} {f : Pos → Γ}
    (hind : ∀ S : Finset Pos, S.card ≤ p → ∃ g : Pos → Γ, P g ∧ ∀ q ∈ S, g q = f q)
    (T : Cslib.PCP.LocalTest Pos R Q Γ)
    (hcomp : ∀ g : Pos → Γ, P g → T.acceptProb g = 1) :
    T.acceptProb f = 1 := by
  classical
  rw [T.acceptProb_eq_one_iff]
  intro r
  let S : Finset Pos := Finset.univ.image (T.query r)
  have hcard : S.card ≤ p := (Finset.card_image_le.trans_eq Finset.card_univ).trans hQ
  obtain ⟨g, hPg, hagree⟩ := hind S hcard
  have hpass := (T.acceptProb_eq_one_iff).mp (hcomp g hPg) r
  have hfun : (fun q : Q => g (T.query r q)) = (fun q : Q => f (T.query r q)) := by
    funext q
    exact hagree (T.query r q) (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩)
  change T.Accepts r (fun q => f (T.query r q))
  rwa [← hfun]

/-! ### Simple Cycles, Coloring Candidates, Skipping Edges, and Gluing -/

/-- Modular successor on `Fin n` (for `1 ≤ n`). -/
@[expose]
def cycNext {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Value projection of `cycNext`. -/
theorem cycNext_val {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (cycNext hn i).val = (i.val + 1) % n := rfl

/-- Cyclic distance `dist_γ(i, j)` between indices `i, j : Fin n` on an `n`-cycle. -/
@[expose]
def cycDist {n : ℕ} (i j : Fin n) : ℕ :=
  min ((j.val + n - i.val) % n) ((i.val + n - j.val) % n)

/-- Formula expressing `cycDist` as the minimum of the two directed cyclic arc lengths. -/
theorem cycDist_eq_min {n : ℕ} (i j : Fin n) :
    cycDist i j = min ((j.val + n - i.val) % n) ((i.val + n - j.val) % n) := rfl

/-- Linear coordinate along the path obtained by deleting edge `{k, cycNext k}` from an `n`-cycle:
`cycPos hn k (cycNext hn k) = 0`, ..., `cycPos hn k k = n - 1`. -/
@[expose]
def cycPos {n : ℕ} (_hn : 0 < n) (k i : Fin n) : ℕ :=
  (i.val + n - (k.val + 1) % n) % n

/-- Modular formula for the cut-path coordinate `cycPos`. -/
theorem cycPos_eq_mod {n : ℕ} (hn : 0 < n) (k i : Fin n) :
    cycPos hn k i = (i.val + n - (k.val + 1) % n) % n := rfl

/-- Cut-edge distance `dist_{γ, k}(i, j)` along the path `γ \ {{γ_k, γ_{k+1}}}`. -/
@[expose]
def cycDistCut {n : ℕ} (hn : 0 < n) (k i j : Fin n) : ℕ :=
  Int.natAbs ((cycPos hn k i : ℤ) - (cycPos hn k j : ℤ))

/-- Formula expressing `cycDistCut` as the integer absolute difference of `cycPos` coordinates. -/
theorem cycDistCut_eq_natAbs {n : ℕ} (hn : 0 < n) (k i j : Fin n) :
    cycDistCut hn k i j = Int.natAbs ((cycPos hn k i : ℤ) - (cycPos hn k j : ℤ)) := rfl

theorem cycDist_comm {n : ℕ} (i j : Fin n) : cycDist i j = cycDist j i :=
  min_comm _ _

theorem cycDist_self {n : ℕ} (i : Fin n) : cycDist i i = 0 := by
  unfold cycDist
  have h : (i.val + n - i.val) % n = 0 := by rw [Nat.add_sub_cancel_left]; exact Nat.mod_self n
  rw [h]; exact min_self 0

theorem cycNext_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cycNext (by omega) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycNext] at hv
  by_cases h1 : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self] at hv; omega

theorem cycDist_next {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : cycDist i (cycNext (by omega) i) = 1 := by
  unfold cycDist cycNext
  have h1 : ((i.val + 1) % n + n - i.val) % n = 1 := by
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]
      have : i.val + 1 + n - i.val = n + 1 := by omega
      rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    · have heq : i.val + 1 = n := by omega
      rw [heq, Nat.mod_self, zero_add]
      have : n - i.val = 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  have h2 : (i.val + n - (i.val + 1) % n) % n = n - 1 := by
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]
      have : i.val + n - (i.val + 1) = n - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · have heq : i.val + 1 = n := by omega
      rw [heq, Nat.mod_self, Nat.sub_zero]
      have : i.val + n = n + (n - 1) := by omega
      rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  omega

theorem cycPos_lt {n : ℕ} (hn : 0 < n) (k i : Fin n) : cycPos hn k i < n :=
  Nat.mod_lt _ hn

theorem cycPos_next_self {n : ℕ} (hn : 0 < n) (k : Fin n) : cycPos hn k (cycNext hn k) = 0 := by
  unfold cycPos cycNext
  rw [Nat.add_sub_cancel_left, Nat.mod_self]

theorem cycPos_self {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : cycPos (by omega) k k = n - 1 := by
  unfold cycPos
  by_cases hlt : k.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]
    have : k.val + n - (k.val + 1) = n - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · have heq : k.val + 1 = n := by omega
    rw [heq, Nat.mod_self, Nat.sub_zero]
    have : k.val + n = n + (n - 1) := by omega
    rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

theorem cycPos_next_of_ne {n : ℕ} (hn : 2 ≤ n) {k i : Fin n} (hik : i ≠ k) :
    cycPos (by omega) k (cycNext (by omega) i) = cycPos (by omega) k i + 1 := by
  unfold cycPos cycNext
  dsimp only
  have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
  by_cases hk : k.val + 1 < n
  · rw [Nat.mod_eq_of_lt hk]
    by_cases hi : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi]
      by_cases hcmp : i.val < k.val
      · have h1 : (i.val + 1 + n - (k.val + 1)) % n = i.val + n - k.val := by
          have : i.val + 1 + n - (k.val + 1) = i.val + n - k.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have h2 : (i.val + n - (k.val + 1)) % n = i.val + n - k.val - 1 := by
          have : i.val + n - (k.val + 1) = i.val + n - k.val - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2]; omega
      · have hgt : k.val + 1 ≤ i.val := by omega
        have h1 : (i.val + 1 + n - (k.val + 1)) % n = i.val - k.val := by
          have : i.val + 1 + n - (k.val + 1) = n + (i.val - k.val) := by omega
          rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        have h2 : (i.val + n - (k.val + 1)) % n = i.val - k.val - 1 := by
          have : i.val + n - (k.val + 1) = n + (i.val - k.val - 1) := by omega
          rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2]; omega
    · have hi_eq : i.val + 1 = n := by omega
      rw [hi_eq, Nat.mod_self, zero_add]
      have h1 : (n - (k.val + 1)) % n = n - k.val - 1 := by
        have : n - (k.val + 1) = n - k.val - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have h2 : (i.val + n - (k.val + 1)) % n = n - k.val - 2 := by
        have : i.val + n - (k.val + 1) = n + (n - k.val - 2) := by omega
        rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]; omega
  · have hk_eq : k.val + 1 = n := by omega
    rw [hk_eq, Nat.mod_self, Nat.sub_zero, Nat.sub_zero]
    have hi : i.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hi]
    have h1 : (i.val + 1 + n) % n = i.val + 1 := by
      rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hi]
    have h2 : (i.val + n) % n = i.val := by
      rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
    rw [h1, h2]

theorem cycDistCut_comm {n : ℕ} (hn : 0 < n) (k i j : Fin n) :
    cycDistCut hn k i j = cycDistCut hn k j i := by
  unfold cycDistCut
  rw [← Int.natAbs_neg, neg_sub]

theorem cycDistCut_zmod2 {n : ℕ} (hn : 0 < n) (k i j : Fin n) :
    (cycDistCut hn k i j : ZMod 2) = (cycPos hn k i : ZMod 2) + (cycPos hn k j : ZMod 2) := by
  unfold cycDistCut
  have hparity : ∀ a b : ℕ,
      (Int.natAbs ((a : ℤ) - (b : ℤ)) : ZMod 2) = (a : ZMod 2) + (b : ZMod 2) := by
    intro a b
    have hcast : ∀ z : ℤ, ((Int.natAbs z : ℕ) : ZMod 2) = (z : ZMod 2) := by
      intro z
      rcases Int.natAbs_eq z with h | h
      · have h1 := congrArg (Int.cast : ℤ → ZMod 2) h.symm
        rwa [Int.cast_natCast] at h1
      · have h1 := congrArg (Int.cast : ℤ → ZMod 2) h
        rw [Int.cast_neg, Int.cast_natCast] at h1
        have hneg : ∀ x : ZMod 2, -x = x := by decide
        rw [hneg] at h1
        exact h1.symm
    rw [hcast]
    push_cast
    have hsub : ∀ x y : ZMod 2, x - y = x + y := by decide
    exact hsub _ _
  exact hparity _ _

/-- A simple cycle `γ = (γ_0, ..., γ_{n-1})` of length `n ≥ 3` in the `1`-skeleton of a pure
complex `K`. -/
public structure SimpleCycle [DecidableEq V] (K : PureComplex V d) where
  /-- Number of vertices and edges in the cycle. -/
  len : ℕ
  /-- Lower bound ensuring the cycle has at least `3` vertices. -/
  hlen : 3 ≤ len
  /-- Vertex map enumerating the vertices of the cycle in cyclic order. -/
  vertex : Fin len → V
  /-- Distinct indices map to distinct vertices. -/
  injective : Function.Injective vertex
  /-- Every consecutive pair along the cycle spans a `1`-face of `K`. -/
  edge_mem : ∀ i : Fin len,
    ({vertex i, vertex (cycNext (by omega) i)} : Finset V) ∈ K.facesOfDim 1

namespace SimpleCycle

variable [DecidableEq V] {K : PureComplex V d}

/-- The finite set of vertices on the cycle `γ`. -/
def vertexSet (γ : SimpleCycle K) : Finset V :=
  Finset.univ.image γ.vertex

/-- The `i`-th cycle edge `{γ_i, γ_{i+1}}`. -/
@[expose]
def edge (γ : SimpleCycle K) (i : Fin γ.len) : Finset V :=
  {γ.vertex i, γ.vertex (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) i)}

/-- Unordered-pair representation of the `i`-th cycle edge. -/
theorem edge_eq_pair (γ : SimpleCycle K) (i : Fin γ.len) :
    γ.edge i = {γ.vertex i, γ.vertex (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) i)} := rfl

/-- Membership characterization for the `i`-th cycle edge. -/
theorem mem_edge_iff (γ : SimpleCycle K) {i : Fin γ.len} {v : V} :
    v ∈ γ.edge i ↔
      v = γ.vertex i ∨ v = γ.vertex (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) i) := by
  simp [edge]

theorem edge_mem_facesOfDim (γ : SimpleCycle K) (i : Fin γ.len) :
    γ.edge i ∈ K.facesOfDim 1 := γ.edge_mem i

theorem mem_vertexSet_iff (γ : SimpleCycle K) {v : V} :
    v ∈ γ.vertexSet ↔ ∃ i : Fin γ.len, γ.vertex i = v := by
  simp [vertexSet]

/-- Index lookup for a vertex on `γ`. -/
noncomputable def indexOf (γ : SimpleCycle K) {v : V} (hv : v ∈ γ.vertexSet) : Fin γ.len :=
  ((γ.mem_vertexSet_iff).mp hv).choose

theorem vertex_indexOf (γ : SimpleCycle K) {v : V} (hv : v ∈ γ.vertexSet) :
    γ.vertex (γ.indexOf hv) = v :=
  ((γ.mem_vertexSet_iff).mp hv).choose_spec

theorem indexOf_vertex (γ : SimpleCycle K) (i : Fin γ.len) :
    γ.indexOf ((γ.mem_vertexSet_iff).mpr ⟨i, rfl⟩) = i :=
  γ.injective (γ.vertex_indexOf _)

/-- Inner helper for `pairColors` taking the two endpoints `(a, b)` explicitly to avoid dependent
`choose` unfolding in proofs. -/
private noncomputable def pairColorsOfPair (γ : SimpleCycle K)
    (sameColor : Fin γ.len → Fin γ.len → Prop) (a b : V) (i : Fin 2) (v : V) : ZMod 2 := by
  classical
  exact if ha : a ∈ γ.vertexSet then
    if hb : b ∈ γ.vertexSet then
      if sameColor (γ.indexOf ha) (γ.indexOf hb) then
        if i = 0 then 0 else 1
      else
        if v = a then (if i = 0 then 0 else 1) else (if i = 0 then 1 else 0)
    else if i = 0 then 1 else 0
  else if i = 0 then 1 else 0

/-- Auxiliary helper: canonical `2`-assignment on an unordered edge `σ` with parity predicate `p`
(if `p` holds, assigns `(0, 1)` and `(1, 0)`; otherwise `(0, 0)` and `(1, 1)`). -/
noncomputable def pairColors (γ : SimpleCycle K) (sameColor : Fin γ.len → Fin γ.len → Prop)
    (σ : Finset V) (i : Fin 2) (v : V) : ZMod 2 :=
  if _hv : v ∈ γ.vertexSet then
    if h2 : σ.card = 2 then
      let q := Finset.card_eq_two.mp h2
      γ.pairColorsOfPair sameColor q.choose q.choose_spec.choose i v
    else if i = 0 then 1 else 0
  else 0

/-- For a symmetric relation `sameColor` on cycle indices, `pairColors` assigns two complementary
functions on every edge `{γ_a, γ_b}`: equal at `γ_a, γ_b` iff `sameColor a b`, and opposite iff
`¬ sameColor a b`. -/
theorem pairColors_on_cycle_edge (γ : SimpleCycle K)
    {sameColor : Fin γ.len → Fin γ.len → Prop}
    (hsym : ∀ a b, sameColor a b ↔ sameColor b a)
    {a b : Fin γ.len} (hab : a ≠ b) :
    let e : Finset V := {γ.vertex a, γ.vertex b}
    let F := γ.pairColors sameColor
    (sameColor a b →
      (F e 0 (γ.vertex a) = 0 ∧ F e 0 (γ.vertex b) = 0 ∧
       F e 1 (γ.vertex a) = 1 ∧ F e 1 (γ.vertex b) = 1)) ∧
    (¬ sameColor a b →
      ((F e 0 (γ.vertex a) = 0 ∧ F e 0 (γ.vertex b) = 1 ∧
        F e 1 (γ.vertex a) = 1 ∧ F e 1 (γ.vertex b) = 0) ∨
       (F e 0 (γ.vertex a) = 1 ∧ F e 0 (γ.vertex b) = 0 ∧
        F e 1 (γ.vertex a) = 0 ∧ F e 1 (γ.vertex b) = 1))) := by
  intro e F
  have hne : γ.vertex a ≠ γ.vertex b := fun h => hab (γ.injective h)
  have h2 : e.card = 2 := Finset.card_pair hne
  have ha_mem : γ.vertex a ∈ γ.vertexSet := (γ.mem_vertexSet_iff).mpr ⟨a, rfl⟩
  have hb_mem : γ.vertex b ∈ γ.vertexSet := (γ.mem_vertexSet_iff).mpr ⟨b, rfl⟩
  have hpair : ∀ (u w : V), u ≠ w → e = {u, w} →
      let G := γ.pairColorsOfPair sameColor u w
      (sameColor a b →
        (G 0 (γ.vertex a) = 0 ∧ G 0 (γ.vertex b) = 0 ∧
         G 1 (γ.vertex a) = 1 ∧ G 1 (γ.vertex b) = 1)) ∧
      (¬ sameColor a b →
        ((G 0 (γ.vertex a) = 0 ∧ G 0 (γ.vertex b) = 1 ∧
          G 1 (γ.vertex a) = 1 ∧ G 1 (γ.vertex b) = 0) ∨
         (G 0 (γ.vertex a) = 1 ∧ G 0 (γ.vertex b) = 0 ∧
          G 1 (γ.vertex a) = 0 ∧ G 1 (γ.vertex b) = 1))) := by
    intro u w huw heq G
    have hcases : (u = γ.vertex a ∧ w = γ.vertex b) ∨ (u = γ.vertex b ∧ w = γ.vertex a) := by
      have h1 : u ∈ e := heq ▸ mem_insert_self u {w}
      have h2' : w ∈ e := heq ▸ mem_insert_of_mem (mem_singleton_self w)
      simp only [e, mem_insert, mem_singleton] at h1 h2'
      rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2'
      · exact absurd (h1.trans h2'.symm) huw
      · exact Or.inl ⟨h1, h2'⟩
      · exact Or.inr ⟨h1, h2'⟩
      · exact absurd (h1.trans h2'.symm) huw
    have hu_mem : u ∈ γ.vertexSet := by
      rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hw_mem : w ∈ γ.vertexSet := by
      rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hsc_iff : sameColor (γ.indexOf hu_mem) (γ.indexOf hw_mem) ↔ sameColor a b := by
      rcases hcases with ⟨hu, hw⟩ | ⟨hu, hw⟩
      · have hi1 : γ.indexOf hu_mem = a := γ.injective ((γ.vertex_indexOf hu_mem).trans hu)
        have hi2 : γ.indexOf hw_mem = b := γ.injective ((γ.vertex_indexOf hw_mem).trans hw)
        rw [hi1, hi2]
      · have hi1 : γ.indexOf hu_mem = b := γ.injective ((γ.vertex_indexOf hu_mem).trans hu)
        have hi2 : γ.indexOf hw_mem = a := γ.injective ((γ.vertex_indexOf hw_mem).trans hw)
        rw [hi1, hi2, hsym b a]
    constructor
    · intro hsame
      have hsame' : sameColor (γ.indexOf hu_mem) (γ.indexOf hw_mem) := hsc_iff.mpr hsame
      simp [G, pairColorsOfPair, hu_mem, hw_mem, hsame']
    · intro hdiff
      have hdiff' : ¬ sameColor (γ.indexOf hu_mem) (γ.indexOf hw_mem) := mt hsc_iff.mp hdiff
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; simp [G, pairColorsOfPair, hu_mem, hw_mem, hdiff', hne.symm]
      · right; simp [G, pairColorsOfPair, hu_mem, hw_mem, hdiff', hne]
  have hspec := (Finset.card_eq_two.mp h2).choose_spec.choose_spec
  have hres := hpair _ _ hspec.1 hspec.2
  have hFa : ∀ i, F e i (γ.vertex a) =
      γ.pairColorsOfPair sameColor (Finset.card_eq_two.mp h2).choose
        (Finset.card_eq_two.mp h2).choose_spec.choose i (γ.vertex a) := fun i => by
    simp only [F, pairColors, ha_mem, h2, dite_true]
  have hFb : ∀ i, F e i (γ.vertex b) =
      γ.pairColorsOfPair sameColor (Finset.card_eq_two.mp h2).choose
        (Finset.card_eq_two.mp h2).choose_spec.choose i (γ.vertex b) := fun i => by
    simp only [F, pairColors, hb_mem, h2, dite_true]
  simp only [hFa, hFb]
  exact hres

/-- Helper: on an edge `e` with at most one vertex on `γ`, `pairColors` agrees with any global
coloring `(g, 1 + g)` on `γ` (and `0` outside `γ`)! -/
theorem pairColors_of_not_both_on_cycle (γ : SimpleCycle K)
    (sameColor : Fin γ.len → Fin γ.len → Prop)
    {e : Finset V} (he : e.card = 2) (hnot : ¬ (∀ v ∈ e, v ∈ γ.vertexSet)) (v : V) :
    γ.pairColors sameColor e 0 v = (if v ∈ γ.vertexSet then 1 else 0) ∧
    γ.pairColors sameColor e 1 v = 0 := by
  have hpair : ∀ (a b : V), e = {a, b} →
      γ.pairColorsOfPair sameColor a b 0 v = 1 ∧ γ.pairColorsOfPair sameColor a b 1 v = 0 := by
    intro a b heq
    have hnot_ab : ¬ (a ∈ γ.vertexSet ∧ b ∈ γ.vertexSet) := by
      rintro ⟨ha, hb⟩
      apply hnot
      intro w hw
      rw [heq, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    by_cases ha : a ∈ γ.vertexSet
    · have hb : b ∉ γ.vertexSet := fun hb => hnot_ab ⟨ha, hb⟩
      simp [pairColorsOfPair, ha, hb]
    · simp [pairColorsOfPair, ha]
  by_cases hv : v ∈ γ.vertexSet
  · simp only [pairColors, hv, he, dite_true, ↓reduceIte]
    exact hpair _ _ (Finset.card_eq_two.mp he).choose_spec.choose_spec.2
  · simp only [pairColors, hv, dite_false, ↓reduceIte, and_self]

/-- Congruence lemma for `pairColors`: if `sc₁` and `sc₂` agree on every index pair `(a, b)`
realizing the unordered edge `e = {γ_a, γ_b}`, then `γ.pairColors sc₁ e = γ.pairColors sc₂ e`. -/
theorem pairColors_congr (γ : SimpleCycle K) {sc₁ sc₂ : Fin γ.len → Fin γ.len → Prop}
    {e : Finset V} (h : ∀ a b : Fin γ.len, e = {γ.vertex a, γ.vertex b} → (sc₁ a b ↔ sc₂ a b))
    (i : Fin 2) (v : V) :
    γ.pairColors sc₁ e i v = γ.pairColors sc₂ e i v := by
  have hpair : ∀ (a b : V), e = {a, b} →
      γ.pairColorsOfPair sc₁ a b i v = γ.pairColorsOfPair sc₂ a b i v := by
    intro a b heq
    unfold pairColorsOfPair
    by_cases ha : a ∈ γ.vertexSet
    · by_cases hb : b ∈ γ.vertexSet
      · have hiff : sc₁ (γ.indexOf ha) (γ.indexOf hb) ↔ sc₂ (γ.indexOf ha) (γ.indexOf hb) :=
          h _ _ (by rw [γ.vertex_indexOf ha, γ.vertex_indexOf hb]; exact heq)
        classical
        simp only [ha, hb, dite_true]
        exact if_congr hiff rfl rfl
      · simp only [ha, hb, dite_true, dite_false]
    · simp only [ha, dite_false]
  unfold pairColors
  by_cases hv : v ∈ γ.vertexSet
  · by_cases h2 : e.card = 2
    · simp only [hv, h2, dite_true]
      exact hpair _ _ (Finset.card_eq_two.mp h2).choose_spec.choose_spec.2
    · simp only [hv, h2, dite_true, dite_false]
  · simp only [hv, dite_false]

/-- The even coloring candidate `𝔽_γ^e` (`main.tex:1572-1577`). -/
@[expose]
noncomputable def coloringCandidateEven (γ : SimpleCycle K) : ListAssignment V 2 :=
  γ.pairColors (fun a b => Even (cycDist a b))

/-- The odd coloring candidate `𝔽_{γ, k}^o` (`main.tex:1578-1585`). -/
@[expose]
noncomputable def coloringCandidateOdd (γ : SimpleCycle K) (k : Fin γ.len) : ListAssignment V 2 :=
  γ.pairColors (fun a b =>
    ({a, b} : Finset (Fin γ.len)) =
        {k, cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) k} ∨
      Even (cycDistCut (Nat.lt_of_lt_of_le (by decide) γ.hlen) k a b))

/-- Helper: `pairColors sameColor` is an agreeing `2`-assignment on `K(1)` iff there exists a
coloring `c : Fin γ.len → ZMod 2` such that for every edge `{γ_a, γ_b} ∈ K(1)` (`a ≠ b`),
`c a = c b ↔ sameColor a b`. -/
theorem pairColors_isAgreeing_iff (γ : SimpleCycle K)
    {sameColor : Fin γ.len → Fin γ.len → Prop}
    (hsym : ∀ a b, sameColor a b ↔ sameColor b a) :
    IsAgreeingListAssignment K 1 2 (γ.pairColors sameColor) ↔
      ∃ c : Fin γ.len → ZMod 2,
        ∀ a b : Fin γ.len, a ≠ b → ({γ.vertex a, γ.vertex b} : Finset V) ∈ K.facesOfDim 1 →
          (c a = c b ↔ sameColor a b) := by
  classical
  rw [isAgreeingListAssignment_iff]
  constructor
  · rintro ⟨g, π, hg⟩
    refine ⟨fun a => g 0 (γ.vertex a), fun a b hab hedge => ?_⟩
    dsimp only
    have h0 := hg {γ.vertex a, γ.vertex b} hedge 0 (γ.vertex a) (by simp)
    have h1 := hg {γ.vertex a, γ.vertex b} hedge 0 (γ.vertex b) (by simp)
    have hpc := γ.pairColors_on_cycle_edge hsym hab
    have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j => by fin_cases j <;> simp
    by_cases hs : sameColor a b
    · have hvals := hpc.1 hs
      constructor
      · intro _; exact hs
      · intro _
        rw [← h0, ← h1]
        rcases hfin2 (π {γ.vertex a, γ.vertex b} 0) with h | h <;> rw [h]
        · exact hvals.1.trans hvals.2.1.symm
        · exact hvals.2.2.1.trans hvals.2.2.2.symm
    · constructor
      · intro heq
        exfalso
        have hvals := hpc.2 hs
        have heq' : γ.pairColors sameColor {γ.vertex a, γ.vertex b}
            (π {γ.vertex a, γ.vertex b} 0) (γ.vertex a) =
            γ.pairColors sameColor {γ.vertex a, γ.vertex b}
            (π {γ.vertex a, γ.vertex b} 0) (γ.vertex b) := by rw [h0, h1, heq]
        rcases hvals with ⟨v1, v2, v3, v4⟩ | ⟨v1, v2, v3, v4⟩ <;>
          rcases hfin2 (π {γ.vertex a, γ.vertex b} 0) with h | h <;> rw [h] at heq'
        · rw [v1, v2] at heq'; exact absurd heq' (by decide)
        · rw [v3, v4] at heq'; exact absurd heq' (by decide)
        · rw [v1, v2] at heq'; exact absurd heq' (by decide)
        · rw [v3, v4] at heq'; exact absurd heq' (by decide)
      · intro h; exact absurd h hs
  · rintro ⟨c, hc⟩
    let g : Fin 2 → V → ZMod 2 := fun i v =>
      if hv : v ∈ γ.vertexSet then
        if i = 0 then c (γ.indexOf hv) else 1 + c (γ.indexOf hv)
      else 0
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hg_on : ∀ (w : V) (hw : w ∈ γ.vertexSet),
        g 0 w = c (γ.indexOf hw) ∧ g 1 w = 1 + c (γ.indexOf hw) := fun w hw => by
      simp [g, hw]
    have hg_off : ∀ (w : V), w ∉ γ.vertexSet → g 0 w = 0 ∧ g 1 w = 0 := fun w hw => by
      simp [g, hw]
    have hex_pi : ∀ e ∈ K.facesOfDim 1, ∃ p : Equiv.Perm (Fin 2),
        ∀ i : Fin 2, ∀ v ∈ e, γ.pairColors sameColor e (p i) v = g i v := by
      intro e he
      have h2 : e.card = 2 := ((K.mem_facesOfDim 1).mp he).2
      obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp h2
      by_cases hboth : ∀ v ∈ ({u, w} : Finset V), v ∈ γ.vertexSet
      · have hu_m : u ∈ γ.vertexSet := hboth u (by simp)
        have hw_m : w ∈ γ.vertexSet := hboth w (by simp)
        set a := γ.indexOf hu_m
        set b := γ.indexOf hw_m
        have hau : γ.vertex a = u := γ.vertex_indexOf hu_m
        have hbw : γ.vertex b = w := γ.vertex_indexOf hw_m
        have hab : a ≠ b := fun h => huw (by rw [← hau, ← hbw, h])
        have hedge : ({γ.vertex a, γ.vertex b} : Finset V) ∈ K.facesOfDim 1 := by rwa [hau, hbw]
        have hpc := γ.pairColors_on_cycle_edge hsym hab
        have hiff := hc a b hab hedge
        have hgu : g 0 u = c a ∧ g 1 u = 1 + c a := hg_on u hu_m
        have hgw : g 0 w = c b ∧ g 1 w = 1 + c b := hg_on w hw_m
        by_cases hsame : sameColor a b
        · have hceq : c a = c b := hiff.mpr hsame
          have hvals := hpc.1 hsame
          rw [hau, hbw] at hvals
          refine ⟨if c a = 0 then 1 else Equiv.swap 0 1, fun i v hv => ?_⟩
          rcases mem_insert.mp hv with hvu | hvw
          · rw [hvu]
            rcases hz2 (c a) with hca | hca <;> fin_cases i <;>
              simp [hgu.1, hgu.2, hca, h11, hvals.1, hvals.2.2.1]
          · rw [mem_singleton.mp hvw]
            rcases hz2 (c a) with hca | hca <;> fin_cases i <;>
              simp [hgw.1, hgw.2, ← hceq, hca, h11, hvals.2.1, hvals.2.2.2]
        · have hcne : c a ≠ c b := mt hiff.mp hsame
          have hvals := hpc.2 hsame
          rcases hvals with ⟨v1, v2, v3, v4⟩ | ⟨v1, v2, v3, v4⟩
          · rw [hau, hbw] at v1 v2 v3 v4
            refine ⟨if c a = 0 then 1 else Equiv.swap 0 1, fun i v hv => ?_⟩
            rcases hz2 (c a) with hca | hca
            · have hcb : c b = 1 := (hz2 (c b)).resolve_left (by rw [← hca]; exact hcne.symm)
              rcases mem_insert.mp hv with hvu | hvw
              · rw [hvu]; fin_cases i <;> simp [hgu.1, hgu.2, hca, v1, v3]
              · rw [mem_singleton.mp hvw]
                fin_cases i <;> simp [hgw.1, hgw.2, hcb, hca, h11, v2, v4]
            · have hcb : c b = 0 := (hz2 (c b)).resolve_right (by rw [← hca]; exact hcne.symm)
              rcases mem_insert.mp hv with hvu | hvw
              · rw [hvu]; fin_cases i <;> simp [hgu.1, hgu.2, hca, h11, v1, v3]
              · rw [mem_singleton.mp hvw]
                fin_cases i <;> simp [hgw.1, hgw.2, hcb, hca, v2, v4]
          · rw [hau, hbw] at v1 v2 v3 v4
            refine ⟨if c a = 1 then 1 else Equiv.swap 0 1, fun i v hv => ?_⟩
            rcases hz2 (c a) with hca | hca
            · have hcb : c b = 1 := (hz2 (c b)).resolve_left (by rw [← hca]; exact hcne.symm)
              rcases mem_insert.mp hv with hvu | hvw
              · rw [hvu]; fin_cases i <;> simp [hgu.1, hgu.2, hca, v1, v3]
              · rw [mem_singleton.mp hvw]
                fin_cases i <;> simp [hgw.1, hgw.2, hcb, hca, h11, v2, v4]
            · have hcb : c b = 0 := (hz2 (c b)).resolve_right (by rw [← hca]; exact hcne.symm)
              rcases mem_insert.mp hv with hvu | hvw
              · rw [hvu]; fin_cases i <;> simp [hgu.1, hgu.2, hca, h11, v1, v3]
              · rw [mem_singleton.mp hvw]
                fin_cases i <;> simp [hgw.1, hgw.2, hcb, hca, v2, v4]
      · -- At most one of `u, w` is on `γ`.
        have hnot_u_or_w : u ∉ γ.vertexSet ∨ w ∉ γ.vertexSet := by
          by_contra h; push Not at h; apply hboth; intro v hv
          rcases mem_insert.mp hv with rfl | hvw
          · exact h.1
          · rw [mem_singleton.mp hvw]; exact h.2
        have hpc01 := fun v => γ.pairColors_of_not_both_on_cycle sameColor (Finset.card_pair huw)
          hboth v
        by_cases hu_m : u ∈ γ.vertexSet
        · have hw_nm : w ∉ γ.vertexSet := hnot_u_or_w.resolve_left (not_not.mpr hu_m)
          have hgu := hg_on u hu_m
          have hgw := hg_off w hw_nm
          refine ⟨if c (γ.indexOf hu_m) = 1 then 1 else Equiv.swap 0 1, fun i v hv => ?_⟩
          rcases mem_insert.mp hv with hvu | hvw
          · rw [hvu]
            rcases hz2 (c (γ.indexOf hu_m)) with hcu | hcu <;> fin_cases i <;>
              simp [hgu.1, hgu.2, hcu, h11, hu_m, (hpc01 u).1, (hpc01 u).2]
          · rw [mem_singleton.mp hvw]
            rcases hz2 (c (γ.indexOf hu_m)) with hcu | hcu <;> fin_cases i <;>
              simp [hgw.1, hgw.2, hcu, hw_nm, (hpc01 w).1, (hpc01 w).2]
        · by_cases hw_m : w ∈ γ.vertexSet
          · have hgu := hg_off u hu_m
            have hgw := hg_on w hw_m
            refine ⟨if c (γ.indexOf hw_m) = 1 then 1 else Equiv.swap 0 1, fun i v hv => ?_⟩
            rcases mem_insert.mp hv with hvu | hvw
            · rw [hvu]
              rcases hz2 (c (γ.indexOf hw_m)) with hcw | hcw <;> fin_cases i <;>
                simp [hgu.1, hgu.2, hcw, hu_m, (hpc01 u).1, (hpc01 u).2]
            · rw [mem_singleton.mp hvw]
              rcases hz2 (c (γ.indexOf hw_m)) with hcw | hcw <;> fin_cases i <;>
                simp [hgw.1, hgw.2, hcw, h11, hw_m, (hpc01 w).1, (hpc01 w).2]
          · have hgu := hg_off u hu_m
            have hgw := hg_off w hw_m
            refine ⟨1, fun i v hv => ?_⟩
            rcases mem_insert.mp hv with hvu | hvw
            · rw [hvu]; fin_cases i <;> simp [hgu.1, hgu.2, hu_m, (hpc01 u).1, (hpc01 u).2]
            · rw [mem_singleton.mp hvw]
              fin_cases i <;> simp [hgw.1, hgw.2, hw_m, (hpc01 w).1, (hpc01 w).2]
    refine ⟨g, fun e => if he : e ∈ K.facesOfDim 1 then (hex_pi e he).choose else 1, ?_⟩
    intro e he i v hv
    simp only [he, dite_true]
    exact (hex_pi e he).choose_spec i v hv

/-- Helper: parity of `cycDist a b` on an even-length cycle equals `(a.val + b.val) % 2`. -/
private theorem even_cycDist_iff_of_even {n : ℕ} (heven : Even n) (a b : Fin n) :
    Even (cycDist a b) ↔ (a.val : ZMod 2) = (b.val : ZMod 2) := by
  have hz2_even : ∀ m : ℕ, Even m ↔ (m : ZMod 2) = 0 := fun m => by
    constructor
    · rintro ⟨r, rfl⟩; push_cast
      have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
      exact h2 _
    · intro h
      have hmod : m % 2 = 0 := by
        have := congrArg ZMod.val h
        simpa [ZMod.val_natCast] using this
      exact ⟨m / 2, by omega⟩
  have hmod_par : ∀ x : ℕ, ((x % n : ℕ) : ZMod 2) = (x : ZMod 2) := by
    intro x
    have hdiv := Nat.div_add_mod x n
    have := congrArg (fun t : ℕ => (t : ZMod 2)) hdiv
    push_cast at this
    obtain ⟨r, rfl⟩ := heven
    have h2r : ((r + r : ℕ) : ZMod 2) = 0 := (hz2_even (r + r)).mp ⟨r, rfl⟩
    rw [h2r, zero_mul, zero_add] at this
    exact this
  have h1 : (((b.val + n - a.val) % n : ℕ) : ZMod 2) = (a.val : ZMod 2) + (b.val : ZMod 2) := by
    rw [hmod_par]
    have hsub : b.val + n - a.val + a.val = b.val + n := Nat.sub_add_cancel (by omega)
    have := congrArg (fun t : ℕ => (t : ZMod 2)) hsub
    push_cast at this
    have hn0 : (n : ZMod 2) = 0 := (hz2_even n).mp heven
    rw [hn0, add_zero] at this
    have hadd : ∀ p q r : ZMod 2, p + q = r → p = q + r := by decide
    exact hadd _ _ _ this
  have h2 : (((a.val + n - b.val) % n : ℕ) : ZMod 2) = (a.val : ZMod 2) + (b.val : ZMod 2) := by
    rw [hmod_par]
    have hsub : a.val + n - b.val + b.val = a.val + n := Nat.sub_add_cancel (by omega)
    have := congrArg (fun t : ℕ => (t : ZMod 2)) hsub
    push_cast at this
    have hn0 : (n : ZMod 2) = 0 := (hz2_even n).mp heven
    rw [hn0, add_zero] at this
    have hadd : ∀ p q r : ZMod 2, p + q = r → p = r + q := by decide
    exact hadd _ _ _ this
  rw [hz2_even]
  unfold cycDist
  have hmin : ((min ((b.val + n - a.val) % n) ((a.val + n - b.val) % n) : ℕ) : ZMod 2) =
      (a.val : ZMod 2) + (b.val : ZMod 2) := by
    rcases le_total ((b.val + n - a.val) % n) ((a.val + n - b.val) % n) with hle | hle
    · rw [min_eq_left hle, h1]
    · rw [min_eq_right hle, h2]
  rw [hmin]
  have hiff : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
  exact hiff _ _

/-- Helper: in `ZMod 2`, summing `c (i + 1) - c i` around a cycle of length `n` equals `0`. -/
private theorem sum_cycNext_zmod2 {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ZMod 2) :
    ∑ i : Fin n, (c i + c (cycNext (by omega) i)) = 0 := by
  rw [Finset.sum_add_distrib]
  have hbij : ∑ i : Fin n, c (cycNext (by omega) i) = ∑ i : Fin n, c i := by
    refine Fintype.sum_equiv
      { toFun := cycNext (by omega)
        invFun := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i => by
          ext; simp only [cycNext]
          by_cases h1 : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt h1]
            have : i.val + 1 + n - 1 = n + i.val := by omega
            rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
          · have : i.val + 1 = n := by omega
            rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        right_inv := fun i => by
          ext; simp only [cycNext]
          by_cases h0 : i.val = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
            have : n - 1 + 1 = n := by omega
            rw [this, Nat.mod_self]
          · have : (i.val + n - 1) % n = i.val - 1 := by
              have h1 : i.val + n - 1 = n + (i.val - 1) := by omega
              rw [h1, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            rw [this]
            have : i.val - 1 + 1 = i.val := by omega
            rw [this, Nat.mod_eq_of_lt i.isLt] }
      _ _ (fun _ => rfl)
  rw [hbij]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h2 _

/-- Lemma (Section 6, `main.tex:1673-1699`), part 1:
`𝔽_γ^e` is an agreeing `2`-assignment iff `γ` has even length. -/
theorem coloringCandidateEven_isAgreeing_iff (γ : SimpleCycle K) :
    IsAgreeingListAssignment K 1 2 γ.coloringCandidateEven ↔ Even γ.len := by
  have hlen := γ.hlen
  have hsym : ∀ a b : Fin γ.len, Even (cycDist a b) ↔ Even (cycDist b a) := fun a b => by
    rw [cycDist_comm]
  rw [coloringCandidateEven, γ.pairColors_isAgreeing_iff hsym]
  constructor
  · rintro ⟨c, hc⟩
    have hstep : ∀ i : Fin γ.len, c i + c (cycNext (by omega) i) = 1 := by
      intro i
      have hne := cycNext_ne_self (by omega : 2 ≤ γ.len) i
      have hiff := hc i (cycNext (by omega) i) hne.symm (γ.edge_mem i)
      have hdist := cycDist_next γ.hlen i
      have hnot : ¬ Even (cycDist i (cycNext (by omega) i)) := by rw [hdist]; decide
      have hcne : c i ≠ c (cycNext (by omega) i) := mt hiff.mp hnot
      have hadd : ∀ x y : ZMod 2, x ≠ y → x + y = 1 := by decide
      exact hadd _ _ hcne
    have hsum := sum_cycNext_zmod2 (by omega : 1 ≤ γ.len) c
    rw [Finset.sum_congr rfl fun i _ => hstep i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    have hmod : γ.len % 2 = 0 := by
      have := congrArg ZMod.val hsum
      simpa [ZMod.val_natCast] using this
    exact ⟨γ.len / 2, by omega⟩
  · intro heven
    refine ⟨fun a => (a.val : ZMod 2), fun a b _ _ => ?_⟩
    exact (even_cycDist_iff_of_even heven a b).symm

/-- Lemma (Section 6, `main.tex:1673-1699`), part 2:
for every `k : Fin γ.len`, `𝔽_{γ, k}^o` is an agreeing `2`-assignment iff `γ` has odd length. -/
theorem coloringCandidateOdd_isAgreeing_iff (γ : SimpleCycle K) (k : Fin γ.len) :
    IsAgreeingListAssignment K 1 2 (γ.coloringCandidateOdd k) ↔ Odd γ.len := by
  have hlen := γ.hlen
  have hsym : ∀ a b : Fin γ.len,
      (({a, b} : Finset (Fin γ.len)) = {k, cycNext (by omega) k} ∨
        Even (cycDistCut (by omega) k a b)) ↔
      (({b, a} : Finset (Fin γ.len)) = {k, cycNext (by omega) k} ∨
        Even (cycDistCut (by omega) k b a)) := fun a b => by
    rw [pair_comm a b, cycDistCut_comm]
  rw [coloringCandidateOdd, γ.pairColors_isAgreeing_iff hsym]
  have hz2_even : ∀ m : ℕ, Even m ↔ (m : ZMod 2) = 0 := fun m => by
    constructor
    · rintro ⟨r, rfl⟩; push_cast
      have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
      exact h2 _
    · intro h
      have hmod : m % 2 = 0 := by
        have := congrArg ZMod.val h
        simpa [ZMod.val_natCast] using this
      exact ⟨m / 2, by omega⟩
  constructor
  · rintro ⟨c, hc⟩
    have hstep : ∀ i : Fin γ.len,
        c i + c (cycNext (by omega) i) = if i = k then 0 else 1 := by
      intro i
      have hne := cycNext_ne_self (by omega : 2 ≤ γ.len) i
      have hiff := hc i (cycNext (by omega) i) hne.symm (γ.edge_mem i)
      by_cases hik : i = k
      · subst hik
        have heq : c i = c (cycNext (by omega) i) := hiff.mpr (Or.inl rfl)
        rw [heq]; simp only [↓reduceIte]
        have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
        exact h2 _
      · simp only [hik, ↓reduceIte]
        have hpair_ne : ({i, cycNext (by omega) i} : Finset (Fin γ.len)) ≠
            {k, cycNext (by omega) k} := by
          intro hpeq
          have hi_mem : i ∈ ({k, cycNext (by omega) k} : Finset (Fin γ.len)) :=
            hpeq ▸ mem_insert_self i _
          rcases mem_insert.mp hi_mem with h1 | h2
          · exact hik h1
          · have hi_eq : i = cycNext (by omega) k := mem_singleton.mp h2
            have hn_mem : cycNext (by omega) i ∈ ({k, cycNext (by omega) k} : Finset (Fin γ.len)) :=
              hpeq ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hn_mem with hn1 | hn2
            · -- `cycNext (cycNext k) = k`, impossible since `len ≥ 3`!
              have hlen := γ.hlen
              have hv := congrArg Fin.val hn1
              rw [hi_eq] at hv
              simp only [cycNext] at hv
              have hmod : (k.val + 2) % γ.len = k.val := by
                have htmp : ((k.val + 1) % γ.len + 1) % γ.len = (k.val + 2) % γ.len := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
                rwa [htmp] at hv
              by_cases hlt : k.val + 2 < γ.len
              · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
              · have hge : k.val + 2 - γ.len < γ.len := by omega
                have h2 : (k.val + 2) % γ.len = k.val + 2 - γ.len := by
                  conv_lhs => rw [show k.val + 2 = γ.len + (k.val + 2 - γ.len) by omega]
                  rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hge]
                rw [h2] at hmod; omega
            · exact hne (mem_singleton.mp hn2 |>.trans hi_eq.symm)
        have hd1 : cycDistCut (by omega) k i (cycNext (by omega) i) = 1 := by
          unfold cycDistCut
          rw [cycPos_next_of_ne (by omega) hik]
          omega
        have hcne : c i ≠ c (cycNext (by omega) i) :=
          mt hiff.mp fun h => h.elim hpair_ne fun h' => absurd (hd1 ▸ h') (by decide)
        have hadd : ∀ x y : ZMod 2, x ≠ y → x + y = 1 := by decide
        exact hadd _ _ hcne
    have hsum := sum_cycNext_zmod2 (by omega : 1 ≤ γ.len) c
    rw [Finset.sum_congr rfl fun i _ => hstep i] at hsum
    have hsum' : ((γ.len - 1 : ℕ) : ZMod 2) = 0 := by
      rw [← hsum]
      calc ((γ.len - 1 : ℕ) : ZMod 2)
          = ∑ i ∈ Finset.univ.erase k, (1 : ZMod 2) := by
            rw [Finset.sum_const, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
        _ = ∑ i : Fin γ.len, (if i = k then (0 : ZMod 2) else 1) := by
            rw [← Finset.add_sum_erase _ _ (mem_univ k)]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]
    have heven1 : Even (γ.len - 1) := (hz2_even (γ.len - 1)).mpr hsum'
    obtain ⟨m, hm⟩ := heven1
    exact ⟨m, by have := γ.hlen; omega⟩
  · intro hodd
    refine ⟨fun a => (cycPos (by omega) k a : ZMod 2), fun a b hab _ => ?_⟩
    dsimp only
    have heven_cut : Even (cycDistCut (by omega) k a b) ↔
        (cycPos (by omega) k a : ZMod 2) = (cycPos (by omega) k b : ZMod 2) := by
      rw [hz2_even, cycDistCut_zmod2]
      have hiff : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
      exact hiff _ _
    rw [heven_cut]
    constructor
    · intro h; exact Or.inr h
    · rintro (hpair | h)
      · have hpos_k : (cycPos (by omega) k k : ZMod 2) = 0 := by
          rw [cycPos_self (by omega)]
          have hev : Even (γ.len - 1) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
          exact (hz2_even _).mp hev
        have hpos_nk : (cycPos (by omega) k (cycNext (by omega) k) : ZMod 2) = 0 := by
          rw [cycPos_next_self]; rfl
        have ha_m : a ∈ ({k, cycNext (by omega) k} : Finset (Fin γ.len)) :=
          hpair ▸ mem_insert_self a {b}
        have hb_m : b ∈ ({k, cycNext (by omega) k} : Finset (Fin γ.len)) :=
          hpair ▸ mem_insert_of_mem (mem_singleton_self b)
        rcases mem_insert.mp ha_m with rfl | ha' <;> rcases mem_insert.mp hb_m with rfl | hb'
        · rfl
        · rw [mem_singleton.mp hb', hpos_k, hpos_nk]
        · rw [mem_singleton.mp ha', hpos_k, hpos_nk]
        · rw [mem_singleton.mp ha', mem_singleton.mp hb']
      · exact h

end SimpleCycle

/-! ### Appendix B: `(l - 1)`-Query Lower Bound for Testing `l`-Agreement -/

/-- The non-agreeing `l`-assignment `𝓡` of Appendix B (`main.tex:2671-2678`):
agrees with `f i` on every `(σ, i)` except at `(q₀, last)`, where it assigns `f_extra`. -/
def appendixBadAssignment [DecidableEq V] {l : ℕ} (hl : 1 ≤ l)
    (f : Fin l → V → ZMod 2) (f_extra : V → ZMod 2) (q₀ : Finset V) : ListAssignment V l :=
  fun σ i v => if σ = q₀ ∧ i = ⟨l - 1, by omega⟩ then f_extra v else f i v

/-- Lemma (Appendix B, `main.tex:2680-2698`):
if `q₀, q₁ ∈ K(k)` (`q₀ ≠ q₁`) and `f_extra` differs from every `f i` on `q₀ ∩ q₁`, then
`appendixBadAssignment` is NOT an agreeing `l`-assignment on `K(k)`. -/
theorem appendixBadAssignment_not_agreeing [DecidableEq V] (K : PureComplex V d) {k l : ℕ}
    (hl : 1 ≤ l) (f : Fin l → V → ZMod 2) (f_extra : V → ZMod 2) {q₀ q₁ : Finset V}
    (hq₀ : q₀ ∈ K.facesOfDim k) (hq₁ : q₁ ∈ K.facesOfDim k) (hne : q₀ ≠ q₁)
    (hdiff : ∀ i : Fin l, ∃ v ∈ q₀ ∩ q₁, f i v ≠ f_extra v) :
    ¬ IsAgreeingListAssignment K k l (appendixBadAssignment hl f f_extra q₀) := by
  intro hagr
  obtain ⟨g, π, hg⟩ := (isAgreeingListAssignment_iff K k l _).mp hagr
  let iLast : Fin l := ⟨l - 1, by omega⟩
  let j := (π q₀).symm iLast
  let i' := π q₁ j
  obtain ⟨v, hv, hfv⟩ := hdiff i'
  obtain ⟨hv₀, hv₁⟩ := mem_inter.mp hv
  have h1 := hg q₀ hq₀ j v hv₀
  have h2 := hg q₁ hq₁ j v hv₁
  simp only [j, Equiv.apply_symm_apply, appendixBadAssignment, iLast, ↓reduceIte,
    and_self] at h1
  simp only [appendixBadAssignment, hne.symm, false_and, ↓reduceIte] at h2
  exact hfv (h2.trans h1.symm)

/-- Lemma (Appendix B, `main.tex:2699-2714`):
for every set `S` of at most `l - 1` single-slice queries `(σ, i)`, there exists an agreeing
`l`-assignment `𝓐` whose single-slice oracle agrees with `appendixBadAssignment` on all of `S`. -/
theorem appendixBadAssignment_locallyIndistinguishable [DecidableEq V] (K : PureComplex V d)
    {k l : ℕ} (hl : 1 ≤ l) (f : Fin l → V → ZMod 2) (f_extra : V → ZMod 2) (q₀ : Finset V)
    (S : Finset (Finset V × Fin l)) (hS : S.card ≤ l - 1) :
    ∃ A : ListAssignment V l,
      IsAgreeingListAssignment K k l A ∧
      ∀ q ∈ S, sliceOracle A q = sliceOracle (appendixBadAssignment hl f f_extra q₀) q := by
  classical
  let used : Finset (Fin l) := S.image Prod.snd
  have hlt : used.card < (Finset.univ : Finset (Fin l)).card := by
    calc used.card ≤ S.card := Finset.card_image_le
      _ ≤ l - 1 := hS
      _ < l := by omega
      _ = (Finset.univ : Finset (Fin l)).card := by simp
  have hex : ∃ a' : Fin l, a' ∉ used := by
    by_contra hall
    push Not at hall
    have : (Finset.univ : Finset (Fin l)) ⊆ used := fun x _ => hall x
    have := Finset.card_le_card this
    omega
  obtain ⟨a', ha'⟩ := hex
  let iLast : Fin l := ⟨l - 1, by omega⟩
  by_cases ha_last : a' = iLast
  · -- Slice `iLast` is never queried: simply return the agreeing assignment `f`!
    refine ⟨fun _ i v => f i v, (isAgreeingListAssignment_iff K k l _).mpr
      ⟨f, fun _ => 1, fun _ _ _ _ _ => rfl⟩, fun q hq => ?_⟩
    have hq_ne : q.2 ≠ iLast := fun h => ha' (ha_last ▸ mem_image.mpr ⟨q, hq, h⟩)
    funext v
    simp [sliceOracle, appendixBadAssignment, iLast, hq_ne]
  · -- Replace slice `a'` globally by `f_extra`, and swap `(a', iLast)` on `q₀`!
    let g : Fin l → V → ZMod 2 := fun i v => if i = a' then f_extra v else f i v
    let π : Finset V → Equiv.Perm (Fin l) := fun σ => if σ = q₀ then Equiv.swap a' iLast else 1
    let A : ListAssignment V l := fun σ i v => g ((π σ).symm i) v
    refine ⟨A, (isAgreeingListAssignment_iff K k l A).mpr ⟨g, π, fun σ _ i v _ => by
      simp [A]⟩, fun q hq => ?_⟩
    have hq_ne : q.2 ≠ a' := fun h => ha' (mem_image.mpr ⟨q, hq, h⟩)
    funext v
    simp only [sliceOracle, A, g, π, appendixBadAssignment, iLast]
    by_cases hσ : q.1 = q₀
    · by_cases hi : q.2 = iLast
      · simp [hσ, hi, iLast, Equiv.swap_apply_right]
      · simp [hσ, hi, hq_ne, iLast, Equiv.swap_apply_of_ne_of_ne hq_ne hi]
    · simp [hσ, hq_ne, Equiv.Perm.one_def]

/-- Corollary (Appendix B, `main.tex:2666-2714`):
if `K(k)` contains two distinct `k`-faces `q₀ ≠ q₁` with nonempty intersection (`k ≥ 1`), then
NO `(l - 1)`-query adaptive randomized tester in the single-slice query model can test
`l`-agreement on `K(k)` with completeness `1` and positive soundness (for `l ≥ 1`, whenever the
alphabet has enough functions to separate `f_extra` from `f 0, ..., f (l - 1)` on `q₀ ∩ q₁`, e.g.,
for any `f, f_extra` witnessing `hdiff`). -/
theorem query_lower_bound_sub_one [DecidableEq V] {R : Type*} [Fintype R] [Nonempty R]
    (K : PureComplex V d) {k l : ℕ} (hl : 1 ≤ l)
    (f : Fin l → V → ZMod 2) (f_extra : V → ZMod 2) {q₀ q₁ : Finset V}
    (hq₀ : q₀ ∈ K.facesOfDim k) (hq₁ : q₁ ∈ K.facesOfDim k) (hne : q₀ ≠ q₁)
    (hdiff : ∀ i : Fin l, ∃ v ∈ q₀ ∩ q₁, f i v ≠ f_extra v) :
    let F_bad := appendixBadAssignment hl f f_extra q₀
    ¬ IsAgreeingListAssignment K k l F_bad ∧
    ¬ ∃ T : RandomizedQueryTester (Finset V × Fin l) (V → ZMod 2) R (l - 1),
      (∀ G : ListAssignment V l, IsAgreeingListAssignment K k l G →
        T.acceptProb (sliceOracle G) = 1) ∧
      T.acceptProb (sliceOracle F_bad) < 1 := by
  refine ⟨appendixBadAssignment_not_agreeing K hl f f_extra hq₀ hq₁ hne hdiff, ?_⟩
  have hf := (tests_fail (R := R) (p := l - 1)
    (P := fun o => ∃ G : ListAssignment V l, IsAgreeingListAssignment K k l G ∧
      o = sliceOracle G)
    (f := sliceOracle (appendixBadAssignment hl f f_extra q₀))
    (fun S hS => by
      obtain ⟨A, hA, hEq⟩ := appendixBadAssignment_locallyIndistinguishable K hl f f_extra q₀ S hS
      exact ⟨sliceOracle A, ⟨A, hA, rfl⟩, hEq⟩)).2
  rintro ⟨T, hcomp, hlt⟩
  exact hf ⟨T, by rintro _ ⟨G, hG, rfl⟩; exact hcomp G hG, hlt⟩

end Papers.arxiv_2210_15714
