module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Lacmou Zeutouo, Vianney Kengne
   Tchendji, Jean Frederic Myoupo, "Four-splitting based coarse-grained multicomputer parallel
   algorithm for the optimal binary search tree problem", arXiv:2207.06083,
   https://arxiv.org/abs/2207.06083, DOI: https://doi.org/10.1080/17445760.2022.2102168.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06083.OBST
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Dynamic graph model of the OBST problem and Duality Theorem

Formalizes Section 3 of Zeutouo, Kengne Tchendji, and Myoupo (`arXiv:2207.06083`), including:

* Definition 3.1 (`main.tex:208–239`): the weighted dynamic graph `D_n = (V, E ∪ E')` with source
  vertex `(-1, -1)` and cells `(i, j)` (`0 ≤ i ≤ j ≤ n`), unit edges `E`, jumps `E'`, and weight
  function `W`.
* Equivalence between shortest paths from `(-1, -1)` to `(i, j)` in `D_n` and `obstDP p q i j`
  (`main.tex:241`).
* Theorem 3.2 (Duality Theorem, `theo:duality`, `main.tex:258–260`) on the symmetric dynamic graph
  matching the weight table (`main.tex:235–236`) and reduced graph `D_n'` (`main.tex:262`),
  together with a counterexample showing that the literal strict inequality `s < t` in
  `main.tex:226` omits the vertical jump `(j, j) ⇑ (i, j)` needed when `k = j - 1`.
* Reduced dynamic graph `D_n'` (`main.tex:262`): preserves exact shortest-path distances while
  leaving a unique incoming edge for each split `k ∈ [i, j)`.

## Main definitions

* `Papers.«arxiv-2207.06083».DynVertex`: vertices `(-1, -1)` and `(i, j)` (`0 ≤ i ≤ j ≤ n`).
* `Papers.«arxiv-2207.06083».DynEdge`: unit edges `E` and jumps `E'` of `D_n`.
* `Papers.«arxiv-2207.06083».DynEdge.IsLiteralDef31`,
  `Papers.«arxiv-2207.06083».DynEdge.IsReduced`: edge filters for `main.tex:225–226` and `D_n'`.
* `Papers.«arxiv-2207.06083».DynPath`, `Papers.«arxiv-2207.06083».pathWeight`: directed paths in
  `D_n` and their total weights.

## Main results

* `Papers.«arxiv-2207.06083».isLeast_pathWeight`: shortest path from `(-1, -1)` to `(i, j)` in
  `D_n` equals `obstDP p q i j`.
* `Papers.«arxiv-2207.06083».duality_theorem`: Theorem 3.2 (Duality Theorem, `theo:duality`).
* `Papers.«arxiv-2207.06083».duality_literal_jump_set_counterexample`: counterexample for
  the literal strict `s < t` inequality in `main.tex:226`.
* `Papers.«arxiv-2207.06083».isLeast_reducedPathWeight`: shortest path in `D_n'` equals
  `obstDP p q i j`.
-/

public section

namespace Papers.arxiv_2207_06083

open Finset
open Cslib.Algorithms.Lean.OptimalBST

/-- Vertex set `V = {(i, j) : 0 ≤ i ≤ j ≤ n} ∪ {(-1, -1)}` of the dynamic graph `D_n`
(`main.tex:212`). -/
inductive DynVertex (n : ℕ) : Type where
  /-- The auxiliary source vertex `(-1, -1)`. -/
  | source : DynVertex n
  /-- A matrix cell `(i, j)` with `0 ≤ i ≤ j ≤ n`. -/
  | cell (i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n) : DynVertex n
  deriving DecidableEq

/-- Interval span `j - i` of a vertex (`0` for the source vertex). -/
def DynVertex.span {n : ℕ} : DynVertex n → ℕ
  | .source => 0
  | .cell i j _ _ => j - i

/-- Directed edge set `E ∪ E'` of the dynamic graph `D_n` (`main.tex:218–237`), with symmetric
jump ranges `0 ≤ i ≤ k < j ≤ n` matching the weight table (`main.tex:235–236`), Theorem 3.2, and
the reduced graph `D_n'` (`main.tex:262`). -/
inductive DynEdge (n : ℕ) : DynVertex n → DynVertex n → Type where
  /-- Source diagonal unit edge `(-1, -1) ↗ (i, i)` (`0 ≤ i ≤ n`). -/
  | srcEdge (i : ℕ) (hin : i ≤ n) :
      DynEdge n .source (.cell i i le_rfl hin)
  /-- Horizontal unit edge `(i, j) → (i, j + 1)` (`0 ≤ i ≤ j < n`). -/
  | horUnit (i j : ℕ) (hij : i ≤ j) (hjn : j < n) :
      DynEdge n (.cell i j hij hjn.le) (.cell i (j + 1) (by omega) hjn)
  /-- Vertical unit edge `(i + 1, j) ↑ (i, j)` (`0 ≤ i < j ≤ n`, equivalently
  `(r, j) ↑ (r - 1, j)` for `0 < r ≤ j ≤ n`). -/
  | verUnit (i j : ℕ) (hij : i < j) (hjn : j ≤ n) :
      DynEdge n (.cell (i + 1) j hij hjn) (.cell i j hij.le hjn)
  /-- Horizontal jump `(i, k) ⇒ (i, j)` (`0 ≤ i ≤ k < j ≤ n`). -/
  | horJump (i k j : ℕ) (hik : i ≤ k) (hkj : k < j) (hjn : j ≤ n) :
      DynEdge n (.cell i k hik (hkj.le.trans hjn)) (.cell i j (hik.trans hkj.le) hjn)
  /-- Vertical jump `(k + 1, j) ⇑ (i, j)` (`0 ≤ i ≤ k < j ≤ n`, i.e. `(s, t) ⇑ (i, t)` with
  `s = k + 1`, `t = j`, `0 ≤ i < s ≤ t ≤ n`). -/
  | verJump (i k j : ℕ) (hik : i ≤ k) (hkj : k < j) (hjn : j ≤ n) :
      DynEdge n (.cell (k + 1) j hkj hjn) (.cell i j (hik.trans hkj.le) hjn)

/-- Edge membership predicate for the literal strict jump-set bounds printed in
`main.tex:225–226` (`i < k` for horizontal jumps and `s < t`, i.e. `k + 1 < j`, for vertical
jumps). -/
def DynEdge.IsLiteralDef31 {n : ℕ} {u v : DynVertex n} : DynEdge n u v → Prop
  | .srcEdge _ _ => True
  | .horUnit _ _ _ _ => True
  | .verUnit _ _ _ _ => True
  | .horJump i k _ _ _ _ => i < k
  | .verJump _ k j _ _ _ => k + 1 < j

/-- Edge membership predicate for the reduced dynamic graph `D_n'` (`main.tex:262`), obtained by
removing horizontal edges `(i, k) → (i, j)` with `i = k` and vertical jumps `(k + 1, j) ⇑ (i, j)`
(deduplicating the `k = j - 1` horizontal jump against the horizontal unit edge). -/
def DynEdge.IsReduced {n : ℕ} {u v : DynVertex n} : DynEdge n u v → Prop
  | .srcEdge _ _ => True
  | .horUnit i j _ _ => i < j
  | .verUnit _ _ _ _ => True
  | .horJump i k j _ _ _ => i < k ∧ k + 1 < j
  | .verJump _ _ _ _ _ _ => False

/-- Directed paths in the dynamic graph `D_n` (snoc-indexed so the last edge enters the target). -/
inductive DynPath (n : ℕ) : DynVertex n → DynVertex n → Type where
  /-- The empty path at a vertex `u`. -/
  | nil (u : DynVertex n) : DynPath n u u
  /-- Extend a path `P : u ↝ v` by a single edge `e : v → w`. -/
  | snoc {u v w : DynVertex n} (P : DynPath n u v) (e : DynEdge n v w) : DynPath n u w

/-- Predicate that every edge in a path satisfies a given edge-subset filter `F`. -/
def DynPath.AllEdges {n : ℕ} (F : ∀ {a b : DynVertex n}, DynEdge n a b → Prop)
    {u v : DynVertex n} : DynPath n u v → Prop
  | .nil _ => True
  | .snoc P e => P.AllEdges F ∧ F e

/-- Predicate that a path `P` traverses a specific edge `e : a → b`. -/
def DynPath.ContainsEdge {n : ℕ} {a b : DynVertex n} (e : DynEdge n a b)
    {u v : DynVertex n} : DynPath n u v → Prop
  | .nil _ => False
  | .snoc P e' => (⟨a, b, e⟩ : Σ x y, DynEdge n x y) = ⟨_, _, e'⟩ ∨ P.ContainsEdge e

private theorem DynPath.AllEdges.mono {n : ℕ}
    {F G : ∀ {a b : DynVertex n}, DynEdge n a b → Prop}
    (hFG : ∀ {a b} (e : DynEdge n a b), F e → G e) {u v : DynVertex n}
    {P : DynPath n u v} (hP : P.AllEdges F) : P.AllEdges G := by
  induction P with
  | nil => trivial
  | snoc _ e ih => exact ⟨ih hP.1, hFG e hP.2⟩

/-- Every reduced edge in `D_n'` also satisfies the literal Definition 3.1 predicate. -/
theorem DynEdge.IsReduced.toLiteralDef31 {n : ℕ} {u v : DynVertex n} {e : DynEdge n u v}
    (he : e.IsReduced) : e.IsLiteralDef31 := by
  cases e with
  | srcEdge => trivial
  | horUnit => trivial
  | verUnit => trivial
  | horJump => exact he.1
  | verJump => exact False.elim he

/-- **Incoming reduced edge for split `k`**: in `D_n'`, each split `k ∈ [i, j)` corresponds to a
unique incoming edge to `(i, j)` (`main.tex:262`). -/
def incomingReducedEdge {n i k j : ℕ} (hik : i ≤ k) (hkj : k < j) (hjn : j ≤ n) :
    Σ u : DynVertex n, {e : DynEdge n u (.cell i j (hik.trans hkj.le) hjn) // e.IsReduced} :=
  if h1 : i = k then
    ⟨.cell (i + 1) j (by omega) hjn,
      ⟨DynEdge.verUnit i j (by omega) hjn, by simp [DynEdge.IsReduced]⟩⟩
  else if h2 : k + 1 = j then
    match j, h2, hik, hkj, hjn with
    | _, rfl, hik', hkj', hjn' =>
      ⟨.cell i k hik' (by omega),
        ⟨DynEdge.horUnit i k hik' hjn', by simp only [DynEdge.IsReduced]; omega⟩⟩
  else
    ⟨.cell i k hik (by omega),
      ⟨DynEdge.horJump i k j hik hkj hjn, by simp only [DynEdge.IsReduced]; omega⟩⟩

section Weights

variable {β : Type*} [AddCommMonoid β] [LinearOrder β]

/-- Edge weight function `W` of Definition 3.1 (`main.tex:231–237`), where
`SP[a, b] = obstDP p q a b`. -/
def edgeWeight (p q : ℕ → β) {n : ℕ} {u v : DynVertex n} : DynEdge n u v → β
  | .srcEdge i _ => q i
  | .horUnit i j _ _ => q (j + 1) + obstWeight p q i (j + 1)
  | .verUnit i j _ _ => q i + obstWeight p q i j
  | .horJump i k j _ _ _ => obstDP p q (k + 1) j + obstWeight p q i j
  | .verJump i k j _ _ _ => obstDP p q i k + obstWeight p q i j

/-- Total weight of a directed path in `D_n`. -/
def pathWeight (p q : ℕ → β) {n : ℕ} {u v : DynVertex n} : DynPath n u v → β
  | .nil _ => 0
  | .snoc P e => pathWeight p q P + edgeWeight p q e

/-- A path `P` from `(-1, -1)` to `v` is a shortest path in `D_n` if its weight is minimal among
all paths from `(-1, -1)` to `v`. -/
def IsShortestPath (p q : ℕ → β) {n : ℕ} {v : DynVertex n} (P : DynPath n .source v) : Prop :=
  ∀ Q : DynPath n .source v, pathWeight p q P ≤ pathWeight p q Q

/-- A path `P` using only edges satisfying `F` is shortest in the subgraph defined by `F`. -/
def IsShortestPathIn (p q : ℕ → β) {n : ℕ}
    (F : ∀ {a b : DynVertex n}, DynEdge n a b → Prop) {v : DynVertex n}
    (P : DynPath n .source v) : Prop :=
  P.AllEdges F ∧ ∀ Q : DynPath n .source v, Q.AllEdges F → pathWeight p q P ≤ pathWeight p q Q

private theorem edge_span_le {n : ℕ} {u v : DynVertex n} (e : DynEdge n u v) :
    u.span ≤ v.span := by
  cases e <;> simp only [DynVertex.span] <;> omega

private theorem edge_span_lt_of_cell {n a b i j : ℕ}
    {hab : a ≤ b} {hbn : b ≤ n} {hij : i ≤ j} {hjn : j ≤ n}
    (e : DynEdge n (.cell a b hab hbn) (.cell i j hij hjn)) :
    (DynVertex.cell a b hab hbn).span < (DynVertex.cell i j hij hjn).span := by
  cases e <;> simp only [DynVertex.span] <;> omega

private theorem path_span_le {n : ℕ} {u v : DynVertex n} (P : DynPath n u v) :
    u.span ≤ v.span := by
  induction P with
  | nil => exact le_rfl
  | snoc _ e ih => exact ih.trans (edge_span_le e)

private theorem contains_edge_to_target_must_be_last (p q : ℕ → β) {n i k j : ℕ}
    {hik : i ≤ k} {hkj : k < j} {hjn : j ≤ n}
    {P : DynPath n .source (.cell i j (hik.trans hkj.le) hjn)}
    (hmem : P.ContainsEdge (DynEdge.horJump i k j hik hkj hjn)) :
    ∃ (P₀ : DynPath n .source (.cell i k hik (hkj.le.trans hjn))),
      pathWeight p q P =
        pathWeight p q P₀ + edgeWeight p q (DynEdge.horJump i k j hik hkj hjn) := by
  cases P with
  | @snoc mid _ P₀ e =>
    rcases hmem with heq | hprev
    · cases heq
      exact ⟨P₀, rfl⟩
    · exfalso
      have hreach : ∀ {u v : DynVertex n} (Q : DynPath n u v),
          Q.ContainsEdge (DynEdge.horJump i k j hik hkj hjn) →
            Nonempty (DynPath n (.cell i j (hik.trans hkj.le) hjn) v) := by
        intro u v Q hQ
        induction Q with
        | nil => exact nomatch hQ
        | snoc Q' e' ih =>
          rcases hQ with h1 | h2
          · cases h1
            exact ⟨.nil _⟩
          · obtain ⟨R⟩ := ih h2
            exact ⟨.snoc R e'⟩
      obtain ⟨R⟩ := hreach P₀ hprev
      cases mid with
      | source =>
        cases R with
        | snoc _ e' => cases e'
      | cell a b hab hbn =>
        have h1 := path_span_le R
        have h2 := edge_span_lt_of_cell e
        omega

section Ordered

variable [IsOrderedAddMonoid β]

private theorem obstDP_le_pathWeight_aux (p q : ℕ → β) {n : ℕ} {v : DynVertex n}
    (P : DynPath n .source v) :
    match v with
    | .source => True
    | .cell i j _ _ => obstDP p q i j ≤ pathWeight p q P := by
  induction P with
  | nil => trivial
  | @snoc mid w P e ih =>
    cases e with
    | srcEdge i' hin' =>
      cases P with
      | nil => simp [pathWeight, edgeWeight]
      | snoc _ e' => cases e'
    | horUnit i' j' hij' hjn' =>
      dsimp only at ih ⊢
      calc obstDP p q i' (j' + 1)
          ≤ obstDP p q i' j' + obstDP p q (j' + 1) (j' + 1) + obstWeight p q i' (j' + 1) :=
            obstDP_le_split p q hij' (Nat.lt_succ_self j')
        _ = obstDP p q i' j' + (q (j' + 1) + obstWeight p q i' (j' + 1)) := by
            rw [obstDP_self, add_assoc]
        _ ≤ pathWeight p q P + edgeWeight p q (.horUnit i' j' hij' hjn') := by
            simp only [edgeWeight]; gcongr
    | verUnit i' j' hij' hjn' =>
      dsimp only at ih ⊢
      calc obstDP p q i' j'
          ≤ obstDP p q i' i' + obstDP p q (i' + 1) j' + obstWeight p q i' j' :=
            obstDP_le_split p q le_rfl hij'
        _ = obstDP p q (i' + 1) j' + (q i' + obstWeight p q i' j') := by
            rw [obstDP_self]; abel
        _ ≤ pathWeight p q P + edgeWeight p q (.verUnit i' j' hij' hjn') := by
            simp only [edgeWeight]; gcongr
    | horJump i' k' j' hik' hkj' hjn' =>
      dsimp only at ih ⊢
      calc obstDP p q i' j'
          ≤ obstDP p q i' k' + obstDP p q (k' + 1) j' + obstWeight p q i' j' :=
            obstDP_le_split p q hik' hkj'
        _ = obstDP p q i' k' + (obstDP p q (k' + 1) j' + obstWeight p q i' j') := by abel
        _ ≤ pathWeight p q P + edgeWeight p q (.horJump i' k' j' hik' hkj' hjn') := by
            simp only [edgeWeight]; gcongr
    | verJump i' k' j' hik' hkj' hjn' =>
      dsimp only at ih ⊢
      calc obstDP p q i' j'
          ≤ obstDP p q i' k' + obstDP p q (k' + 1) j' + obstWeight p q i' j' :=
            obstDP_le_split p q hik' hkj'
        _ = obstDP p q (k' + 1) j' + (obstDP p q i' k' + obstWeight p q i' j') := by abel
        _ ≤ pathWeight p q P + edgeWeight p q (.verJump i' k' j' hik' hkj' hjn') := by
            simp only [edgeWeight]; gcongr

/-- Every path in `D_n` from `(-1, -1)` to `(i, j)` has weight at least `obstDP p q i j`. -/
theorem obstDP_le_pathWeight (p q : ℕ → β) {n i j : ℕ} {hij : i ≤ j} {hjn : j ≤ n}
    (P : DynPath n .source (.cell i j hij hjn)) :
    obstDP p q i j ≤ pathWeight p q P :=
  obstDP_le_pathWeight_aux p q P

/-- Existence of a reduced path in `D_n'` from `(-1, -1)` to `(i, j)` achieving exact weight
`obstDP p q i j`. -/
theorem exists_reducedPath_eq_obstDP (p q : ℕ → β) {n : ℕ} :
    ∀ (d i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n), j - i = d →
      ∃ P : DynPath n .source (.cell i j hij hjn),
        P.AllEdges DynEdge.IsReduced ∧ pathWeight p q P = obstDP p q i j := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i j hij hjn hd
    rcases hij.eq_or_lt with rfl | hlt
    · refine ⟨.snoc (.nil .source) (.srcEdge i hjn), ⟨trivial, trivial⟩, ?_⟩
      simp [pathWeight, edgeWeight]
    · have hopt := obstDP_eq_optSplit p q hlt
      have hr := mem_Ioc.1 (optRoot_mem (obstWeight p q) hlt)
      obtain ⟨k, hkr⟩ : ∃ k, k + 1 = optRoot (obstWeight p q) i j :=
        ⟨optRoot (obstWeight p q) i j - 1, by omega⟩
      have hsub : optRoot (obstWeight p q) i j - 1 = k := by omega
      rw [hsub, ← hkr] at hopt
      have hik : i ≤ k := by omega
      have hkj : k < j := by omega
      rcases hik.eq_or_lt with hik_eq | hik_lt
      · -- `k = i`: use vertical unit edge `(i + 1, j) ↑ (i, j)`
        obtain ⟨P, hPred, hPw⟩ := ih (j - (i + 1)) (by omega) (i + 1) j (by omega) hjn rfl
        refine ⟨.snoc P (.verUnit i j hlt hjn), ⟨hPred, trivial⟩, ?_⟩
        simp only [pathWeight, edgeWeight, hPw]
        rw [hopt, ← hik_eq, obstDP_self]
        abel
      · rcases (Nat.succ_le_of_lt hkj).eq_or_lt with hk_last | hk_mid
        · -- `k = j - 1 > i`: use horizontal unit edge `(i, j - 1) → (i, j)`
          obtain ⟨P, hPred, hPw⟩ := ih (k - i) (by omega) i k hik_lt.le (by omega) rfl
          have hkjn : k < n := by omega
          have hP' : ∃ P' : DynPath n .source (.cell i (k + 1) (by omega) hkjn),
              P'.AllEdges DynEdge.IsReduced ∧
                pathWeight p q P' = obstDP p q i (k + 1) := by
            refine ⟨.snoc P (.horUnit i k hik_lt.le hkjn), ⟨hPred, hik_lt⟩, ?_⟩
            simp only [pathWeight, edgeWeight, hPw]
            have hopt' : obstDP p q i (k + 1) =
                obstDP p q i k + obstDP p q (k + 1) (k + 1) + obstWeight p q i (k + 1) := by
              simpa only [← hk_last] using hopt
            rw [hopt', obstDP_self]
            abel
          cases hk_last
          exact hP'
        · -- `i < k < j - 1`: use horizontal jump `(i, k) ⇒ (i, j)`
          obtain ⟨P, hPred, hPw⟩ := ih (k - i) (by omega) i k hik_lt.le (by omega) rfl
          refine ⟨.snoc P (.horJump i k j hik_lt.le hkj hjn), ⟨hPred, hik_lt, hk_mid⟩, ?_⟩
          simp only [pathWeight, edgeWeight, hPw]
          rw [hopt]
          abel

/-- **Shortest-path equivalence for `D_n`** (`main.tex:241`): the minimum weight of a path from
`(-1, -1)` to `(i, j)` in `D_n` is `obstDP p q i j`. -/
theorem isLeast_pathWeight (p q : ℕ → β) {n i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    IsLeast {c | ∃ P : DynPath n .source (.cell i j hij hjn), pathWeight p q P = c}
      (obstDP p q i j) := by
  obtain ⟨P, _, hPw⟩ := exists_reducedPath_eq_obstDP p q (j - i) i j hij hjn rfl
  exact ⟨⟨P, hPw⟩, fun _ ⟨Q, hQ⟩ ↦ hQ ▸ obstDP_le_pathWeight p q Q⟩

/-- **Shortest-path equivalence for the reduced dynamic graph `D_n'`** (`main.tex:262`): removing
horizontal edges `(i, i) → (i, j)` and all vertical jumps preserves exact shortest-path weights. -/
theorem isLeast_reducedPathWeight (p q : ℕ → β) {n i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    IsLeast {c | ∃ P : DynPath n .source (.cell i j hij hjn),
      P.AllEdges DynEdge.IsReduced ∧ pathWeight p q P = c} (obstDP p q i j) := by
  obtain ⟨P, hPred, hPw⟩ := exists_reducedPath_eq_obstDP p q (j - i) i j hij hjn rfl
  exact ⟨⟨P, hPred, hPw⟩, fun _ ⟨Q, _, hQ⟩ ↦ hQ ▸ obstDP_le_pathWeight p q Q⟩

/-- **Shortest-path equivalence for the literal `main.tex:225–226` edge set**: shortest-path
weights in the literal edge set also equal `obstDP p q i j`. -/
theorem isLeast_literalPathWeight (p q : ℕ → β) {n i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    IsLeast {c | ∃ P : DynPath n .source (.cell i j hij hjn),
      P.AllEdges DynEdge.IsLiteralDef31 ∧ pathWeight p q P = c} (obstDP p q i j) := by
  obtain ⟨P, hPred, hPw⟩ := exists_reducedPath_eq_obstDP p q (j - i) i j hij hjn rfl
  have hlit : P.AllEdges DynEdge.IsLiteralDef31 :=
    hPred.mono fun _ he ↦ he.toLiteralDef31
  exact ⟨⟨P, hlit, hPw⟩, fun _ ⟨Q, _, hQ⟩ ↦ hQ ▸ obstDP_le_pathWeight p q Q⟩

end Ordered

section Duality

variable [IsOrderedCancelAddMonoid β]

/-- **Theorem 3.2 (Duality Theorem, `theo:duality`, `main.tex:258–260`)**: if a shortest path from
`(-1, -1)` to `(i, j)` in `D_n` contains the horizontal jump `(i, k) ⇒ (i, j)`
(`0 ≤ i ≤ k < j ≤ n`), then there exists a dual shortest path from `(-1, -1)` to `(i, j)`
containing:
* the vertical unit edge `(k + 1, j) ↑ (i, j)` when `i = k`, and
* the vertical jump `(k + 1, j) ⇑ (i, j)` when `i < k < j`. -/
theorem duality_theorem (p q : ℕ → β) {n i k j : ℕ}
    (hik : i ≤ k) (hkj : k < j) (hjn : j ≤ n)
    (P : DynPath n .source (.cell i j (hik.trans hkj.le) hjn))
    (hshort : IsShortestPath p q P)
    (hmem : P.ContainsEdge (DynEdge.horJump i k j hik hkj hjn)) :
    (i = k → ∃ Q : DynPath n .source (.cell i j (hik.trans hkj.le) hjn),
      IsShortestPath p q Q ∧
        Q.ContainsEdge (DynEdge.verUnit i j (hik.trans_lt hkj) hjn)) ∧
    (i < k → ∃ Q : DynPath n .source (.cell i j (hik.trans hkj.le) hjn),
      IsShortestPath p q Q ∧
        Q.ContainsEdge (DynEdge.verJump i k j hik hkj hjn)) := by
  have hPw_eq : pathWeight p q P = obstDP p q i j := by
    obtain ⟨Popt, _, hPopt⟩ :=
      exists_reducedPath_eq_obstDP p q (j - i) i j (hik.trans hkj.le) hjn rfl
    exact le_antisymm (hPopt ▸ hshort Popt) (obstDP_le_pathWeight p q P)
  obtain ⟨P₀, hdecomp⟩ := contains_edge_to_target_must_be_last p q hmem
  have hP₀_ge : obstDP p q i k ≤ pathWeight p q P₀ := obstDP_le_pathWeight p q P₀
  have hsplit_ge : obstDP p q i j ≤
      obstDP p q i k + obstDP p q (k + 1) j + obstWeight p q i j :=
    obstDP_le_split p q hik hkj
  have hsplit_eq : obstDP p q i k + obstDP p q (k + 1) j + obstWeight p q i j =
      obstDP p q i j := by
    apply le_antisymm _ hsplit_ge
    calc obstDP p q i k + obstDP p q (k + 1) j + obstWeight p q i j
        = obstDP p q i k + (obstDP p q (k + 1) j + obstWeight p q i j) := by abel
      _ ≤ pathWeight p q P₀ + (obstDP p q (k + 1) j + obstWeight p q i j) := by gcongr
      _ = pathWeight p q P := hdecomp.symm
      _ = obstDP p q i j := hPw_eq
  obtain ⟨Pright, _, hPright⟩ :=
    exists_reducedPath_eq_obstDP p q (j - (k + 1)) (k + 1) j hkj hjn rfl
  constructor
  · intro hik_eq
    subst hik_eq
    let eVer : DynEdge n (.cell (i + 1) j hkj hjn) (.cell i j (hik.trans hkj.le) hjn) :=
      DynEdge.verUnit i j (hik.trans_lt hkj) hjn
    refine ⟨.snoc Pright eVer, ?_, Or.inl rfl⟩
    intro R
    have hR := obstDP_le_pathWeight p q R
    have hQ : pathWeight p q (.snoc Pright eVer) = obstDP p q i j := by
      simp only [pathWeight, edgeWeight, eVer, hPright]
      rw [← hsplit_eq, obstDP_self]
      abel
    exact hQ.trans_le hR
  · intro _
    let eVer : DynEdge n (.cell (k + 1) j hkj hjn) (.cell i j (hik.trans hkj.le) hjn) :=
      DynEdge.verJump i k j hik hkj hjn
    refine ⟨.snoc Pright eVer, ?_, Or.inl rfl⟩
    intro R
    have hR := obstDP_le_pathWeight p q R
    have hQ : pathWeight p q (.snoc Pright eVer) = obstDP p q i j := by
      simp only [pathWeight, edgeWeight, eVer, hPright]
      rw [← hsplit_eq]
      abel
    exact hQ.trans_le hR

end Duality

end Weights

/-! ### Counterexample for the literal strict `s < t` jump set (`main.tex:225–226`) -/

/-- Access weights for the `n = 2` counterexample showing that the literal strict inequality
`0 ≤ i < s < t ≤ n` of `main.tex:226` omits the dual vertical jump `(2, 2) ⇑ (0, 2)` required by
Theorem 3.2 when `k = j - 1`. -/
noncomputable def literalCounterexampleP : ℕ → ℝ
  | 1 => 1 / 14
  | 2 => 10 / 14
  | _ => 0

/-- Failure weights for the `n = 2` counterexample (`∑ p + ∑ q = 1`, all strictly positive). -/
noncomputable def literalCounterexampleQ : ℕ → ℝ
  | 0 => 1 / 14
  | 1 => 1 / 14
  | 2 => 1 / 14
  | _ => 0

/-- The `n = 2` counterexample weights form a strictly positive OBST probability distribution. -/
theorem literalCounterexample_isStrictOBSTProbDist :
    IsStrictOBSTProbDist 2 literalCounterexampleP literalCounterexampleQ := by
  rw [isStrictOBSTProbDist_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rcases mem_Icc.1 hi with ⟨h1, h2⟩
    interval_cases i <;> norm_num [literalCounterexampleP]
  · intro i hi
    rcases mem_Icc.1 hi with ⟨h1, h2⟩
    interval_cases i <;> norm_num [literalCounterexampleQ]
  · have h1 : Icc 1 2 = {1, 2} := by decide
    have h2 : Icc 0 2 = {0, 1, 2} := by decide
    rw [h1, h2, sum_pair (by omega), sum_insert (by decide), sum_pair (by omega)]
    norm_num [literalCounterexampleP, literalCounterexampleQ]

/-- **Counterexample to literal `main.tex:225–226` + Theorem 3.2**: on `n = 2` with the
strictly positive probability distribution `(literalCounterexampleP, literalCounterexampleQ)`,
there is a shortest path in the literal edge set of `main.tex:225–226` from `(-1, -1)` to `(0, 2)`
traversing the literal horizontal jump `(0, 1) ⇒ (0, 2)` (`0 ≤ 0 < 1 < 2 ≤ 2`), yet the claimed
dual vertical jump `(2, 2) ⇑ (0, 2)` fails the literal condition `IsLiteralDef31` (`2 < 2` is
false). -/
theorem duality_literal_jump_set_counterexample :
    ∃ (P : DynPath 2 .source (.cell 0 2 (by omega) (by omega))),
      IsShortestPathIn literalCounterexampleP literalCounterexampleQ DynEdge.IsLiteralDef31 P ∧
      P.ContainsEdge (DynEdge.horJump 0 1 2 (by omega) (by omega) (by omega)) ∧
      ¬ (DynEdge.verJump (n := 2) 0 1 2 (by omega) (by omega) (by omega)).IsLiteralDef31 := by
  let e0 : DynEdge 2 .source (.cell 0 0 (by omega) (by omega)) := .srcEdge 0 (by omega)
  let e1 : DynEdge 2 (.cell 0 0 (by omega) (by omega)) (.cell 0 1 (by omega) (by omega)) :=
    .horUnit 0 0 (by omega) (by omega)
  let e2 : DynEdge 2 (.cell 0 1 (by omega) (by omega)) (.cell 0 2 (by omega) (by omega)) :=
    .horJump 0 1 2 (by omega) (by omega) (by omega)
  let P : DynPath 2 .source (.cell 0 2 (by omega) (by omega)) :=
    .snoc (.snoc (.snoc (.nil .source) e0) e1) e2
  have hP_lit : P.AllEdges DynEdge.IsLiteralDef31 := by
    exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, by simp [e2, DynEdge.IsLiteralDef31]⟩
  have hw01 : obstWeight literalCounterexampleP literalCounterexampleQ 0 1 = 3 / 14 := by
    rw [obstWeight_eq_sum]
    simp only [Nat.Ioc_succ_singleton, sum_singleton]
    have hIcc : Icc 0 1 = {0, 1} := by decide
    rw [hIcc, sum_pair (by omega)]
    norm_num [literalCounterexampleP, literalCounterexampleQ]
  have hw12 : obstWeight literalCounterexampleP literalCounterexampleQ 1 2 = 12 / 14 := by
    rw [obstWeight_eq_sum]
    simp only [Nat.Ioc_succ_singleton, sum_singleton]
    have hIcc : Icc 1 2 = {1, 2} := by decide
    rw [hIcc, sum_pair (by omega)]
    norm_num [literalCounterexampleP, literalCounterexampleQ]
  have hw02 : obstWeight literalCounterexampleP literalCounterexampleQ 0 2 = 1 := by
    rw [obstWeight_eq_sum]
    have hIoc : Ioc 0 2 = {1, 2} := by decide
    have hIcc : Icc 0 2 = {0, 1, 2} := by decide
    rw [hIoc, hIcc, sum_pair (by omega), sum_insert (by decide), sum_pair (by omega)]
    norm_num [literalCounterexampleP, literalCounterexampleQ]
  have hdp01 : obstDP literalCounterexampleP literalCounterexampleQ 0 1 = 5 / 14 := by
    rw [obstDP_eq_inf literalCounterexampleP literalCounterexampleQ (by omega)]
    have hIco : Ico 0 1 = {0} := by decide
    simp only [hIco, inf'_singleton, obstDP_self, hw01]
    norm_num [literalCounterexampleQ]
  have hdp12 : obstDP literalCounterexampleP literalCounterexampleQ 1 2 = 14 / 14 := by
    rw [obstDP_eq_inf literalCounterexampleP literalCounterexampleQ (by omega)]
    have hIco : Ico 1 2 = {1} := by decide
    simp only [hIco, inf'_singleton, obstDP_self, hw12]
    norm_num [literalCounterexampleQ]
  have hdp02 : obstDP literalCounterexampleP literalCounterexampleQ 0 2 = 20 / 14 := by
    rw [obstDP_eq_inf literalCounterexampleP literalCounterexampleQ (by omega)]
    apply le_antisymm
    · calc (Ico 0 2).inf' (nonempty_Ico.2 (by omega))
            (fun k ↦ obstDP literalCounterexampleP literalCounterexampleQ 0 k +
              obstDP literalCounterexampleP literalCounterexampleQ (k + 1) 2 +
              obstWeight literalCounterexampleP literalCounterexampleQ 0 2)
          ≤ obstDP literalCounterexampleP literalCounterexampleQ 0 1 +
              obstDP literalCounterexampleP literalCounterexampleQ 2 2 +
              obstWeight literalCounterexampleP literalCounterexampleQ 0 2 :=
            inf'_le _ (mem_Ico.2 ⟨by omega, by omega⟩)
        _ = 20 / 14 := by
            rw [hdp01, obstDP_self, hw02]
            norm_num [literalCounterexampleQ]
    · refine le_inf' _ _ fun k hk ↦ ?_
      rcases mem_Ico.1 hk with ⟨h1, h2⟩
      interval_cases k
      · rw [obstDP_self, hdp12, hw02]
        norm_num [literalCounterexampleQ]
      · rw [hdp01, obstDP_self, hw02]
        norm_num [literalCounterexampleQ]
  have hPw : pathWeight literalCounterexampleP literalCounterexampleQ P = 20 / 14 := by
    simp only [P, pathWeight, edgeWeight, e0, e1, e2, obstDP_self, hw01, hw02]
    norm_num [literalCounterexampleQ]
  refine ⟨P, ⟨hP_lit, fun Q _ ↦ ?_⟩, Or.inl rfl, by simp [DynEdge.IsLiteralDef31]⟩
  rw [hPw, ← hdp02]
  exact obstDP_le_pathWeight literalCounterexampleP literalCounterexampleQ Q

end Papers.arxiv_2207_06083
