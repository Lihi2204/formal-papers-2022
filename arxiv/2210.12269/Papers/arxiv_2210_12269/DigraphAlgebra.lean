module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Spahn, Doron Zeilberger, "Variations
   on the Missionaries and Cannibals Problem", arXiv:2210.12269,
   https://arxiv.org/abs/2210.12269. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12269.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import PaperLib.Combinatorics.Digraph.WalkCounting
public import PaperLib.Combinatorics.Digraph.MetricGirth

/-!
# Directed Graph Shortest Paths, Symbolic Adjacency Matrices, and Concrete Puzzle Instances

General directed-graph shortest-path bounds, adjacency-matrix and symbolic adjacency-matrix walk
identities, memoized dynamic-programming walk table, and concrete verifications for the
Missionaries and Cannibals instances `(3, 3, 2, 0)`, `(5, 5, 3, 0)`, and `(4, 4, 2, 0)` from
Spahn and Zeilberger (`arXiv:2210.12269`).

## Main declarations

- `Papers.arxiv_2210_12269.isPath_of_length_eq_edist`: every shortest walk in a digraph is a
  simple path.
- `Papers.arxiv_2210_12269.edist_lt_card_of_ne_top`: every finite shortest-path distance in a
  finite digraph is strictly less than the number of vertices.
- `Papers.arxiv_2210_12269.edist_eq_coe_iff_adjMatrix_pow`: characterization of `D.edist u v`
  via the first positive power of the adjacency matrix.
- `Papers.arxiv_2210_12269.symbolicAdjMatrix`, `walkMonomial`, `symbolicAdjMatrix_pow_apply`,
  `eval_one_symbolicAdjMatrix_pow`, `symbolicAdjMatrix_pow_apply_ne_zero_iff`: symbolic adjacency
  matrix whose `k`-th power enumerates all walks of length `k` as edge-product monomials.
- `Papers.arxiv_2210_12269.classic3320_minLength`, `classic3320_solutionCount`,
  `classic3320_four_solutions`: exact verification of `(3, 3, 2, 0)`.
- `Papers.arxiv_2210_12269.mc5530_minLength`, `mc5530_solutionCount`: exact verification of
  `(5, 5, 3, 0)`.
- `Papers.arxiv_2210_12269.mc4420_not_solvable`, `mc4420_solutionCount`,
  `mc4420_legalBank_card`: unsolvability and legal-state count for `(4, 4, 2, 0)`.
-/

public section

namespace Papers.arxiv_2210_12269

open Digraph TauCeti

/-! ### General Directed Graph Shortest Paths and Symbolic Adjacency Matrices -/

private lemma arrowWalk_length_vertices {V : Type*} {D : Digraph V} {u v : V}
    (p : ArrowWalk D.AdjHom u v) : p.vertices.length = p.length + 1 := by
  rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
    ArrowWalk.length_arrows]

/-- Every walk achieving the extended shortest-path distance in a directed graph is a simple
(self-avoiding) path. -/
theorem isPath_of_length_eq_edist {V : Type*} {D : Digraph V} {u v : V}
    {p : ArrowWalk D.AdjHom u v} (hp : (p.length : ℕ∞) = D.edist u v) :
    p.IsPath := by
  classical
  rw [ArrowWalk.isPath_def]
  by_contra hnot
  obtain ⟨p', hp'path, hsub⟩ := ArrowWalk.exists_isPath_vertices_subset p
  have hp'nodup : p'.vertices.Nodup := (ArrowWalk.isPath_def p').mp hp'path
  have hcard1 : p'.vertices.length = p'.vertices.toFinset.card :=
    (List.toFinset_card_of_nodup hp'nodup).symm
  have hsubfin : p'.vertices.toFinset ⊆ p.vertices.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
  have hcard_le : p'.vertices.toFinset.card ≤ p.vertices.toFinset.card :=
    Finset.card_le_card hsubfin
  have hcard_lt : p.vertices.toFinset.card < p.vertices.length := by
    rw [List.card_toFinset]
    have hsublist : p.vertices.dedup.Sublist p.vertices := List.dedup_sublist p.vertices
    have hle : p.vertices.dedup.length ≤ p.vertices.length := hsublist.length_le
    have hne : p.vertices.dedup.length ≠ p.vertices.length := by
      intro heq
      have hdedup : p.vertices.dedup = p.vertices := hsublist.eq_of_length heq
      exact hnot (List.dedup_eq_self.mp hdedup)
    omega
  have hvlen : p'.vertices.length < p.vertices.length := by omega
  rw [arrowWalk_length_vertices p', arrowWalk_length_vertices p] at hvlen
  have hlen_lt : p'.length < p.length := by omega
  have hle : D.edist u v ≤ (p'.length : ℕ∞) := Digraph.edist_le_length p'
  rw [← hp] at hle
  exact absurd (ENat.natCast_le_natCast.mp hle) (not_le_of_gt hlen_lt)

/-- The length of any simple path in a finite directed graph is strictly less than the number
of vertices. -/
theorem length_lt_card_of_isPath {V : Type*} [Fintype V] {D : Digraph V} {u v : V}
    {p : ArrowWalk D.AdjHom u v} (hp : p.IsPath) :
    p.length < Fintype.card V := by
  have hnodup : p.vertices.Nodup := (ArrowWalk.isPath_def p).mp hp
  have hle : p.vertices.length ≤ Fintype.card V := hnodup.length_le_card
  rw [arrowWalk_length_vertices] at hle
  omega

/-- Every finite shortest-path distance in a finite directed graph is strictly less than the
number of vertices. -/
theorem edist_lt_card_of_ne_top {V : Type*} [Fintype V] {D : Digraph V} {u v : V}
    (h : D.edist u v ≠ ⊤) :
    D.edist u v < Fintype.card V := by
  obtain ⟨p, hp⟩ := Digraph.exists_arrowWalk_length_eq_edist_of_ne_top h
  have hpath : p.IsPath := isPath_of_length_eq_edist hp
  have hlt : p.length < Fintype.card V := length_lt_card_of_isPath hpath
  rw [← hp]
  exact Nat.cast_lt.mpr hlt

/-- If no adjacency-matrix power up to `Fintype.card V` has a nonzero `(u, v)` entry, then `v`
is unreachable from `u`. -/
theorem edist_eq_top_of_adjMatrix_pow_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {u v : V}
    (h : ∀ k ≤ Fintype.card V, (D.adjMatrix ℕ ^ k) u v = 0) :
    D.edist u v = ⊤ := by
  by_contra hne
  obtain ⟨p, hp⟩ := Digraph.exists_arrowWalk_length_eq_edist_of_ne_top hne
  have hpath : p.IsPath := isPath_of_length_eq_edist hp
  have hlt : p.length < Fintype.card V := length_lt_card_of_isPath hpath
  have h0 : (D.adjMatrix ℕ ^ p.length) u v = 0 := h p.length (Nat.le_of_lt hlt)
  have hne0 : (D.adjMatrix ℕ ^ p.length) u v ≠ 0 :=
    (Digraph.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk D ℕ p.length u v).mpr ⟨p, rfl⟩
  exact hne0 h0

/-- Characterization of `D.edist u v = k` via the smallest power of `D.adjMatrix ℕ` whose
`(u, v)` entry is positive. -/
theorem edist_eq_coe_iff_adjMatrix_pow {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {u v : V} {k : ℕ} :
    D.edist u v = (k : ℕ∞) ↔
      0 < (D.adjMatrix ℕ ^ k) u v ∧ ∀ j < k, (D.adjMatrix ℕ ^ j) u v = 0 := by
  constructor
  · intro hk
    refine ⟨?_, ?_⟩
    · obtain ⟨p, _, hp⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hk
      have hne : (D.adjMatrix ℕ ^ k) u v ≠ 0 :=
        (Digraph.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk D ℕ k u v).mpr ⟨p, hp⟩
      exact Nat.pos_of_ne_zero hne
    · intro j hj
      by_contra hne
      obtain ⟨p, hp⟩ :=
        (Digraph.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk D ℕ j u v).mp hne
      have hle : D.edist u v ≤ (p.length : ℕ∞) := Digraph.edist_le_length p
      rw [hk, hp] at hle
      exact absurd (ENat.natCast_le_natCast.mp hle) (not_le_of_gt hj)
  · rintro ⟨hpos, hzero⟩
    obtain ⟨p, hp⟩ :=
      (Digraph.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk D ℕ k u v).mp
        (Nat.ne_of_gt hpos)
    have hle : D.edist u v ≤ (k : ℕ∞) := by
      rw [← hp]
      exact Digraph.edist_le_length p
    have hne : D.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
    obtain ⟨q, hq⟩ := Digraph.exists_arrowWalk_length_eq_edist_of_ne_top hne
    have hqk : q.length ≤ k := ENat.natCast_le_natCast.mp (hq ▸ hle)
    have hnotlt : ¬ q.length < k := by
      intro hlt
      have h0 := hzero q.length hlt
      have hne0 : (D.adjMatrix ℕ ^ q.length) u v ≠ 0 :=
        (Digraph.adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk D ℕ q.length u v).mpr ⟨q, rfl⟩
      exact hne0 h0
    have hlen : q.length = k := le_antisymm hqk (not_lt.mp hnotlt)
    rw [← hq, hlen]

/-- Symbolic adjacency matrix of a directed graph `D`, placing the indeterminate `X (u, v)`
on directed edges `(u, v)` and `0` elsewhere. -/
noncomputable def symbolicAdjMatrix {V : Type*} (D : Digraph V) [DecidableRel D.Adj] :
    Matrix V V (MvPolynomial (V × V) ℕ) :=
  Matrix.of fun u v ↦ if D.Adj u v then MvPolynomial.X (u, v) else 0

lemma symbolicAdjMatrix_def {V : Type*} (D : Digraph V) [DecidableRel D.Adj] :
    symbolicAdjMatrix D =
      Matrix.of fun u v ↦ if D.Adj u v then MvPolynomial.X (u, v) else 0 := by
  rfl

@[simp]
lemma symbolicAdjMatrix_apply {V : Type*} (D : Digraph V) [DecidableRel D.Adj] (u v : V) :
    symbolicAdjMatrix D u v = if D.Adj u v then MvPolynomial.X (u, v) else 0 := by
  rfl

/-- Edge-product monomial associated with a directed walk `p`: the product of `X (a.1, a.2.1)`
over all arrows `a` traversed by `p`. -/
noncomputable def walkMonomial {V : Type*} {D : Digraph V} {u v : V}
    (p : ArrowWalk D.AdjHom u v) : MvPolynomial (V × V) ℕ :=
  (p.arrows.map fun a ↦ MvPolynomial.X (a.1, a.2.1)).prod

lemma walkMonomial_def {V : Type*} {D : Digraph V} {u v : V}
    (p : ArrowWalk D.AdjHom u v) :
    walkMonomial p = (p.arrows.map fun a ↦ MvPolynomial.X (a.1, a.2.1)).prod := by
  rfl

@[simp]
lemma walkMonomial_nil {V : Type*} {D : Digraph V} (u : V) :
    walkMonomial (ArrowWalk.nil u : ArrowWalk D.AdjHom u u) = 1 := by
  simp [walkMonomial_def, ArrowWalk.arrows_nil]

@[simp]
lemma walkMonomial_cons {V : Type*} {D : Digraph V} {u t v : V}
    (p : ArrowWalk D.AdjHom u t) (e : D.AdjHom t v) :
    walkMonomial (p.cons e) = walkMonomial p * MvPolynomial.X (t, v) := by
  simp [walkMonomial_def, ArrowWalk.arrows_cons, List.map_append, List.prod_append]

/-- The `(u, v)` entry of the `k`-th power of the symbolic adjacency matrix equals the sum of
edge-product monomials over all directed walks of length `k` from `u` to `v`. -/
theorem symbolicAdjMatrix_pow_apply {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (k : ℕ) (u v : V) :
    (symbolicAdjMatrix D ^ k) u v =
      ∑ p ∈ D.finsetWalkLength k u v, walkMonomial p := by
  induction k generalizing v with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      simp [Digraph.finsetWalkLength_zero_self]
    · simp [huv, D.finsetWalkLength_zero_of_ne huv]
  | succ k ih =>
    classical
    rw [pow_succ, Matrix.mul_apply]
    have hstep :
        ∑ w : V, (symbolicAdjMatrix D ^ k) u w * symbolicAdjMatrix D w v =
          ∑ w : V,
            if hw : D.Adj w v then
              ∑ p ∈ D.finsetWalkLength k u w, walkMonomial (p.cons ⟨hw⟩)
            else 0 := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [ih w, symbolicAdjMatrix_apply]
      split_ifs with hw
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [walkMonomial_cons]
      · simp
    have hbiUnion :
        D.finsetWalkLength (k + 1) u v =
          Finset.univ.biUnion fun w : V ↦
            if hw : D.Adj w v then
              (D.finsetWalkLength k u w).map
                ⟨fun p ↦ p.cons ⟨hw⟩, fun _ _ hpq ↦ by cases hpq; rfl⟩
            else ∅ := by
      ext r
      rw [Digraph.mem_finsetWalkLength_iff, Finset.mem_biUnion]
      cases r with
      | nil =>
        simp only [Quiver.Path.length_nil, Nat.zero_ne_add_one, false_iff, not_exists, not_and]
        intro w _
        split_ifs with hw
        · rw [Finset.mem_map]
          rintro ⟨p, _, hp⟩
          cases hp
        · simp
      | @cons w _ p e =>
        constructor
        · intro hlen
          refine ⟨w, Finset.mem_univ w, ?_⟩
          simp only [e.down, ↓reduceDIte, Finset.mem_map]
          exact ⟨p, (Digraph.mem_finsetWalkLength_iff).mpr (by simpa using hlen), rfl⟩
        · rintro ⟨w', _, hr⟩
          split_ifs at hr with hw'
          · rw [Finset.mem_map] at hr
            obtain ⟨p', hp', hpeq⟩ := hr
            change p'.cons ⟨hw'⟩ = ArrowWalk.cons p e at hpeq
            have hlen : p'.length = k := (Digraph.mem_finsetWalkLength_iff).mp hp'
            have hlen_eq : ArrowWalk.length (ArrowWalk.cons p e) = (p'.cons ⟨hw'⟩).length :=
              congrArg ArrowWalk.length hpeq.symm
            exact hlen_eq.trans (congrArg (· + 1) hlen)
          · simp at hr
    have hdisj :
        Set.PairwiseDisjoint (↑(Finset.univ : Finset V))
          (fun w : V ↦
            if hw : D.Adj w v then
              (D.finsetWalkLength k u w).map
                ⟨fun p ↦ p.cons ⟨hw⟩, fun _ _ hpq ↦ by cases hpq; rfl⟩
            else ∅) := by
      intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      dsimp only at hr₁ hr₂
      split_ifs at hr₁ with hw₁
      · split_ifs at hr₂ with hw₂
        · rw [Finset.mem_map] at hr₁ hr₂
          obtain ⟨p₁, _, hp₁⟩ := hr₁
          obtain ⟨p₂, _, hp₂⟩ := hr₂
          change p₁.cons ⟨hw₁⟩ = r at hp₁
          change p₂.cons ⟨hw₂⟩ = r at hp₂
          have hcons : p₁.cons ⟨hw₁⟩ = p₂.cons ⟨hw₂⟩ := hp₁.trans hp₂.symm
          have hvert : (p₁.cons ⟨hw₁⟩).vertices = (p₂.cons ⟨hw₂⟩).vertices :=
            congrArg ArrowWalk.vertices hcons
          have hlast₁ : p₁.vertices.getLast? = some w₁ := ArrowWalk.vertices_getLast? p₁
          have hlast₂ : p₂.vertices.getLast? = some w₂ := ArrowWalk.vertices_getLast? p₂
          simp only [ArrowWalk.vertices_cons, List.concat_eq_append] at hvert
          have hpv : p₁.vertices = p₂.vertices :=
            List.append_inj_left' hvert rfl
          rw [hpv] at hlast₁
          exact hne (Option.some.inj (hlast₁.symm.trans hlast₂))
        · simp at hr₂
      · simp at hr₁
    rw [hstep, hbiUnion, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs with hw
    · rw [Finset.sum_map]
      rfl
    · simp

/-- Evaluating every indeterminate at `1` sends any walk monomial to `1`. -/
@[simp]
theorem eval_one_walkMonomial {V : Type*} {D : Digraph V} {u v : V}
    (p : ArrowWalk D.AdjHom u v) :
    MvPolynomial.eval (fun _ : V × V ↦ (1 : ℕ)) (walkMonomial p) = 1 := by
  induction p with
  | nil => simp
  | cons q e ih =>
    rw [walkMonomial_cons, map_mul, ih, MvPolynomial.eval_X, mul_one]

/-- Evaluating all indeterminates at `1` maps the `(u, v)` entry of `(symbolicAdjMatrix D) ^ k`
to the `(u, v)` entry of `(D.adjMatrix ℕ) ^ k`. -/
theorem eval_one_symbolicAdjMatrix_pow {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (k : ℕ) (u v : V) :
    MvPolynomial.eval (fun _ : V × V ↦ (1 : ℕ)) ((symbolicAdjMatrix D ^ k) u v) =
      (D.adjMatrix ℕ ^ k) u v := by
  rw [symbolicAdjMatrix_pow_apply, map_sum]
  simp only [eval_one_walkMonomial, Finset.sum_const, smul_eq_mul, mul_one]
  simpa using (Digraph.adjMatrix_pow_apply_eq_card_finsetWalkLength D ℕ k u v).symm

/-- The `(u, v)` entry of `(symbolicAdjMatrix D) ^ k` is nonzero iff the `(u, v)` entry of the
numeric adjacency matrix power `(D.adjMatrix ℕ) ^ k` is nonzero. -/
theorem symbolicAdjMatrix_pow_apply_ne_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (k : ℕ) (u v : V) :
    (symbolicAdjMatrix D ^ k) u v ≠ 0 ↔ (D.adjMatrix ℕ ^ k) u v ≠ 0 := by
  constructor
  · intro hsym hnum
    have hcard : (D.finsetWalkLength k u v).card = 0 := by
      simpa [Digraph.adjMatrix_pow_apply_eq_card_finsetWalkLength] using hnum
    have hempty : D.finsetWalkLength k u v = ∅ := Finset.card_eq_zero.mp hcard
    rw [symbolicAdjMatrix_pow_apply, hempty, Finset.sum_empty] at hsym
    exact hsym rfl
  · intro hnum hsym
    have hev := eval_one_symbolicAdjMatrix_pow D k u v
    rw [hsym, map_zero] at hev
    exact hnum hev.symm

/-! ### Memoized Dynamic-Programming Walk Table -/

/-- Entry lookup in a 2D `List (List ℕ)` walk-count table. -/
@[expose] def mcTabGet (t : List (List ℕ)) (m c : ℕ) : ℕ :=
  (t.getD m []).getD c 0

/-- Initial 2D walk-count table at step `0`, placing `1` at `(M, C)` and `0` elsewhere. -/
@[expose] def mcTabInit (M C : ℕ) : List (List ℕ) :=
  (List.range (M + 1)).map fun m ↦
    (List.range (C + 1)).map fun c ↦
      if m = M ∧ c = C then 1 else 0

/-- One memoized dynamic-programming step updating a 2D bank-count table from boat position
`bPrev` to `!bPrev`. -/
@[expose] def mcTabStep (M C B d : ℕ) (bPrev : Bool) (prev : List (List ℕ)) :
    List (List ℕ) :=
  (List.range (M + 1)).map fun m ↦
    (List.range (C + 1)).map fun c ↦
      if hm : m < M + 1 then
        if hc : c < C + 1 then
          ((List.range (M + 1)).map fun m' ↦
            ((List.range (C + 1)).map fun c' ↦
              if hm' : m' < M + 1 then
                if hc' : c' < C + 1 then
                  let val := mcTabGet prev m' c'
                  if val = 0 then 0
                  else if (mcDigraph M C B d).Adj
                      (⟨m', hm'⟩, ⟨c', hc'⟩, bPrev) (⟨m, hm⟩, ⟨c, hc⟩, !bPrev) then
                    val
                  else 0
                else 0
              else 0).sum).sum
        else 0
      else 0

/-- Memoized 2D table of walk counts of length `k` from `mcStart M C` to
`(m, c, decide (k % 2 = 0))`. -/
@[expose] def mcTab (M C B d : ℕ) : ℕ → List (List ℕ)
  | 0 => mcTabInit M C
  | k + 1 => mcTabStep M C B d (decide (k % 2 = 0)) (mcTab M C B d k)

private lemma list_getD_map_range {α : Type*} (n i : ℕ) (f : ℕ → α) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hi]

private lemma list_sum_map_range_eq_fin_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [ih, Fin.sum_univ_castSucc]
    simp

/-- Parity vanishing: `mcWalkDP M C B d k v = 0` whenever `v.2.2 ≠ decide (k % 2 = 0)`. -/
theorem mcWalkDP_eq_zero_of_boat_ne (M C B d k : ℕ) (v : MCState M C)
    (h : v.2.2 ≠ decide (k % 2 = 0)) :
    mcWalkDP M C B d k v = 0 := by
  rw [mcWalkDP_eq_card_finsetWalkLength, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hlen : p.length = k := (Digraph.mem_finsetWalkLength_iff).mp hp
  have hpar := walk_boat_parity p
  rw [hlen, mcStart_snd_snd, Bool.not_true] at hpar
  by_cases hev : k % 2 = 0
  · simp_all
  · simp_all

/-- The memoized 2D table `mcTab M C B d k` agrees with `mcWalkDP M C B d k` at every bank
coordinate `(m, c)` with matching boat parity `decide (k % 2 = 0)`. -/
theorem mcTabGet_mcTab_eq_mcWalkDP (M C B d k : ℕ) (m : Fin (M + 1)) (c : Fin (C + 1)) :
    mcTabGet (mcTab M C B d k) m.val c.val =
      mcWalkDP M C B d k (m, c, decide (k % 2 = 0)) := by
  induction k generalizing m c with
  | zero =>
    simp only [mcTab, mcTabInit, mcTabGet, mcWalkDP_zero]
    rw [list_getD_map_range (M + 1) m.val _ _ m.isLt]
    rw [list_getD_map_range (C + 1) c.val _ _ c.isLt]
    by_cases h : m.val = M ∧ c.val = C
    · have hst : (m, c, true) = mcStart M C := by
        ext
        · exact h.1
        · exact h.2
        · rfl
      simp [h, hst]
    · have hst : (m, c, true) ≠ mcStart M C := by
        intro heq
        apply h
        exact ⟨congrArg (fun s : MCState M C ↦ s.1.val) heq,
          congrArg (fun s : MCState M C ↦ s.2.1.val) heq⟩
      simp [h, hst]
  | succ k ih =>
    have hflip : decide ((k + 1) % 2 = 0) = !decide (k % 2 = 0) := by
      by_cases hpar : k % 2 = 0
      · have hpar' : (k + 1) % 2 ≠ 0 := by omega
        simp [hpar, hpar']
      · have hpar' : (k + 1) % 2 = 0 := by omega
        simp [hpar, hpar']
    rw [hflip, mcWalkDP_succ]
    conv_lhs => rw [mcTab, mcTabStep, mcTabGet]
    rw [list_getD_map_range (M + 1) m.val _ _ m.isLt]
    rw [list_getD_map_range (C + 1) c.val _ _ c.isLt]
    simp only [m.isLt, c.isLt, ↓reduceDIte]
    rw [list_sum_map_range_eq_fin_sum]
    have hinner :
        ∀ m' : Fin (M + 1),
          ((List.range (C + 1)).map fun c' ↦
            if hm' : m'.val < M + 1 then
              if hc' : c' < C + 1 then
                let val := mcTabGet (mcTab M C B d k) m'.val c'
                if val = 0 then 0
                else if (mcDigraph M C B d).Adj
                    (⟨m'.val, hm'⟩, ⟨c', hc'⟩, decide (k % 2 = 0))
                    (m, c, !decide (k % 2 = 0)) then
                  val
                else 0
              else 0
            else 0).sum =
          ∑ c' : Fin (C + 1),
            if (mcDigraph M C B d).Adj (m', c', decide (k % 2 = 0))
                (m, c, !decide (k % 2 = 0)) then
              mcWalkDP M C B d k (m', c', decide (k % 2 = 0))
            else 0 := by
      intro m'
      rw [list_sum_map_range_eq_fin_sum]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      simp only [m'.isLt, c'.isLt, ↓reduceDIte, Fin.eta]
      rw [ih m' c']
      split_ifs <;> simp_all
    simp_rw [hinner]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [Fintype.sum_bool]
    cases hb : decide (k % 2 = 0)
    · have hzero : mcWalkDP M C B d k (m', c', true) = 0 := by
        apply mcWalkDP_eq_zero_of_boat_ne
        simp [hb]
      simp [hzero]
    · have hzero : mcWalkDP M C B d k (m', c', false) = 0 := by
        apply mcWalkDP_eq_zero_of_boat_ne
        simp [hb]
      simp [hzero]

/-- For odd `k`, `mcWalkCount M C B d k` equals the `(0, 0)` entry of `mcTab M C B d k`. -/
theorem mcWalkCount_eq_mcTabGet_of_odd (M C B d k : ℕ) (hk : k % 2 = 1) :
    mcWalkCount M C B d k = mcTabGet (mcTab M C B d k) 0 0 := by
  have hdec : decide (k % 2 = 0) = false := by
    simp [hk]
  have htab := mcTabGet_mcTab_eq_mcWalkDP M C B d k ⟨0, Nat.zero_lt_succ M⟩ ⟨0, Nat.zero_lt_succ C⟩
  rw [hdec] at htab
  rw [mcWalkCount_eq_mcWalkDP]
  exact htab.symm

/-- For even `k`, `mcWalkCount M C B d k = 0`. -/
theorem mcWalkCount_eq_zero_of_even (M C B d k : ℕ) (hk : k % 2 = 0) :
    mcWalkCount M C B d k = 0 := by
  rw [mcWalkCount_eq_mcWalkDP]
  apply mcWalkDP_eq_zero_of_boat_ne
  simp [hk]

/-! ### Concrete Puzzle Verifications: `(3, 3, 2, 0)`, `(5, 5, 3, 0)`, `(4, 4, 2, 0)` -/

private lemma classic3320_tab_vals :
    mcTabGet (mcTab 3 3 2 0 1) 0 0 = 0 ∧
    mcTabGet (mcTab 3 3 2 0 3) 0 0 = 0 ∧
    mcTabGet (mcTab 3 3 2 0 5) 0 0 = 0 ∧
    mcTabGet (mcTab 3 3 2 0 7) 0 0 = 0 ∧
    mcTabGet (mcTab 3 3 2 0 9) 0 0 = 0 ∧
    mcTabGet (mcTab 3 3 2 0 11) 0 0 = 4 := by
  decide

/-- The classic `(3, 3, 2, 0)` Missionaries and Cannibals puzzle has minimal length `11`. -/
theorem classic3320_minLength : mcMinLength 3 3 2 0 = 11 := by
  refine (mcMinLength_eq_coe_iff 3 3 2 0 11).mpr ⟨?_, ?_⟩
  · rw [mcWalkCount_eq_mcTabGet_of_odd 3 3 2 0 11 (by decide), classic3320_tab_vals.2.2.2.2.2]
    decide
  · intro j hj
    by_cases hev : j % 2 = 0
    · exact mcWalkCount_eq_zero_of_even 3 3 2 0 j hev
    · have hodd : j % 2 = 1 := by omega
      rw [mcWalkCount_eq_mcTabGet_of_odd 3 3 2 0 j hodd]
      have hcases : j = 1 ∨ j = 3 ∨ j = 5 ∨ j = 7 ∨ j = 9 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact classic3320_tab_vals.1
      · exact classic3320_tab_vals.2.1
      · exact classic3320_tab_vals.2.2.1
      · exact classic3320_tab_vals.2.2.2.1
      · exact classic3320_tab_vals.2.2.2.2.1

/-- The classic `(3, 3, 2, 0)` puzzle has exactly `4` shortest solutions. -/
theorem classic3320_solutionCount : mcSolutionCount 3 3 2 0 = 4 := by
  rw [mcSolutionCount_eq_of_minLength 3 3 2 0 11 classic3320_minLength]
  rw [mcWalkCount_eq_mcTabGet_of_odd 3 3 2 0 11 (by decide)]
  exact classic3320_tab_vals.2.2.2.2.2

/-- First explicit 11-crossing solution for `(3, 3, 2, 0)`. -/
@[expose] def classic3320Sol1 : List (MCState 3 3) :=
  [(3, 3, true), (2, 2, false), (3, 2, true), (3, 0, false), (3, 1, true), (1, 1, false),
   (2, 2, true), (0, 2, false), (0, 3, true), (0, 1, false), (0, 2, true), (0, 0, false)]

/-- Second explicit 11-crossing solution for `(3, 3, 2, 0)`. -/
@[expose] def classic3320Sol2 : List (MCState 3 3) :=
  [(3, 3, true), (2, 2, false), (3, 2, true), (3, 0, false), (3, 1, true), (1, 1, false),
   (2, 2, true), (0, 2, false), (0, 3, true), (0, 1, false), (1, 1, true), (0, 0, false)]

/-- Third explicit 11-crossing solution for `(3, 3, 2, 0)`. -/
@[expose] def classic3320Sol3 : List (MCState 3 3) :=
  [(3, 3, true), (3, 1, false), (3, 2, true), (3, 0, false), (3, 1, true), (1, 1, false),
   (2, 2, true), (0, 2, false), (0, 3, true), (0, 1, false), (0, 2, true), (0, 0, false)]

/-- Fourth explicit 11-crossing solution for `(3, 3, 2, 0)`. -/
@[expose] def classic3320Sol4 : List (MCState 3 3) :=
  [(3, 3, true), (3, 1, false), (3, 2, true), (3, 0, false), (3, 1, true), (1, 1, false),
   (2, 2, true), (0, 2, false), (0, 3, true), (0, 1, false), (1, 1, true), (0, 0, false)]

/-- All four explicit 12-vertex sequences for `(3, 3, 2, 0)` are valid legal chains of length `11`
from `mcStart 3 3` to `mcGoal 3 3` and are pairwise distinct. -/
theorem classic3320_four_solutions :
    (∀ s ∈ [classic3320Sol1, classic3320Sol2, classic3320Sol3, classic3320Sol4],
      s.length = 12 ∧ s.head? = some (mcStart 3 3) ∧ s.getLast? = some (mcGoal 3 3) ∧
      s.IsChain (mcDigraph 3 3 2 0).Adj) ∧
    [classic3320Sol1, classic3320Sol2, classic3320Sol3, classic3320Sol4].Nodup := by
  decide

private lemma mc5530_tab_vals :
    mcTabGet (mcTab 5 5 3 0 1) 0 0 = 0 ∧
    mcTabGet (mcTab 5 5 3 0 3) 0 0 = 0 ∧
    mcTabGet (mcTab 5 5 3 0 5) 0 0 = 0 ∧
    mcTabGet (mcTab 5 5 3 0 7) 0 0 = 0 ∧
    mcTabGet (mcTab 5 5 3 0 9) 0 0 = 0 ∧
    mcTabGet (mcTab 5 5 3 0 11) 0 0 = 25 := by
  decide

/-- The `(5, 5, 3, 0)` Missionaries and Cannibals puzzle has minimal length `11`. -/
theorem mc5530_minLength : mcMinLength 5 5 3 0 = 11 := by
  refine (mcMinLength_eq_coe_iff 5 5 3 0 11).mpr ⟨?_, ?_⟩
  · rw [mcWalkCount_eq_mcTabGet_of_odd 5 5 3 0 11 (by decide), mc5530_tab_vals.2.2.2.2.2]
    decide
  · intro j hj
    by_cases hev : j % 2 = 0
    · exact mcWalkCount_eq_zero_of_even 5 5 3 0 j hev
    · have hodd : j % 2 = 1 := by omega
      rw [mcWalkCount_eq_mcTabGet_of_odd 5 5 3 0 j hodd]
      have hcases : j = 1 ∨ j = 3 ∨ j = 5 ∨ j = 7 ∨ j = 9 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact mc5530_tab_vals.1
      · exact mc5530_tab_vals.2.1
      · exact mc5530_tab_vals.2.2.1
      · exact mc5530_tab_vals.2.2.2.1
      · exact mc5530_tab_vals.2.2.2.2.1

/-- The `(5, 5, 3, 0)` puzzle has exactly `25` shortest solutions. -/
theorem mc5530_solutionCount : mcSolutionCount 5 5 3 0 = 25 := by
  rw [mcSolutionCount_eq_of_minLength 5 5 3 0 11 mc5530_minLength]
  rw [mcWalkCount_eq_mcTabGet_of_odd 5 5 3 0 11 (by decide)]
  exact mc5530_tab_vals.2.2.2.2.2

private def mc4420Inv (u : MCState 4 4) : Prop :=
  (u.2.2 = true → 3 ≤ u.1.val) ∧ (u.2.2 = false → 2 ≤ u.1.val)

private instance (u : MCState 4 4) : Decidable (mc4420Inv u) :=
  inferInstanceAs (Decidable (_ ∧ _))

private lemma mc4420Inv_step :
    ∀ u v : MCState 4 4, mc4420Inv u → (mcDigraph 4 4 2 0).Adj u v → mc4420Inv v := by
  decide

private lemma mc4420Inv_reflTransGen {u v : MCState 4 4}
    (h : Relation.ReflTransGen (mcDigraph 4 4 2 0).Adj u v) (hu : mc4420Inv u) :
    mc4420Inv v := by
  induction h with
  | refl => exact hu
  | tail _ hadj ih => exact mc4420Inv_step _ _ ih hadj

/-- The `(4, 4, 2, 0)` puzzle is unsolvable. -/
theorem mc4420_not_solvable : ¬ mcSolvable 4 4 2 0 := by
  rw [mcSolvable_iff_reflTransGen]
  intro hreach
  exact absurd (mc4420Inv_reflTransGen hreach (by decide)) (by decide)

/-- The `(4, 4, 2, 0)` puzzle has `0` solutions. -/
theorem mc4420_solutionCount : mcSolutionCount 4 4 2 0 = 0 :=
  mcSolutionCount_eq_zero_of_not_solvable 4 4 2 0 mc4420_not_solvable

/-- There are exactly `13` legal bank configurations `(m, c)` for `(4, 4, 0)`. -/
theorem mc4420_legalBank_card :
    (Finset.univ.filter (fun p : Fin 5 × Fin 5 ↦ isLegalBank 4 4 0 p.1.val p.2.val)).card = 13 := by
  decide

end Papers.arxiv_2210_12269
