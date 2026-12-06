module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renzo Gómez, Juan Gutiérrez, "Path
   eccentricity of graphs", arXiv:2202.02599 (v1), https://arxiv.org/abs/2202.02599. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2202_02599.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Fan
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Upper Bounds on Path Eccentricity in Connected and $k$-Connected Graphs

This module formalizes the upper bounds on path eccentricity $\mathrm{pe}(G)$ for general finite
connected graphs and $k$-vertex-connected graphs ($k \ge 2$), the subdivided-$K_{1,3}$ tightness
family for connected graphs, the set-based Fan Lemma interface, and the $1$-dominating path
threshold for $k$-vertex-connected graphs from Section 3 of Gómez and Gutiérrez, *Path eccentricity
of graphs* (`arXiv:2202.02599v1`), under standard Lean axioms.

## Main declarations

- **Connected-graph longest-path bounds and tight upper bound**:
  `walkEccent_add_length_add_one_le_natCard`, `walkEccent_le_natCard_sub_length_sub_one`,
  `two_mul_walkEccent_le_length`, `walkEccent_le_length_div_two`,
  `thm_connected_pathEccent_bound_nat`, `thm_connected_pathEccent_bound`.
- **Subdivided claw $K_{1,3}$ tightness family**: `subdividedClaw`, `subdividedClaw_def`,
  `connected_subdividedClaw`, `isVertexConnected_one_subdividedClaw`, `natCard_subdividedClaw`,
  `pathEccent_subdividedClaw`, `pathEccent_subdividedClaw_eq_bound`,
  `exists_tight_connected_pathEccent_bound`.
- **Distance-layer walk eccentricity bound in $k$-connected graphs**:
  `prop_eccent_le_of_isVertexConnected_nat_pos`, `prop_eccent_le_of_isVertexConnected_nat`,
  `prop_eccent_le_of_isVertexConnected`.
- **Set-based Fan Lemma and longest-path eccentricity bound for $k \ge 2$**:
  `prop_fan_lemma`, `lemma_longestPath_eccent_le_nat`, `lemma_longestPath_eccent_le`.
- **Main $k$-connected path eccentricity bound ($k \ge 2$)**:
  `thm_kConnected_pathEccent_bound_nat`, `thm_kConnected_pathEccent_bound`.
- **Dominating-path threshold ($k > (n - 4)/5$ for $k \ge 2$, counterexample at $k = 1$)**:
  `counterexample_cor_k_conn_dom_k_eq_one`, `cor_k_conn_dom_of_two_le_nat`,
  `cor_k_conn_dom_of_two_le`, `cor_connected_dom_of_card_le_six`.

## Source correspondence

- `kcon.tex` lines 9–40:
  `walkEccent_add_length_add_one_le_natCard`, `walkEccent_le_natCard_sub_length_sub_one`,
  `two_mul_walkEccent_le_length`, `walkEccent_le_length_div_two`,
  `thm_connected_pathEccent_bound_nat`, `thm_connected_pathEccent_bound`, `subdividedClaw`,
  `pathEccent_subdividedClaw`, `pathEccent_subdividedClaw_eq_bound`.
- `kcon.tex` lines 49–64: `prop_eccent_le_of_isVertexConnected_nat_pos`,
  `prop_eccent_le_of_isVertexConnected_nat`, `prop_eccent_le_of_isVertexConnected`.
- `kcon.tex` lines 69–71 and 106–155: `lemma_longestPath_eccent_le_nat`,
  `lemma_longestPath_eccent_le`.
- `kcon.tex` lines 75–93: `thm_kConnected_pathEccent_bound_nat`,
  `thm_kConnected_pathEccent_bound`.
- `kcon.tex` lines 98–104: `prop_fan_lemma`.
- `kcon.tex` lines 285–287: `counterexample_cor_k_conn_dom_k_eq_one`,
  `cor_k_conn_dom_of_two_le_nat`, `cor_k_conn_dom_of_two_le`, `cor_connected_dom_of_card_le_six`.

## Formalization Notes

- In `kcon.tex` lines 285–287 (`arXiv:2202.02599v1`, Corollary 5), the corollary
  deduces that any $k$-connected graph on $n$ vertices with $k > (n - 4)/5$ admits a dominating
  path by applying Theorem 5 (`kcon.tex` lines 75–78), omitting the hypothesis
  $k \ge 2$ required by Theorem 5. For $k = 1$ and $n = 7$, $1 > (7 - 4)/5 = 3/5$,
  yet the $1$-vertex-connected $7$-vertex graph `subdividedClaw 2` (obtained by subdividing each
  edge of $K_{1,3}$ once) has $\mathrm{pe}(G) = 2$ and admits no $1$-dominating path
  (`counterexample_cor_k_conn_dom_k_eq_one`). Adding $k \ge 2$ yields the sharp repaired statement
  (`cor_k_conn_dom_of_two_le`), while for $k = 1$ the sharp order bound from Theorem 4 is
  $n \le 6$ (`cor_connected_dom_of_card_le_six`).
-/

public section

namespace Papers.arxiv_2202_02599

open SimpleGraph

/-! ### Private Walk Splicing Helpers -/

/-- Appending two paths `A : G.Walk a b` and `B : G.Walk b c` whose supports meet only at `b`
produces a path. -/
private theorem isPath_append_of_inter_eq {V : Type*} {G : SimpleGraph V} {a b c : V}
    {A : G.Walk a b} {B : G.Walk b c} (hA : A.IsPath) (hB : B.IsPath)
    (hinter : ∀ z ∈ A.support, z ∈ B.support → z = b) :
    (A.append B).IsPath := by
  refine (Walk.isPath_append A B).mpr ⟨hA, hB.tail, fun z hzA hzB ↦ ?_⟩
  have hzb : z = b := hinter z hzA (List.mem_of_mem_tail hzB)
  exact hB.start_notMem_tail_support (hzb ▸ hzB)

/-- Dropping the terminal vertex `y` of a nontrivial path `Q : G.Walk x y` (`x ≠ y`) yields a path
`R : G.Walk x w` of length `Q.length - 1` whose support is contained in `Q.support \ {y}`. -/
private theorem exists_init_isPath_of_ne {V : Type*} {G : SimpleGraph V} {x y : V}
    {Q : G.Walk x y} (hQ : Q.IsPath) (hxy : x ≠ y) :
    ∃ (w : V) (R : G.Walk x w), R.IsPath ∧ R.length + 1 = Q.length ∧
      (∀ z ∈ R.support, z ∈ Q.support ∧ z ≠ y) := by
  obtain ⟨w, hadj, R', hrev⟩ := Walk.exists_eq_cons_of_ne hxy.symm Q.reverse
  have hcons : (Walk.cons hadj R').IsPath := hrev ▸ hQ.reverse
  obtain ⟨hR'path, hy_not_R'⟩ := (Walk.cons_isPath_iff hadj R').mp hcons
  refine ⟨w, R'.reverse, hR'path.reverse, ?_, fun z hz ↦ ?_⟩
  · have hlen := congrArg Walk.length hrev
    simp only [Walk.length_reverse, Walk.length_cons] at hlen ⊢
    omega
  · rw [Walk.support_reverse, List.mem_reverse] at hz
    refine ⟨?_, fun hzy ↦ hy_not_R' (hzy ▸ hz)⟩
    have hmem : z ∈ Q.reverse.support := by
      rw [hrev, Walk.support_cons]
      exact List.mem_cons_of_mem _ hz
    simpa using hmem

/-- Three-piece decomposition of a path `P : G.Walk p₁ p₂` at two vertices `a, b ∈ P.support`
ordered strictly along `P` (`(P.takeUntil a ha).length < (P.takeUntil b hb).length`). -/
private theorem decompose_isPath_three {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p₁ p₂ a b : V} {P : G.Walk p₁ p₂} (hP : P.IsPath) (ha : a ∈ P.support) (hb : b ∈ P.support)
    (hab : (P.takeUntil a ha).length < (P.takeUntil b hb).length) :
    ∃ (L : G.Walk p₁ a) (M : G.Walk a b) (R : G.Walk b p₂),
      L.IsPath ∧ M.IsPath ∧ R.IsPath ∧
      L.length = (P.takeUntil a ha).length ∧
      L.length + M.length = (P.takeUntil b hb).length ∧
      L.length + M.length + R.length = P.length ∧
      (∀ z ∈ L.support, z ∈ P.support) ∧
      (∀ z ∈ R.support, z ∈ P.support) ∧
      (∀ z ∈ L.support, z ∉ R.support) := by
  have ha_in_b : a ∈ (P.takeUntil b hb).support := by
    have hget : (P.takeUntil b hb).getVert (P.takeUntil a ha).length = a :=
      (P.getVert_takeUntil hb hab.le).trans (P.getVert_length_takeUntil ha)
    exact hget ▸ Walk.getVert_mem_support _ _
  let Pb : G.Walk p₁ b := P.takeUntil b hb
  let L : G.Walk p₁ a := Pb.takeUntil a ha_in_b
  let M : G.Walk a b := Pb.dropUntil a ha_in_b
  let R : G.Walk b p₂ := P.dropUntil b hb
  have hPb_path : Pb.IsPath := Walk.isPath_of_isSubwalk (P.isSubwalk_takeUntil hb) hP
  have hL_eq : L = P.takeUntil a ha := P.takeUntil_takeUntil hb ha_in_b
  have hLM : L.append M = Pb := Pb.take_spec ha_in_b
  have hPbR : Pb.append R = P := P.take_spec hb
  have hL_path : L.IsPath := Walk.isPath_of_isSubwalk (Pb.isSubwalk_takeUntil ha_in_b) hPb_path
  have hM_path : M.IsPath := Walk.isPath_of_isSubwalk (Pb.isSubwalk_dropUntil ha_in_b) hPb_path
  have hR_path : R.IsPath := Walk.isPath_of_isSubwalk (P.isSubwalk_dropUntil hb) hP
  have hL_len : L.length = (P.takeUntil a ha).length := congrArg Walk.length hL_eq
  have hLM_len : L.length + M.length = Pb.length := by
    simpa [Walk.length_append] using congrArg Walk.length hLM
  have hP_len : L.length + M.length + R.length = P.length := by
    have h1 := congrArg Walk.length hPbR
    rw [Walk.length_append, ← hLM_len] at h1
    exact h1
  have hab_ne : a ≠ b := by
    rintro rfl
    exact hab.ne rfl
  refine ⟨L, M, R, hL_path, hM_path, hR_path, hL_len, hLM_len, hP_len,
    fun z hz ↦ P.support_takeUntil_subset_support ha (hL_eq ▸ hz),
    fun z hz ↦ P.support_dropUntil_subset_support hb hz,
    fun z hzL hzR ↦ ?_⟩
  have hLM_path : (L.append M).IsPath := hLM ▸ hPb_path
  have hzb : z ≠ b := hLM_path.ne_of_mem_support_of_append hab_ne.symm hzL M.end_mem_support
  have hzPb : z ∈ Pb.support := hLM ▸ (Walk.mem_support_append_iff L M).mpr (.inl hzL)
  have hPbR_path : (Pb.append R).IsPath := hPbR ▸ hP
  exact (hPbR_path.ne_of_mem_support_of_append hzb hzPb hzR).symm rfl

/-! ### 1. Connected-Graph Upper Bound and Subdivided $K_{1,3}$ Tightness -/

section ConnectedBound

variable {V : Type*}

/-- Vertex-count upper bound on the walk eccentricity of any path `P` in a finite connected graph:
`walkEccent G P + P.length + 1 ≤ Nat.card V`. -/
theorem walkEccent_add_length_add_one_le_natCard [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} {P : G.Walk u v} (hP : P.IsPath) :
    walkEccent G P + P.length + 1 ≤ Nat.card V := by
  obtain ⟨w, hw⟩ := exists_distToSet_eq_walkEccent P
  obtain ⟨x, hxP, Q, hQpath, hQlen, hQint⟩ :=
    exists_shortest_path_to_set (walkVertSet_nonempty P) hconn w
  have hinter : walkVertSet P ∩ walkVertSet Q = {x} := by
    ext z
    simp only [Set.mem_inter_iff, mem_walkVertSet, Set.mem_singleton_iff]
    refine ⟨fun ⟨hzP, hzQ⟩ ↦ hQint z hzQ hzP, ?_⟩
    rintro rfl
    exact ⟨mem_walkVertSet.mp hxP, Q.end_mem_support⟩
  have hunion_le : (walkVertSet P ∪ walkVertSet Q).ncard ≤ Nat.card V := by
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ _)
  have hadd := Set.ncard_union_add_ncard_inter (walkVertSet P) (walkVertSet Q)
    (walkVertSet_finite P) (walkVertSet_finite Q)
  rw [hinter, Set.ncard_singleton, ncard_walkVertSet_of_isPath hP,
    ncard_walkVertSet_of_isPath hQpath, hQlen, hw] at hadd
  omega

/-- Subtracted form of the vertex-count upper bound on `walkEccent G P` for any path `P` in a
finite connected graph. -/
theorem walkEccent_le_natCard_sub_length_sub_one [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} {P : G.Walk u v} (hP : P.IsPath) :
    walkEccent G P ≤ Nat.card V - P.length - 1 := by
  have hle := walkEccent_add_length_add_one_le_natCard hconn hP
  omega

/-- For a longest path `P` in a finite connected graph `G`, twice the walk eccentricity of `P` is at
most the length of `P`. -/
theorem two_mul_walkEccent_le_length [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {P : G.Walk u v} (hP : IsLongestPath G P) :
    2 * walkEccent G P ≤ P.length := by
  classical
  obtain ⟨hPpath, hPmax⟩ := isLongestPath_iff.mp hP
  obtain ⟨w, hw⟩ := exists_distToSet_eq_walkEccent P
  obtain ⟨x, hxP, Q, hQpath, hQlen, hQint⟩ :=
    exists_shortest_path_to_set (walkVertSet_nonempty P) hconn w
  rw [mem_walkVertSet] at hxP
  let P₁ : G.Walk u x := P.takeUntil x hxP
  let P₂ : G.Walk x v := P.dropUntil x hxP
  have hP₁ : P₁.IsPath := Walk.isPath_of_isSubwalk (P.isSubwalk_takeUntil hxP) hPpath
  have hP₂ : P₂.IsPath := Walk.isPath_of_isSubwalk (P.isSubwalk_dropUntil hxP) hPpath
  have hsum : P₁.length + P₂.length = P.length := by
    rw [← Walk.length_append, P.take_spec hxP]
  have hQP₁ : (Q.append P₁.reverse).IsPath := by
    refine isPath_append_of_inter_eq hQpath hP₁.reverse fun z hzQ hzP₁ ↦ ?_
    rw [Walk.support_reverse, List.mem_reverse] at hzP₁
    exact hQint z hzQ (P.support_takeUntil_subset_support hxP hzP₁)
  have hQP₂ : (Q.append P₂).IsPath := by
    refine isPath_append_of_inter_eq hQpath hP₂ fun z hzQ hzP₂ ↦ ?_
    exact hQint z hzQ (P.support_dropUntil_subset_support hxP hzP₂)
  have hle₁ : Q.length + P₁.length ≤ P.length := by
    simpa [Walk.length_append] using hPmax w u (Q.append P₁.reverse) hQP₁
  have hle₂ : Q.length + P₂.length ≤ P.length := by
    simpa [Walk.length_append] using hPmax w v (Q.append P₂) hQP₂
  rw [hQlen, hw] at hle₁ hle₂
  omega

/-- Real-valued form of the longest-path eccentricity bound `walkEccent G P ≤ P.length / 2`. -/
theorem walkEccent_le_length_div_two [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {P : G.Walk u v} (hP : IsLongestPath G P) :
    (walkEccent G P : ℝ) ≤ (P.length : ℝ) / 2 := by
  have hnat : (2 * walkEccent G P : ℝ) ≤ (P.length : ℝ) := by
    exact_mod_cast two_mul_walkEccent_le_length hconn hP
  linarith

/-- Natural-number form of the connected-graph path eccentricity upper bound: for every finite
connected graph `G`, `3 * pathEccent G + 1 ≤ Nat.card V`. -/
theorem thm_connected_pathEccent_bound_nat [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    3 * pathEccent G + 1 ≤ Nat.card V := by
  have := hconn.nonempty
  obtain ⟨u, v, P, hP⟩ := exists_isLongestPath G
  have hPpath : P.IsPath := (isLongestPath_iff.mp hP).1
  have h1 := walkEccent_add_length_add_one_le_natCard hconn hPpath
  have h2 := two_mul_walkEccent_le_length hconn hP
  have hpe := pathEccent_le_walkEccent hPpath
  omega

/-- For every finite connected graph `G` on $n$ vertices, $\mathrm{pe}(G) \le \frac{n - 1}{3}$. -/
theorem thm_connected_pathEccent_bound [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    (pathEccent G : ℝ) ≤ (Nat.card V - 1 : ℝ) / 3 := by
  have hnat : (3 * pathEccent G + 1 : ℝ) ≤ (Nat.card V : ℝ) := by
    exact_mod_cast thm_connected_pathEccent_bound_nat hconn
  linarith

end ConnectedBound

/-! ### 2. Subdivided $K_{1,3}$ Tightness Family -/

section SubdividedClaw

/-- The graph obtained from the claw $K_{1,3}$ by replacing each of its three edges with a path of
length `ℓ`: `none` is the central vertex and `some (a, j)` is the $(j + 1)$-th vertex along arm
`a : Fin 3`. -/
@[expose]
def subdividedClaw (ℓ : ℕ) : SimpleGraph (Option (Fin 3 × Fin ℓ)) where
  Adj x y :=
    match x, y with
    | none, some (_, j) => j.val = 0
    | some (_, j), none => j.val = 0
    | some (a₁, j₁), some (a₂, j₂) =>
        a₁ = a₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)
    | none, none => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [or_comm, eq_comm]⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp_all⟩

/-- Definitional expansion of adjacency in `subdividedClaw ℓ`. -/
theorem subdividedClaw_def (ℓ : ℕ) (x y : Option (Fin 3 × Fin ℓ)) :
    (subdividedClaw ℓ).Adj x y =
      match x, y with
      | none, some (_, j) => j.val = 0
      | some (_, j), none => j.val = 0
      | some (a₁, j₁), some (a₂, j₂) =>
          a₁ = a₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)
      | none, none => False := rfl

@[simp, grind =]
theorem subdividedClaw_adj_none_some {ℓ : ℕ} (a : Fin 3) (j : Fin ℓ) :
    (subdividedClaw ℓ).Adj none (some (a, j)) ↔ j.val = 0 := Iff.rfl

@[simp, grind =]
theorem subdividedClaw_adj_some_none {ℓ : ℕ} (a : Fin 3) (j : Fin ℓ) :
    (subdividedClaw ℓ).Adj (some (a, j)) none ↔ j.val = 0 := Iff.rfl

@[simp, grind =]
theorem subdividedClaw_adj_some_some {ℓ : ℕ} (a₁ a₂ : Fin 3) (j₁ j₂ : Fin ℓ) :
    (subdividedClaw ℓ).Adj (some (a₁, j₁)) (some (a₂, j₂)) ↔
      a₁ = a₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val) := Iff.rfl

@[grind =]
theorem subdividedClaw_adj_none_none (ℓ : ℕ) :
    (subdividedClaw ℓ).Adj none none ↔ False := Iff.rfl

/-- `subdividedClaw ℓ` has exactly $3\ell + 1$ vertices. -/
theorem natCard_subdividedClaw (ℓ : ℕ) :
    Nat.card (Option (Fin 3 × Fin ℓ)) = 3 * ℓ + 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

private theorem reachable_arm_induce {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin 3) :
    ∀ (m : ℕ) (hm : m < ℓ),
      (((subdividedClaw ℓ).induce ({none} : Set (Option (Fin 3 × Fin ℓ)))ᶜ).Reachable
        ⟨some (a, ⟨0, hℓ⟩), by simp⟩ ⟨some (a, ⟨m, hm⟩), by simp⟩) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact Reachable.rfl
  | succ m ih =>
    intro hm
    have hm' : m < ℓ := Nat.lt_of_succ_lt hm
    have hadj : ((subdividedClaw ℓ).induce ({none} : Set _)ᶜ).Adj
        ⟨some (a, ⟨m, hm'⟩), by simp⟩ ⟨some (a, ⟨m + 1, hm⟩), by simp⟩ := by
      simp
    exact (ih hm').trans hadj.reachable

/-- `subdividedClaw ℓ` is connected for every `ℓ : ℕ`. -/
theorem connected_subdividedClaw (ℓ : ℕ) : (subdividedClaw ℓ).Connected := by
  refine Connected.mk ?_
  intro x y
  suffices hreach : ∀ z : Option (Fin 3 × Fin ℓ), (subdividedClaw ℓ).Reachable none z from
    (hreach x).symm.trans (hreach y)
  rintro (_ | ⟨a, ⟨m, hm⟩⟩)
  · exact Reachable.rfl
  · have hℓ : 1 ≤ ℓ := by omega
    have h0 : (subdividedClaw ℓ).Adj none (some (a, ⟨0, hℓ⟩)) := by simp
    have hind := reachable_arm_induce hℓ a m hm
    exact h0.reachable.trans (hind.map (Embedding.induce _).toHom)

/-- For every `ℓ ≥ 1`, `subdividedClaw ℓ` is $1$-vertex-connected. -/
theorem isVertexConnected_one_subdividedClaw {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (subdividedClaw ℓ).IsVertexConnected 1 := by
  rw [isVertexConnected_one]
  exact ⟨connected_subdividedClaw ℓ, ⟨none, some (0, ⟨0, hℓ⟩), by simp⟩⟩

private def clawArm {ℓ : ℕ} :
    ↑(({none} : Set (Option (Fin 3 × Fin ℓ)))ᶜ) → Fin 3
  | ⟨none, hx⟩ => (hx rfl).elim
  | ⟨some (a, _), _⟩ => a

private def clawPot {ℓ : ℕ} : Option (Fin 3 × Fin ℓ) → ℕ
  | none => 0
  | some (_, j) => j.val + 1

private theorem clawPot_le_add_length {ℓ : ℕ} :
    ∀ {x y : Option (Fin 3 × Fin ℓ)} (W : (subdividedClaw ℓ).Walk x y),
      clawPot x ≤ clawPot y + W.length := by
  intro x y W
  induction W with
  | nil => simp
  | @cons u v z huv W' ih =>
    have hstep : clawPot u ≤ clawPot v + 1 := by
      rcases u with _ | ⟨a₁, j₁⟩ <;> rcases v with _ | ⟨a₂, j₂⟩
      · exact ((subdividedClaw_adj_none_none ℓ).mp huv).elim
      · simp only [clawPot]
        omega
      · simp only [subdividedClaw_adj_some_none] at huv
        simp only [clawPot, huv, le_rfl]
      · simp only [subdividedClaw_adj_some_some] at huv
        simp only [clawPot]
        omega
    simp only [Walk.length_cons]
    omega

/-- For every `ℓ ≥ 1`, the subdivided claw `subdividedClaw ℓ` has exact path eccentricity `ℓ`. -/
theorem pathEccent_subdividedClaw {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    pathEccent (subdividedClaw ℓ) = ℓ := by
  apply le_antisymm
  · have hbound := thm_connected_pathEccent_bound_nat (connected_subdividedClaw ℓ)
    rw [natCard_subdividedClaw] at hbound
    omega
  · let S : Set (Option (Fin 3 × Fin ℓ)) := {none}
    let G := subdividedClaw ℓ
    let compArm : (G.induce Sᶜ).ConnectedComponent → Fin 3 :=
      ConnectedComponent.lift clawArm fun u v p hp ↦ by
        induction p with
        | nil => rfl
        | @cons x y z hxy _ ih =>
          rw [← ih hp.of_cons]
          rcases x with ⟨_ | ⟨a₁, j₁⟩, hx⟩ <;> rcases y with ⟨_ | ⟨a₂, j₂⟩, hy⟩
          · exact (hx rfl).elim
          · exact (hx rfl).elim
          · exact (hy rfl).elim
          · simp only [induce_adj, subdividedClaw_adj_some_some, G] at hxy
            exact hxy.1
    let armComp : Fin 3 → (G.induce Sᶜ).ConnectedComponent :=
      fun a ↦ SimpleGraph.connectedComponentMk _ ⟨some (a, ⟨0, hℓ⟩), by simp [S]⟩
    have hleft_inv : ∀ C : (G.induce Sᶜ).ConnectedComponent, armComp (compArm C) = C :=
      ConnectedComponent.ind fun u ↦ by
        rcases u with ⟨_ | ⟨a, ⟨m, hm⟩⟩, hu⟩
        · exact (hu rfl).elim
        · exact ConnectedComponent.eq.mpr (reachable_arm_induce hℓ a m hm)
    have hequiv : (G.induce Sᶜ).ConnectedComponent ≃ Fin 3 :=
      { toFun := compArm
        invFun := armComp
        left_inv := hleft_inv
        right_inv := fun _ ↦ rfl }
    have hcard_S : S.ncard = 1 := Set.ncard_singleton _
    have hcard_comp : Nat.card (G.induce Sᶜ).ConnectedComponent = 3 := by
      simpa using Nat.card_congr hequiv
    have hS_bound : S.ncard + 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent := by omega
    refine le_pathEccent_of_forall_compEccent (connected_subdividedClaw ℓ) hS_bound fun C ↦ ?_
    rw [le_compEccent_iff]
    let leaf : ↑Sᶜ := ⟨some (compArm C, ⟨ℓ - 1, by omega⟩), by simp [S]⟩
    have hleaf_mem : leaf ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      calc SimpleGraph.connectedComponentMk (G.induce Sᶜ) leaf
          = armComp (compArm C) :=
            ConnectedComponent.eq.mpr
              (reachable_arm_induce hℓ (compArm C) (ℓ - 1) (by omega)).symm
        _ = C := hleft_inv C
    refine ⟨leaf, hleaf_mem, ?_⟩
    rw [distToSet_singleton]
    obtain ⟨W, hWlen⟩ := (connected_subdividedClaw ℓ).exists_walk_length_eq_dist leaf.1 none
    have hpot := clawPot_le_add_length W
    simp only [clawPot, leaf] at hpot
    omega

/-- For every `ℓ ≥ 1`, `subdividedClaw ℓ` attains the connected-graph upper bound
$\mathrm{pe}(G) = \frac{n - 1}{3}$ with equality. -/
theorem pathEccent_subdividedClaw_eq_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (pathEccent (subdividedClaw ℓ) : ℝ) =
      (Nat.card (Option (Fin 3 × Fin ℓ)) - 1 : ℝ) / 3 := by
  rw [pathEccent_subdividedClaw hℓ, natCard_subdividedClaw]
  push_cast
  ring

/-- Tightness of the connected-graph upper bound: for every `ℓ ≥ 1`, there exists a finite
$1$-vertex-connected graph `G` with `pathEccent G = ℓ = (Nat.card V - 1) / 3`. -/
theorem exists_tight_connected_pathEccent_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.IsVertexConnected 1 ∧ pathEccent G = ℓ ∧
        (pathEccent G : ℝ) = (Nat.card V - 1 : ℝ) / 3 :=
  ⟨Option (Fin 3 × Fin ℓ), inferInstance, subdividedClaw ℓ, connected_subdividedClaw ℓ,
    isVertexConnected_one_subdividedClaw hℓ, pathEccent_subdividedClaw hℓ,
    pathEccent_subdividedClaw_eq_bound hℓ⟩

end SubdividedClaw

/-! ### 3. Distance-Layer Walk Eccentricity Bound in $k$-Connected Graphs -/

section EccentPathBound

variable {V : Type*}

/-- Discrete intermediate-value property along walks: if `f : V → ℕ` decreases by at most `1`
along every edge (`f x ≤ f y + 1`), then any walk from `a` to `b` with `f b ≤ i ≤ f a` visits some
vertex `z` with `f z = i`. -/
private theorem exists_mem_support_of_step_down {G : SimpleGraph V} {f : V → ℕ}
    (hstep : ∀ ⦃x y : V⦄, G.Adj x y → f x ≤ f y + 1) :
    ∀ {a b : V} (W : G.Walk a b) {i : ℕ}, f b ≤ i → i ≤ f a → ∃ z ∈ W.support, f z = i := by
  intro a b W
  induction W with
  | nil =>
    intro i hbi hia
    exact ⟨_, Walk.start_mem_support _, le_antisymm hbi hia⟩
  | @cons x y b hxy W' ih =>
    intro i hbi hix
    have hxy_le := hstep hxy
    by_cases hiy : i ≤ f y
    · obtain ⟨z, hz, hfz⟩ := ih hbi hiy
      exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩
    · exact ⟨x, Walk.start_mem_support _, by omega⟩

/-- Natural-number distance-layer bound when `1 ≤ walkEccent G P`: in a finite $k$-vertex-connected
graph `G`, `k * (walkEccent G P - 1) + P.length + 2 ≤ Nat.card V`. -/
theorem prop_eccent_le_of_isVertexConnected_nat_pos [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsVertexConnected k) {u v : V} {P : G.Walk u v} (hP : P.IsPath)
    (he : 1 ≤ walkEccent G P) :
    k * (walkEccent G P - 1) + P.length + 2 ≤ Nat.card V := by
  classical
  obtain ⟨w_max, hw_max⟩ := exists_distToSet_eq_walkEccent P
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hw_not_P : w_max ∉ walkVertSet P := by
      intro hmem
      have h0 := distToSet_eq_zero_of_mem (G := G) hmem
      omega
    have hle : (insert w_max (walkVertSet P)).ncard ≤ Nat.card V := by
      simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hw_not_P (walkVertSet_finite P),
      ncard_walkVertSet_of_isPath hP] at hle
    omega
  · have := Fintype.ofFinite V
    have hconn : G.Connected := hk.connected (by positivity)
    let e : ℕ := walkEccent G P
    let f : V → ℕ := fun w ↦ distToSet G w (walkVertSet P)
    let levelSet : ℕ → Finset V := fun i ↦ Finset.univ.filter (fun w ↦ f w = i)
    have hdisj : (Finset.Icc 0 e : Set ℕ).PairwiseDisjoint levelSet := by
      intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun w hwi hwj ↦ hij ?_
      simp only [Finset.mem_filter, levelSet] at hwi hwj
      exact hwi.2.symm.trans hwj.2
    have hsum_le : ∑ i ∈ Finset.Icc 0 e, (levelSet i).card ≤ Nat.card V := by
      rw [← Finset.card_biUnion hdisj, Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _
    have hIcc_eq : Finset.Icc 0 e = insert 0 (insert e (Finset.Ioo 0 e)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
      omega
    have h0_not : (0 : ℕ) ∉ insert e (Finset.Ioo 0 e) := by
      simp only [Finset.mem_insert, Finset.mem_Ioo]
      omega
    have he_not : e ∉ Finset.Ioo 0 e := by simp
    have hcard0 : (levelSet 0).card = P.length + 1 := by
      have hcoe : ((levelSet 0 : Finset V) : Set V) = walkVertSet P := by
        ext w
        simp [levelSet, f, distToSet_eq_zero_iff hconn (walkVertSet_nonempty P)]
      rw [← Set.ncard_coe_finset, hcoe, ncard_walkVertSet_of_isPath hP]
    have hcard_e : 1 ≤ (levelSet e).card := by
      refine Finset.one_le_card.mpr ⟨w_max, ?_⟩
      simp [levelSet, f, e, hw_max]
    have hu0 : f u = 0 :=
      distToSet_eq_zero_of_mem (G := G) (mem_walkVertSet.mpr P.start_mem_support)
    have hcard_mid : ∀ i ∈ Finset.Ioo 0 e, k ≤ (levelSet i).card := by
      intro i hi
      rw [Finset.mem_Ioo] at hi
      by_contra! hlt
      have hs : ((levelSet i : Finset V) : Set V).encard < (k : ℕ∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast hlt
      have hw_not : w_max ∉ ((levelSet i : Finset V) : Set V) := by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, levelSet, f]
        omega
      have hu_not : u ∉ ((levelSet i : Finset V) : Set V) := by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, levelSet]
        omega
      obtain ⟨W, hW⟩ :=
        isVertexReachable_iff_exists_walk.mp (hk.isVertexReachable w_max u) hs hw_not hu_not
      have hstep : ∀ ⦃x y : V⦄, G.Adj x y → f x ≤ f y + 1 := by
        intro x y hxy
        have htri := distToSet_le_dist_add_distToSet hconn (walkVertSet_nonempty P) x y
        have hd : G.dist x y ≤ 1 := G.dist_le hxy.toWalk
        dsimp only [f]
        omega
      have hu_le : f u ≤ i := by omega
      have hi_le : i ≤ f w_max := by
        dsimp only [f, e] at hi ⊢
        omega
      obtain ⟨z, hzW, hfz⟩ := exists_mem_support_of_step_down hstep W hu_le hi_le
      exact hW z hzW (by simp [levelSet, hfz])
    have hmid_sum : k * (e - 1) ≤ ∑ i ∈ Finset.Ioo 0 e, (levelSet i).card := by
      calc k * (e - 1)
          = (Finset.Ioo 0 e).card * k := by rw [Nat.card_Ioo, Nat.sub_zero, Nat.mul_comm]
        _ = ∑ _i ∈ Finset.Ioo 0 e, k := (Finset.sum_const_nat fun _ _ ↦ rfl).symm
        _ ≤ ∑ i ∈ Finset.Ioo 0 e, (levelSet i).card := Finset.sum_le_sum hcard_mid
    rw [hIcc_eq, Finset.sum_insert h0_not, Finset.sum_insert he_not, hcard0] at hsum_le
    change k * (e - 1) + P.length + 2 ≤ Nat.card V
    omega

/-- Unconditional natural-number distance-layer bound in a finite $k$-vertex-connected graph with
`1 ≤ k`: `k * walkEccent G P + P.length + 2 ≤ Nat.card V + k`. -/
theorem prop_eccent_le_of_isVertexConnected_nat [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsVertexConnected k) (hk_pos : 1 ≤ k) {u v : V} {P : G.Walk u v} (hP : P.IsPath) :
    k * walkEccent G P + P.length + 2 ≤ Nat.card V + k := by
  rcases Nat.eq_zero_or_pos (walkEccent G P) with he0 | he_pos
  · rw [he0, Nat.mul_zero, Nat.zero_add]
    have hlt := isPath_length_lt_natCard hP
    omega
  · have hpos := prop_eccent_le_of_isVertexConnected_nat_pos hk hP he_pos
    have hmul : k * walkEccent G P = k * (walkEccent G P - 1) + k := by
      conv_lhs => rw [← Nat.sub_add_cancel he_pos]
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- For any path `P` in a finite $k$-vertex-connected graph `G` (`k ≥ 1`) on $n$ vertices,
$\mathrm{ecc}_G(P) \le \frac{n - |P| + k - 2}{k}$. -/
theorem prop_eccent_le_of_isVertexConnected [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsVertexConnected k) (hk_pos : 1 ≤ k) {u v : V} {P : G.Walk u v} (hP : P.IsPath) :
    (walkEccent G P : ℝ) ≤ (Nat.card V - P.length + k - 2 : ℝ) / k := by
  have hnat : (k * walkEccent G P + P.length + 2 : ℝ) ≤ (Nat.card V + k : ℝ) := by
    exact_mod_cast prop_eccent_le_of_isVertexConnected_nat hk hk_pos hP
  have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  rw [le_div_iff₀ hk_real]
  linarith

end EccentPathBound

/-! ### 4. Set-Based Fan Lemma and Longest-Path Eccentricity Bound for $k \ge 2$ -/

section FanAndLongestPath

variable {V : Type*}

/-- **Fan Lemma** (set-based form): in a finite $k$-vertex-connected graph `G`, for every vertex
`v` and every vertex subset `S ⊆ V \ {v}` (`v ∉ S`) with `k ≤ S.ncard`, there exist `k` paths from
`v` to distinct terminals in `S`, internally avoiding `S`, whose pairwise vertex intersections are
all equal to `{v}`. -/
theorem prop_fan_lemma [Finite V] {G : SimpleGraph V} {k : ℕ} (hk : G.IsVertexConnected k)
    {v : V} {S : Set V} (hv : v ∉ S) (hS : k ≤ S.ncard) :
    ∃ (u : Fin k → V) (Q : ∀ i, G.Walk v (u i)),
      Function.Injective u ∧
      (∀ i, u i ∈ S) ∧
      (∀ i, (Q i).IsPath) ∧
      (∀ i, ∀ w ∈ (Q i).support, w ≠ u i → w ∉ S) ∧
      Pairwise fun i j ↦ walkVertSet (Q i) ∩ walkVertSet (Q j) = {v} := by
  classical
  have hfin : S.Finite := Set.toFinite S
  let U : Finset V := hfin.toFinset
  have hvU : v ∉ U := by simpa [U] using hv
  have hkU : k ≤ U.card := by
    rwa [← Set.ncard_eq_toFinset_card S hfin]
  obtain ⟨u, Q, hinj, huU, hQpath, hint, hdisj⟩ := hk.exists_fan hvU hkU
  refine ⟨u, Q, hinj, fun i ↦ (hfin.mem_toFinset).mp (huU i), hQpath,
    fun i w hw hwu hwS ↦ hint i w hw hwu ((hfin.mem_toFinset).mpr hwS),
    fun i j hij ↦ ?_⟩
  ext w
  simp only [Set.mem_inter_iff, mem_walkVertSet, Set.mem_singleton_iff]
  refine ⟨fun ⟨hwi, hwj⟩ ↦ hdisj hij w hwi hwj, ?_⟩
  rintro rfl
  exact ⟨(Q i).start_mem_support, (Q j).start_mem_support⟩

/-- In a finite $k$-vertex-connected graph, every vertex has at least `k` neighbours. -/
private theorem le_ncard_neighborSet_of_isVertexConnected [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsVertexConnected k) (u : V) :
    k ≤ (G.neighborSet u).ncard := by
  by_contra! hlt
  have hcardV : k + 1 ≤ Nat.card V := hk.add_one_le_natCard
  have hins_lt : (insert u (G.neighborSet u)).ncard < (Set.univ : Set V).ncard := by
    rw [Set.ncard_univ]
    have hins := Set.ncard_insert_le u (G.neighborSet u)
    omega
  have hne : ((Set.univ : Set V) \ insert u (G.neighborSet u)).Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    have hdiff := Set.ncard_sdiff (Set.subset_univ (insert u (G.neighborSet u))) (Set.toFinite _)
    omega
  obtain ⟨z, -, hz_not⟩ := hne
  simp only [Set.mem_insert_iff, mem_neighborSet, not_or] at hz_not
  obtain ⟨hzu, hnot_adj⟩ := hz_not
  have hs_lt : (G.neighborSet u).encard < (k : ℕ∞) := by
    rw [← (Set.toFinite (G.neighborSet u)).cast_ncard_eq]
    exact_mod_cast hlt
  have hu_not : u ∉ G.neighborSet u := G.loopless.irrefl u
  obtain ⟨W, hW⟩ :=
    isVertexReachable_iff_exists_walk.mp (hk.isVertexReachable u z) hs_lt hu_not hnot_adj
  obtain ⟨y, hadj, W', hW_eq⟩ := Walk.exists_eq_cons_of_ne (Ne.symm hzu) W
  have hy_mem : y ∈ W.support := by
    rw [hW_eq, Walk.support_cons]
    exact List.mem_cons_of_mem _ W'.start_mem_support
  exact hW y hy_mem hadj

/-- Every longest path in a finite $k$-vertex-connected graph has length at least `k`. -/
private theorem le_length_of_isLongestPath_of_isVertexConnected [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hk : G.IsVertexConnected k) {p₁ p₂ : V} {P : G.Walk p₁ p₂}
    (hP : IsLongestPath G P) :
    k ≤ P.length := by
  obtain ⟨hPpath, hPmax⟩ := isLongestPath_iff.mp hP
  have hsub : insert p₁ (G.neighborSet p₁) ⊆ walkVertSet P := by
    intro y hy
    rw [mem_walkVertSet]
    rcases Set.mem_insert_iff.mp hy with rfl | hadj
    · exact P.start_mem_support
    · by_contra hy_not
      have hcons : (Walk.cons hadj.symm P).IsPath :=
        (Walk.cons_isPath_iff hadj.symm P).mpr ⟨hPpath, hy_not⟩
      have hle := hPmax y p₂ (Walk.cons hadj.symm P) hcons
      simp only [Walk.length_cons] at hle
      omega
  have hncard := Set.ncard_le_ncard hsub (walkVertSet_finite P)
  rw [Set.ncard_insert_of_notMem (G.loopless.irrefl p₁) (Set.toFinite _),
    ncard_walkVertSet_of_isPath hPpath] at hncard
  have hdeg := le_ncard_neighborSet_of_isVertexConnected hk p₁
  omega

/-- Natural-number form of the longest-path eccentricity bound in $k$-connected graphs ($k \ge 2$):
for any longest path `P` in `G`, `(2 * k + 2) * walkEccent G P ≤ P.length + 2`. -/
theorem lemma_longestPath_eccent_le_nat [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsVertexConnected k) (hk2 : 2 ≤ k) {p₁ p₂ : V} {P : G.Walk p₁ p₂}
    (hP : IsLongestPath G P) :
    (2 * k + 2) * walkEccent G P ≤ P.length + 2 := by
  classical
  rcases Nat.eq_zero_or_pos (walkEccent G P) with he0 | he_pos
  · rw [he0, Nat.mul_zero]
    omega
  obtain ⟨hPpath, hPmax⟩ := isLongestPath_iff.mp hP
  obtain ⟨x, hx_dist⟩ := exists_distToSet_eq_walkEccent P
  have hx_not_P : x ∉ walkVertSet P := by
    intro hxP
    have h0 := distToSet_eq_zero_of_mem (G := G) hxP
    omega
  have hk_ncard : k ≤ (walkVertSet P).ncard := by
    rw [ncard_walkVertSet_of_isPath hPpath]
    have hlen := le_length_of_isLongestPath_of_isVertexConnected hk hP
    omega
  obtain ⟨u₀, Q₀, hinj₀, hu₀, hQ₀_path, hQ₀_int, hQ₀_disj⟩ :=
    prop_fan_lemma hk hx_not_P hk_ncard
  have hu₀_supp : ∀ i, u₀ i ∈ P.support := fun i ↦ (mem_walkVertSet.mp (hu₀ i))
  let d₀ : Fin k → ℕ := fun i ↦ (P.takeUntil (u₀ i) (hu₀_supp i)).length
  have hd₀_inj : Function.Injective d₀ := by
    intro i j hij
    apply hinj₀
    have hi := P.getVert_length_takeUntil (hu₀_supp i)
    have hj := P.getVert_length_takeUntil (hu₀_supp j)
    exact hi.symm.trans ((congrArg P.getVert hij).trans hj)
  let σ : Equiv.Perm (Fin k) := Tuple.sort d₀
  let v : Fin k → V := u₀ ∘ σ
  let Q : ∀ i, G.Walk x (v i) := fun i ↦ Q₀ (σ i)
  have hv_supp : ∀ i, v i ∈ P.support := fun i ↦ hu₀_supp (σ i)
  let pos : Fin k → ℕ := fun i ↦ (P.takeUntil (v i) (hv_supp i)).length
  have hmono : StrictMono pos :=
    (Tuple.monotone_sort d₀).strictMono_of_injective (hd₀_inj.comp σ.injective)
  have hQ_path : ∀ i, (Q i).IsPath := fun i ↦ hQ₀_path (σ i)
  have hQ_int : ∀ i, ∀ w ∈ (Q i).support, w ≠ v i → w ∉ P.support :=
    fun i w hw hne hwP ↦ hQ₀_int (σ i) w hw hne hwP
  have hQ_disj : Pairwise fun i j ↦ ∀ w ∈ (Q i).support, w ∈ (Q j).support → w = x := by
    intro i j hij w hwi hwj
    have hpair := hQ₀_disj (σ.injective.ne hij)
    have hw_inter : w ∈ walkVertSet (Q i) ∩ walkVertSet (Q j) := ⟨hwi, hwj⟩
    exact Set.mem_singleton_iff.mp (hpair ▸ hw_inter)
  have hx_ne_v : ∀ i, x ≠ v i := fun i hxv ↦ hx_not_P (hxv ▸ hv_supp i)
  let i₀ : Fin k := ⟨0, by omega⟩
  let i_last : Fin k := ⟨k - 1, by omega⟩
  have hi₀_ne_last : i₀ ≠ i_last := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [i₀, i_last] at hval
    omega
  -- Claim 1, Part 1: `(Q i₀).length + (Q i_last).length ≤ pos i₀ + 1`
  have hclaim1_left : (Q i₀).length + (Q i_last).length ≤ pos i₀ + 1 := by
    obtain ⟨w_k, R_k, hRk_path, hRk_len, hRk_supp⟩ :=
      exists_init_isPath_of_ne (hQ_path i_last) (hx_ne_v i_last)
    let L₁ : G.Walk p₁ (v i₀) := P.takeUntil (v i₀) (hv_supp i₀)
    let S₁ : G.Walk (v i₀) p₂ := P.dropUntil (v i₀) (hv_supp i₀)
    have hS₁_path : S₁.IsPath := Walk.isPath_of_isSubwalk (P.isSubwalk_dropUntil _) hPpath
    have hLS₁_len : L₁.length + S₁.length = P.length := by
      rw [← Walk.length_append, P.take_spec (hv_supp i₀)]
    have hSQ_path : (S₁.reverse.append (Q i₀).reverse).IsPath := by
      refine isPath_append_of_inter_eq hS₁_path.reverse (hQ_path i₀).reverse fun z hzS hzQ ↦ ?_
      rw [Walk.support_reverse, List.mem_reverse] at hzS hzQ
      by_contra hzv
      exact hQ_int i₀ z hzQ hzv (P.support_dropUntil_subset_support _ hzS)
    have hfull_path : ((S₁.reverse.append (Q i₀).reverse).append R_k).IsPath := by
      refine isPath_append_of_inter_eq hSQ_path hRk_path fun z hzSQ hzRk ↦ ?_
      obtain ⟨hzQk, hzne⟩ := hRk_supp z hzRk
      rcases (Walk.mem_support_append_iff _ _).mp hzSQ with hzS | hzQ₀
      · rw [Walk.support_reverse, List.mem_reverse] at hzS
        exact (hQ_int i_last z hzQk hzne (P.support_dropUntil_subset_support _ hzS)).elim
      · rw [Walk.support_reverse, List.mem_reverse] at hzQ₀
        exact hQ_disj hi₀_ne_last z hzQ₀ hzQk
    have hlen_le := hPmax p₂ w_k _ hfull_path
    simp only [Walk.length_append, Walk.length_reverse] at hlen_le
    have hL₁_eq : L₁.length = pos i₀ := rfl
    omega
  -- Claim 1, Part 2: `pos i_last + (Q i_last).length + (Q i₀).length ≤ P.length + 1`
  have hclaim1_right : pos i_last + (Q i_last).length + (Q i₀).length ≤ P.length + 1 := by
    obtain ⟨w₁, R₁, hR₁_path, hR₁_len, hR₁_supp⟩ :=
      exists_init_isPath_of_ne (hQ_path i₀) (hx_ne_v i₀)
    let L_k : G.Walk p₁ (v i_last) := P.takeUntil (v i_last) (hv_supp i_last)
    let S_k : G.Walk (v i_last) p₂ := P.dropUntil (v i_last) (hv_supp i_last)
    have hLk_path : L_k.IsPath := Walk.isPath_of_isSubwalk (P.isSubwalk_takeUntil _) hPpath
    have hLSk_len : L_k.length + S_k.length = P.length := by
      rw [← Walk.length_append, P.take_spec (hv_supp i_last)]
    have hLQ_path : (L_k.append (Q i_last).reverse).IsPath := by
      refine isPath_append_of_inter_eq hLk_path (hQ_path i_last).reverse fun z hzL hzQ ↦ ?_
      rw [Walk.support_reverse, List.mem_reverse] at hzQ
      by_contra hzv
      exact hQ_int i_last z hzQ hzv (P.support_takeUntil_subset_support _ hzL)
    have hfull_path : ((L_k.append (Q i_last).reverse).append R₁).IsPath := by
      refine isPath_append_of_inter_eq hLQ_path hR₁_path fun z hzLQ hzR₁ ↦ ?_
      obtain ⟨hzQ₀, hzne⟩ := hR₁_supp z hzR₁
      rcases (Walk.mem_support_append_iff _ _).mp hzLQ with hzL | hzQk
      · exact (hQ_int i₀ z hzQ₀ hzne (P.support_takeUntil_subset_support _ hzL)).elim
      · rw [Walk.support_reverse, List.mem_reverse] at hzQk
        exact hQ_disj hi₀_ne_last.symm z hzQk hzQ₀
    have hlen_le := hPmax p₁ w₁ _ hfull_path
    simp only [Walk.length_append, Walk.length_reverse] at hlen_le
    have hLk_eq : L_k.length = pos i_last := rfl
    omega
  -- Claim 2: consecutive fan terminals are separated by at least `(Q i₁).length + (Q i₂).length`
  have hclaim2 : ∀ (m : ℕ) (hm : m + 1 < k),
      pos ⟨m, Nat.lt_of_succ_lt hm⟩ + (Q ⟨m, Nat.lt_of_succ_lt hm⟩).length +
        (Q ⟨m + 1, hm⟩).length ≤ pos ⟨m + 1, hm⟩ := by
    intro m hm
    let i₁ : Fin k := ⟨m, Nat.lt_of_succ_lt hm⟩
    let i₂ : Fin k := ⟨m + 1, hm⟩
    have hi₁_lt : i₁ < i₂ := Nat.lt_succ_self m
    have hi₁_ne : i₁ ≠ i₂ := ne_of_lt hi₁_lt
    obtain ⟨L, M, R, hL_path, _, hR_path, hL_len, hLM_len, hLMR_len, hL_sub, hR_sub, hLR_disj⟩ :=
      decompose_isPath_three hPpath (hv_supp i₁) (hv_supp i₂) (hmono hi₁_lt)
    let E : G.Walk (v i₁) (v i₂) := (Q i₁).reverse.append (Q i₂)
    have hE_path : E.IsPath := by
      refine isPath_append_of_inter_eq (hQ_path i₁).reverse (hQ_path i₂) fun z hz1 hz2 ↦ ?_
      rw [Walk.support_reverse, List.mem_reverse] at hz1
      exact hQ_disj hi₁_ne z hz1 hz2
    have hE_P : ∀ z ∈ E.support, z ∈ P.support → z = v i₁ ∨ z = v i₂ := by
      intro z hzE hzP
      rcases (Walk.mem_support_append_iff _ _).mp hzE with hz1 | hz2
      · rw [Walk.support_reverse, List.mem_reverse] at hz1
        by_cases h1 : z = v i₁
        · exact Or.inl h1
        · exact (hQ_int i₁ z hz1 h1 hzP).elim
      · by_cases h2 : z = v i₂
        · exact Or.inr h2
        · exact (hQ_int i₂ z hz2 h2 hzP).elim
    have hLE_path : (L.append E).IsPath := by
      refine isPath_append_of_inter_eq hL_path hE_path fun z hzL hzE ↦ ?_
      rcases hE_P z hzE (hL_sub z hzL) with h1 | h2
      · exact h1
      · exact (hLR_disj z hzL (h2 ▸ R.start_mem_support)).elim
    have hLER_path : ((L.append E).append R).IsPath := by
      refine isPath_append_of_inter_eq hLE_path hR_path fun z hzLE hzR ↦ ?_
      rcases (Walk.mem_support_append_iff _ _).mp hzLE with hzL | hzE
      · exact (hLR_disj z hzL hzR).elim
      · rcases hE_P z hzE (hR_sub z hzR) with h1 | h2
        · exact (hLR_disj z (h1 ▸ L.end_mem_support) hzR).elim
        · exact h2
    have hlen_le := hPmax p₁ p₂ _ hLER_path
    simp only [Walk.length_append, Walk.length_reverse, E] at hlen_le
    have hpos1 : L.length = pos i₁ := hL_len
    have hpos2 : L.length + M.length = pos i₂ := hLM_len
    dsimp only [i₁, i₂] at hlen_le hpos1 hpos2
    omega
  -- Every fan path has length at least `walkEccent G P`
  have hd_le_Q : ∀ i : Fin k, walkEccent G P ≤ (Q i).length := by
    intro i
    calc walkEccent G P
        = distToSet G x (walkVertSet P) := hx_dist.symm
      _ ≤ G.dist x (v i) := distToSet_le_of_mem (hv_supp i)
      _ ≤ (Q i).length := G.dist_le (Q i)
  -- Telescope Claim 2 across `m = 0, ..., k - 1`
  have htele : ∀ (m : ℕ) (hm : m < k),
      pos i₀ + 2 * m * walkEccent G P ≤ pos ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [i₀]
    | succ m ih =>
      intro hm
      have hm' : m < k := Nat.lt_of_succ_lt hm
      have hstep := hclaim2 m hm
      have hd1 := hd_le_Q ⟨m, hm'⟩
      have hd2 := hd_le_Q ⟨m + 1, hm⟩
      have hih := ih hm'
      have hmul : 2 * (m + 1) * walkEccent G P = 2 * m * walkEccent G P + 2 * walkEccent G P := by
        ring
      omega
  have hmid := htele (k - 1) (by omega)
  have hd0 := hd_le_Q i₀
  have hdk := hd_le_Q i_last
  have hcomb : (2 * k + 2) * walkEccent G P =
      2 * walkEccent G P + 2 * (k - 1) * walkEccent G P + 2 * walkEccent G P := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
    conv_lhs => rw [hk_eq]
    ring
  change pos i₀ + 2 * (k - 1) * walkEccent G P ≤ pos i_last at hmid
  omega

/-- For any longest path `P` in a finite $k$-vertex-connected graph `G` with `2 ≤ k`,
$\mathrm{ecc}_G(P) \le \frac{|P| + 2}{2k + 2}$. -/
theorem lemma_longestPath_eccent_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsVertexConnected k) (hk2 : 2 ≤ k) {p₁ p₂ : V} {P : G.Walk p₁ p₂}
    (hP : IsLongestPath G P) :
    (walkEccent G P : ℝ) ≤ (P.length + 2 : ℝ) / (2 * k + 2) := by
  have hnat : ((2 * k + 2) * walkEccent G P : ℝ) ≤ (P.length + 2 : ℝ) := by
    exact_mod_cast lemma_longestPath_eccent_le_nat hk hk2 hP
  have hden : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
  rw [le_div_iff₀ hden]
  linarith

end FanAndLongestPath

/-! ### 5. Main $k$-Connected Path Eccentricity Upper Bound ($k \ge 2$) -/

section KConnectedMain

variable {V : Type*}

/-- Natural-number form of the $k$-connected path eccentricity upper bound ($k \ge 2$):
`(3 * k + 2) * pathEccent G ≤ Nat.card V + k`. -/
theorem thm_kConnected_pathEccent_bound_nat [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsVertexConnected k) (hk2 : 2 ≤ k) :
    (3 * k + 2) * pathEccent G ≤ Nat.card V + k := by
  have := hk.nonempty
  obtain ⟨p₁, p₂, P, hP⟩ := exists_isLongestPath G
  have hPpath : P.IsPath := (isLongestPath_iff.mp hP).1
  have hprop := prop_eccent_le_of_isVertexConnected_nat hk (by omega) hPpath
  have hlem := lemma_longestPath_eccent_le_nat hk hk2 hP
  have hpe : (3 * k + 2) * pathEccent G ≤ (3 * k + 2) * walkEccent G P :=
    Nat.mul_le_mul_left _ (pathEccent_le_walkEccent hPpath)
  have hlin : (3 * k + 2) * walkEccent G P =
      k * walkEccent G P + (2 * k + 2) * walkEccent G P := by ring
  omega

/-- For every finite $k$-vertex-connected graph `G` of order $n$ with `2 ≤ k`,
$\mathrm{pe}(G) \le \frac{n + k}{3k + 2}$. -/
theorem thm_kConnected_pathEccent_bound [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsVertexConnected k) (hk2 : 2 ≤ k) :
    (pathEccent G : ℝ) ≤ (Nat.card V + k : ℝ) / (3 * k + 2) := by
  have hnat : ((3 * k + 2) * pathEccent G : ℝ) ≤ (Nat.card V + k : ℝ) := by
    exact_mod_cast thm_kConnected_pathEccent_bound_nat hk hk2
  have hden : (0 : ℝ) < 3 * (k : ℝ) + 2 := by positivity
  rw [le_div_iff₀ hden]
  linarith

end KConnectedMain

/-! ### 6. Dominating-Path Threshold ($k > (n - 4)/5$) and Counterexample at $k = 1$ -/

section DominatingPathCorollary

variable {V : Type*}

/-- Counterexample showing that $k \ge 2$ cannot be omitted from the $k > (n - 4)/5$ dominating-path
criterion: for $k = 1$ and $n = 7$, `subdividedClaw 2` is $1$-vertex-connected on $7$ vertices and
satisfies $1 > (7 - 4)/5$, yet has `pathEccent (subdividedClaw 2) = 2` and therefore admits no
$1$-dominating path. -/
theorem counterexample_cor_k_conn_dom_k_eq_one :
    (subdividedClaw 2).IsVertexConnected 1 ∧
      Nat.card (Option (Fin 3 × Fin 2)) = 7 ∧
      ((1 : ℕ) : ℝ) > (Nat.card (Option (Fin 3 × Fin 2)) - 4 : ℝ) / 5 ∧
      pathEccent (subdividedClaw 2) = 2 ∧
      ¬ ∃ (u v : Option (Fin 3 × Fin 2)) (P : (subdividedClaw 2).Walk u v),
          IsDominatingPath (subdividedClaw 2) 1 P := by
  have hpe : pathEccent (subdividedClaw 2) = 2 := pathEccent_subdividedClaw (by decide)
  refine ⟨isVertexConnected_one_subdividedClaw (by decide), natCard_subdividedClaw 2, ?_, hpe, ?_⟩
  · rw [natCard_subdividedClaw]
    norm_num
  · rw [exists_isDominatingPath_iff_pathEccent_le 1, hpe]
    omega

/-- Natural-number form of the repaired dominating-path corollary: if `G` is finite and
$k$-vertex-connected with `2 ≤ k` and `Nat.card V < 5 * k + 4`, then `pathEccent G ≤ 1` and `G`
admits a $1$-dominating path. -/
theorem cor_k_conn_dom_of_two_le_nat [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsVertexConnected k) (hk2 : 2 ≤ k) (hcard : Nat.card V < 5 * k + 4) :
    pathEccent G ≤ 1 ∧ ∃ (u v : V) (P : G.Walk u v), IsDominatingPath G 1 P := by
  have := hk.nonempty
  have hbound := thm_kConnected_pathEccent_bound_nat hk hk2
  have hpe : pathEccent G ≤ 1 := by
    by_contra! hgt
    have hge2 : (3 * k + 2) * 2 ≤ (3 * k + 2) * pathEccent G :=
      Nat.mul_le_mul_left _ hgt
    omega
  exact ⟨hpe, (exists_isDominatingPath_iff_pathEccent_le 1).mpr hpe⟩

/-- Sharp repaired dominating-path corollary: for every finite $k$-vertex-connected graph `G` on
$n$ vertices with `2 ≤ k` and $k > (n - 4)/5$, $\mathrm{pe}(G) \le 1$ and `G` admits a
$1$-dominating path. -/
theorem cor_k_conn_dom_of_two_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.IsVertexConnected k) (hk2 : 2 ≤ k) (hdom : (k : ℝ) > (Nat.card V - 4 : ℝ) / 5) :
    pathEccent G ≤ 1 ∧ ∃ (u v : V) (P : G.Walk u v), IsDominatingPath G 1 P := by
  have hcard_real : (Nat.card V : ℝ) < (5 * k + 4 : ℝ) := by linarith
  have hcard_nat : Nat.card V < 5 * k + 4 := by exact_mod_cast hcard_real
  exact cor_k_conn_dom_of_two_le_nat hk hk2 hcard_nat

/-- Companion sharp $k = 1$ dominating-path regime: every finite connected graph on at most $6$
vertices has `pathEccent G ≤ 1` and admits a $1$-dominating path (sharp by `subdividedClaw 2` on
$7$ vertices). -/
theorem cor_connected_dom_of_card_le_six [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : Nat.card V ≤ 6) :
    pathEccent G ≤ 1 ∧ ∃ (u v : V) (P : G.Walk u v), IsDominatingPath G 1 P := by
  have := hconn.nonempty
  have hbound := thm_connected_pathEccent_bound_nat hconn
  have hpe : pathEccent G ≤ 1 := by omega
  exact ⟨hpe, (exists_isDominatingPath_iff_pathEccent_le 1).mpr hpe⟩

end DominatingPathCorollary

end Papers.arxiv_2202_02599
