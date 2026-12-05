module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v1),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import Mathlib.Data.ENat.Lattice

/-!
# Non-Backtracking Leaf Walks and Montanari–Semerjian Message Passing

This module formalizes the bipartite non-backtracking walk distance to degree-1 leaves and the
Montanari–Semerjian minimal-size rearrangement message-passing algorithm from Appendix C of
Braunstein–Budzynski–Crotti–Ricci-Tersenghi (`arXiv:2207.00504v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2207_00504.LeafNBWalk`: alternating non-backtracking walk starting at a
  degree-1 variable leaf and ending at `(i, a)`.
* `Papers.arxiv_2207_00504.VarToLeafWalk`: alternating non-backtracking walk from `i` through
  factor `a` to a degree-1 variable leaf.
* `Papers.arxiv_2207_00504.VarLeafWalk`, `Papers.arxiv_2207_00504.leafDepth`: factor-step
  distance from degree-1 leaves.
* `Papers.arxiv_2207_00504.shortestNonBacktrackWeight`,
  `Papers.arxiv_2207_00504.shortestVarToLeafWeight`: minimum non-backtracking walk weights in
  `ℕ∞`.
* `Papers.arxiv_2207_00504.msRearrangeStep`, `Papers.arxiv_2207_00504.msRearrangeIter`,
  `Papers.arxiv_2207_00504.msRearrangeTotal`,
  `Papers.arxiv_2207_00504.msRearrangeIter_eq_shortestNonBacktrackWeight_of_le`:
  Montanari–Semerjian message-passing operator and exact finite-step convergence in at most
  `|E|` steps when every variable node has degree at most `2`.
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset

section NonBacktrackingWalks

variable {V F : Type*} [Fintype V] [Fintype F]

/-- If the infimum of a `ℕ`-valued family in `ℕ∞` equals `(n : ℕ∞)`, then some element achieves
the value `n`. -/
theorem eq_of_iInf_natCast_eq_coe {α : Sort*} {f : α → ℕ} {n : ℕ}
    (h : (⨅ x : α, (f x : ℕ∞)) = (n : ℕ∞)) : ∃ x : α, f x = n := by
  classical
  have hne : Nonempty α := by
    by_contra hempty
    have : IsEmpty α := not_nonempty_iff.mp hempty
    simp at h
  let S : Set ℕ := {k : ℕ | ∃ x : α, f x = k}
  have hSne : S.Nonempty := let ⟨x⟩ := hne; ⟨f x, x, rfl⟩
  obtain ⟨x, hx⟩ := Nat.sInf_mem hSne
  have hle : ((sInf S : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
    rw [← h]
    refine le_iInf fun y ↦ ?_
    exact_mod_cast Nat.sInf_le (s := S) ⟨y, rfl⟩
  have hge : (n : ℕ∞) ≤ ((sInf S : ℕ) : ℕ∞) := by
    rw [← h, ← hx]
    exact iInf_le (fun y : α ↦ (f y : ℕ∞)) x
  have heq : sInf S = n := Nat.cast_injective (le_antisymm hle hge)
  exact ⟨x, hx.trans heq⟩

private lemma enat_add_one_le_of_lt {a b : ℕ∞} (h : a < b) : a + 1 ≤ b := by
  cases a with
  | top => exact absurd h (not_lt_of_ge le_top)
  | coe m =>
    cases b with
    | top => exact le_top
    | coe n =>
      have hmn : m < n := Nat.cast_lt.mp h
      exact_mod_cast Nat.succ_le_of_lt hmn

private lemma one_add_finset_inf_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) :
    (1 : ℕ∞) + s.inf f = s.inf fun x ↦ 1 + f x := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf fun x hx ↦ add_le_add_right (Finset.inf_le hx) 1
  · by_cases htop : s.inf f = ⊤
    · rw [htop, add_top]
      exact le_top
    · obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [← hd]
      by_contra hlt
      rw [not_le] at hlt
      have hsucc : ∀ x ∈ s, (d : ℕ∞) + 1 ≤ f x := by
        intro x hx
        have hxlt : (1 : ℕ∞) + (d : ℕ∞) < 1 + f x := hlt.trans_le (Finset.inf_le hx)
        have hfx : (d : ℕ∞) < f x := by
          by_contra hle
          rw [not_lt] at hle
          have h1 : (1 : ℕ∞) + f x ≤ 1 + (d : ℕ∞) := add_le_add_right hle 1
          exact not_le.mpr hxlt h1
        exact enat_add_one_le_of_lt hfx
      have hle : (d : ℕ∞) + 1 ≤ s.inf f := Finset.le_inf hsucc
      rw [← hd] at hle
      have h1 : (d : ℕ∞) + 1 = ((d + 1 : ℕ) : ℕ∞) := by norm_cast
      rw [h1] at hle
      have : d + 1 ≤ d := Nat.cast_le.mp hle
      omega

private lemma enat_add_one_le_iff {a : ℕ∞} {n : ℕ} :
    1 + a ≤ (n + 1 : ℕ∞) ↔ a ≤ (n : ℕ∞) := by
  cases a with
  | top => simp
  | coe k =>
    have h1 : (1 : ℕ∞) + (k : ℕ∞) = ((1 + k : ℕ) : ℕ∞) := by norm_cast
    have h2 : ((n : ℕ∞) + 1) = ((n + 1 : ℕ) : ℕ∞) := by norm_cast
    rw [h1, h2, Nat.cast_le, Nat.cast_le]
    omega

/-- When variable `i` has degree `2` and is adjacent to `a`, erasing `a` from
`G.checkNeighbors i` leaves a unique other check neighbor `b`. -/
theorem erase_eq_singleton_of_vnDegree_eq_two [DecidableEq F]
    {G : TannerGraph V F} {i : V} {a : F} (hdeg : G.vnDegree i = 2) (hadj : G.adj i a) :
    ∃ b : F, b ≠ a ∧ G.adj i b ∧ (G.checkNeighbors i).erase a = {b} := by
  have hmem : a ∈ G.checkNeighbors i := (G.mem_checkNeighbors i a).mpr hadj
  have hcard : ((G.checkNeighbors i).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem hmem, ← G.vnDegree_def, hdeg]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
  have hbmem : b ∈ (G.checkNeighbors i).erase a := by
    rw [hb]; exact Finset.mem_singleton_self b
  obtain ⟨hbne, hbadj⟩ := Finset.mem_erase.mp hbmem
  exact ⟨b, hbne, (G.mem_checkNeighbors i b).mp hbadj, hb⟩

/-- Alternating non-backtracking walk in `G` starting at a degree-`1` variable leaf and ending
at the variable-to-factor pair `(i, a)`. -/
inductive LeafNBWalk (G : TannerGraph V F) : V → F → Type _
  | leaf {i : V} {a : F} (hleaf : G.vnDegree i = 1) (hadj : G.adj i a) : LeafNBWalk G i a
  | step {j i : V} {b a : F} (p : LeafNBWalk G j b)
      (hadjb : G.adj i b) (hadja : G.adj i a) (hneV : j ≠ i) (hneF : b ≠ a) :
      LeafNBWalk G i a

namespace LeafNBWalk

/-- Number of variable vertices visited along a `LeafNBWalk`. -/
def weight {G : TannerGraph V F} : ∀ {i : V} {a : F}, LeafNBWalk G i a → ℕ
  | _, _, .leaf _ _ => 1
  | _, _, .step p _ _ _ _ => p.weight + 1

/-- Every `LeafNBWalk` has weight at least `1`. -/
theorem weight_pos {G : TannerGraph V F} {i : V} {a : F} (p : LeafNBWalk G i a) :
    1 ≤ p.weight := by
  cases p <;> simp [weight]

/-- Every `LeafNBWalk G i a` ends at an edge `(i, a)` present in `G`. -/
theorem hadj {G : TannerGraph V F} {i : V} {a : F} : LeafNBWalk G i a → G.adj i a
  | .leaf _ hadj => hadj
  | .step _ _ hadja _ _ => hadja

/-- List of directed variable-to-check pairs `(v_r, c_r)` visited by `p` (from end to start). -/
def pairs {G : TannerGraph V F} : ∀ {i : V} {a : F}, LeafNBWalk G i a → List (V × F)
  | i, a, .leaf _ _ => [(i, a)]
  | i, a, .step p _ _ _ _ => (i, a) :: p.pairs

/-- The length of `p.pairs` equals `p.weight`. -/
theorem length_pairs {G : TannerGraph V F} {i : V} {a : F} (p : LeafNBWalk G i a) :
    p.pairs.length = p.weight := by
  induction p with
  | leaf _ _ => rfl
  | step _ _ _ _ _ ih => simp [pairs, weight, ih]

/-- Every pair in `p.pairs` is an edge of `G`. -/
theorem mem_pairs_edgeFinset {G : TannerGraph V F} {i : V} {a : F} (p : LeafNBWalk G i a) :
    ∀ e ∈ p.pairs, e ∈ G.edgeFinset := by
  induction p with
  | leaf _ hadj =>
    intro e he
    simp only [pairs, List.mem_singleton] at he
    subst he
    exact (G.mem_edgeFinset _).mpr hadj
  | step _ _ hadja _ _ ih =>
    intro e he
    simp only [pairs, List.mem_cons] at he
    rcases he with rfl | he'
    · exact (G.mem_edgeFinset _).mpr hadja
    · exact ih e he'

private lemma exists_takeAt {G : TannerGraph V F} :
    ∀ {j : V} {b : F} (p : LeafNBWalk G j b) {i : V} {a : F},
      p.pairs.Nodup → (i, a) ∈ p.pairs →
      ∃ q : LeafNBWalk G i a, q.pairs.Nodup ∧ q.weight ≤ p.weight
  | j, b, .leaf hleaf hadj, i, a, _, hmem => by
    simp only [pairs, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨.leaf hleaf hadj, by simp [pairs], le_rfl⟩
  | j, b, .step p hadjb hadja hneV hneF, i, a, hnodup, hmem => by
    simp only [pairs, List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem'
    · exact ⟨.step p hadjb hadja hneV hneF, hnodup, le_rfl⟩
    · have hpn : p.pairs.Nodup := (List.nodup_cons.mp hnodup).2
      obtain ⟨q, hqn, hqw⟩ := exists_takeAt p hpn hmem'
      exact ⟨q, hqn, Nat.le_succ_of_le hqw⟩

/-- Every `LeafNBWalk G i a` admits a shortcut without repeated directed edges. -/
theorem exists_nodup_le {G : TannerGraph V F} {i : V} {a : F} (p : LeafNBWalk G i a) :
    ∃ q : LeafNBWalk G i a, q.pairs.Nodup ∧ q.weight ≤ p.weight := by
  induction p with
  | leaf hleaf hadj => exact ⟨.leaf hleaf hadj, by simp [pairs], le_rfl⟩
  | @step j i b a p hadjb hadja hneV hneF ih =>
    obtain ⟨q', hq'n, hq'w⟩ := ih
    by_cases hmem : (i, a) ∈ q'.pairs
    · obtain ⟨q, hqn, hqw⟩ := exists_takeAt q' hq'n hmem
      exact ⟨q, hqn, hqw.trans (Nat.le_succ_of_le hq'w)⟩
    · exact ⟨.step q' hadjb hadja hneV hneF, List.nodup_cons.mpr ⟨hmem, hq'n⟩,
        Nat.succ_le_succ hq'w⟩

/-- A directed-edge-simple `LeafNBWalk` has weight at most `G.edgeFinset.card`. -/
theorem weight_le_card_edgeFinset_of_nodup {G : TannerGraph V F} {i : V} {a : F}
    {p : LeafNBWalk G i a} (hnodup : p.pairs.Nodup) :
    p.weight ≤ G.edgeFinset.card := by
  classical
  rw [← p.length_pairs, ← List.toFinset_card_of_nodup hnodup]
  exact Finset.card_le_card fun e he ↦ p.mem_pairs_edgeFinset e (List.mem_toFinset.mp he)

end LeafNBWalk

/-- Alternating non-backtracking walk starting at variable `i`, taking its first step through
factor `a`, and ending at a variable leaf of degree `1`. -/
inductive VarToLeafWalk (G : TannerGraph V F) : V → F → Type _
  | single {i j : V} {a : F} (hadji : G.adj i a) (hadjj : G.adj j a)
      (hne : i ≠ j) (hleaf : G.vnDegree j = 1) : VarToLeafWalk G i a
  | cons {i k : V} {a b : F} (hadji : G.adj i a) (hadjk : G.adj k a)
      (hneV : i ≠ k) (hneF : a ≠ b) (p : VarToLeafWalk G k b) : VarToLeafWalk G i a

namespace VarToLeafWalk

/-- Every `VarToLeafWalk G i a` begins with an edge `(i, a)` in `G`. -/
theorem hadj {G : TannerGraph V F} {i : V} {a : F} : VarToLeafWalk G i a → G.adj i a
  | .single hadji _ _ _ => hadji
  | .cons hadji _ _ _ _ => hadji

/-- Number of variable vertices visited along a `VarToLeafWalk` (including `i` and the leaf). -/
def weight {G : TannerGraph V F} : ∀ {i : V} {a : F}, VarToLeafWalk G i a → ℕ
  | _, _, .single _ _ _ _ => 2
  | _, _, .cons _ _ _ _ p => p.weight + 1

/-- Weight of a single-step `VarToLeafWalk` is `2`. -/
@[simp]
theorem weight_single {G : TannerGraph V F} {i j : V} {a : F}
    (hadji : G.adj i a) (hadjj : G.adj j a) (hne : i ≠ j) (hleaf : G.vnDegree j = 1) :
    (VarToLeafWalk.single hadji hadjj hne hleaf).weight = 2 := by rfl

/-- Weight of a `cons` step in `VarToLeafWalk` increases by `1`. -/
@[simp]
theorem weight_cons {G : TannerGraph V F} {i k : V} {a b : F}
    (hadji : G.adj i a) (hadjk : G.adj k a) (hneV : i ≠ k) (hneF : a ≠ b)
    (p : VarToLeafWalk G k b) :
    (VarToLeafWalk.cons hadji hadjk hneV hneF p).weight = p.weight + 1 := by rfl

/-- Every `VarToLeafWalk` visits at least `2` variable vertices. -/
theorem two_le_weight {G : TannerGraph V F} {i : V} {a : F} (p : VarToLeafWalk G i a) :
    2 ≤ p.weight := by
  induction p with
  | single _ _ _ _ => exact le_rfl
  | cons _ _ _ _ _ ih => simp; omega

/-- Set of variable vertices visited by a `VarToLeafWalk`. -/
def vars [DecidableEq V] {G : TannerGraph V F} :
    ∀ {i : V} {a : F}, VarToLeafWalk G i a → Finset V
  | i, _, .single (j := j) _ _ _ _ => {i, j}
  | i, _, .cons _ _ _ _ p => insert i p.vars

/-- Variable set of a single-step `VarToLeafWalk` is `{i, j}`. -/
@[simp]
theorem vars_single [DecidableEq V] {G : TannerGraph V F} {i j : V} {a : F}
    (hadji : G.adj i a) (hadjj : G.adj j a) (hne : i ≠ j) (hleaf : G.vnDegree j = 1) :
    (VarToLeafWalk.single hadji hadjj hne hleaf).vars = {i, j} := by rfl

/-- Variable set of a `cons` step in `VarToLeafWalk` inserts `i`. -/
@[simp]
theorem vars_cons [DecidableEq V] {G : TannerGraph V F} {i k : V} {a b : F}
    (hadji : G.adj i a) (hadjk : G.adj k a) (hneV : i ≠ k) (hneF : a ≠ b)
    (p : VarToLeafWalk G k b) :
    (VarToLeafWalk.cons hadji hadjk hneV hneF p).vars = insert i p.vars := by rfl

/-- Starting variable `i` always belongs to `p.vars`. -/
theorem mem_vars_self [DecidableEq V] {G : TannerGraph V F} {i : V} {a : F}
    (p : VarToLeafWalk G i a) : i ∈ p.vars := by
  cases p <;> simp

/-- The number of distinct variable vertices in `p.vars` is at most `p.weight`. -/
theorem card_vars_le_weight [DecidableEq V] {G : TannerGraph V F} {i : V} {a : F}
    (p : VarToLeafWalk G i a) : p.vars.card ≤ p.weight := by
  induction p with
  | single _ _ hne _ =>
    simp [Finset.card_pair hne]
  | cons _ _ _ _ p ih =>
    simp only [vars_cons, weight_cons]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)

/-- Convert a `VarToLeafWalk G i b` into a `LeafNBWalk G i a` of equal weight when `G.adj i a`
and `b ≠ a`. -/
def toLeafNBWalk {G : TannerGraph V F} :
    ∀ {i : V} {b a : F}, VarToLeafWalk G i b → G.adj i a → b ≠ a → LeafNBWalk G i a
  | _, _, _, .single hadji hadjj hne hleaf, hadja, hba =>
    .step (.leaf hleaf hadjj) hadji hadja hne.symm hba
  | _, _, _, .cons hadji hadjk hneV hneF p, hadja, hba =>
    .step (p.toLeafNBWalk hadjk hneF.symm) hadji hadja hneV.symm hba

/-- `toLeafNBWalk` preserves walk weight. -/
theorem weight_toLeafNBWalk {G : TannerGraph V F} {i : V} {b a : F}
    (p : VarToLeafWalk G i b) (hadja : G.adj i a) (hba : b ≠ a) :
    (p.toLeafNBWalk hadja hba).weight = p.weight := by
  induction p generalizing a with
  | single _ _ _ _ => rfl
  | cons _ _ _ _ _ ih => simp [toLeafNBWalk, LeafNBWalk.weight, ih]

end VarToLeafWalk

/-- Reverse a `LeafNBWalk G j b` into a `VarToLeafWalk G i b` of weight `p.weight + 1` when
`G.adj i b` and `i ≠ j`. -/
def leafNBWalkToVarToLeaf {G : TannerGraph V F} :
    ∀ {j : V} {b : F} (p : LeafNBWalk G j b) {i : V},
      G.adj i b → i ≠ j → {q : VarToLeafWalk G i b // q.weight = p.weight + 1}
  | _, _, .leaf hleaf hadjb, _, hadji, hne =>
    ⟨.single hadji hadjb hne hleaf, rfl⟩
  | _, _, .step p hadjc hadjb hneV hneF, _, hadji, hne => by
    obtain ⟨q, hqw⟩ := leafNBWalkToVarToLeaf p hadjc hneV.symm
    exact ⟨.cons hadji hadjb hne hneF.symm q,
      by simp [LeafNBWalk.weight, hqw]⟩

/-- Minimum weight over non-backtracking walks starting at a leaf and ending in `(i, a)`. -/
noncomputable def shortestNonBacktrackWeight (G : TannerGraph V F) (i : V) (a : F) : ℕ∞ :=
  ⨅ p : LeafNBWalk G i a, (p.weight : ℕ∞)

/-- Definitional unfolding of `shortestNonBacktrackWeight`. -/
theorem shortestNonBacktrackWeight_def (G : TannerGraph V F) (i : V) (a : F) :
    shortestNonBacktrackWeight G i a = ⨅ p : LeafNBWalk G i a, (p.weight : ℕ∞) := by rfl

/-- Minimum weight over non-backtracking walks from `i` through `a` to a degree-`1` leaf. -/
noncomputable def shortestVarToLeafWeight (G : TannerGraph V F) (i : V) (a : F) : ℕ∞ :=
  ⨅ p : VarToLeafWalk G i a, (p.weight : ℕ∞)

/-- Definitional unfolding of `shortestVarToLeafWeight`. -/
theorem shortestVarToLeafWeight_def (G : TannerGraph V F) (i : V) (a : F) :
    shortestVarToLeafWeight G i a = ⨅ p : VarToLeafWalk G i a, (p.weight : ℕ∞) := by rfl

/-- Every `LeafNBWalk G i a` bounds `shortestNonBacktrackWeight G i a` from above. -/
theorem shortestNonBacktrackWeight_le {G : TannerGraph V F} {i : V} {a : F}
    (p : LeafNBWalk G i a) : shortestNonBacktrackWeight G i a ≤ p.weight :=
  iInf_le (fun q : LeafNBWalk G i a ↦ (q.weight : ℕ∞)) p

/-- Every `VarToLeafWalk G i a` bounds `shortestVarToLeafWeight G i a` from above. -/
theorem shortestVarToLeafWeight_le {G : TannerGraph V F} {i : V} {a : F}
    (p : VarToLeafWalk G i a) : shortestVarToLeafWeight G i a ≤ p.weight :=
  iInf_le (fun q : VarToLeafWalk G i a ↦ (q.weight : ℕ∞)) p

/-- `1 ≤ shortestNonBacktrackWeight G i a`. -/
theorem one_le_shortestNonBacktrackWeight (G : TannerGraph V F) (i : V) (a : F) :
    1 ≤ shortestNonBacktrackWeight G i a :=
  le_iInf fun p ↦ by exact_mod_cast p.weight_pos

/-- `2 ≤ shortestVarToLeafWeight G i a`. -/
theorem two_le_shortestVarToLeafWeight (G : TannerGraph V F) (i : V) (a : F) :
    2 ≤ shortestVarToLeafWeight G i a :=
  le_iInf fun p ↦ by exact_mod_cast p.two_le_weight

/-- If `shortestNonBacktrackWeight G i a` is finite, it is at most `G.edgeFinset.card`. -/
theorem shortestNonBacktrackWeight_le_card_edgeFinset {G : TannerGraph V F} {i : V} {a : F}
    (hfin : shortestNonBacktrackWeight G i a ≠ ⊤) :
    shortestNonBacktrackWeight G i a ≤ G.edgeFinset.card := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
  obtain ⟨p, _⟩ := eq_of_iInf_natCast_eq_coe hn.symm
  obtain ⟨q, hqn, _⟩ := p.exists_nodup_le
  refine (shortestNonBacktrackWeight_le q).trans ?_
  exact_mod_cast q.weight_le_card_edgeFinset_of_nodup hqn

/-- On a degree-`1` leaf `i` adjacent to `a`, `shortestNonBacktrackWeight G i a = 1`. -/
theorem shortestNonBacktrackWeight_eq_one_of_vnDegree_eq_one {G : TannerGraph V F} {i : V} {a : F}
    (hleaf : G.vnDegree i = 1) (hadj : G.adj i a) :
    shortestNonBacktrackWeight G i a = 1 :=
  le_antisymm (shortestNonBacktrackWeight_le (.leaf hleaf hadj))
    (one_le_shortestNonBacktrackWeight G i a)

/-- When `i` has degree `2` with neighbors `{a, b}`,
`shortestNonBacktrackWeight G i a = shortestVarToLeafWeight G i b`. -/
theorem shortestNonBacktrackWeight_eq_shortestVarToLeafWeight
    {G : TannerGraph V F} {i : V} {a b : F}
    (hdeg : G.vnDegree i = 2) (hadja : G.adj i a) (hadjb : G.adj i b) (hne : b ≠ a) :
    shortestNonBacktrackWeight G i a = shortestVarToLeafWeight G i b := by
  classical
  have herase : (G.checkNeighbors i).erase a = {b} := by
    obtain ⟨b', _, _, hb'eq⟩ := erase_eq_singleton_of_vnDegree_eq_two hdeg hadja
    have hmem : b ∈ (G.checkNeighbors i).erase a :=
      Finset.mem_erase.mpr ⟨hne, (G.mem_checkNeighbors i b).mpr hadjb⟩
    rw [hb'eq, Finset.mem_singleton] at hmem
    subst hmem
    exact hb'eq
  refine le_antisymm ?_ ?_
  · refine le_iInf fun q ↦ ?_
    calc
      shortestNonBacktrackWeight G i a
          ≤ ((q.toLeafNBWalk hadja hne).weight : ℕ∞) := shortestNonBacktrackWeight_le _
      _ = q.weight := by rw [q.weight_toLeafNBWalk]
  · refine le_iInf fun p ↦ ?_
    cases p with
    | leaf hleaf _ => exact absurd hleaf (by omega)
    | @step j _ b' _ p' hadjb' _ hneV hneF =>
      have hb'mem : b' ∈ (G.checkNeighbors i).erase a :=
        Finset.mem_erase.mpr ⟨hneF, (G.mem_checkNeighbors i b').mpr hadjb'⟩
      rw [herase, Finset.mem_singleton] at hb'mem
      subst hb'mem
      obtain ⟨q, hqw⟩ := leafNBWalkToVarToLeaf p' hadjb' hneV.symm
      refine (shortestVarToLeafWeight_le q).trans ?_
      simp [LeafNBWalk.weight, hqw]

/-- Variable-to-variable walk in `G` starting at a degree-`1` leaf and ending at `v`, counting
the number of factor-node steps (`0` for a degree-`1` leaf). -/
inductive VarLeafWalk (G : TannerGraph V F) : V → Type _
  | leaf {v : V} (hleaf : G.vnDegree v = 1) : VarLeafWalk G v
  | step {u v : V} (p : VarLeafWalk G u) (c : F)
      (hadju : G.adj u c) (hadjv : G.adj v c) : VarLeafWalk G v

namespace VarLeafWalk

/-- Number of factor-node transitions along a `VarLeafWalk` (`0` at a leaf). -/
def len {G : TannerGraph V F} : ∀ {v : V}, VarLeafWalk G v → ℕ
  | _, .leaf _ => 0
  | _, .step p _ _ _ => p.len + 1

/-- Length of a leaf `VarLeafWalk` is `0`. -/
@[simp]
theorem len_leaf {G : TannerGraph V F} {v : V} (hleaf : G.vnDegree v = 1) :
    (VarLeafWalk.leaf hleaf).len = 0 := by rfl

/-- Length of a `step` in `VarLeafWalk` increases by `1`. -/
@[simp]
theorem len_step {G : TannerGraph V F} {u v : V} (p : VarLeafWalk G u) (c : F)
    (hadju : G.adj u c) (hadjv : G.adj v c) :
    (VarLeafWalk.step p c hadju hadjv).len = p.len + 1 := by rfl

end VarLeafWalk

/-- Depth of variable `v` in `G`: minimum factor-step distance from a degree-`1` leaf to `v`
(`0` on leaves, `⊤` if no leaf reaches `v`). -/
noncomputable def leafDepth (G : TannerGraph V F) (v : V) : ℕ∞ :=
  ⨅ p : VarLeafWalk G v, (p.len : ℕ∞)

/-- Definitional unfolding of `leafDepth`. -/
theorem leafDepth_def (G : TannerGraph V F) (v : V) :
    leafDepth G v = ⨅ p : VarLeafWalk G v, (p.len : ℕ∞) := by rfl

/-- Every `VarLeafWalk G v` bounds `leafDepth G v` from above. -/
theorem leafDepth_le {G : TannerGraph V F} {v : V} (p : VarLeafWalk G v) :
    leafDepth G v ≤ p.len :=
  iInf_le (fun q : VarLeafWalk G v ↦ (q.len : ℕ∞)) p

/-- `leafDepth G v = 0` iff `v` is a degree-`1` leaf. -/
theorem leafDepth_eq_zero_iff (G : TannerGraph V F) (v : V) :
    leafDepth G v = 0 ↔ G.vnDegree v = 1 := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := eq_of_iInf_natCast_eq_coe h
    cases p with
    | leaf hleaf => exact hleaf
    | step _ _ _ _ => simp at hp
  · intro hleaf
    exact le_antisymm (by simpa using leafDepth_le (.leaf hleaf)) bot_le

/-- Sharing a check node `c` increases `leafDepth` by at most `1`. -/
theorem leafDepth_le_add_one {G : TannerGraph V F} {u v : V} {c : F}
    (hadju : G.adj u c) (hadjv : G.adj v c) :
    leafDepth G v ≤ leafDepth G u + 1 := by
  by_cases htop : leafDepth G u = ⊤
  · simp [htop]
  · obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp htop
    obtain ⟨p, hp⟩ := eq_of_iInf_natCast_eq_coe hd.symm
    have hlen : ((VarLeafWalk.step p c hadju hadjv).len : ℕ∞) = (d : ℕ∞) + 1 := by
      simp [hp]
    rw [← hd]
    exact (leafDepth_le (.step p c hadju hadjv)).trans hlen.le

/-- Any `VarToLeafWalk G x a` contains a neighbor `y ≠ x` of `a` with `leafDepth G y + 2` at most
the walk weight. -/
theorem exists_tail_leafDepth_of_varToLeafWalk {G : TannerGraph V F} :
    ∀ {x : V} {a : F} (p : VarToLeafWalk G x a),
      ∃ y : V, G.adj y a ∧ x ≠ y ∧ leafDepth G y + 2 ≤ p.weight
  | _, _, .single _ hadjj hne hleaf =>
    ⟨_, hadjj, hne, by
      have hz : leafDepth G _ = 0 := (leafDepth_eq_zero_iff G _).mpr hleaf
      simp [hz, VarToLeafWalk.weight]⟩
  | _, _, .cons _ hadjk hneV _ q => by
    obtain ⟨z, hadjz, _, hz⟩ := exists_tail_leafDepth_of_varToLeafWalk q
    have hle : leafDepth G _ ≤ leafDepth G z + 1 := leafDepth_le_add_one hadjz q.hadj
    refine ⟨_, hadjk, hneV, ?_⟩
    simp only [VarToLeafWalk.weight]
    have h1 : leafDepth G _ + 2 ≤ (leafDepth G z + 1) + 2 := add_le_add hle le_rfl
    have h2 : (leafDepth G z + 1) + 2 = (leafDepth G z + 2) + 1 := by ac_rfl
    have h3 : (leafDepth G z + 2) + 1 ≤ (q.weight : ℕ∞) + 1 := add_le_add hz le_rfl
    have h4 : (q.weight : ℕ∞) + 1 = ((q.weight + 1 : ℕ) : ℕ∞) := by norm_cast
    exact (h1.trans (h2 ▸ h3)).trans h4.le

private lemma shortestNonBacktrackWeight_eq_rec [DecidableEq V] [DecidableEq F]
    {G : TannerGraph V F} (hdeg : ∀ v : V, G.vnDegree v ≤ 2)
    {i : V} {a : F} (hadj : G.adj i a) :
    shortestNonBacktrackWeight G i a =
      1 + ∑ b ∈ (G.checkNeighbors i).erase a,
        ((G.vnNeighbors b).erase i).inf (fun j ↦ shortestNonBacktrackWeight G j b) := by
  have h1le : 1 ≤ G.vnDegree i := by
    rw [G.vnDegree_def]
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨a, (G.mem_checkNeighbors i a).mpr hadj⟩)
  have hle2 : G.vnDegree i ≤ 2 := hdeg i
  rcases Nat.eq_or_lt_of_le hle2 with hd2 | hdlt
  · obtain ⟨b, hbne, hbadj, herase⟩ := erase_eq_singleton_of_vnDegree_eq_two hd2 hadj
    rw [herase, Finset.sum_singleton, one_add_finset_inf_eq]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf fun j hj ↦ ?_
      obtain ⟨hjne, hjadj⟩ := Finset.mem_erase.mp hj
      have hjadj' : G.adj j b := (G.mem_vnNeighbors b j).mp hjadj
      cases hjw : shortestNonBacktrackWeight G j b with
      | top => simp
      | coe n =>
        have hjw' : (⨅ q : LeafNBWalk G j b, (q.weight : ℕ∞)) = (n : ℕ∞) := by
          rw [← shortestNonBacktrackWeight_def]
          exact_mod_cast hjw
        obtain ⟨p, hp⟩ := eq_of_iInf_natCast_eq_coe hjw'
        refine (shortestNonBacktrackWeight_le (.step p hbadj hadj hjne hbne)).trans ?_
        simp [LeafNBWalk.weight, hp, add_comm]
    · refine le_iInf fun p ↦ ?_
      cases p with
      | leaf hleaf _ => exact absurd hleaf (by omega)
      | @step j _ b' _ p' hadjb' _ hneV hneF =>
        have hb'mem : b' ∈ (G.checkNeighbors i).erase a :=
          Finset.mem_erase.mpr ⟨hneF, (G.mem_checkNeighbors i b').mpr hadjb'⟩
        rw [herase, Finset.mem_singleton] at hb'mem
        subst hb'mem
        have hjmem : j ∈ (G.vnNeighbors b').erase i :=
          Finset.mem_erase.mpr ⟨hneV, (G.mem_vnNeighbors b' j).mpr p'.hadj⟩
        refine (Finset.inf_le hjmem).trans ?_
        have hle := add_le_add_right (shortestNonBacktrackWeight_le p') 1
        simpa [LeafNBWalk.weight, add_comm] using hle
  · have hd1 : G.vnDegree i = 1 := by omega
    have herase : (G.checkNeighbors i).erase a = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem ((G.mem_checkNeighbors i a).mpr hadj),
        ← G.vnDegree_def, hd1]
    rw [herase, Finset.sum_empty, add_zero]
    exact shortestNonBacktrackWeight_eq_one_of_vnDegree_eq_one hd1 hadj

/-- Single Montanari–Semerjian minimal-size rearrangement message-passing update on `(i, a)`. -/
noncomputable def msRearrangeStep [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (h : V → F → ℕ∞) (i : V) (a : F) : ℕ∞ :=
  1 + ∑ b ∈ (G.checkNeighbors i).erase a, ((G.vnNeighbors b).erase i).inf fun j ↦ h j b

/-- Definitional unfolding of `msRearrangeStep`. -/
theorem msRearrangeStep_def [DecidableEq V] [DecidableEq F] (G : TannerGraph V F) :
    msRearrangeStep G = fun h i a ↦
      1 + ∑ b ∈ (G.checkNeighbors i).erase a, ((G.vnNeighbors b).erase i).inf fun j ↦ h j b := by
  rfl

/-- Pointwise evaluation of `msRearrangeStep`. -/
@[simp, grind =]
theorem msRearrangeStep_apply [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (h : V → F → ℕ∞) (i : V) (a : F) :
    msRearrangeStep G h i a =
      1 + ∑ b ∈ (G.checkNeighbors i).erase a, ((G.vnNeighbors b).erase i).inf fun j ↦ h j b := by
  rfl

/-- `t`-step Montanari–Semerjian message-passing iterate initialized at `⊤`. -/
noncomputable def msRearrangeIter [DecidableEq V] [DecidableEq F] (G : TannerGraph V F) :
    ℕ → V → F → ℕ∞
  | 0 => fun _ _ ↦ ⊤
  | t + 1 => msRearrangeStep G (msRearrangeIter G t)

/-- Base step `msRearrangeIter G 0 i a = ⊤`. -/
@[simp]
theorem msRearrangeIter_zero [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (i : V) (a : F) :
    msRearrangeIter G 0 i a = ⊤ := by rfl

/-- Recursive step `msRearrangeIter G (t + 1) i a = msRearrangeStep G (msRearrangeIter G t) i a`. -/
@[simp]
theorem msRearrangeIter_succ [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (t : ℕ) (i : V) (a : F) :
    msRearrangeIter G (t + 1) i a = msRearrangeStep G (msRearrangeIter G t) i a := by rfl

/-- Total variable-node rearrangement bound `msRearrangeTotal G h i`. -/
noncomputable def msRearrangeTotal [DecidableEq V] (G : TannerGraph V F)
    (h : V → F → ℕ∞) (i : V) : ℕ∞ :=
  1 + ∑ b ∈ G.checkNeighbors i, ((G.vnNeighbors b).erase i).inf fun j ↦ h j b

/-- Definitional unfolding of `msRearrangeTotal`. -/
theorem msRearrangeTotal_def [DecidableEq V] (G : TannerGraph V F) :
    msRearrangeTotal G = fun h i ↦
      1 + ∑ b ∈ G.checkNeighbors i, ((G.vnNeighbors b).erase i).inf fun j ↦ h j b := by rfl

/-- Pointwise evaluation of `msRearrangeTotal`. -/
@[simp, grind =]
theorem msRearrangeTotal_apply [DecidableEq V] (G : TannerGraph V F)
    (h : V → F → ℕ∞) (i : V) :
    msRearrangeTotal G h i =
      1 + ∑ b ∈ G.checkNeighbors i, ((G.vnNeighbors b).erase i).inf fun j ↦ h j b := by rfl

private lemma msRearrangeStep_mono [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    {h₁ h₂ : V → F → ℕ∞} (hle : ∀ j b, h₁ j b ≤ h₂ j b) (i : V) (a : F) :
    msRearrangeStep G h₁ i a ≤ msRearrangeStep G h₂ i a := by
  simp only [msRearrangeStep_apply]
  refine add_le_add_right (Finset.sum_le_sum fun b _ ↦ ?_) 1
  exact Finset.le_inf fun j hj ↦ (Finset.inf_le hj).trans (hle j b)

/-- The iterates `msRearrangeIter G t` are antitone (non-increasing) in `t`. -/
theorem msRearrangeIter_antitone [DecidableEq V] [DecidableEq F] (G : TannerGraph V F) :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → ∀ i a, msRearrangeIter G t₂ i a ≤ msRearrangeIter G t₁ i a := by
  have hstep : ∀ t i a, msRearrangeIter G (t + 1) i a ≤ msRearrangeIter G t i a := by
    intro t
    induction t with
    | zero => intro i a; exact le_top
    | succ t ih => intro i a; exact msRearrangeStep_mono G ih i a
  intro t₁ t₂ hle i a
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact (hstep _ i a).trans ih

private lemma msRearrangeIter_exact [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) :
    ∀ (t : ℕ) (i : V) (a : F), G.adj i a →
      (shortestNonBacktrackWeight G i a ≤ t →
        msRearrangeIter G t i a = shortestNonBacktrackWeight G i a) ∧
      ((t : ℕ∞) < shortestNonBacktrackWeight G i a → msRearrangeIter G t i a = ⊤)
  | 0, i, a, _ => ⟨
      fun hle ↦ absurd (one_le_shortestNonBacktrackWeight G i a |>.trans hle) (by decide),
      fun _ ↦ rfl⟩
  | t + 1, i, a, hadj => by
    have ih := msRearrangeIter_exact G hdeg t
    have h1le : 1 ≤ G.vnDegree i := by
      rw [G.vnDegree_def]
      exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨a, (G.mem_checkNeighbors i a).mpr hadj⟩)
    have hle2 : G.vnDegree i ≤ 2 := hdeg i
    rcases Nat.eq_or_lt_of_le hle2 with hd2 | hdlt
    · obtain ⟨b, _, _, herase⟩ := erase_eq_singleton_of_vnDegree_eq_two hd2 hadj
      have hw : shortestNonBacktrackWeight G i a =
          1 + ((G.vnNeighbors b).erase i).inf (fun j ↦ shortestNonBacktrackWeight G j b) := by
        rw [shortestNonBacktrackWeight_eq_rec hdeg hadj, herase, Finset.sum_singleton]
      have hiter : msRearrangeIter G (t + 1) i a =
          1 + ((G.vnNeighbors b).erase i).inf (fun j ↦ msRearrangeIter G t j b) := by
        simp [msRearrangeIter_succ, msRearrangeStep_apply, herase]
      constructor
      · intro hle
        rw [hw] at hle ⊢
        rw [hiter]
        congr 1
        refine le_antisymm ?_ ?_
        · have ht_inf : ((G.vnNeighbors b).erase i).inf
              (fun j ↦ shortestNonBacktrackWeight G j b) ≤ t := by
            have hle' : 1 + ((G.vnNeighbors b).erase i).inf
                (fun j ↦ shortestNonBacktrackWeight G j b) ≤ ((t + 1 : ℕ) : ℕ∞) := by
              simpa using hle
            exact enat_add_one_le_iff.mp hle'
          by_cases htop : ((G.vnNeighbors b).erase i).inf
              (fun j ↦ shortestNonBacktrackWeight G j b) = ⊤
          · simp [htop] at ht_inf
          · obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp htop
            have hne_s : ((G.vnNeighbors b).erase i).Nonempty := by
              by_contra hne
              rw [Finset.not_nonempty_iff_eq_empty] at hne
              rw [hne, Finset.inf_empty] at hd
              exact WithTop.coe_ne_top hd
            obtain ⟨j₀, hj₀, hj₀eq⟩ := Finset.exists_mem_eq_inf ((G.vnNeighbors b).erase i) hne_s
              (fun j ↦ shortestNonBacktrackWeight G j b)
            have hj₀adj : G.adj j₀ b := (G.mem_vnNeighbors b j₀).mp (Finset.mem_erase.mp hj₀).2
            have hj₀le : shortestNonBacktrackWeight G j₀ b ≤ t := hj₀eq.symm.le.trans ht_inf
            have hiter_j₀ : msRearrangeIter G t j₀ b = shortestNonBacktrackWeight G j₀ b :=
              (ih j₀ b hj₀adj).1 hj₀le
            refine (Finset.inf_le hj₀).trans ?_
            rw [hiter_j₀, hj₀eq]
        · refine Finset.le_inf fun j hj ↦ ?_
          have hjadj : G.adj j b := (G.mem_vnNeighbors b j).mp (Finset.mem_erase.mp hj).2
          rcases le_or_gt (shortestNonBacktrackWeight G j b) t with hjle | hjlt
          · rw [(ih j b hjadj).1 hjle]
            exact Finset.inf_le hj
          · rw [(ih j b hjadj).2 hjlt]
            exact le_top
      · intro hlt
        rw [hiter]
        have hinf : ((G.vnNeighbors b).erase i).inf (fun j ↦ msRearrangeIter G t j b) = ⊤ := by
          rw [Finset.inf_eq_top_iff]
          intro j hj
          have hjadj : G.adj j b := (G.mem_vnNeighbors b j).mp (Finset.mem_erase.mp hj).2
          have hjt : (t : ℕ∞) < shortestNonBacktrackWeight G j b := by
            have hlt' : ((t + 1 : ℕ) : ℕ∞) < shortestNonBacktrackWeight G i a := by simpa using hlt
            have hle_j : shortestNonBacktrackWeight G i a ≤
                1 + shortestNonBacktrackWeight G j b := by
              rw [hw]
              exact add_le_add_right (Finset.inf_le hj) 1
            have h1 : ((t + 1 : ℕ) : ℕ∞) < 1 + shortestNonBacktrackWeight G j b :=
              hlt'.trans_le hle_j
            cases hjw : shortestNonBacktrackWeight G j b with
            | top => simp
            | coe k =>
              rw [hjw] at h1
              have h1' : ((t + 1 : ℕ) : ℕ∞) < ((1 + k : ℕ) : ℕ∞) := by
                simpa [add_comm] using h1
              have : t < k := by
                have := Nat.cast_lt (α := ℕ∞).mp h1'
                omega
              exact_mod_cast this
          exact (ih j b hjadj).2 hjt
        rw [hinf, add_top]
    · have hd1 : G.vnDegree i = 1 := by omega
      have hW : shortestNonBacktrackWeight G i a = 1 :=
        shortestNonBacktrackWeight_eq_one_of_vnDegree_eq_one hd1 hadj
      have herase : (G.checkNeighbors i).erase a = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_erase_of_mem ((G.mem_checkNeighbors i a).mpr hadj),
          ← G.vnDegree_def, hd1]
      constructor
      · intro _
        rw [hW]
        simp [msRearrangeIter_succ, msRearrangeStep_apply, herase]
      · intro hlt
        rw [hW] at hlt
        have hlt' : ((t + 1 : ℕ) : ℕ∞) < (1 : ℕ∞) := by simp at hlt
        have : t + 1 < 1 := by exact_mod_cast hlt'
        omega

/-- At time `t`, if `shortestNonBacktrackWeight G i a ≤ t`, then
`msRearrangeIter G t i a = shortestNonBacktrackWeight G i a`. -/
theorem msRearrangeIter_eq_of_le [DecidableEq V] [DecidableEq F] {G : TannerGraph V F}
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) {t : ℕ} {i : V} {a : F} (hadj : G.adj i a)
    (hle : shortestNonBacktrackWeight G i a ≤ t) :
    msRearrangeIter G t i a = shortestNonBacktrackWeight G i a :=
  (msRearrangeIter_exact G hdeg t i a hadj).1 hle

/-- At time `t`, if `t < shortestNonBacktrackWeight G i a`, then `msRearrangeIter G t i a = ⊤`. -/
theorem msRearrangeIter_eq_top_of_lt [DecidableEq V] [DecidableEq F] {G : TannerGraph V F}
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) {t : ℕ} {i : V} {a : F} (hadj : G.adj i a)
    (hlt : (t : ℕ∞) < shortestNonBacktrackWeight G i a) :
    msRearrangeIter G t i a = ⊤ :=
  (msRearrangeIter_exact G hdeg t i a hadj).2 hlt

/-- Finite-step convergence: for any `t ≥ G.edgeFinset.card` and every edge `(i, a)`, the
Montanari–Semerjian message `msRearrangeIter G t i a` equals
`shortestNonBacktrackWeight G i a`. -/
theorem msRearrangeIter_eq_shortestNonBacktrackWeight_of_le [DecidableEq V] [DecidableEq F]
    {G : TannerGraph V F} (hdeg : ∀ v : V, G.vnDegree v ≤ 2)
    {t : ℕ} (ht : G.edgeFinset.card ≤ t) {i : V} {a : F} (hadj : G.adj i a) :
    msRearrangeIter G t i a = shortestNonBacktrackWeight G i a := by
  by_cases htop : shortestNonBacktrackWeight G i a = ⊤
  · rw [htop]
    exact msRearrangeIter_eq_top_of_lt hdeg hadj (by rw [htop]; exact ENat.natCast_lt_top t)
  · have hle : shortestNonBacktrackWeight G i a ≤ t :=
      (shortestNonBacktrackWeight_le_card_edgeFinset htop).trans (by exact_mod_cast ht)
    exact msRearrangeIter_eq_of_le hdeg hadj hle

/-- At convergence (`t ≥ |E|`), for a degree-`2` variable `i` with check neighbors `{a, b}`,
`msRearrangeTotal G (msRearrangeIter G t) i` is at most
`shortestVarToLeafWeight G i a + shortestVarToLeafWeight G i b`. -/
theorem msRearrangeTotal_converged_le_of_vnDegree_eq_two [DecidableEq V] [DecidableEq F]
    {G : TannerGraph V F} (hdeg : ∀ v : V, G.vnDegree v ≤ 2)
    {t : ℕ} (ht : G.edgeFinset.card ≤ t) {i : V} {a b : F}
    (hdegi : G.vnDegree i = 2) (hadja : G.adj i a) (hadjb : G.adj i b) (hne : a ≠ b) :
    msRearrangeTotal G (msRearrangeIter G t) i ≤
      shortestVarToLeafWeight G i a + shortestVarToLeafWeight G i b := by
  have hpair : G.checkNeighbors i = {a, b} := by
    obtain ⟨b', _, _, hb'eq⟩ := erase_eq_singleton_of_vnDegree_eq_two hdegi hadja
    have hbmem : b ∈ (G.checkNeighbors i).erase a :=
      Finset.mem_erase.mpr ⟨hne.symm, (G.mem_checkNeighbors i b).mpr hadjb⟩
    rw [hb'eq, Finset.mem_singleton] at hbmem
    subst hbmem
    rw [← Finset.insert_erase ((G.mem_checkNeighbors i a).mpr hadja), hb'eq]
  have hcongr : ∀ c ∈ G.checkNeighbors i,
      ((G.vnNeighbors c).erase i).inf (fun j ↦ msRearrangeIter G t j c) =
        ((G.vnNeighbors c).erase i).inf (fun j ↦ shortestNonBacktrackWeight G j c) := by
    intro c _
    refine Finset.inf_congr rfl fun j hj ↦ ?_
    have hjadj : G.adj j c := (G.mem_vnNeighbors c j).mp (Finset.mem_erase.mp hj).2
    exact msRearrangeIter_eq_shortestNonBacktrackWeight_of_le hdeg ht hjadj
  rw [msRearrangeTotal_apply, Finset.sum_congr rfl hcongr, hpair, Finset.sum_pair hne]
  have ha_rec := shortestNonBacktrackWeight_eq_rec hdeg hadjb
  have hb_rec := shortestNonBacktrackWeight_eq_rec hdeg hadja
  have her_b : (G.checkNeighbors i).erase b = {a} := by
    rw [hpair, Finset.pair_comm, Finset.erase_insert (Finset.mem_singleton.not.mpr hne.symm)]
  have her_a : (G.checkNeighbors i).erase a = {b} := by
    rw [hpair, Finset.erase_insert (Finset.mem_singleton.not.mpr hne)]
  rw [her_b, Finset.sum_singleton] at ha_rec
  rw [her_a, Finset.sum_singleton] at hb_rec
  rw [shortestNonBacktrackWeight_eq_shortestVarToLeafWeight hdegi hadjb hadja hne] at ha_rec
  rw [shortestNonBacktrackWeight_eq_shortestVarToLeafWeight hdegi hadja hadjb hne.symm] at hb_rec
  have h1a : 1 + ((G.vnNeighbors a).erase i).inf (fun j ↦ shortestNonBacktrackWeight G j a) =
      shortestVarToLeafWeight G i a := ha_rec.symm
  have h1b : 1 + ((G.vnNeighbors b).erase i).inf (fun j ↦ shortestNonBacktrackWeight G j b) =
      shortestVarToLeafWeight G i b := hb_rec.symm
  let Sa := ((G.vnNeighbors a).erase i).inf (fun j ↦ shortestNonBacktrackWeight G j a)
  let Sb := ((G.vnNeighbors b).erase i).inf (fun j ↦ shortestNonBacktrackWeight G j b)
  change 1 + (Sa + Sb) ≤ shortestVarToLeafWeight G i a + shortestVarToLeafWeight G i b
  rw [← h1a, ← h1b]
  have hle : 1 + (Sa + Sb) ≤ (1 + Sa) + (1 + Sb) := by
    cases Sa with
    | top => simp
    | coe sa =>
      cases Sb with
      | top => simp
      | coe sb => norm_cast; omega
  exact hle

end NonBacktrackingWalks

end Papers.arxiv_2207_00504
