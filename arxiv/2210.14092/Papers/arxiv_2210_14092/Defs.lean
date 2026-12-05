module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kavya. R. Nair, M. S. Sunitha, "Operations
   on Fuzzy Incidence Graphs and Strong Incidence Domination", arXiv:2210.14092v1,
   https://arxiv.org/abs/2210.14092v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Foundations of Fuzzy Incidence Graphs, Incidence Strength, and Strong Pairs

Core structure and incidence-strength foundations for fuzzy incidence graphs (`FIG`), support sets,
active graphs, effective pairs, complete fuzzy incidence graphs (`CFIG`), incidence connectivity
$\eta'^{\infty}$, $\alpha$/$\beta$/$\delta$-pairs, and strong fuzzy incidence graphs (`SFIG`), built
directly on Mathlib's `SimpleGraph` and `SimpleGraph.Dart`.

## Main declarations

- **Fuzzy incidence graphs and supports**: `Papers.arxiv_2210_14092.FuzzyIncidenceGraph`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.epsStar`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.rhoStar`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.etaStar`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.activeGraph`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsTrivialFIG`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsEffectivePair`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.HasEffectivePairs`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsCompleteFIG`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsConnectedFIG`.
- **Incidence paths and strength**:
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.stepMinEta`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.walkMinEta`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.walkIncStrength`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.etaPrimeInfty`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsAlphaStrong`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsBetaStrong`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsDeltaPair`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsStrongPair`,
  `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsSFIG`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.14092v1`), Section 2
(Preliminaries): `FuzzyIncidenceGraph`, `epsStar`, `rhoStar`, `etaStar`, `activeGraph`,
`IsTrivialFIG`, `IsEffectivePair`, `HasEffectivePairs`, `IsCompleteFIG`, `IsConnectedFIG`,
`walkMinEta`, `etaPrimeInfty`, `IsAlphaStrong`, `IsBetaStrong`, `IsDeltaPair`, `IsStrongPair`,
`IsSFIG`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_14092

open SimpleGraph

/-! ### 1. Fuzzy Incidence Graphs and Basic Bounds -/

/-- A fuzzy incidence graph on vertex type `V`, consisting of an underlying simple graph, a set of
directed incidence pairs (`graph.Dart`), and `[0, 1]`-valued membership functions `eps`, `rho`,
and `eta` on vertices, unordered edges, and directed incidence pairs. -/
@[ext]
structure FuzzyIncidenceGraph (V : Type*) where
  /-- Underlying simple graph of vertices and unordered edges. -/
  graph : SimpleGraph V
  /-- Set of directed incidence pairs present in the incidence graph. -/
  pairMem : Set graph.Dart
  /-- Vertex membership function taking values in `[0, 1]`. -/
  eps : V → ℝ
  /-- Edge membership function taking values in `[0, 1]`. -/
  rho : Sym2 V → ℝ
  /-- Directed incidence pair membership function taking values in `[0, 1]`. -/
  eta : graph.Dart → ℝ
  /-- Nonnegativity of vertex membership values. -/
  eps_nonneg : ∀ v, 0 ≤ eps v
  /-- Upper bound `1` on vertex membership values. -/
  eps_le_one : ∀ v, eps v ≤ 1
  /-- Nonnegativity of edge membership values. -/
  rho_nonneg : ∀ e, 0 ≤ rho e
  /-- Edge membership vanishes outside the underlying graph edge set. -/
  rho_eq_zero_of_notMem : ∀ e, e ∉ graph.edgeSet → rho e = 0
  /-- Edge membership is bounded above by the minimum of endpoint vertex memberships. -/
  rho_le : ∀ u v, rho s(u, v) ≤ min (eps u) (eps v)
  /-- Nonnegativity of directed incidence pair membership values. -/
  eta_nonneg : ∀ d, 0 ≤ eta d
  /-- Incidence pair membership vanishes outside `pairMem`. -/
  eta_eq_zero_of_notMem : ∀ d, d ∉ pairMem → eta d = 0
  /-- Incidence pair membership is bounded by the incident vertex and edge memberships. -/
  eta_le : ∀ d, eta d ≤ min (eps d.fst) (rho d.edge)

namespace FuzzyIncidenceGraph

section BasicBounds

variable {V : Type*} (X : FuzzyIncidenceGraph V)

lemma rho_le_eps_left (u v : V) : X.rho s(u, v) ≤ X.eps u :=
  (X.rho_le u v).trans (min_le_left _ _)

lemma rho_le_eps_right (u v : V) : X.rho s(u, v) ≤ X.eps v :=
  (X.rho_le u v).trans (min_le_right _ _)

lemma rho_le_one (e : Sym2 V) : X.rho e ≤ 1 := by
  induction e with | h u v =>
  exact (X.rho_le_eps_left u v).trans (X.eps_le_one u)

lemma eta_le_eps_fst (d : X.graph.Dart) : X.eta d ≤ X.eps d.fst :=
  (X.eta_le d).trans (min_le_left _ _)

lemma eta_le_rho (d : X.graph.Dart) : X.eta d ≤ X.rho d.edge :=
  (X.eta_le d).trans (min_le_right _ _)

lemma eta_le_eps_snd (d : X.graph.Dart) : X.eta d ≤ X.eps d.snd := by
  have h : X.rho d.edge ≤ X.eps d.snd := by
    rw [Dart.edge]
    exact X.rho_le_eps_right d.fst d.snd
  exact (X.eta_le_rho d).trans h

lemma eta_le_one (d : X.graph.Dart) : X.eta d ≤ 1 :=
  (X.eta_le_eps_fst d).trans (X.eps_le_one d.fst)

lemma mem_pairMem_of_eta_pos {d : X.graph.Dart} (h : 0 < X.eta d) : d ∈ X.pairMem := by
  by_contra hnot
  have h0 := X.eta_eq_zero_of_notMem d hnot
  exact h.ne' h0

lemma mem_edgeSet_of_rho_pos {e : Sym2 V} (h : 0 < X.rho e) : e ∈ X.graph.edgeSet := by
  by_contra hnot
  have h0 := X.rho_eq_zero_of_notMem e hnot
  exact h.ne' h0

lemma eps_pos_of_eta_pos {d : X.graph.Dart} (h : 0 < X.eta d) : 0 < X.eps d.fst :=
  lt_of_lt_of_le h (X.eta_le_eps_fst d)

lemma eps_snd_pos_of_eta_pos {d : X.graph.Dart} (h : 0 < X.eta d) : 0 < X.eps d.snd :=
  lt_of_lt_of_le h (X.eta_le_eps_snd d)

lemma rho_pos_of_eta_pos {d : X.graph.Dart} (h : 0 < X.eta d) : 0 < X.rho d.edge :=
  lt_of_lt_of_le h (X.eta_le_rho d)

lemma eps_pos_of_rho_pos {u v : V} (h : 0 < X.rho s(u, v)) : 0 < X.eps u :=
  lt_of_lt_of_le h (X.rho_le_eps_left u v)

end BasicBounds

/-! ### 2. Supports, Active Graph, and Structural Properties -/

section Supports

variable {V : Type*} (X : FuzzyIncidenceGraph V)

/-- Support set $\varepsilon^* = \{v \in V \mid 0 < \varepsilon(v)\}$ of vertices with positive
membership. -/
def epsStar : Set V := {v | 0 < X.eps v}

/-- Support set $\rho^* = \{e \in E \mid 0 < \rho(e)\}$ of edges with positive membership. -/
def rhoStar : Set (Sym2 V) := {e ∈ X.graph.edgeSet | 0 < X.rho e}

/-- Support set $\eta^* = \{d \in I \mid 0 < \eta(d)\}$ of incidence pairs with positive
membership. -/
def etaStar : Set X.graph.Dart := {d ∈ X.pairMem | 0 < X.eta d}

@[simp, grind =]
lemma mem_epsStar (v : V) : v ∈ X.epsStar ↔ 0 < X.eps v := Iff.rfl

@[simp, grind =]
lemma mem_rhoStar (e : Sym2 V) : e ∈ X.rhoStar ↔ 0 < X.rho e :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨X.mem_edgeSet_of_rho_pos h, h⟩⟩

@[simp, grind =]
lemma mem_etaStar (d : X.graph.Dart) : d ∈ X.etaStar ↔ 0 < X.eta d :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨X.mem_pairMem_of_eta_pos h, h⟩⟩

lemma rhoStar_subset_edgeSet : X.rhoStar ⊆ X.graph.edgeSet := fun _ h ↦ h.1

lemma etaStar_subset_pairMem : X.etaStar ⊆ X.pairMem := fun _ h ↦ h.1

/-- The active simple graph of a fuzzy incidence graph: two vertices `u` and `v` are adjacent iff
they are adjacent in `X.graph` and both directed pairs `(u, uv)` and `(v, uv)` lie in `X.etaStar`.
-/
def activeGraph : SimpleGraph V where
  Adj u v :=
    ∃ h : X.graph.Adj u v,
      (⟨(u, v), h⟩ : X.graph.Dart) ∈ X.etaStar ∧
      (⟨(v, u), h.symm⟩ : X.graph.Dart) ∈ X.etaStar
  symm.symm _ _ := fun ⟨h, h1, h2⟩ ↦ ⟨h.symm, h2, h1⟩
  loopless.irrefl _ := fun ⟨h, _, _⟩ ↦ X.graph.loopless.irrefl _ h

lemma activeGraph_le : X.activeGraph ≤ X.graph := fun _ _ ⟨h, _, _⟩ ↦ h

lemma activeGraph_adj_def (u v : V) :
    X.activeGraph.Adj u v ↔
      ∃ h : X.graph.Adj u v,
        (⟨(u, v), h⟩ : X.graph.Dart) ∈ X.etaStar ∧
        (⟨(v, u), h.symm⟩ : X.graph.Dart) ∈ X.etaStar := Iff.rfl

@[simp, grind =]
lemma activeGraph_adj (u v : V) :
    X.activeGraph.Adj u v ↔
      ∃ h : X.graph.Adj u v,
        0 < X.eta ⟨(u, v), h⟩ ∧ 0 < X.eta ⟨(v, u), h.symm⟩ := by
  simp [activeGraph_adj_def]

lemma eps_pos_of_activeGraph_adj {u v : V} (h : X.activeGraph.Adj u v) : 0 < X.eps u := by
  obtain ⟨huv, h1, _⟩ := (X.activeGraph_adj u v).mp h
  exact X.eps_pos_of_eta_pos h1

lemma rho_pos_of_activeGraph_adj {u v : V} (h : X.activeGraph.Adj u v) :
    0 < X.rho s(u, v) := by
  obtain ⟨huv, h1, _⟩ := (X.activeGraph_adj u v).mp h
  exact X.rho_pos_of_eta_pos h1

/-- A fuzzy incidence graph is **trivial** if its vertex support `epsStar` has cardinality `1`. -/
noncomputable def IsTrivialFIG : Prop := X.epsStar.ncard = 1

lemma isTrivialFIG_iff : X.IsTrivialFIG ↔ X.epsStar.ncard = 1 := Iff.rfl

/-- A directed incidence pair `d` is **effective** if `d ∈ X.pairMem` and
$\eta(d) = \min(\varepsilon(d.\mathrm{fst}), \rho(d.\mathrm{edge}))$. -/
def IsEffectivePair (d : X.graph.Dart) : Prop :=
  d ∈ X.pairMem ∧ X.eta d = min (X.eps d.fst) (X.rho d.edge)

lemma isEffectivePair_iff (d : X.graph.Dart) :
    X.IsEffectivePair d ↔ d ∈ X.pairMem ∧ X.eta d = min (X.eps d.fst) (X.rho d.edge) := Iff.rfl

/-- A fuzzy incidence graph **has effective pairs** if every pair in `X.pairMem` is effective. -/
def HasEffectivePairs : Prop := ∀ d ∈ X.pairMem, X.IsEffectivePair d

lemma hasEffectivePairs_iff : X.HasEffectivePairs ↔ ∀ d ∈ X.pairMem, X.IsEffectivePair d :=
  Iff.rfl

/-- A fuzzy incidence graph is **complete** (`CFIG`) if its underlying graph is complete, all darts
belong to `pairMem`, every edge weight equals $\min(\varepsilon(u), \varepsilon(v))$, and every
pair is effective. -/
def IsCompleteFIG : Prop :=
  X.graph = ⊤ ∧ X.pairMem = Set.univ ∧
    (∀ u v, u ≠ v → X.rho s(u, v) = min (X.eps u) (X.eps v)) ∧
    ∀ d : X.graph.Dart, X.eta d = min (X.eps d.fst) (X.rho d.edge)

lemma isCompleteFIG_iff :
    X.IsCompleteFIG ↔
      X.graph = ⊤ ∧ X.pairMem = Set.univ ∧
        (∀ u v, u ≠ v → X.rho s(u, v) = min (X.eps u) (X.eps v)) ∧
        ∀ d : X.graph.Dart, X.eta d = min (X.eps d.fst) (X.rho d.edge) := Iff.rfl

lemma IsCompleteFIG.hasEffectivePairs {X : FuzzyIncidenceGraph V} (hX : X.IsCompleteFIG) :
    X.HasEffectivePairs := fun d hd ↦ ⟨hd, hX.2.2.2 d⟩

lemma IsCompleteFIG.adj {X : FuzzyIncidenceGraph V} (hX : X.IsCompleteFIG) {u v : V}
    (huv : u ≠ v) : X.graph.Adj u v := by
  rw [hX.1]
  exact huv

lemma IsCompleteFIG.eta_eq_min {X : FuzzyIncidenceGraph V} (hX : X.IsCompleteFIG)
    (d : X.graph.Dart) : X.eta d = min (X.eps d.fst) (X.rho d.edge) :=
  hX.2.2.2 d

lemma IsCompleteFIG.rho_eq_min {X : FuzzyIncidenceGraph V} (hX : X.IsCompleteFIG)
    (u v : V) (huv : u ≠ v) : X.rho s(u, v) = min (X.eps u) (X.eps v) :=
  hX.2.2.1 u v huv

/-- A fuzzy incidence graph is **connected** if its active graph is connected. -/
def IsConnectedFIG : Prop := X.activeGraph.Connected

lemma isConnectedFIG_iff : X.IsConnectedFIG ↔ X.activeGraph.Connected := Iff.rfl

end Supports

/-! ### 3. Incidence Paths, `ICONN`, Strong Pairs, and SFIG -/

section IncidencePaths

variable {V : Type*} (X : FuzzyIncidenceGraph V)

/-- Minimum of the two directed pair membership values on a single edge step `h : X.graph.Adj u v`.
-/
def stepMinEta {u v : V} (h : X.graph.Adj u v) : ℝ :=
  min (X.eta ⟨(u, v), h⟩) (X.eta ⟨(v, u), h.symm⟩)

lemma stepMinEta_def {u v : V} (h : X.graph.Adj u v) :
    X.stepMinEta h = min (X.eta ⟨(u, v), h⟩) (X.eta ⟨(v, u), h.symm⟩) := rfl

lemma stepMinEta_symm {u v : V} (h : X.graph.Adj u v) :
    X.stepMinEta h.symm = X.stepMinEta h := by
  simp [stepMinEta_def, min_comm]

lemma stepMinEta_nonneg {u v : V} (h : X.graph.Adj u v) : 0 ≤ X.stepMinEta h :=
  le_min (X.eta_nonneg _) (X.eta_nonneg _)

lemma stepMinEta_le_one {u v : V} (h : X.graph.Adj u v) : X.stepMinEta h ≤ 1 :=
  (min_le_left _ _).trans (X.eta_le_one _)

lemma stepMinEta_le_left {u v : V} (h : X.graph.Adj u v) :
    X.stepMinEta h ≤ X.eta ⟨(u, v), h⟩ :=
  min_le_left _ _

lemma stepMinEta_le_right {u v : V} (h : X.graph.Adj u v) :
    X.stepMinEta h ≤ X.eta ⟨(v, u), h.symm⟩ :=
  min_le_right _ _

/-- Minimum incidence pair weight along a walk `w` in `X.graph` (taking `1` on the trivial walk).
-/
def walkMinEta : ∀ {u v : V}, X.graph.Walk u v → ℝ
  | _, _, .nil => 1
  | _, _, .cons h rest => min (X.stepMinEta h) (walkMinEta rest)

@[simp]
lemma walkMinEta_nil (u : V) : X.walkMinEta (.nil : X.graph.Walk u u) = 1 := rfl

@[simp]
lemma walkMinEta_cons {u v w : V} (h : X.graph.Adj u v) (rest : X.graph.Walk v w) :
    X.walkMinEta (.cons h rest) = min (X.stepMinEta h) (X.walkMinEta rest) := rfl

lemma walkMinEta_nonneg {u v : V} (w : X.graph.Walk u v) : 0 ≤ X.walkMinEta w := by
  induction w with
  | nil => exact zero_le_one
  | cons h rest ih => exact le_min (X.stepMinEta_nonneg h) ih

lemma walkMinEta_le_one {u v : V} (w : X.graph.Walk u v) : X.walkMinEta w ≤ 1 := by
  induction w with
  | nil => exact le_rfl
  | cons h rest ih => exact (min_le_left _ _).trans (X.stepMinEta_le_one h)

lemma walkMinEta_append {u v w : V} (p : X.graph.Walk u v) (q : X.graph.Walk v w) :
    X.walkMinEta (p.append q) = min (X.walkMinEta p) (X.walkMinEta q) := by
  induction p with
  | nil => simp [walkMinEta_le_one]
  | cons h rest ih => simp [ih, min_assoc]

lemma walkMinEta_reverse {u v : V} (w : X.graph.Walk u v) :
    X.walkMinEta w.reverse = X.walkMinEta w := by
  induction w with
  | nil => rfl
  | cons h rest ih =>
    calc
      X.walkMinEta (Walk.cons h rest).reverse
          = min (X.walkMinEta rest.reverse) (min (X.stepMinEta h.symm) 1) := by
        rw [Walk.reverse_cons, walkMinEta_append, walkMinEta_cons, walkMinEta_nil]
      _ = min (X.walkMinEta rest) (X.stepMinEta h) := by
        rw [ih, min_eq_left (X.stepMinEta_le_one h.symm), stepMinEta_symm]
      _ = X.walkMinEta (Walk.cons h rest) := by rw [min_comm, walkMinEta_cons]

lemma walkMinEta_le_of_mem_darts {u v : V} {w : X.graph.Walk u v} {d : X.graph.Dart}
    (hd : d ∈ w.darts) : X.walkMinEta w ≤ X.eta d := by
  induction w with
  | nil => simp at hd
  | cons h rest ih =>
    simp only [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact (min_le_left _ _).trans (X.stepMinEta_le_left h)
    · exact (min_le_right _ _).trans (ih hd)

lemma walkMinEta_le_symm_of_mem_darts {u v : V} {w : X.graph.Walk u v} {d : X.graph.Dart}
    (hd : d ∈ w.darts) : X.walkMinEta w ≤ X.eta d.symm := by
  induction w with
  | nil => simp at hd
  | cons h rest ih =>
    simp only [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact (min_le_left _ _).trans (X.stepMinEta_le_right h)
    · exact (min_le_right _ _).trans (ih hd)

lemma walkMinEta_le_stepMinEta_of_mem_darts {u v a b : V} {w : X.graph.Walk u v}
    (h : X.graph.Adj a b) (hd : (⟨(a, b), h⟩ : X.graph.Dart) ∈ w.darts) :
    X.walkMinEta w ≤ X.stepMinEta h :=
  le_min (X.walkMinEta_le_of_mem_darts hd) (X.walkMinEta_le_symm_of_mem_darts hd)

lemma walkMinEta_le_of_darts_subset {u v u' v' : V} {w : X.graph.Walk u v}
    {w' : X.graph.Walk u' v'} (hsub : w'.darts ⊆ w.darts) :
    X.walkMinEta w ≤ X.walkMinEta w' := by
  induction w' with
  | nil => exact X.walkMinEta_le_one w
  | cons h rest ih =>
    refine le_min ?_ (ih fun d hd ↦ hsub (List.mem_cons_of_mem _ hd))
    exact X.walkMinEta_le_stepMinEta_of_mem_darts h (hsub (List.mem_cons_self ..))

lemma exists_mem_darts_eta_eq_walkMinEta {u v : V} {w : X.graph.Walk u v} (hw : ¬ w.Nil) :
    ∃ d ∈ w.darts, X.walkMinEta w = X.eta d ∨ X.walkMinEta w = X.eta d.symm := by
  induction w with
  | nil => exact (hw .nil).elim
  | @cons a b c h rest ih =>
    cases rest with
    | nil =>
      refine ⟨⟨(a, b), h⟩, List.mem_cons_self .., ?_⟩
      rw [walkMinEta_cons, walkMinEta_nil, min_eq_left (X.stepMinEta_le_one h), stepMinEta_def]
      exact min_choice (X.eta ⟨(a, b), h⟩) (X.eta ⟨(b, a), h.symm⟩)
    | cons h' rest' =>
      obtain ⟨d, hd, hdeq⟩ := ih Walk.not_nil_cons
      rcases min_choice (X.stepMinEta h) (X.walkMinEta (.cons h' rest')) with hm | hm
      · refine ⟨⟨(a, b), h⟩, List.mem_cons_self .., ?_⟩
        rw [walkMinEta_cons, hm]
        exact min_choice (X.eta ⟨(a, b), h⟩) (X.eta ⟨(b, a), h.symm⟩)
      · refine ⟨d, List.mem_cons_of_mem _ hd, ?_⟩
        rwa [walkMinEta_cons, hm]

lemma walkMinEta_pos_of_active {u v : V} (w : X.activeGraph.Walk u v) :
    0 < X.walkMinEta (w.map (SimpleGraph.Hom.ofLE X.activeGraph_le)) := by
  induction w with
  | nil => simp
  | @cons a b c h rest ih =>
    obtain ⟨hab, h1, h2⟩ := (X.activeGraph_adj a b).mp h
    rw [Walk.map_cons, walkMinEta_cons]
    exact lt_min (lt_min h1 h2) ih

/-- Incidence strength of an incidence path from `d.fst` to `d.edge` obtained by concatenating
`p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd` with the opposite dart `d.symm`. -/
def walkIncStrength (d : X.graph.Dart)
    (p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd) : ℝ :=
  min
    (X.walkMinEta
      (p.map (SimpleGraph.Hom.ofLE ((SimpleGraph.deleteEdges_le _).trans X.activeGraph_le))))
    (X.eta d.symm)

lemma walkIncStrength_def (d : X.graph.Dart)
    (p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd) :
    X.walkIncStrength d p =
      min
        (X.walkMinEta
          (p.map (SimpleGraph.Hom.ofLE ((SimpleGraph.deleteEdges_le _).trans X.activeGraph_le))))
        (X.eta d.symm) := rfl

lemma walkIncStrength_nonneg (d : X.graph.Dart)
    (p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd) : 0 ≤ X.walkIncStrength d p :=
  le_min (X.walkMinEta_nonneg _) (X.eta_nonneg _)

lemma walkIncStrength_le_one (d : X.graph.Dart)
    (p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd) : X.walkIncStrength d p ≤ 1 :=
  (min_le_left _ _).trans (X.walkMinEta_le_one _)

lemma walkIncStrength_le_walkMinEta (d : X.graph.Dart)
    (p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd) :
    X.walkIncStrength d p ≤
      X.walkMinEta
        (p.map (SimpleGraph.Hom.ofLE ((SimpleGraph.deleteEdges_le _).trans X.activeGraph_le))) :=
  min_le_left _ _

lemma walkIncStrength_le_eta_symm (d : X.graph.Dart)
    (p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd) :
    X.walkIncStrength d p ≤ X.eta d.symm :=
  min_le_right _ _

/-- The deleted-pair maximum incidence connectivity $\eta'^{\infty}(x, xy)$: the supremum of
incidence strengths of all incidence paths from `d.fst` to `d.edge` in the graph obtained by
removing the directed pair `d`. -/
noncomputable def etaPrimeInfty (d : X.graph.Dart) : ℝ :=
  sSup
    (insert 0
      {r | ∃ p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd,
        p.IsPath ∧ 0 < X.eta d.symm ∧ r = X.walkIncStrength d p})

private lemma etaPrimeInftySet_nonempty (d : X.graph.Dart) :
    (insert 0
      {r | ∃ p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd,
        p.IsPath ∧ 0 < X.eta d.symm ∧ r = X.walkIncStrength d p}).Nonempty :=
  ⟨0, Set.mem_insert 0 _⟩

private lemma etaPrimeInftySet_bddAbove (d : X.graph.Dart) :
    BddAbove
      (insert 0
        {r | ∃ p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd,
          p.IsPath ∧ 0 < X.eta d.symm ∧ r = X.walkIncStrength d p}) := by
  refine ⟨1, fun r hr ↦ ?_⟩
  rcases hr with rfl | ⟨p, _, _, rfl⟩
  · exact zero_le_one
  · exact X.walkIncStrength_le_one d p

lemma etaPrimeInfty_nonneg (d : X.graph.Dart) : 0 ≤ X.etaPrimeInfty d :=
  le_csSup (X.etaPrimeInftySet_bddAbove d) (Set.mem_insert 0 _)

lemma etaPrimeInfty_le_one (d : X.graph.Dart) : X.etaPrimeInfty d ≤ 1 := by
  refine csSup_le (X.etaPrimeInftySet_nonempty d) fun r hr ↦ ?_
  rcases hr with rfl | ⟨p, _, _, rfl⟩
  · exact zero_le_one
  · exact X.walkIncStrength_le_one d p

lemma walkIncStrength_le_etaPrimeInfty {d : X.graph.Dart}
    {p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd}
    (hp : p.IsPath) (hη : 0 < X.eta d.symm) :
    X.walkIncStrength d p ≤ X.etaPrimeInfty d :=
  le_csSup (X.etaPrimeInftySet_bddAbove d) (Set.mem_insert_of_mem 0 ⟨p, hp, hη, rfl⟩)

lemma etaPrimeInfty_le_iff {d : X.graph.Dart} {r : ℝ} (hr : 0 ≤ r) :
    X.etaPrimeInfty d ≤ r ↔
      ∀ p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd,
        p.IsPath → 0 < X.eta d.symm → X.walkIncStrength d p ≤ r := by
  refine ⟨fun h p hp hη ↦ (X.walkIncStrength_le_etaPrimeInfty hp hη).trans h, fun h ↦ ?_⟩
  refine csSup_le (X.etaPrimeInftySet_nonempty d) fun x hx ↦ ?_
  rcases hx with rfl | ⟨p, hp, hη, rfl⟩
  · exact hr
  · exact h p hp hη

lemma lt_etaPrimeInfty_iff {d : X.graph.Dart} {r : ℝ} (hr : 0 ≤ r) :
    r < X.etaPrimeInfty d ↔
      ∃ p : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd,
        p.IsPath ∧ 0 < X.eta d.symm ∧ r < X.walkIncStrength d p := by
  refine ⟨fun h ↦ ?_,
    fun ⟨p, hp, hη, hlt⟩ ↦ lt_of_lt_of_le hlt (X.walkIncStrength_le_etaPrimeInfty hp hη)⟩
  obtain ⟨x, hx, hrx⟩ := (lt_csSup_iff (X.etaPrimeInftySet_bddAbove d)
    (X.etaPrimeInftySet_nonempty d)).mp h
  rcases hx with rfl | ⟨p, hp, hη, rfl⟩
  · exact absurd hrx (not_lt_of_ge hr)
  · exact ⟨p, hp, hη, hrx⟩

lemma walkIncStrength_walk_le_etaPrimeInfty {d : X.graph.Dart}
    (w : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd) :
    X.walkIncStrength d w ≤ X.etaPrimeInfty d := by
  classical
  by_cases hη : 0 < X.eta d.symm
  · let f := SimpleGraph.Hom.ofLE (G₁ := X.activeGraph.deleteEdges {d.edge})
      ((SimpleGraph.deleteEdges_le _).trans X.activeGraph_le)
    have hsub : ((w.toPath : (X.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd).map f).darts ⊆
        (w.map f).darts := by
      intro q hq
      simp only [Walk.darts_map, List.mem_map] at hq ⊢
      obtain ⟨q₀, hq₀, rfl⟩ := hq
      exact ⟨q₀, w.darts_toPath_subset_darts hq₀, rfl⟩
    have hle : X.walkIncStrength d w ≤ X.walkIncStrength d (w.toPath : _) :=
      min_le_min_right _ (X.walkMinEta_le_of_darts_subset hsub)
    exact hle.trans (X.walkIncStrength_le_etaPrimeInfty w.toPath.isPath hη)
  · have h0 : X.eta d.symm = 0 := le_antisymm (not_lt.mp hη) (X.eta_nonneg _)
    calc
      X.walkIncStrength d w ≤ X.eta d.symm := X.walkIncStrength_le_eta_symm d w
      _ = 0 := h0
      _ ≤ X.etaPrimeInfty d := X.etaPrimeInfty_nonneg d

/-- A directed pair `d` is **$\alpha$-strong** if $\eta'^{\infty}(d) < \eta(d)$. -/
def IsAlphaStrong (d : X.graph.Dart) : Prop := X.etaPrimeInfty d < X.eta d

/-- A directed pair `d` is **$\beta$-strong** if $\eta(d) = \eta'^{\infty}(d)$. -/
def IsBetaStrong (d : X.graph.Dart) : Prop := X.eta d = X.etaPrimeInfty d

/-- A directed pair `d` is a **$\delta$-pair** if $\eta(d) < \eta'^{\infty}(d)$. -/
def IsDeltaPair (d : X.graph.Dart) : Prop := X.eta d < X.etaPrimeInfty d

/-- A directed pair `d` is **strong** if it is either $\alpha$-strong or $\beta$-strong. -/
def IsStrongPair (d : X.graph.Dart) : Prop := X.IsAlphaStrong d ∨ X.IsBetaStrong d

lemma isAlphaStrong_iff (d : X.graph.Dart) :
    X.IsAlphaStrong d ↔ X.etaPrimeInfty d < X.eta d := Iff.rfl

lemma isBetaStrong_iff (d : X.graph.Dart) :
    X.IsBetaStrong d ↔ X.eta d = X.etaPrimeInfty d := Iff.rfl

lemma isDeltaPair_iff (d : X.graph.Dart) :
    X.IsDeltaPair d ↔ X.eta d < X.etaPrimeInfty d := Iff.rfl

lemma isStrongPair_iff (d : X.graph.Dart) :
    X.IsStrongPair d ↔ X.IsAlphaStrong d ∨ X.IsBetaStrong d := Iff.rfl

@[simp]
lemma isStrongPair_iff_etaPrimeInfty_le (d : X.graph.Dart) :
    X.IsStrongPair d ↔ X.etaPrimeInfty d ≤ X.eta d := by
  simp only [isStrongPair_iff, isAlphaStrong_iff, isBetaStrong_iff, le_iff_lt_or_eq, eq_comm]

lemma isStrongPair_iff_not_isDeltaPair (d : X.graph.Dart) :
    X.IsStrongPair d ↔ ¬ X.IsDeltaPair d := by
  rw [isStrongPair_iff_etaPrimeInfty_le, isDeltaPair_iff, not_lt]

lemma IsAlphaStrong.isStrongPair {X : FuzzyIncidenceGraph V} {d : X.graph.Dart}
    (h : X.IsAlphaStrong d) : X.IsStrongPair d := Or.inl h

lemma IsBetaStrong.isStrongPair {X : FuzzyIncidenceGraph V} {d : X.graph.Dart}
    (h : X.IsBetaStrong d) : X.IsStrongPair d := Or.inr h

/-- A fuzzy incidence graph is a **strong fuzzy incidence graph** (`SFIG`) if every incidence pair
in its positive support `etaStar` is strong. -/
def IsSFIG : Prop := ∀ d ∈ X.etaStar, X.IsStrongPair d

lemma isSFIG_iff : X.IsSFIG ↔ ∀ d ∈ X.etaStar, X.IsStrongPair d := Iff.rfl

end IncidencePaths

end FuzzyIncidenceGraph

end Papers.arxiv_2210_14092
