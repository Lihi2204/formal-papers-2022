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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2210_14092.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Weak Fuzzy Incidence Cycles, SFIG Characterization, and Sufficient Conditions

Characterization of strong fuzzy incidence graphs (`SFIG`) via weak fuzzy incidence cycles (`WFIC`),
the 5-cycle example of a `WFIC` that is not a fuzzy incidence cycle (`FIC`) because its underlying
fuzzy graph is not a fuzzy cycle (`FC`), equal incident weights implying `SFIG`, and effective pairs
implying strong pairs.

## Main declarations

- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.cycleDartSet`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsWFIC`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsFC`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsFIC`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.fuzzyIncidenceGraph_isSFIG_iff_forall_isWFIC`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.example3FIG`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.example3Cycle`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.example3_isWFIC_and_not_isFC`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.isSFIG_of_forall_incident_eta_eq`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsEffectivePair.isStrongPair`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.HasEffectivePairs.isSFIG`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsCompleteFIG.isSFIG`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.14092v1`), Sections 2, 3,
and 4:
- `\label{1}` (Remark) and `\label{2}` (Definition): `FuzzyIncidenceGraph.IsWFIC`,
  `FuzzyIncidenceGraph.IsFC`, `FuzzyIncidenceGraph.IsFIC`.
- `\label{3}` (Example, Fig. 1): `FuzzyIncidenceGraph.example3FIG`,
  `FuzzyIncidenceGraph.example3Cycle`, `FuzzyIncidenceGraph.example3_isWFIC_and_not_isFC`.
- `\label{4}` (Theorem): `FuzzyIncidenceGraph.fuzzyIncidenceGraph_isSFIG_iff_forall_isWFIC`.
- `\label{9}` (Proposition): `FuzzyIncidenceGraph.isSFIG_of_forall_incident_eta_eq`.
- `\label{22}` (Theorem): `FuzzyIncidenceGraph.IsEffectivePair.isStrongPair`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_14092

open SimpleGraph

namespace FuzzyIncidenceGraph

section CyclesAndStrongConditions

variable {V : Type*} (X : FuzzyIncidenceGraph V)

/-- Set of directed incidence pairs belonging to an active-graph closed walk `c` (including both
orientations of every edge traversed by `c`). -/
def cycleDartSet {v : V} (c : X.activeGraph.Walk v v) : Set X.graph.Dart :=
  {d | ∃ q ∈ (c.map (SimpleGraph.Hom.ofLE X.activeGraph_le)).darts, d = q ∨ d = q.symm}

lemma mem_cycleDartSet {v : V} (c : X.activeGraph.Walk v v) (d : X.graph.Dart) :
    d ∈ X.cycleDartSet c ↔
      ∃ q ∈ (c.map (SimpleGraph.Hom.ofLE X.activeGraph_le)).darts, d = q ∨ d = q.symm := Iff.rfl

lemma symm_mem_cycleDartSet_iff {v : V} (c : X.activeGraph.Walk v v) (d : X.graph.Dart) :
    d.symm ∈ X.cycleDartSet c ↔ d ∈ X.cycleDartSet c := by
  simp only [mem_cycleDartSet]
  constructor <;> rintro ⟨q, hq, h | h⟩ <;> refine ⟨q, hq, ?_⟩
  · exact Or.inr (by simpa using congrArg Dart.symm h)
  · exact Or.inl (by simpa using congrArg Dart.symm h)
  · exact Or.inr (by simp [h])
  · exact Or.inl (by simp [h])

lemma cycleDartSet_reverse {v : V} (c : X.activeGraph.Walk v v) :
    X.cycleDartSet c.reverse = X.cycleDartSet c := by
  have hrev : ∀ q : X.graph.Dart,
      q ∈ (c.reverse.map (SimpleGraph.Hom.ofLE X.activeGraph_le)).darts ↔
        q.symm ∈ (c.map (SimpleGraph.Hom.ofLE X.activeGraph_le)).darts := by
    intro q
    rw [← Walk.reverse_map, Walk.mem_darts_reverse]
  ext d
  simp only [mem_cycleDartSet, hrev]
  constructor
  · rintro ⟨q, hq, h | h⟩
    · exact ⟨q.symm, hq, Or.inr (by simp [h])⟩
    · exact ⟨q.symm, hq, Or.inl (by simp [h])⟩
  · rintro ⟨q, hq, h | h⟩
    · exact ⟨q.symm, by simpa using hq, Or.inr (by simp [h])⟩
    · exact ⟨q.symm, by simpa using hq, Or.inl (by simp [h])⟩

lemma cycleDartSet_rotate [DecidableEq V] {u v : V} (c : X.activeGraph.Walk v v)
    (hu : u ∈ c.support) : X.cycleDartSet (c.rotate u hu) = X.cycleDartSet c := by
  ext d
  have hmem : ∀ q, q ∈ ((c.rotate u hu).map (SimpleGraph.Hom.ofLE X.activeGraph_le)).darts ↔
      q ∈ (c.map (SimpleGraph.Hom.ofLE X.activeGraph_le)).darts := by
    intro q
    simp only [Walk.darts_map, List.mem_map]
    exact exists_congr fun q₀ ↦ and_congr_left fun _ ↦ (c.rotate_darts u hu).perm.mem_iff
  simp only [mem_cycleDartSet, hmem]

lemma mem_etaStar_of_mem_cycleDartSet {v : V} {c : X.activeGraph.Walk v v} {d : X.graph.Dart}
    (hd : d ∈ X.cycleDartSet c) : d ∈ X.etaStar := by
  obtain ⟨q, hq, rfl | rfl⟩ := (X.mem_cycleDartSet c d).mp hd <;>
    simp only [Walk.darts_map, List.mem_map] at hq <;>
    obtain ⟨q₀, _, rfl⟩ := hq <;>
    obtain ⟨hadj, h1, h2⟩ := (X.activeGraph_adj_def q₀.fst q₀.snd).mp q₀.adj
  · rwa [show (Hom.ofLE X.activeGraph_le).mapDart q₀ = ⟨(q₀.fst, q₀.snd), hadj⟩ from
      Dart.ext _ _ rfl]
  · rwa [show ((Hom.ofLE X.activeGraph_le).mapDart q₀).symm = ⟨(q₀.snd, q₀.fst), hadj.symm⟩ from
      Dart.ext _ _ rfl]

/-- A cycle `c` in `X.activeGraph` is a **weak fuzzy incidence cycle** (`WFIC`) if it is a cycle
and has no unique weakest incidence pair in `cycleDartSet c`. -/
def IsWFIC {v : V} (c : X.activeGraph.Walk v v) : Prop :=
  c.IsCycle ∧ ∀ d₀ ∈ X.cycleDartSet c, ∃ d₁ ∈ X.cycleDartSet c, d₁ ≠ d₀ ∧ X.eta d₁ ≤ X.eta d₀

lemma isWFIC_iff {v : V} (c : X.activeGraph.Walk v v) :
    X.IsWFIC c ↔
      c.IsCycle ∧
        ∀ d₀ ∈ X.cycleDartSet c, ∃ d₁ ∈ X.cycleDartSet c, d₁ ≠ d₀ ∧ X.eta d₁ ≤ X.eta d₀ := Iff.rfl

/-- A cycle `c` in `X.activeGraph` is a **fuzzy cycle** (`FC`) if it is a cycle and has no unique
weakest edge with respect to `X.rho`. -/
def IsFC {v : V} (c : X.activeGraph.Walk v v) : Prop :=
  c.IsCycle ∧
    ∀ e₀ ∈ (c.map (SimpleGraph.Hom.ofLE X.activeGraph_le)).edges,
      ∃ e₁ ∈ (c.map (SimpleGraph.Hom.ofLE X.activeGraph_le)).edges, e₁ ≠ e₀ ∧ X.rho e₁ ≤ X.rho e₀

lemma isFC_iff {v : V} (c : X.activeGraph.Walk v v) :
    X.IsFC c ↔
      c.IsCycle ∧
        ∀ e₀ ∈ (c.map (SimpleGraph.Hom.ofLE X.activeGraph_le)).edges,
          ∃ e₁ ∈ (c.map (SimpleGraph.Hom.ofLE X.activeGraph_le)).edges,
            e₁ ≠ e₀ ∧ X.rho e₁ ≤ X.rho e₀ := Iff.rfl

/-- A cycle `c` in `X.activeGraph` is a **fuzzy incidence cycle** (`FIC`) if it is both a fuzzy
cycle (`FC`) and a weak fuzzy incidence cycle (`WFIC`). -/
def IsFIC {v : V} (c : X.activeGraph.Walk v v) : Prop :=
  X.IsFC c ∧ X.IsWFIC c

lemma isFIC_iff {v : V} (c : X.activeGraph.Walk v v) :
    X.IsFIC c ↔ X.IsFC c ∧ X.IsWFIC c := Iff.rfl

lemma IsFIC.isFC {X : FuzzyIncidenceGraph V} {v : V} {c : X.activeGraph.Walk v v}
    (h : X.IsFIC c) : X.IsFC c := h.1

lemma IsFIC.isWFIC {X : FuzzyIncidenceGraph V} {v : V} {c : X.activeGraph.Walk v v}
    (h : X.IsFIC c) : X.IsWFIC c := h.2

private lemma isWFIC_of_isSFIG_aux (hX : X.IsSFIG) {v : V} {c : X.activeGraph.Walk v v}
    (hc : c.IsCycle) {d₀ : X.graph.Dart} (hd₀ : d₀ ∈ X.cycleDartSet c)
    (hsnd : d₀.snd = c.snd) (hfst : v = d₀.fst) :
    ∃ d₁ ∈ X.cycleDartSet c, d₁ ≠ d₀ ∧ X.eta d₁ ≤ X.eta d₀ := by
  subst hfst
  cases c with
  | nil => exact (Walk.not_isCycle_nil hc).elim
  | @cons _ w _ hadj p =>
    simp only [Walk.snd_cons] at hsnd
    subst hsnd
    obtain ⟨hp, hedge⟩ := (Walk.cons_isCycle_iff p hadj).mp hc
    have hd_symm_mem : d₀.symm ∈ X.etaStar :=
      X.mem_etaStar_of_mem_cycleDartSet ((X.symm_mem_cycleDartSet_iff _ d₀).mpr hd₀)
    have hη_symm : 0 < X.eta d₀.symm := (X.mem_etaStar _).mp hd_symm_mem
    have hd₀_mem : d₀ ∈ X.etaStar := X.mem_etaStar_of_mem_cycleDartSet hd₀
    have hstrong : X.etaPrimeInfty d₀ ≤ X.eta d₀ :=
      (X.isStrongPair_iff_etaPrimeInfty_le d₀).mp (hX d₀ hd₀_mem)
    have hedge_rev : d₀.edge ∉ p.reverse.edges := by
      rw [Walk.edges_reverse, List.mem_reverse, Dart.edge]
      exact hedge
    let p' : (X.activeGraph.deleteEdges {d₀.edge}).Walk d₀.fst d₀.snd :=
      p.reverse.toDeleteEdge d₀.edge hedge_rev
    have hp'_path : p'.IsPath := Walk.IsPath.toDeleteEdges X.activeGraph {d₀.edge} hp.reverse _
    have hstrength_le : X.walkIncStrength d₀ p' ≤ X.eta d₀ :=
      (X.walkIncStrength_le_etaPrimeInfty hp'_path hη_symm).trans hstrong
    let fdel := SimpleGraph.Hom.ofLE ((SimpleGraph.deleteEdges_le {d₀.edge}).trans X.activeGraph_le)
    have hp'_map_eq : p'.map fdel = p.reverse.map (SimpleGraph.Hom.ofLE X.activeGraph_le) := by
      calc
        p'.map fdel
            = (p'.mapLe (X.activeGraph.deleteEdges_le {d₀.edge})).map
                (SimpleGraph.Hom.ofLE X.activeGraph_le) := by
          rw [Walk.mapLe, Walk.map_map]; rfl
        _ = p.reverse.map (SimpleGraph.Hom.ofLE X.activeGraph_le) := by
          rw [Walk.mapLe_toDeleteEdges_eq]
    have hp'_not_nil : ¬ (p'.map fdel).Nil := by
      rw [Walk.nil_map_iff]
      exact Walk.not_nil_of_ne d₀.fst_ne_snd
    rcases min_le_iff.mp hstrength_le with hwalk | hsymm
    · obtain ⟨q, hq, hqeq⟩ := X.exists_mem_darts_eta_eq_walkMinEta hp'_not_nil
      rw [hp'_map_eq, ← Walk.reverse_map, Walk.mem_darts_reverse] at hq
      have hq_edge : q.edge ∈ p.edges := by
        have hq_ed := Walk.edge_mem_edges_of_mem_darts hq
        rw [← Dart.edge_symm]
        simpa [Walk.edges_map] using hq_ed
      have hq_ne_edge : q.edge ≠ d₀.edge := by
        intro heq
        rw [heq, Dart.edge] at hq_edge
        exact hedge hq_edge
      have hq_in_cycle : q ∈ X.cycleDartSet (.cons hadj p) :=
        (X.mem_cycleDartSet (.cons hadj p) q).mpr
          ⟨q.symm, List.mem_cons_of_mem _ hq, Or.inr (Dart.symm_symm q).symm⟩
      rcases hqeq with hqeq | hqeq
      · refine ⟨q, hq_in_cycle, fun hqd ↦ hq_ne_edge (congrArg Dart.edge hqd), hqeq ▸ hwalk⟩
      · refine ⟨q.symm, (X.symm_mem_cycleDartSet_iff _ q).mpr hq_in_cycle,
          fun hqd ↦ hq_ne_edge (by simpa using congrArg Dart.edge hqd), hqeq ▸ hwalk⟩
    · exact ⟨d₀.symm, (X.symm_mem_cycleDartSet_iff _ d₀).mpr hd₀, d₀.symm_ne, hsymm⟩

/-- A fuzzy incidence graph is a strong fuzzy incidence graph (`SFIG`) iff every cycle in its
active graph is a weak fuzzy incidence cycle (`WFIC`). -/
theorem fuzzyIncidenceGraph_isSFIG_iff_forall_isWFIC :
    X.IsSFIG ↔ ∀ {v : V} (c : X.activeGraph.Walk v v), c.IsCycle → X.IsWFIC c := by
  classical
  refine ⟨fun hX v c hc ↦ ⟨hc, fun d₀ hd₀ ↦ ?_⟩, fun hcyc d hd ↦ ?_⟩
  · have hmem_edges : s(d₀.fst, d₀.snd) ∈ c.edges := by
      obtain ⟨q, hq, rfl | rfl⟩ := (X.mem_cycleDartSet c d₀).mp hd₀ <;>
        simp only [Walk.darts_map, List.mem_map] at hq <;>
        obtain ⟨q₀, hq₀, rfl⟩ := hq
      · exact Walk.edge_mem_edges_of_mem_darts hq₀
      · rw [Sym2.eq_swap]
        exact Walk.edge_mem_edges_of_mem_darts hq₀
    have hfst_mem : d₀.fst ∈ c.support := c.fst_mem_support_of_mem_edges hmem_edges
    let c' := c.rotate d₀.fst hfst_mem
    have hc' : c'.IsCycle := hc.rotate hfst_mem
    have hd₀' : d₀ ∈ X.cycleDartSet c' := by rwa [X.cycleDartSet_rotate c hfst_mem]
    have hed' : s(d₀.fst, d₀.snd) ∈ c'.edges := by
      rwa [(c.rotate_edges d₀.fst hfst_mem).mem_iff]
    rcases hc'.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hed' with hsnd | hpen
    · obtain ⟨d₁, hd₁, hne, hle⟩ := X.isWFIC_of_isSFIG_aux hX hc' hd₀' hsnd rfl
      rw [X.cycleDartSet_rotate c hfst_mem] at hd₁
      exact ⟨d₁, hd₁, hne, hle⟩
    · have hrev_snd : d₀.snd = c'.reverse.snd := by simpa using hpen
      have hd₀'' : d₀ ∈ X.cycleDartSet c'.reverse := by rwa [X.cycleDartSet_reverse c']
      obtain ⟨d₁, hd₁, hne, hle⟩ := X.isWFIC_of_isSFIG_aux hX hc'.reverse hd₀'' hrev_snd rfl
      rw [X.cycleDartSet_reverse c', X.cycleDartSet_rotate c hfst_mem] at hd₁
      exact ⟨d₁, hd₁, hne, hle⟩
  · rw [X.isStrongPair_iff_etaPrimeInfty_le, X.etaPrimeInfty_le_iff (X.eta_nonneg d)]
    intro p hp hη
    have h_act : X.activeGraph.Adj d.fst d.snd :=
      (X.activeGraph_adj_def d.fst d.snd).mpr ⟨d.adj, hd, (X.mem_etaStar _).mpr hη⟩
    let p_act : X.activeGraph.Walk d.fst d.snd := p.mapLe (X.activeGraph.deleteEdges_le {d.edge})
    have hp_act : p_act.IsPath := hp.mapLe _
    have hnot_mem : s(d.snd, d.fst) ∉ p_act.edges := by
      intro hmem
      rw [Walk.edges_mapLe_eq_edges] at hmem
      have hadj_del := p.adj_of_mem_edges hmem
      rw [deleteEdges_adj] at hadj_del
      exact hadj_del.2 (by rw [Dart.edge, Sym2.eq_swap]; rfl)
    let c : X.activeGraph.Walk d.snd d.snd := Walk.cons h_act.symm p_act
    have hc : c.IsCycle := (Walk.cons_isCycle_iff p_act h_act.symm).mpr ⟨hp_act, hnot_mem⟩
    have hd_cyc : d ∈ X.cycleDartSet c := by
      refine (X.mem_cycleDartSet c d).mpr ⟨d.symm, ?_, Or.inr (Dart.symm_symm d).symm⟩
      rw [Walk.map_cons, Walk.darts_cons, List.mem_cons]
      exact Or.inl (Dart.ext _ _ rfl)
    obtain ⟨d₁, hd₁, hd₁_ne, hle⟩ := (hcyc c hc).2 d hd_cyc
    obtain ⟨q, hq, hq_eq⟩ := (X.mem_cycleDartSet c d₁).mp hd₁
    simp only [c, Walk.map_cons, Walk.darts_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rcases hq_eq with h | h
      · have h' : d₁ = d.symm := Dart.ext _ _ (Prod.ext (by simp [h]) (by simp [h]))
        exact (X.walkIncStrength_le_eta_symm d p).trans (h' ▸ hle)
      · have h' : d₁ = d := Dart.ext _ _ (Prod.ext (by simp [h]) (by simp [h]))
        exact (hd₁_ne h').elim
    · have hp_eq : p_act.map (SimpleGraph.Hom.ofLE X.activeGraph_le) =
          p.map (SimpleGraph.Hom.ofLE
            ((SimpleGraph.deleteEdges_le _).trans X.activeGraph_le)) := by
        rw [Walk.map_map]
        rfl
      rw [hp_eq] at hq
      rcases hq_eq with rfl | rfl
      · exact (X.walkIncStrength_le_walkMinEta d p).trans
          ((X.walkMinEta_le_of_mem_darts hq).trans hle)
      · exact (X.walkIncStrength_le_walkMinEta d p).trans
          ((X.walkMinEta_le_symm_of_mem_darts hq).trans hle)

private lemma example3FIG_adj_iff (a b : Fin 5) :
    (cycleGraph 5).Adj a b ↔
      s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(2, 3) ∨
        s(a, b) = s(3, 4) ∨ s(a, b) = s(4, 0) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Edge and incidence-pair weight assignment for the 5-cycle counterexample. -/
def example3Weight (e : Sym2 (Fin 5)) : ℝ :=
  if e = s(0, 1) then 0.3
  else if e = s(1, 2) then 0.5
  else if e = s(2, 3) then 0.1
  else if e = s(3, 4) then 0.2
  else if e = s(4, 0) then 0.3
  else 0

/-- Explicit 5-cycle fuzzy incidence graph on `Fin 5` (`0-1-2-3-4-0`, edge weights
`0.3, 0.5, 0.1, 0.2, 0.3`, vertex weights `1`, and `eta = rho` on all darts). -/
def example3FIG : FuzzyIncidenceGraph (Fin 5) where
  graph := cycleGraph 5
  pairMem := Set.univ
  eps := fun _ ↦ 1
  rho := example3Weight
  eta := fun d ↦ example3Weight d.edge
  eps_nonneg _ := by norm_num
  eps_le_one _ := le_rfl
  rho_nonneg e := by dsimp [example3Weight]; split_ifs <;> norm_num
  rho_eq_zero_of_notMem e he := by
    induction e with | h a b =>
    have h := (example3FIG_adj_iff a b).not.mp he
    simp only [not_or] at h
    dsimp [example3Weight]
    simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
  rho_le u v := by dsimp [example3Weight]; simp; split_ifs <;> norm_num
  eta_nonneg d := by dsimp [example3Weight]; split_ifs <;> norm_num
  eta_eq_zero_of_notMem d hd := (hd (Set.mem_univ d)).elim
  eta_le d := by
    simp only [le_min_iff, le_refl]
    dsimp [example3Weight]
    split_ifs <;> norm_num

private lemma example3Weight_ge_of_adj {a b : Fin 5} (h : (cycleGraph 5).Adj a b) :
    (0.1 : ℝ) ≤ example3Weight s(a, b) := by
  dsimp [example3Weight]
  split_ifs
  all_goals norm_num
  have hadj := (example3FIG_adj_iff a b).mp h
  tauto

private lemma example3FIG_eta_pos (d : example3FIG.graph.Dart) : 0 < example3FIG.eta d := by
  change 0 < example3Weight s(d.fst, d.snd)
  exact lt_of_lt_of_le (by norm_num) (example3Weight_ge_of_adj d.adj)

lemma example3FIG_activeGraph_adj (a b : Fin 5) :
    example3FIG.activeGraph.Adj a b ↔ (cycleGraph 5).Adj a b :=
  ⟨fun h ↦ example3FIG.activeGraph_le h, fun h ↦
    (example3FIG.activeGraph_adj a b).mpr
      ⟨h, example3FIG_eta_pos ⟨(a, b), h⟩, example3FIG_eta_pos ⟨(b, a), h.symm⟩⟩⟩

/-- The canonical 5-cycle `0 - 1 - 2 - 3 - 4 - 0` in `example3FIG.activeGraph`. -/
def example3Cycle : example3FIG.activeGraph.Walk 0 0 :=
  Walk.cons ((example3FIG_activeGraph_adj 0 1).mpr (by decide)) <|
  Walk.cons ((example3FIG_activeGraph_adj 1 2).mpr (by decide)) <|
  Walk.cons ((example3FIG_activeGraph_adj 2 3).mpr (by decide)) <|
  Walk.cons ((example3FIG_activeGraph_adj 3 4).mpr (by decide)) <|
  Walk.cons ((example3FIG_activeGraph_adj 4 0).mpr (by decide)) Walk.nil

private def example3Pos : Fin 5 → ℕ := ![2, 1, 0, 4, 3]

private lemma example3FIG_pos_step (a b : Fin 5) (h : (cycleGraph 5).Adj a b)
    (hne : s(a, b) ≠ s(2, 3)) :
    example3Pos a + 1 = example3Pos b ∨ example3Pos b + 1 = example3Pos a := by
  revert h hne
  fin_cases a <;> fin_cases b <;> decide

private lemma example3FIG_pos_inj : Function.Injective example3Pos := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [example3Pos]

private lemma example3FIG_s23_mem_edges_of_path {d : example3FIG.graph.Dart}
    (hd : d.edge ≠ s(2, 3))
    (p : (example3FIG.activeGraph.deleteEdges {d.edge}).Walk d.fst d.snd) :
    s(2, 3) ∈ p.edges := by
  by_contra hnot
  let k : ℕ := min (example3Pos d.fst) (example3Pos d.snd)
  have hd_ne23 : s(d.fst, d.snd) ≠ s(2, 3) := by rw [Dart.sym2Mk_fst_snd]; exact hd
  have hd_step := example3FIG_pos_step d.fst d.snd d.adj hd_ne23
  have hwalk : ∀ {x y : Fin 5} (q : (example3FIG.activeGraph.deleteEdges {d.edge}).Walk x y),
      s(2, 3) ∉ q.edges → (example3Pos x ≤ k ↔ example3Pos y ≤ k) := by
    intro x y q hq
    induction q with
    | nil => rfl
    | @cons u v w hadj rest ih =>
      have hne23 : s(u, v) ≠ s(2, 3) := fun h ↦ hq (by simp [h])
      have hrest : s(2, 3) ∉ rest.edges := fun h ↦ hq (by simp [h])
      have huv_del := deleteEdges_adj.mp hadj
      have huv_cyc := (example3FIG_activeGraph_adj u v).mp huv_del.1
      have huv_step := example3FIG_pos_step u v huv_cyc hne23
      have huv_ne_d : s(u, v) ≠ d.edge := huv_del.2
      have hstep_iff : example3Pos u ≤ k ↔ example3Pos v ≤ k := by
        by_contra hne_iff
        have hpair : s(example3Pos u, example3Pos v) = s(example3Pos d.fst, example3Pos d.snd) := by
          rcases hd_step with h1 | h1 <;> rcases huv_step with h2 | h2 <;>
            simp only [k] at hne_iff <;>
            simp only [Sym2.eq_iff] <;> omega
        have hsub : s(u, v) = s(d.fst, d.snd) := by
          rw [← Sym2.map_mk (f := example3Pos), ← Sym2.map_mk (f := example3Pos)] at hpair
          exact Sym2.map.injective example3FIG_pos_inj hpair
        rw [Dart.sym2Mk_fst_snd] at hsub
        exact huv_ne_d hsub
      exact hstep_iff.trans (ih hrest)
  have hiff := hwalk p hnot
  rcases hd_step with h1 | h1 <;> simp only [k] at hiff <;> omega

/-- The 5-cycle `example3Cycle` in `example3FIG` is a weak fuzzy incidence cycle (`WFIC`) and
`example3FIG` is a strong fuzzy incidence graph (`SFIG`), whereas `example3Cycle` is neither a
fuzzy cycle (`FC`) nor a fuzzy incidence cycle (`FIC`) because `s(2, 3)` is the unique weakest edge
in `rhoStar`. -/
theorem example3_isWFIC_and_not_isFC :
    example3FIG.IsWFIC example3Cycle ∧ example3FIG.IsSFIG ∧
      ¬ example3FIG.IsFC example3Cycle ∧
      ¬ example3FIG.IsFIC example3Cycle ∧
      s(2, 3) ∈ example3FIG.rhoStar ∧
      ∀ e ∈ example3FIG.rhoStar, e ≠ s(2, 3) → example3FIG.rho s(2, 3) < example3FIG.rho e := by
  have hSFIG : example3FIG.IsSFIG := by
    intro d _
    rw [example3FIG.isStrongPair_iff_etaPrimeInfty_le,
      example3FIG.etaPrimeInfty_le_iff (example3FIG.eta_nonneg d)]
    intro p _ _
    have h01 : (0.1 : ℝ) ≤ example3FIG.eta d := by
      change (0.1 : ℝ) ≤ example3Weight s(d.fst, d.snd)
      exact example3Weight_ge_of_adj d.adj
    by_cases hd23 : d.edge = s(2, 3)
    · have hsymm_eq : example3FIG.eta d.symm = example3FIG.eta d :=
        congrArg example3Weight d.edge_symm
      calc
        example3FIG.walkIncStrength d p ≤ example3FIG.eta d.symm :=
          example3FIG.walkIncStrength_le_eta_symm d p
        _ = example3FIG.eta d := hsymm_eq
    · have hs23 := example3FIG_s23_mem_edges_of_path hd23 p
      obtain ⟨q₀, hq₀, hq₀_edge⟩ := List.mem_map.mp hs23
      let f := SimpleGraph.Hom.ofLE
        ((SimpleGraph.deleteEdges_le {d.edge}).trans example3FIG.activeGraph_le)
      have hq_mem : f.mapDart q₀ ∈ (p.map f).darts := by
        rw [Walk.darts_map, List.mem_map]
        exact ⟨q₀, hq₀, rfl⟩
      have hq_edge : (f.mapDart q₀).edge = s(2, 3) := by
        rw [Dart.edge]
        exact hq₀_edge
      have hq_eta : example3FIG.eta (f.mapDart q₀) = 0.1 := by
        change example3Weight (f.mapDart q₀).edge = 0.1
        rw [hq_edge]
        simp [example3Weight]
      calc
        example3FIG.walkIncStrength d p ≤ example3FIG.walkMinEta (p.map f) :=
          example3FIG.walkIncStrength_le_walkMinEta d p
        _ ≤ example3FIG.eta (f.mapDart q₀) := example3FIG.walkMinEta_le_of_mem_darts hq_mem
        _ = 0.1 := hq_eta
        _ ≤ example3FIG.eta d := h01
  have hcyc : example3Cycle.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨?_, ?_, ?_⟩
    · simp only [example3Cycle, Walk.edges_cons, Walk.edges_nil]; decide
    · simp [example3Cycle]
    · simp only [example3Cycle, Walk.support_cons, Walk.support_nil, List.tail_cons]; decide
  have hWFIC : example3FIG.IsWFIC example3Cycle :=
    (example3FIG.fuzzyIncidenceGraph_isSFIG_iff_forall_isWFIC).mp hSFIG example3Cycle hcyc
  have hnotFC : ¬ example3FIG.IsFC example3Cycle := by
    intro ⟨_, hFC⟩
    have he23 : s(2, 3) ∈
        (example3Cycle.map (SimpleGraph.Hom.ofLE example3FIG.activeGraph_le)).edges := by
      simp [example3Cycle]
    obtain ⟨e₁, he₁, hne, hle⟩ := hFC s(2, 3) he23
    simp only [example3Cycle, Walk.map_cons, Walk.map_nil, Walk.edges_cons, Walk.edges_nil,
      Hom.coe_ofLE, id_eq, List.mem_cons, List.not_mem_nil, or_false] at he₁
    change example3Weight e₁ ≤ example3Weight s(2, 3) at hle
    dsimp [example3Weight] at hle
    rcases he₁ with rfl | rfl | rfl | rfl | rfl
    · simp at hle; norm_num at hle
    · simp at hle; norm_num at hle
    · exact hne rfl
    · simp at hle; norm_num at hle
    · simp at hle; norm_num at hle
  have hmem23 : s(2, 3) ∈ example3FIG.rhoStar := by
    rw [example3FIG.mem_rhoStar]
    change (0 : ℝ) < example3Weight s(2, 3)
    simp [example3Weight]; norm_num
  have huniq : ∀ e ∈ example3FIG.rhoStar, e ≠ s(2, 3) →
      example3FIG.rho s(2, 3) < example3FIG.rho e := by
    intro e he hne
    rw [example3FIG.mem_rhoStar] at he
    induction e with | h a b =>
    have hadj := (example3FIG_adj_iff a b).mp (example3FIG.mem_edgeSet_of_rho_pos he)
    change example3Weight s(2, 3) < example3Weight s(a, b)
    dsimp [example3Weight]
    rcases hadj with h | h | h | h | h
    · simp [h]; norm_num
    · simp [h]; norm_num
    · exact (hne h).elim
    · simp [h]; norm_num
    · simp [h]; norm_num
  exact ⟨hWFIC, hSFIG, hnotFC, fun hFIC ↦ hnotFC hFIC.1, hmem23, huniq⟩

/-- If at every vertex `x`, all incidence pairs in `etaStar` originating at `x` have equal
weight, then `X` is a strong fuzzy incidence graph (`SFIG`). -/
theorem isSFIG_of_forall_incident_eta_eq
    (h : ∀ x (d₁ d₂ : X.graph.Dart),
      d₁ ∈ X.etaStar → d₂ ∈ X.etaStar → d₁.fst = x → d₂.fst = x → X.eta d₁ = X.eta d₂) :
    X.IsSFIG := by
  intro d hd
  rw [X.isStrongPair_iff_etaPrimeInfty_le, X.etaPrimeInfty_le_iff (X.eta_nonneg d)]
  intro p _ _
  obtain ⟨w, hadj, rest, rfl⟩ := p.exists_eq_cons_of_ne d.fst_ne_snd
  have h_act : X.activeGraph.Adj d.fst w := (deleteEdges_adj.mp hadj).1
  obtain ⟨hadj_g, hw_eta, _⟩ := (X.activeGraph_adj_def d.fst w).mp h_act
  let q : X.graph.Dart := ⟨(d.fst, w), hadj_g⟩
  have hq_eq : X.eta q = X.eta d := h d.fst q d hw_eta hd rfl rfl
  calc
    X.walkIncStrength d (.cons hadj rest)
        ≤ X.walkMinEta ((Walk.cons hadj rest).map
            (SimpleGraph.Hom.ofLE ((SimpleGraph.deleteEdges_le _).trans X.activeGraph_le))) :=
      X.walkIncStrength_le_walkMinEta d _
    _ ≤ X.eta q := by
      rw [Walk.map_cons, walkMinEta_cons]
      exact (min_le_left _ _).trans (X.stepMinEta_le_left _)
    _ = X.eta d := hq_eq

/-- Every effective incidence pair is strong. -/
theorem IsEffectivePair.isStrongPair {X : FuzzyIncidenceGraph V} {d : X.graph.Dart}
    (hd : X.IsEffectivePair d) : X.IsStrongPair d := by
  rw [X.isStrongPair_iff_etaPrimeInfty_le, X.etaPrimeInfty_le_iff (X.eta_nonneg d)]
  intro p _ _
  obtain ⟨w, hadj, rest, rfl⟩ := p.exists_eq_cons_of_ne d.fst_ne_snd
  have h_act : X.activeGraph.Adj d.fst w := (deleteEdges_adj.mp hadj).1
  obtain ⟨hadj_g, _, _⟩ := (X.activeGraph_adj d.fst w).mp h_act
  have h_le_eps : X.walkIncStrength d (.cons hadj rest) ≤ X.eps d.fst := by
    calc
      X.walkIncStrength d (.cons hadj rest)
          ≤ X.walkMinEta ((Walk.cons hadj rest).map
              (SimpleGraph.Hom.ofLE ((SimpleGraph.deleteEdges_le _).trans X.activeGraph_le))) :=
        X.walkIncStrength_le_walkMinEta d _
      _ ≤ X.eta ⟨(d.fst, w), hadj_g⟩ := by
        rw [Walk.map_cons, walkMinEta_cons]
        exact (min_le_left _ _).trans (X.stepMinEta_le_left _)
      _ ≤ X.eps d.fst := X.eta_le_eps_fst _
  have h_le_rho : X.walkIncStrength d (.cons hadj rest) ≤ X.rho d.edge := by
    calc
      X.walkIncStrength d (.cons hadj rest) ≤ X.eta d.symm :=
        X.walkIncStrength_le_eta_symm d _
      _ ≤ X.rho d.symm.edge := X.eta_le_rho d.symm
      _ = X.rho d.edge := by simp
  rw [hd.2]
  exact le_min h_le_eps h_le_rho

/-- A fuzzy incidence graph whose pairs are all effective is a strong fuzzy incidence graph. -/
theorem HasEffectivePairs.isSFIG {X : FuzzyIncidenceGraph V} (hX : X.HasEffectivePairs) :
    X.IsSFIG := fun d hd ↦ (hX d (X.etaStar_subset_pairMem hd)).isStrongPair

/-- Every complete fuzzy incidence graph is a strong fuzzy incidence graph. -/
theorem IsCompleteFIG.isSFIG {X : FuzzyIncidenceGraph V} (hX : X.IsCompleteFIG) : X.IsSFIG :=
  hX.hasEffectivePairs.isSFIG

end CyclesAndStrongConditions

end FuzzyIncidenceGraph

end Papers.arxiv_2210_14092
