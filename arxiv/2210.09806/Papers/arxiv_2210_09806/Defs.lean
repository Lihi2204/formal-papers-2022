module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Mömke, Hang Zhou, "Capacitated
   Vehicle Routing in Graphic Metrics", arXiv:2210.09806, https://arxiv.org/abs/2210.09806.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.List.Nodup
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Graphic CVRP and Graphic TSP Definitions

This module defines the core mathematical objects of Mömke and Zhou,
*Capacitated Vehicle Routing in Graphic Metrics* (`arXiv:2210.09806`):

* the terminal set `terminals` ($V = V(G) \setminus \{O\}$),
* the radius cost `radiusCost` (Definition, `main.tex:130-134`),
* served tours `ServedTour` and feasible graphic CVRP solutions `FeasibleSolution`
  (Definition of graphic CVRP, `main.tex:272-291`),
* the optimal CVRP cost `opt`, traveling salesman tours `IsTSPTour`, and optimal graphic
  TSP cost `optTSP`.

## Main definitions

* `Papers.arxiv_2210_09806.terminals`: the `Finset` of terminals $V = V(G) \setminus \{O\}$.
* `Papers.arxiv_2210_09806.radiusCost`:
  $\mathrm{rad} = \frac{2}{k} \sum_{v \in V} \mathrm{dist}(v)$.
* `Papers.arxiv_2210_09806.ServedTour`: a closed walk based at the depot paired with the
  terminals whose unit demands it covers.
* `Papers.arxiv_2210_09806.FeasibleSolution`: a finite collection of served tours of
  capacity at most $k$ partitioning all terminals.
* `Papers.arxiv_2210_09806.opt`: minimum total tour cost of a feasible graphic CVRP solution.
* `Papers.arxiv_2210_09806.IsTSPTour`: a closed walk based at the depot visiting every vertex.
* `Papers.arxiv_2210_09806.optTSP`: minimum cost of a traveling salesman tour.

## Main results

* `Papers.arxiv_2210_09806.exists_opt_solution`: every connected graphic CVRP instance
  with $k \ge 1$ admits an optimal feasible solution achieving `opt`.
* `Papers.arxiv_2210_09806.card_terminals_le_opt`: $n \le \mathrm{opt}$.
* `Papers.arxiv_2210_09806.optTSP_le_opt`: $\mathrm{opt}_{\mathrm{TSP}} \le \mathrm{opt}$.
* `Papers.arxiv_2210_09806.optTSP_eq_of_depot`: $\mathrm{opt}_{\mathrm{TSP}}$ is independent
  of the choice of depot vertex.
-/

public section

namespace Papers.arxiv_2210_09806

open SimpleGraph

variable {W : Type*}

/-! ### Terminals and radius cost -/

/-- The finite set of terminals $V = V(G) \setminus \{O\}$ in a graphic CVRP instance. -/
noncomputable def terminals [Fintype W] (O : W) : Finset W := by
  classical exact Finset.univ.erase O

@[simp]
theorem mem_terminals [Fintype W] {O v : W} : v ∈ terminals O ↔ v ≠ O := by
  classical
  simp [terminals]

theorem notMem_terminals_self [Fintype W] (O : W) : O ∉ terminals O := by
  simp

theorem card_terminals_add_one [Fintype W] (O : W) :
    (terminals O).card + 1 = Fintype.card W := by
  classical
  have h := Finset.card_erase_add_one (s := (Finset.univ : Finset W)) (Finset.mem_univ O)
  simpa [terminals, Finset.card_univ] using h

theorem card_terminals [Fintype W] (O : W) :
    (terminals O).card = Fintype.card W - 1 := by
  have h := card_terminals_add_one O
  omega

/-- The **radius cost** $\mathrm{rad} = \frac{2}{k} \sum_{v \in V} \mathrm{dist}(v, O)$
(Haimovich and Rinnooy Kan 1985; `main.tex:130-134`). -/
noncomputable def radiusCost [Fintype W] (G : SimpleGraph W) (O : W) (k : ℕ) : ℝ :=
  (2 / (k : ℝ)) * ∑ v ∈ terminals O, (G.dist v O : ℝ)

theorem radiusCost_eq [Fintype W] (G : SimpleGraph W) (O : W) (k : ℕ) :
    radiusCost G O k = (2 / (k : ℝ)) * ∑ v ∈ terminals O, (G.dist v O : ℝ) := by
  rfl

theorem radiusCost_nonneg [Fintype W] (G : SimpleGraph W) (O : W) (k : ℕ) :
    0 ≤ radiusCost G O k := by
  rw [radiusCost_eq]
  positivity

/-! ### Graphic CVRP tours and feasible solutions -/

/-- A single tour $T$ starting and ending at the depot $O$ in $G$, together with the finite set
`served` of terminals whose unit demands are covered by $T$ (`main.tex:268-288`). -/
@[ext]
structure ServedTour (G : SimpleGraph W) (O : W) where
  /-- The underlying closed walk $z_1 z_2 \dots z_p$ with $z_1 = z_p = O$. -/
  walk : G.Walk O O
  /-- The set $U \subseteq V$ of terminals whose unit demands are covered by `walk`. -/
  served : Finset W
  /-- Served vertices are terminals (not the depot $O$). -/
  served_ne_depot : ∀ v ∈ served, v ≠ O
  /-- Every served terminal is visited by `walk`. -/
  served_subset_support : ∀ v ∈ served, v ∈ walk.support

/-- The cost (number of edges) of a served tour (`main.tex:269`). -/
def ServedTour.cost {G : SimpleGraph W} {O : W} (t : ServedTour G O) : ℕ :=
  t.walk.length

@[simp]
theorem ServedTour.cost_mk {G : SimpleGraph W} {O : W} (w : G.Walk O O) (U : Finset W)
    (h1 : ∀ v ∈ U, v ≠ O) (h2 : ∀ v ∈ U, v ∈ w.support) :
    (ServedTour.mk w U h1 h2).cost = w.length := by
  rfl

theorem ServedTour.cost_eq {G : SimpleGraph W} {O : W} (t : ServedTour G O) :
    t.cost = t.walk.length := by
  rfl

/-- Any tour serving a nonempty set of terminals has cost at least `|served| + 1`. -/
theorem ServedTour.card_served_add_one_le_cost {G : SimpleGraph W} {O : W} (t : ServedTour G O)
    (hne : t.served.Nonempty) : t.served.card + 1 ≤ t.cost := by
  classical
  have hnotnil : ¬ t.walk.Nil := by
    intro hnil
    obtain ⟨v, hv⟩ := hne
    have hmem := t.served_subset_support v hv
    rw [Walk.nil_iff_support_eq.mp hnil, List.mem_singleton] at hmem
    exact t.served_ne_depot v hv hmem
  cases hw : t.walk with
  | nil => exact absurd (hw ▸ Walk.nil_nil) hnotnil
  | @cons _ u _ hadj rest =>
    have hsub : t.served ⊆ rest.support.toFinset := by
      intro v hv
      have hmem : v ∈ (Walk.cons hadj rest).support := hw ▸ t.served_subset_support v hv
      simp only [Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact absurd rfl (t.served_ne_depot v hv)
      · exact List.mem_toFinset.mpr hrest
    have hO_mem : O ∈ rest.support.toFinset :=
      List.mem_toFinset.mpr rest.end_mem_support
    have hO_not : O ∉ t.served := fun h => t.served_ne_depot O h rfl
    have hssub : insert O t.served ⊆ rest.support.toFinset :=
      Finset.insert_subset_iff.mpr ⟨hO_mem, hsub⟩
    have hcard1 : t.served.card + 1 ≤ rest.support.toFinset.card := by
      have h1 := Finset.card_le_card hssub
      rw [Finset.card_insert_of_notMem hO_not] at h1
      exact h1
    have hcard2 : rest.support.toFinset.card ≤ rest.support.length :=
      List.toFinset_card_le rest.support
    have hlen : t.cost = rest.length + 1 := by
      simp [ServedTour.cost, hw]
    have hsupp : rest.support.length = rest.length + 1 := rest.length_support
    omega

theorem ServedTour.card_served_le_cost {G : SimpleGraph W} {O : W} (t : ServedTour G O) :
    t.served.card ≤ t.cost := by
  by_cases h : t.served.Nonempty
  · have := t.card_served_add_one_le_cost h
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

/-- A feasible solution to a graphic CVRP instance `(G, O, k)` (`main.tex:272-291`): a finite list
of tours starting and ending at `O`, each serving at most `k` terminals, whose served sets are
pairwise disjoint and cover every terminal. -/
@[ext]
structure FeasibleSolution [Fintype W] (G : SimpleGraph W) (O : W) (k : ℕ) where
  /-- The tours in the solution. -/
  tours : List (ServedTour G O)
  /-- Each tour covers the demand of at most `k` terminals. -/
  card_served_le : ∀ t ∈ tours, t.served.card ≤ k
  /-- Each terminal's unit demand is covered by at most one tour. -/
  pairwise_disjoint : tours.Pairwise (fun t₁ t₂ => Disjoint t₁.served t₂.served)
  /-- Every terminal is covered by some tour. -/
  covers_all : ∀ v : W, v ≠ O → ∃ t ∈ tours, v ∈ t.served

/-- The total cost of a feasible CVRP solution. -/
def FeasibleSolution.cost [Fintype W] {G : SimpleGraph W} {O : W} {k : ℕ}
    (sol : FeasibleSolution G O k) : ℕ :=
  (sol.tours.map ServedTour.cost).sum

theorem FeasibleSolution.cost_eq [Fintype W] {G : SimpleGraph W} {O : W} {k : ℕ}
    (sol : FeasibleSolution G O k) :
    sol.cost = (sol.tours.map ServedTour.cost).sum := by
  rfl

/-- Helper: sum of a function over disjoint `Finset`s in a list equals the sum over their union. -/
theorem sum_list_finset_of_pairwise_disjoint {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (L : List (Finset α)) (hdisj : L.Pairwise Disjoint) (f : α → β) :
    (L.map fun s => ∑ x ∈ s, f x).sum = ∑ x ∈ L.foldr (· ∪ ·) ∅, f x := by
  induction L with
  | nil => simp
  | cons s rest ih =>
    rw [List.pairwise_cons] at hdisj
    have hdisj_union : Disjoint s (rest.foldr (· ∪ ·) ∅) := by
      rw [Finset.disjoint_left]
      intro a ha hmem
      have hfold : ∀ {M : List (Finset α)}, a ∈ M.foldr (· ∪ ·) ∅ → ∃ u ∈ M, a ∈ u := by
        intro M
        induction M with
        | nil => simp
        | cons u M' ihM =>
          simp only [List.foldr_cons, Finset.mem_union]
          rintro (hu | hM')
          · exact ⟨u, List.mem_cons_self .., hu⟩
          · obtain ⟨w, hwM, haw⟩ := ihM hM'
            exact ⟨w, List.mem_cons_of_mem _ hwM, haw⟩
      obtain ⟨u, hu, hau⟩ := hfold hmem
      exact Finset.disjoint_left.mp (hdisj.1 u hu) ha hau
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, ih hdisj.2]
    exact (Finset.sum_union hdisj_union).symm

/-- The union of all served terminal sets in a feasible solution equals `terminals O`. -/
theorem FeasibleSolution.foldr_union_served [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {O : W} {k : ℕ} (sol : FeasibleSolution G O k) :
    (sol.tours.map ServedTour.served).foldr (· ∪ ·) ∅ = terminals O := by
  ext v
  have hmem_fold : ∀ {L : List (ServedTour G O)},
      v ∈ (L.map ServedTour.served).foldr (· ∪ ·) ∅ ↔ ∃ t ∈ L, v ∈ t.served := by
    intro L
    induction L with
    | nil => simp
    | cons t rest ih =>
      simp only [List.map_cons, List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨t', ht', hv⟩)
        · exact ⟨t, Or.inl rfl, h⟩
        · exact ⟨t', Or.inr ht', hv⟩
      · rintro ⟨t', rfl | ht', hv⟩
        · exact Or.inl hv
        · exact Or.inr ⟨t', ht', hv⟩
  rw [hmem_fold, mem_terminals]
  constructor
  · rintro ⟨t, _, hv⟩
    exact t.served_ne_depot v hv
  · exact sol.covers_all v

/-- Summing any terminal function over the served sets of a feasible solution yields the sum over
all terminals. -/
theorem FeasibleSolution.sum_served [Fintype W] {β : Type*} [AddCommMonoid β]
    {G : SimpleGraph W} {O : W} {k : ℕ} (sol : FeasibleSolution G O k) (f : W → β) :
    (sol.tours.map fun t => ∑ v ∈ t.served, f v).sum = ∑ v ∈ terminals O, f v := by
  classical
  have hdisj : (sol.tours.map ServedTour.served).Pairwise Disjoint :=
    sol.pairwise_disjoint.map ServedTour.served (fun _ _ h => h)
  have h := sum_list_finset_of_pairwise_disjoint (sol.tours.map ServedTour.served) hdisj f
  rw [List.map_map, sol.foldr_union_served] at h
  simpa [Function.comp_def] using h

/-- The served cardinalities of a feasible solution sum to `|terminals O|`. -/
theorem FeasibleSolution.sum_card_served [Fintype W] {G : SimpleGraph W} {O : W} {k : ℕ}
    (sol : FeasibleSolution G O k) :
    (sol.tours.map fun t => t.served.card).sum = (terminals O).card := by
  simpa using sol.sum_served (fun _ => (1 : ℕ))

/-- Every feasible solution has cost at least the number of terminals $n$. -/
theorem FeasibleSolution.card_terminals_le_cost [Fintype W] {G : SimpleGraph W} {O : W} {k : ℕ}
    (sol : FeasibleSolution G O k) : (terminals O).card ≤ sol.cost := by
  rw [← sol.sum_card_served, FeasibleSolution.cost_eq]
  induction sol.tours with
  | nil => simp
  | cons t rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add t.card_served_le_cost ih

/-- Filtering out tours with empty served set preserves feasibility and does not increase cost. -/
noncomputable def FeasibleSolution.removeEmpty [Fintype W] {G : SimpleGraph W} {O : W} {k : ℕ}
    (sol : FeasibleSolution G O k) : FeasibleSolution G O k where
  tours := by
    classical exact sol.tours.filter (fun t => decide t.served.Nonempty)
  card_served_le := by
    classical
    intro t ht
    exact sol.card_served_le t (List.mem_of_mem_filter ht)
  pairwise_disjoint := by
    classical
    exact sol.pairwise_disjoint.filter _
  covers_all := by
    classical
    intro v hv
    obtain ⟨t, ht, hvt⟩ := sol.covers_all v hv
    exact ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true ⟨v, hvt⟩⟩, hvt⟩

theorem FeasibleSolution.removeEmpty_nonempty [Fintype W] {G : SimpleGraph W} {O : W} {k : ℕ}
    (sol : FeasibleSolution G O k) :
    ∀ t ∈ sol.removeEmpty.tours, t.served.Nonempty := by
  classical
  intro t ht
  exact of_decide_eq_true (List.mem_filter.mp ht).2

theorem FeasibleSolution.removeEmpty_cost_le [Fintype W] {G : SimpleGraph W} {O : W} {k : ℕ}
    (sol : FeasibleSolution G O k) : sol.removeEmpty.cost ≤ sol.cost := by
  classical
  simp only [FeasibleSolution.cost, FeasibleSolution.removeEmpty]
  exact ((List.filter_sublist).map ServedTour.cost).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- Every connected graphic CVRP instance with capacity $k \ge 1$ admits a feasible solution
(sending one round-trip shortest path to each terminal). -/
theorem exists_feasibleSolution [Fintype W] {G : SimpleGraph W} (hconn : G.Connected) (O : W)
    {k : ℕ} (hk : 1 ≤ k) : Nonempty (FeasibleSolution G O k) := by
  classical
  let L : List W := (terminals O).toList
  have hnodup : L.Nodup := Finset.nodup_toList _
  let mkTour : W → ServedTour G O := fun v =>
    if hv : v = O then
      ⟨Walk.nil, ∅, by simp, by simp⟩
    else
      let p : G.Walk O v := Classical.choose (hconn.exists_walk_length_eq_dist O v)
      ⟨p.append p.reverse, {v},
        by intro u hu; simp only [Finset.mem_singleton] at hu; exact hu ▸ hv,
        by
          intro u hu
          simp only [Finset.mem_singleton] at hu
          subst hu
          exact (Walk.mem_support_append_iff p p.reverse).mpr (Or.inl p.end_mem_support)⟩
  refine ⟨⟨L.map mkTour, ?_, ?_, ?_⟩⟩
  · intro t ht
    rw [List.mem_map] at ht
    obtain ⟨v, _, rfl⟩ := ht
    by_cases hv : v = O
    · simp [mkTour, hv]
    · simp [mkTour, hv, hk]
  · rw [List.pairwise_map]
    refine hnodup.imp fun {a b} hab => ?_
    by_cases ha : a = O <;> by_cases hb : b = O
    · exact absurd (ha.trans hb.symm) hab
    · simp [mkTour, ha, hb]
    · simp [mkTour, ha, hb]
    · simp [mkTour, ha, hb, hab]
  · intro v hv
    have hvL : v ∈ L := Finset.mem_toList.mpr (mem_terminals.mpr hv)
    refine ⟨mkTour v, List.mem_map_of_mem hvL, ?_⟩
    simp [mkTour, hv]

/-- The optimal cost $\mathrm{opt}$ of a graphic CVRP instance (`main.tex:136, 292`). -/
noncomputable def opt [Fintype W] (G : SimpleGraph W) (O : W) (k : ℕ) : ℕ :=
  sInf { c : ℕ | ∃ sol : FeasibleSolution G O k, sol.cost = c }

theorem opt_le_cost [Fintype W] {G : SimpleGraph W} {O : W} {k : ℕ}
    (sol : FeasibleSolution G O k) : opt G O k ≤ sol.cost :=
  Nat.sInf_le ⟨sol, rfl⟩

theorem exists_opt_solution [Fintype W] {G : SimpleGraph W} (hconn : G.Connected) (O : W)
    {k : ℕ} (hk : 1 ≤ k) : ∃ sol : FeasibleSolution G O k, sol.cost = opt G O k := by
  obtain ⟨sol₀⟩ := exists_feasibleSolution hconn O hk
  exact Nat.sInf_mem (s := { c : ℕ | ∃ sol : FeasibleSolution G O k, sol.cost = c })
    ⟨sol₀.cost, sol₀, rfl⟩

theorem card_terminals_le_opt [Fintype W] {G : SimpleGraph W} (hconn : G.Connected) (O : W)
    {k : ℕ} (hk : 1 ≤ k) : (terminals O).card ≤ opt G O k := by
  obtain ⟨sol, hsol⟩ := exists_opt_solution hconn O hk
  rw [← hsol]
  exact sol.card_terminals_le_cost

theorem opt_pos [Fintype W] {G : SimpleGraph W} (hconn : G.Connected) (O : W)
    {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ (terminals O).card) : 0 < opt G O k :=
  lt_of_lt_of_le (by omega) (card_terminals_le_opt hconn O hk)

/-! ### Graphic TSP tours and optimal TSP cost -/

/-- A traveling salesman tour on $V \cup \{O\}$ in $G$ is a closed walk starting and ending at
$O$ that visits every vertex of $G$ (`main.tex:160, 443`). -/
def IsTSPTour (G : SimpleGraph W) (O : W) (S : G.Walk O O) : Prop :=
  ∀ v : W, v ∈ S.support

theorem isTSPTour_iff {G : SimpleGraph W} {O : W} {S : G.Walk O O} :
    IsTSPTour G O S ↔ ∀ v : W, v ∈ S.support :=
  Iff.rfl

/-- Concatenate a list of depot-based walks into a single depot-based walk. -/
def concatWalks {G : SimpleGraph W} {O : W} : List (G.Walk O O) → G.Walk O O
  | [] => Walk.nil
  | w :: ws => w.append (concatWalks ws)

@[simp]
theorem length_concatWalks {G : SimpleGraph W} {O : W} (ws : List (G.Walk O O)) :
    (concatWalks ws).length = (ws.map Walk.length).sum := by
  induction ws with
  | nil => simp [concatWalks]
  | cons w rest ih => simp [concatWalks, ih]

theorem mem_support_concatWalks {G : SimpleGraph W} {O : W} {ws : List (G.Walk O O)}
    {w : G.Walk O O} (hw : w ∈ ws) {v : W} (hv : v ∈ w.support) :
    v ∈ (concatWalks ws).support := by
  induction ws with
  | nil => simp at hw
  | cons w' rest ih =>
    simp only [concatWalks, Walk.mem_support_append_iff]
    rcases List.mem_cons.mp hw with rfl | hrest
    · exact Or.inl hv
    · exact Or.inr (ih hrest)

/-- Concatenating all tours of a feasible CVRP solution produces a TSP tour of the same cost. -/
def FeasibleSolution.toTSPTour [Fintype W] {G : SimpleGraph W} {O : W} {k : ℕ}
    (sol : FeasibleSolution G O k) : G.Walk O O :=
  concatWalks (sol.tours.map ServedTour.walk)

theorem FeasibleSolution.length_toTSPTour [Fintype W] {G : SimpleGraph W} {O : W} {k : ℕ}
    (sol : FeasibleSolution G O k) : sol.toTSPTour.length = sol.cost := by
  simp only [FeasibleSolution.toTSPTour, FeasibleSolution.cost, length_concatWalks, List.map_map]
  rfl

theorem FeasibleSolution.isTSPTour_toTSPTour [Fintype W] {G : SimpleGraph W} {O : W} {k : ℕ}
    (sol : FeasibleSolution G O k) : IsTSPTour G O sol.toTSPTour := by
  intro v
  by_cases hv : v = O
  · subst hv
    exact sol.toTSPTour.start_mem_support
  · obtain ⟨t, ht, hvt⟩ := sol.covers_all v hv
    exact mem_support_concatWalks (List.mem_map_of_mem ht) (t.served_subset_support v hvt)

theorem exists_isTSPTour [Finite W] {G : SimpleGraph W} (hconn : G.Connected) (O : W) :
    ∃ S : G.Walk O O, IsTSPTour G O S := by
  have := Fintype.ofFinite W
  obtain ⟨sol⟩ := exists_feasibleSolution hconn O (k := 1) le_rfl
  exact ⟨sol.toTSPTour, sol.isTSPTour_toTSPTour⟩

/-- The optimal cost $\mathrm{opt}_{\mathrm{TSP}}$ of a graphic traveling salesman tour on
$G$ (`main.tex:160`). -/
noncomputable def optTSP (G : SimpleGraph W) (O : W) : ℕ :=
  sInf { c : ℕ | ∃ S : G.Walk O O, IsTSPTour G O S ∧ S.length = c }

theorem optTSP_le_length {G : SimpleGraph W} {O : W} {S : G.Walk O O}
    (hS : IsTSPTour G O S) : optTSP G O ≤ S.length :=
  Nat.sInf_le ⟨S, hS, rfl⟩

theorem exists_optTSP_tour [Finite W] {G : SimpleGraph W} (hconn : G.Connected) (O : W) :
    ∃ S : G.Walk O O, IsTSPTour G O S ∧ S.length = optTSP G O := by
  obtain ⟨S₀, hS₀⟩ := exists_isTSPTour hconn O
  exact Nat.sInf_mem (s := { c : ℕ | ∃ S : G.Walk O O, IsTSPTour G O S ∧ S.length = c })
    ⟨S₀.length, S₀, hS₀, rfl⟩

/-- $\mathrm{opt}_{\mathrm{TSP}} \le \mathrm{opt}$ (`main.tex:461`). -/
theorem optTSP_le_opt [Fintype W] {G : SimpleGraph W} (hconn : G.Connected) (O : W)
    {k : ℕ} (hk : 1 ≤ k) : optTSP G O ≤ opt G O k := by
  obtain ⟨sol, hsol⟩ := exists_opt_solution hconn O hk
  rw [← hsol, ← sol.length_toTSPTour]
  exact optTSP_le_length sol.isTSPTour_toTSPTour

/-- Rotating a spanning closed walk to start at another vertex preserves length and support. -/
theorem exists_rotate_isTSPTour {G : SimpleGraph W} {O₁ : W} {S : G.Walk O₁ O₁}
    (hS : IsTSPTour G O₁ S) (O₂ : W) :
    ∃ S' : G.Walk O₂ O₂, IsTSPTour G O₂ S' ∧ S'.length = S.length := by
  classical
  have hO₂ : O₂ ∈ S.support := hS O₂
  let p₁ : G.Walk O₁ O₂ := S.takeUntil O₂ hO₂
  let p₂ : G.Walk O₂ O₁ := S.dropUntil O₂ hO₂
  have hspec : p₁.append p₂ = S := Walk.take_spec S hO₂
  refine ⟨p₂.append p₁, ?_, ?_⟩
  · intro v
    have hv : v ∈ (p₁.append p₂).support := hspec.symm ▸ hS v
    rw [Walk.mem_support_append_iff] at hv ⊢
    exact hv.symm
  · have hlen : p₁.length + p₂.length = S.length := by
      have := congrArg Walk.length hspec
      simpa [Walk.length_append] using this
    rw [Walk.length_append, Nat.add_comm, hlen]

/-- The optimal graphic TSP cost does not depend on the choice of starting vertex. -/
theorem optTSP_eq_of_depot [Finite W] {G : SimpleGraph W} (hconn : G.Connected) (O₁ O₂ : W) :
    optTSP G O₁ = optTSP G O₂ := by
  apply le_antisymm
  · obtain ⟨S₂, hS₂, hlen⟩ := exists_optTSP_tour hconn O₂
    obtain ⟨S₁, hS₁, hlen'⟩ := exists_rotate_isTSPTour hS₂ O₁
    exact (optTSP_le_length hS₁).trans (hlen'.trans hlen).le
  · obtain ⟨S₁, hS₁, hlen⟩ := exists_optTSP_tour hconn O₁
    obtain ⟨S₂, hS₂, hlen'⟩ := exists_rotate_isTSPTour hS₁ O₂
    exact (optTSP_le_length hS₂).trans (hlen'.trans hlen).le

/-- Any TSP tour on a graph with at least 2 vertices has length at least `|V(G)|`. -/
theorem card_le_length_of_isTSPTour [Fintype W] {G : SimpleGraph W} {O : W} {S : G.Walk O O}
    (hS : IsTSPTour G O S) (hcard : 2 ≤ Fintype.card W) : Fintype.card W ≤ S.length := by
  classical
  have hne : ∃ v : W, v ≠ O := by
    by_contra h
    push Not at h
    have : Subsingleton W := ⟨fun a b => (h a).trans (h b).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr this
    omega
  obtain ⟨v, hv⟩ := hne
  cases hw : S with
  | nil =>
    have hvmem := hS v
    rw [hw, Walk.support_nil, List.mem_singleton] at hvmem
    exact absurd hvmem hv
  | @cons _ u _ hadj rest =>
    have hcov : Finset.univ ⊆ rest.support.toFinset := by
      intro x _
      by_cases hx : x = O
      · subst hx
        exact List.mem_toFinset.mpr rest.end_mem_support
      · have hmem : x ∈ (Walk.cons hadj rest).support := hw ▸ hS x
        simp only [Walk.support_cons, List.mem_cons] at hmem
        rcases hmem with rfl | hrest
        · exact absurd rfl hx
        · exact List.mem_toFinset.mpr hrest
    have h1 : Fintype.card W ≤ rest.support.toFinset.card := by
      simpa [Finset.card_univ] using Finset.card_le_card hcov
    have h2 : rest.support.toFinset.card ≤ rest.support.length := List.toFinset_card_le _
    have h3 : rest.support.length = rest.length + 1 := rest.length_support
    simp only [Walk.length_cons]
    omega

theorem card_le_optTSP [Fintype W] {G : SimpleGraph W} (hconn : G.Connected) (O : W)
    (hcard : 2 ≤ Fintype.card W) : Fintype.card W ≤ optTSP G O := by
  obtain ⟨S, hS, hlen⟩ := exists_optTSP_tour hconn O
  rw [← hlen]
  exact card_le_length_of_isTSPTour hS hcard

end Papers.arxiv_2210_09806
