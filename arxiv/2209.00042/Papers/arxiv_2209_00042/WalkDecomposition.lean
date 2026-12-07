module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fernando H. C. Dias, Lucia Williams, Brendan Mumey, and Alexandru I. Tomescu, "Minimum Flow
Decomposition in Graphs with Cycles using Integer Linear Programming", arXiv:2209.00042 (v4),
https://arxiv.org/abs/2209.00042. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_00042.Network

/-!
# Edge-Cardinality Bound for Flow Decompositions into $s$–$t$ Walks

Proves that every finite flow network `N` admits an `s`–`t` walk flow decomposition of size at
most `|E|` (`exists_fdw_le_card_edges`, Section 2.2 of `arXiv:2209.00042v4`) by iteratively
splicing closed cycles into `s`–`t` walks, together with reusable walk-splicing and edge-count
lemmas used in `WalkReachabilityILP`.
-/

@[expose] public section

open Finset Relation TauCeti

namespace Papers.arxiv_2209_00042

lemma start_mem_vertices {V : Type*} {Q : V → V → Type*} {a : V} :
    ∀ {b : V} (p : ArrowWalk Q a b), a ∈ p.vertices
  | _, .nil _ => by simp
  | _, .cons q _ => by
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
    exact .inl (start_mem_vertices q)

lemma arrowWalk_splice_at_vertex {V : Type*} {D : Digraph V}
    [DecidableEq (Σ u v : V, D.AdjHom u v)] {s y : V} :
    ∀ {t : V} (w : ArrowWalk D.AdjHom s t), y ∈ w.vertices → ∀ c : ArrowWalk D.AdjHom y y,
      ∃ w' : ArrowWalk D.AdjHom s t,
        ∀ a : Σ u v : V, D.AdjHom u v, w'.arrows.count a = w.arrows.count a + c.arrows.count a
  | _, .nil _, hy, c => by
    simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hy
    subst hy
    exact ⟨c, fun a ↦ by simp⟩
  | _, .cons q e, hy, c => by
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · obtain ⟨q', hq'⟩ := arrowWalk_splice_at_vertex q hy c
      refine ⟨q'.cons e, fun a ↦ ?_⟩
      simp only [ArrowWalk.arrows_cons, List.count_append, List.count_singleton]
      rw [hq' a]
      omega
    · refine ⟨(q.cons e).comp c, fun a ↦ ?_⟩
      simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_comp, List.count_append,
        List.count_singleton]

lemma closed_arrowWalk_repeat {V : Type*} {D : Digraph V}
    [DecidableEq (Σ u v : V, D.AdjHom u v)] {y : V} (c : ArrowWalk D.AdjHom y y) (m : ℕ) :
    ∃ cm : ArrowWalk D.AdjHom y y,
      ∀ a : Σ u v : V, D.AdjHom u v, cm.arrows.count a = m * c.arrows.count a := by
  induction m with
  | zero =>
    refine ⟨ArrowWalk.nil y, fun a ↦ ?_⟩
    simp
  | succ k ih =>
    obtain ⟨ck, hck⟩ := ih
    refine ⟨ck.comp c, fun a ↦ ?_⟩
    rw [ArrowWalk.arrows_comp, List.count_append, hck a, Nat.succ_mul]

lemma exists_common_vertex_of_cycles_of_reachable {V : Type*}
    {D : Digraph V} (s : V)
    (W : List (Σ a b : V, ArrowWalk D.AdjHom a b)) (hW_s : ∃ w ∈ W, s ∈ w.2.2.vertices)
    (C : List (Σ y : V, ArrowWalk D.AdjHom y y)) (hC_ne : C ≠ [])
    (hC_pos : ∀ c ∈ C, ∃ a : Σ u v : V, D.AdjHom u v, a ∈ c.2.arrows)
    (hreach : ∀ c ∈ C, ∀ y ∈ c.2.vertices,
      ReflTransGen (fun p q ↦ ∃ e : D.AdjHom p q,
        (∃ w ∈ W, (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ w.2.2.arrows) ∨
        (∃ c' ∈ C, (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ c'.2.arrows)) s y) :
    ∃ w ∈ W, ∃ c ∈ C, ∃ y : V, y ∈ w.2.2.vertices ∧ y ∈ c.2.vertices := by
  classical
  obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil C hC_ne
  obtain ⟨⟨u₀, _, _⟩, he₀⟩ := hC_pos c₀ hc₀
  have hu₀_cycle : u₀ ∈ c₀.2.vertices := (mem_vertices_of_mem_arrows c₀.2 he₀).1
  have hr := hreach c₀ hc₀ u₀ hu₀_cycle
  have hstep : ∀ x : V, ReflTransGen (fun p q ↦ ∃ e : D.AdjHom p q,
      (∃ w ∈ W, (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ w.2.2.arrows) ∨
      (∃ c' ∈ C, (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ c'.2.arrows)) s x →
      (∃ c ∈ C, x ∈ c.2.vertices) →
      ∃ w ∈ W, ∃ c ∈ C, ∃ y : V, y ∈ w.2.2.vertices ∧ y ∈ c.2.vertices := by
    intro x hx
    induction hx with
    | refl =>
      intro ⟨c, hc, hsc⟩
      obtain ⟨w₀, hw₀, hsw₀⟩ := hW_s
      exact ⟨w₀, hw₀, c, hc, s, hsw₀, hsc⟩
    | @tail p q _ hadj ih =>
      intro ⟨cq, hcq, hqcq⟩
      by_cases hp_in_C : ∃ cp ∈ C, p ∈ cp.2.vertices
      · exact ih hp_in_C
      · obtain ⟨e, he⟩ := hadj
        rcases he with ⟨w, hw, hew⟩ | ⟨c', hc', hec'⟩
        · exact ⟨w, hw, cq, hcq, q, (mem_vertices_of_mem_arrows w.2.2 hew).2, hqcq⟩
        · exact absurd ⟨c', hc', (mem_vertices_of_mem_arrows c'.2 hec').1⟩ hp_in_C
  exact hstep u₀ hr ⟨c₀, hc₀, hu₀_cycle⟩

private lemma exists_common_vertex_of_cycles {V : Type*} [Fintype V]
    (N : FlowNetwork V)
    (W : List (Σ a b : V, ArrowWalk N.digraph.AdjHom a b)) (hW_ne : W ≠ [])
    (hW_start : ∀ w ∈ W, w.1 = N.source)
    (C : List (Σ y : V, ArrowWalk N.digraph.AdjHom y y)) (hC_ne : C ≠ [])
    (hC_pos : ∀ c ∈ C, ∃ a : Σ u v : V, N.digraph.AdjHom u v, a ∈ c.2.arrows)
    (hcov : ∀ u v : V, (e : N.digraph.AdjHom u v) →
      (∃ w ∈ W, (⟨u, v, e⟩ : Σ x y : V, N.digraph.AdjHom x y) ∈ w.2.2.arrows) ∨
      (∃ c ∈ C, (⟨u, v, e⟩ : Σ x y : V, N.digraph.AdjHom x y) ∈ c.2.arrows)) :
    ∃ w ∈ W, ∃ c ∈ C, ∃ y : V, y ∈ w.2.2.vertices ∧ y ∈ c.2.vertices := by
  obtain ⟨w₀, hw₀⟩ := List.exists_mem_of_ne_nil W hW_ne
  refine exists_common_vertex_of_cycles_of_reachable N.source W
    ⟨w₀, hw₀, hW_start w₀ hw₀ ▸ start_mem_vertices w₀.2.2⟩ C hC_ne hC_pos ?_
  intro _ _ y _
  exact (N.reachable_from_source y).lift (fun x ↦ x) fun _ _ hadj ↦ ⟨⟨hadj⟩, hcov _ _ ⟨hadj⟩⟩

private def walkListEdgeCount {V : Type*} (D : Digraph V)
    [DecidableEq (Σ u v : V, D.AdjHom u v)]
    (W : List ((Σ a b : V, ArrowWalk D.AdjHom a b) × ℕ)) (a : Σ u v : V, D.AdjHom u v) : ℤ :=
  (W.map fun x ↦ (x.2 : ℤ) * ((x.1.2.2.arrows.count a : ℕ) : ℤ)).sum

/-- Total multiplicity of arrow `a` across a weighted list `C` of closed walks. -/
def cycleListEdgeCount {V : Type*} (D : Digraph V)
    [DecidableEq (Σ u v : V, D.AdjHom u v)]
    (C : List ((Σ y : V, ArrowWalk D.AdjHom y y) × ℕ)) (a : Σ u v : V, D.AdjHom u v) : ℤ :=
  (C.map fun c ↦ (c.2 : ℤ) * ((c.1.2.arrows.count a : ℕ) : ℤ)).sum

@[simp]
private lemma walkListEdgeCount_nil {V : Type*} (D : Digraph V)
    [DecidableEq (Σ u v : V, D.AdjHom u v)] (a : Σ u v : V, D.AdjHom u v) :
    walkListEdgeCount D [] a = 0 := rfl

@[simp]
private lemma walkListEdgeCount_cons {V : Type*} (D : Digraph V)
    [DecidableEq (Σ u v : V, D.AdjHom u v)] (x : (Σ a b : V, ArrowWalk D.AdjHom a b) × ℕ)
    (W : List ((Σ a b : V, ArrowWalk D.AdjHom a b) × ℕ)) (a : Σ u v : V, D.AdjHom u v) :
    walkListEdgeCount D (x :: W) a =
      (x.2 : ℤ) * ((x.1.2.2.arrows.count a : ℕ) : ℤ) + walkListEdgeCount D W a := by
  simp [walkListEdgeCount]

@[simp]
private lemma walkListEdgeCount_append {V : Type*} (D : Digraph V)
    [DecidableEq (Σ u v : V, D.AdjHom u v)]
    (W₁ W₂ : List ((Σ a b : V, ArrowWalk D.AdjHom a b) × ℕ)) (a : Σ u v : V, D.AdjHom u v) :
    walkListEdgeCount D (W₁ ++ W₂) a = walkListEdgeCount D W₁ a + walkListEdgeCount D W₂ a := by
  simp [walkListEdgeCount]

@[simp]
lemma cycleListEdgeCount_nil {V : Type*} (D : Digraph V)
    [DecidableEq (Σ u v : V, D.AdjHom u v)] (a : Σ u v : V, D.AdjHom u v) :
    cycleListEdgeCount D [] a = 0 := rfl

@[simp]
lemma cycleListEdgeCount_cons {V : Type*} (D : Digraph V)
    [DecidableEq (Σ u v : V, D.AdjHom u v)] (c : (Σ y : V, ArrowWalk D.AdjHom y y) × ℕ)
    (C : List ((Σ y : V, ArrowWalk D.AdjHom y y) × ℕ)) (a : Σ u v : V, D.AdjHom u v) :
    cycleListEdgeCount D (c :: C) a =
      (c.2 : ℤ) * ((c.1.2.arrows.count a : ℕ) : ℤ) + cycleListEdgeCount D C a := by
  simp [cycleListEdgeCount]

@[simp]
lemma cycleListEdgeCount_append {V : Type*} (D : Digraph V)
    [DecidableEq (Σ u v : V, D.AdjHom u v)]
    (C₁ C₂ : List ((Σ y : V, ArrowWalk D.AdjHom y y) × ℕ)) (a : Σ u v : V, D.AdjHom u v) :
    cycleListEdgeCount D (C₁ ++ C₂) a = cycleListEdgeCount D C₁ a + cycleListEdgeCount D C₂ a := by
  simp [cycleListEdgeCount]

private lemma mem_walkList_of_walkListEdgeCount_pos {V : Type*} (D : Digraph V)
    [DecidableEq (Σ u v : V, D.AdjHom u v)]
    (W : List ((Σ a b : V, ArrowWalk D.AdjHom a b) × ℕ))
    (a : Σ u v : V, D.AdjHom u v) (hpos : 0 < walkListEdgeCount D W a) :
    ∃ x ∈ W, a ∈ x.1.2.2.arrows := by
  induction W with
  | nil => simp at hpos
  | cons x W ih =>
    rw [walkListEdgeCount_cons] at hpos
    by_cases ha : a ∈ x.1.2.2.arrows
    · exact ⟨x, List.mem_cons_self, ha⟩
    · have hcnt : x.1.2.2.arrows.count a = 0 := List.count_eq_zero.mpr ha
      rw [hcnt, Nat.cast_zero, mul_zero, zero_add] at hpos
      obtain ⟨y, hy, hya⟩ := ih hpos
      exact ⟨y, List.mem_cons_of_mem _ hy, hya⟩

lemma mem_cycleList_of_cycleListEdgeCount_pos {V : Type*} (D : Digraph V)
    [DecidableEq (Σ u v : V, D.AdjHom u v)]
    (C : List ((Σ y : V, ArrowWalk D.AdjHom y y) × ℕ))
    (a : Σ u v : V, D.AdjHom u v) (hpos : 0 < cycleListEdgeCount D C a) :
    ∃ c ∈ C, a ∈ c.1.2.arrows := by
  induction C with
  | nil => simp at hpos
  | cons c C ih =>
    rw [cycleListEdgeCount_cons] at hpos
    by_cases ha : a ∈ c.1.2.arrows
    · exact ⟨c, List.mem_cons_self, ha⟩
    · have hcnt : c.1.2.arrows.count a = 0 := List.count_eq_zero.mpr ha
      rw [hcnt, Nat.cast_zero, mul_zero, zero_add] at hpos
      obtain ⟨c', hc', hca⟩ := ih hpos
      exact ⟨c', List.mem_cons_of_mem _ hc', hca⟩

private lemma exists_split_arrowWalk {V : Type*} {D : Digraph V}
    [DecidableEq (Σ u v : V, D.AdjHom u v)] {x y : V} :
    ∀ {z : V} (p : ArrowWalk D.AdjHom x z), y ∈ p.vertices →
      ∃ (p₁ : ArrowWalk D.AdjHom x y) (p₂ : ArrowWalk D.AdjHom y z),
        ∀ a : Σ u v : V, D.AdjHom u v, p.arrows.count a = p₁.arrows.count a + p₂.arrows.count a
  | _, .nil _, hy => by
    simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hy
    subst hy
    exact ⟨.nil _, .nil _, fun a ↦ by simp⟩
  | _, .cons q e, hy => by
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · obtain ⟨q₁, q₂, hq⟩ := exists_split_arrowWalk q hy
      exact ⟨q₁, q₂.cons e, fun a ↦ by simp [hq a]; omega⟩
    · exact ⟨q.cons e, .nil _, fun a ↦ by simp⟩

lemma exists_closed_arrowWalk_at_vertex {V : Type*} {D : Digraph V}
    [DecidableEq (Σ u v : V, D.AdjHom u v)] {x y : V} (c : ArrowWalk D.AdjHom x x)
    (hy : y ∈ c.vertices) :
    ∃ c' : ArrowWalk D.AdjHom y y,
      ∀ a : Σ u v : V, D.AdjHom u v, c'.arrows.count a = c.arrows.count a := by
  obtain ⟨c₁, c₂, hc⟩ := exists_split_arrowWalk c hy
  exact ⟨c₂.comp c₁, fun a ↦ by rw [ArrowWalk.arrows_comp, List.count_append, hc a]; omega⟩

lemma exists_arrow_mem_of_mem_vertices_of_length_pos {V : Type*} {Q : V → V → Type*}
    {s y : V} :
    ∀ {t : V} (p : ArrowWalk Q s t), 0 < p.length → y ∈ p.vertices →
      ∃ a b : V, ∃ e : Q a b, (⟨a, b, e⟩ : Σ u v : V, Q u v) ∈ p.arrows ∧ (y = a ∨ y = b)
  | _, .nil _, hlen, _ => by simp at hlen
  | _, .cons (.nil _) e, _, hy => by
    rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
      List.mem_append, List.mem_singleton, List.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨_, _, e, by simp, .inl rfl⟩
    · exact ⟨_, _, e, by simp, .inr rfl⟩
  | _, .cons (.cons q' e') e, _, hy => by
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · obtain ⟨a, b, e₀, he₀, hab⟩ :=
        exists_arrow_mem_of_mem_vertices_of_length_pos (q'.cons e') (by simp) hy
      exact ⟨a, b, e₀, by rw [ArrowWalk.arrows_cons, List.mem_append]; exact .inl he₀, hab⟩
    · exact ⟨_, _, e, by simp, .inr rfl⟩

lemma walkAssignment_eq_count' {V : Type*} {D : Digraph V}
    [DecidableEq (Σ u v : V, D.AdjHom u v)] {u v : V}
    (p : ArrowWalk D.AdjHom u v) (w : ℤ) {a b : V} (e : D.AdjHom a b) :
    walkAssignment p w e = w * ((p.arrows.count ⟨a, b, e⟩ : ℕ) : ℤ) := by
  rw [walkAssignment_apply, nsmul_eq_mul, mul_comm]
  convert rfl

lemma assignment_list_sum_apply {V : Type*} {Q : V → V → Type*} {K : Type*}
    [AddCommMonoid K] (L : List (Assignment Q K)) {u v : V} (e : Q u v) :
    L.sum e = (L.map fun f : Assignment Q K ↦ f e).sum := by
  induction L with
  | nil => rfl
  | cons f L ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons, ← ih]
    rfl

lemma assignment_fin_sum_apply {V : Type*} {Q : V → V → Type*} {K : Type*}
    [AddCommMonoid K] (n : ℕ) (f : Fin n → Assignment Q K) {u v : V} (e : Q u v) :
    (∑ i : Fin n, f i) e = ∑ i : Fin n, f i e := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← ih (fun i ↦ f i.succ)]
    rfl

private lemma splice_single_cycle {V : Type*} [Fintype V] (N : FlowNetwork V)
    [DecidableEq (Σ u v : V, N.digraph.AdjHom u v)] (b : ℕ)
    (W : List ((Σ a b : V, ArrowWalk N.digraph.AdjHom a b) × ℕ))
    (C : List ((Σ y : V, ArrowWalk N.digraph.AdjHom y y) × ℕ))
    (hlen : C.length = b + 1) (hne_imp : C ≠ [] → W ≠ [])
    (hW_ok : ∀ x ∈ W, 0 < x.2 ∧ x.1.1 = N.source ∧ x.1.2.1 = N.sink)
    (hC_ok : ∀ c ∈ C, 0 < c.2 ∧ ∃ a : Σ u v : V, N.digraph.AdjHom u v, a ∈ c.1.2.arrows)
    (hsum : ∀ a : Σ u v : V, N.digraph.AdjHom u v,
      walkListEdgeCount N.digraph W a + cycleListEdgeCount N.digraph C a = (N.flow a.2.2 : ℤ)) :
    ∃ (W' : List ((Σ a b : V, ArrowWalk N.digraph.AdjHom a b) × ℕ))
      (C' : List ((Σ y : V, ArrowWalk N.digraph.AdjHom y y) × ℕ)),
      C'.length = b ∧
      W'.length + C'.length ≤ W.length + C.length ∧
      (C' ≠ [] → W' ≠ []) ∧
      (∀ x ∈ W', 0 < x.2 ∧ x.1.1 = N.source ∧ x.1.2.1 = N.sink) ∧
      (∀ c ∈ C', 0 < c.2 ∧ ∃ a : Σ u v : V, N.digraph.AdjHom u v, a ∈ c.1.2.arrows) ∧
      (∀ a : Σ u v : V, N.digraph.AdjHom u v,
        walkListEdgeCount N.digraph W' a + cycleListEdgeCount N.digraph C' a =
          (N.flow a.2.2 : ℤ)) := by
  have hC_ne : C ≠ [] := by intro h; simp [h] at hlen
  have hW_ne : W ≠ [] := hne_imp hC_ne
  have hcov : ∀ u v : V, (e : N.digraph.AdjHom u v) →
      (∃ w ∈ W.map Prod.fst, (⟨u, v, e⟩ : Σ x y : V, N.digraph.AdjHom x y) ∈ w.2.2.arrows) ∨
      (∃ c ∈ C.map Prod.fst, (⟨u, v, e⟩ : Σ x y : V, N.digraph.AdjHom x y) ∈ c.2.arrows) := by
    intro u v e
    have hsa := hsum ⟨u, v, e⟩
    have hpos : (0 : ℤ) < walkListEdgeCount N.digraph W ⟨u, v, e⟩ +
        cycleListEdgeCount N.digraph C ⟨u, v, e⟩ := by
      rw [hsa]; exact Int.natCast_pos.mpr (N.flow_pos e)
    by_cases hw : (0 : ℤ) < walkListEdgeCount N.digraph W ⟨u, v, e⟩
    · left
      obtain ⟨x, hx, hxa⟩ := mem_walkList_of_walkListEdgeCount_pos N.digraph W ⟨u, v, e⟩ hw
      exact ⟨x.1, List.mem_map.mpr ⟨x, hx, rfl⟩, hxa⟩
    · right
      obtain ⟨c, hc', hca⟩ :=
        mem_cycleList_of_cycleListEdgeCount_pos N.digraph C ⟨u, v, e⟩ (by omega)
      exact ⟨c.1, List.mem_map.mpr ⟨c, hc', rfl⟩, hca⟩
  obtain ⟨w₀, hw₀, c₀, hc₀, y, hyw, hyc⟩ :=
    exists_common_vertex_of_cycles N (W.map Prod.fst)
      (fun h ↦ hW_ne (List.map_eq_nil_iff.mp h))
      (fun w hw ↦ by
        obtain ⟨⟨w', k⟩, hmem, rfl⟩ := List.mem_map.mp hw
        exact (hW_ok _ hmem).2.1)
      (C.map Prod.fst)
      (fun h ↦ hC_ne (List.map_eq_nil_iff.mp h))
      (fun c hc ↦ by
        obtain ⟨⟨c', m⟩, hmem, rfl⟩ := List.mem_map.mp hc
        exact (hC_ok _ hmem).2)
      hcov
  obtain ⟨⟨w₁, kw⟩, hmemW, rfl⟩ := List.mem_map.mp hw₀
  obtain ⟨⟨c₁, kc⟩, hmemC, rfl⟩ := List.mem_map.mp hc₀
  obtain ⟨kw_pos, hw_src, hw_dst⟩ := hW_ok (w₁, kw) hmemW
  obtain ⟨kc_pos, _⟩ := hC_ok (c₁, kc) hmemC
  obtain ⟨W_pre, W_post, hW_eq⟩ := List.append_of_mem hmemW
  obtain ⟨C_pre, C_post, hC_eq⟩ := List.append_of_mem hmemC
  let C_rem := C_pre ++ C_post
  have hC_rem_len : C_rem.length = b := by
    rw [hC_eq, List.length_append, List.length_cons] at hlen
    rw [List.length_append]
    omega
  obtain ⟨c_y, hc_y⟩ := exists_closed_arrowWalk_at_vertex c₁.2 hyc
  obtain ⟨c_rep, hc_rep⟩ := closed_arrowWalk_repeat c_y kc
  rcases w₁ with ⟨a_w, b_w, p_w⟩
  dsimp only at hw_src hw_dst hyw
  subst hw_src hw_dst
  obtain ⟨w_spliced, hw_spliced⟩ := arrowWalk_splice_at_vertex p_w hyw c_rep
  let W_rem := W_pre ++ W_post
  let W_new : List ((Σ a b : V, ArrowWalk N.digraph.AdjHom a b) × ℕ) :=
    if kw = 1 then
      (⟨N.source, N.sink, w_spliced⟩, 1) :: W_rem
    else
      (⟨N.source, N.sink, w_spliced⟩, 1) :: (⟨N.source, N.sink, p_w⟩, kw - 1) :: W_rem
  have hW_rem_len : W_rem.length + 1 = W.length := by
    simp only [W_rem, hW_eq, List.length_append, List.length_cons]
    omega
  have hlen_le : W_new.length + C_rem.length ≤ W.length + C.length := by
    dsimp only [W_new]
    split_ifs <;> simp only [List.length_cons] <;> omega
  have hW_rem_ok : ∀ x ∈ W_rem, 0 < x.2 ∧ x.1.1 = N.source ∧ x.1.2.1 = N.sink := by
    intro x hx
    refine hW_ok x (hW_eq ▸ ?_)
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  refine ⟨W_new, C_rem, hC_rem_len, hlen_le,
    fun _ ↦ by dsimp only [W_new]; split_ifs <;> simp,
    fun x hx ↦ ?_, fun c hc ↦ ?_, fun a ↦ ?_⟩
  · dsimp only [W_new] at hx
    split_ifs at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨Nat.one_pos, rfl, rfl⟩
      · exact hW_rem_ok x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨Nat.one_pos, rfl, rfl⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨by omega, rfl, rfl⟩
        · exact hW_rem_ok x hx
  · refine hC_ok c (hC_eq ▸ ?_)
    rcases List.mem_append.mp hc with hc | hc
    · exact List.mem_append_left _ hc
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)
  · have hsa := hsum a
    have hW_split : walkListEdgeCount N.digraph W a =
        (kw : ℤ) * ((p_w.arrows.count a : ℕ) : ℤ) + walkListEdgeCount N.digraph W_rem a := by
      rw [hW_eq, walkListEdgeCount_append, walkListEdgeCount_cons, walkListEdgeCount_append]
      ring
    have hC_split : cycleListEdgeCount N.digraph C a =
        (kc : ℤ) * ((c₁.2.arrows.count a : ℕ) : ℤ) + cycleListEdgeCount N.digraph C_rem a := by
      rw [hC_eq, cycleListEdgeCount_append, cycleListEdgeCount_cons, cycleListEdgeCount_append]
      ring
    have hW_new_cnt : walkListEdgeCount N.digraph W_new a =
        (kw : ℤ) * ((p_w.arrows.count a : ℕ) : ℤ) + (kc : ℤ) * ((c₁.2.arrows.count a : ℕ) : ℤ) +
          walkListEdgeCount N.digraph W_rem a := by
      dsimp only [W_new]
      split_ifs with hkw
      · simp [walkListEdgeCount_cons, hw_spliced a, hc_rep a, hc_y a, hkw]
      · have hsub : ((kw - 1 : ℕ) : ℤ) = (kw : ℤ) - 1 := Int.ofNat_sub kw_pos
        simp [walkListEdgeCount_cons, hw_spliced a, hc_rep a, hc_y a, hsub]
        ring
    linarith [hsa, hW_split, hC_split, hW_new_cnt]

private lemma splice_cycles_into_walks {V : Type*} [Fintype V] (N : FlowNetwork V)
    [DecidableEq (Σ u v : V, N.digraph.AdjHom u v)] (b : ℕ) :
    ∀ (W : List ((Σ a b : V, ArrowWalk N.digraph.AdjHom a b) × ℕ))
      (C : List ((Σ y : V, ArrowWalk N.digraph.AdjHom y y) × ℕ)),
      C.length = b →
      (C ≠ [] → W ≠ []) →
      (∀ x ∈ W, 0 < x.2 ∧ x.1.1 = N.source ∧ x.1.2.1 = N.sink) →
      (∀ c ∈ C, 0 < c.2 ∧ ∃ a : Σ u v : V, N.digraph.AdjHom u v, a ∈ c.1.2.arrows) →
      (∀ a : Σ u v : V, N.digraph.AdjHom u v,
        walkListEdgeCount N.digraph W a + cycleListEdgeCount N.digraph C a =
          (N.flow a.2.2 : ℤ)) →
      ∃ W' : List ((Σ a b : V, ArrowWalk N.digraph.AdjHom a b) × ℕ),
        W'.length ≤ W.length + C.length ∧
        (∀ x ∈ W', 0 < x.2 ∧ x.1.1 = N.source ∧ x.1.2.1 = N.sink) ∧
        (∀ a : Σ u v : V, N.digraph.AdjHom u v,
          walkListEdgeCount N.digraph W' a = (N.flow a.2.2 : ℤ)) := by
  induction b with
  | zero =>
    intro W C hlen _ hW_ok _ hsum
    obtain rfl : C = [] := List.length_eq_zero_iff.mp hlen
    refine ⟨W, Nat.le_add_right _ _, hW_ok, fun a ↦ ?_⟩
    simpa using hsum a
  | succ b ih =>
    intro W C hlen hne_imp hW_ok hC_ok hsum
    obtain ⟨W', C', hlen', hlen_le, hne', hW', hC', hsum'⟩ :=
      splice_single_cycle N b W C hlen hne_imp hW_ok hC_ok hsum
    obtain ⟨W'', hlen'', hW'', hsum''⟩ := ih W' C' hlen' hne' hW' hC' hsum'
    exact ⟨W'', hlen''.trans hlen_le, hW'', hsum''⟩

/-- Every flow network `N` admits a flow decomposition into at most `|E|` `s`–`t` walks. -/
theorem exists_fdw_le_card_edges {V : Type*} [Fintype V] (N : FlowNetwork V) :
    HasFDW N (Fintype.card (Σ u v : V, N.digraph.AdjHom u v)) := by
  classical
  obtain ⟨D, _, _, hlen⟩ :=
    exists_pathCycleDecomposition (f := N.intFlow) ⊤ N.intFlow_nonneg
      fun _ _ _ ↦ AddSubgroup.mem_top _
  let W₀ : List ((Σ a b : V, ArrowWalk N.digraph.AdjHom a b) × ℕ) :=
    D.paths.map fun p ↦ (⟨p.source, p.target, p.walk⟩, p.weight.toNat)
  let C₀ : List ((Σ y : V, ArrowWalk N.digraph.AdjHom y y) × ℕ) :=
    D.cycles.map fun c ↦ (⟨c.base, c.walk⟩, c.weight.toNat)
  have hW₀_ok : ∀ x ∈ W₀, 0 < x.2 ∧ x.1.1 = N.source ∧ x.1.2.1 = N.sink := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hw := D.weight_pos_of_mem_paths p hp
    exact ⟨by omega, D.source_eq_of_mem_paths (f := N.toFlow) hp,
      D.target_eq_of_mem_paths (f := N.toFlow) hp⟩
  have hC₀_ok : ∀ c ∈ C₀, 0 < c.2 ∧ ∃ a : Σ u v : V, N.digraph.AdjHom u v, a ∈ c.1.2.arrows := by
    intro c hc
    obtain ⟨cyc, hcyc, rfl⟩ := List.mem_map.mp hc
    have hw := D.weight_pos_of_mem_cycles cyc hcyc
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (D.isCycle_walk cyc hcyc).arrows_ne_nil
    exact ⟨by omega, a, ha⟩
  have hW₀_sum : ∀ a : Σ u v : V, N.digraph.AdjHom u v,
      walkListEdgeCount N.digraph W₀ a = D.pathAssignment a.2.2 := by
    intro a
    rw [PathCycleDecomposition.pathAssignment_def, assignment_list_sum_apply]
    simp only [walkListEdgeCount, W₀, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp ↦ ?_
    have hw := D.weight_pos_of_mem_paths p hp
    simp [WeightedWalk.assignment_def, walkAssignment_eq_count, Int.toNat_of_nonneg hw.le]
  have hC₀_sum : ∀ a : Σ u v : V, N.digraph.AdjHom u v,
      cycleListEdgeCount N.digraph C₀ a = D.cycleAssignment a.2.2 := by
    intro a
    rw [PathCycleDecomposition.cycleAssignment_def, assignment_list_sum_apply]
    simp only [cycleListEdgeCount, C₀, List.map_map]
    congr 1
    refine List.map_congr_left fun cyc hcyc ↦ ?_
    have hw := D.weight_pos_of_mem_cycles cyc hcyc
    simp [WeightedClosedWalk.assignment_def, walkAssignment_eq_count, Int.toNat_of_nonneg hw.le]
  have hsum₀ : ∀ a : Σ u v : V, N.digraph.AdjHom u v,
      walkListEdgeCount N.digraph W₀ a + cycleListEdgeCount N.digraph C₀ a =
        (N.flow a.2.2 : ℤ) := by
    intro a
    rw [hW₀_sum a, hC₀_sum a]
    exact congrFun (congrFun (congrFun D.pathAssignment_add_cycleAssignment a.1) a.2.1) a.2.2
  have hne_imp : C₀ ≠ [] → W₀ ≠ [] := by
    intro hC_ne hW_nil
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil C₀ hC_ne
    obtain ⟨_, ⟨⟨u₀, v₀, e₀⟩, _⟩⟩ := hC₀_ok c hc
    have hne_st : N.source ≠ N.sink :=
      N.source_ne_sink_of_nonempty_edge ⟨⟨u₀, v₀, e₀⟩⟩
    have hex_neg : excessAt N.intFlow N.source < 0 := by
      have hs_eq := sum_excessAt_eq_arrowSum_sub N.intFlow {N.source}
      rw [Finset.sum_singleton] at hs_eq
      have hs_in0 : arrowSum N.intFlow {N.source}ᶜ {N.source} = 0 := by
        rw [arrowSum_def]
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y hy ↦
          Finset.sum_eq_zero fun e _ ↦ by
            rw [Finset.mem_singleton] at hy
            subst hy
            exact absurd e.down (N.isSource_source x)
      have hs_out_pos : 0 < arrowSum N.intFlow {N.source} {N.source}ᶜ := by
        obtain ⟨y₀, e_s, he_s⟩ :
            ∃ y₀ : V, ∃ e_s : N.digraph.AdjHom N.source y₀, 0 < N.intFlow e_s := by
          rcases eq_or_ne u₀ N.source with rfl | hu₀
          · exact ⟨v₀, e₀, N.intFlow_pos e₀⟩
          · obtain ⟨p⟩ := N.weaklyConnected N.source u₀
            cases p with
            | nil => exact absurd rfl hu₀
            | @cons _ b _ hadj _ =>
              rcases hadj.2 with hab | hba
              · exact ⟨b, ⟨hab⟩, N.intFlow_pos ⟨hab⟩⟩
              · exact absurd hba (N.isSource_source b)
        have hy_ne : y₀ ≠ N.source := fun h ↦ N.isSource_source N.source (h ▸ e_s.down)
        exact lt_of_lt_of_le he_s (apply_le_arrowSum N.intFlow_nonneg
          (Finset.mem_singleton_self N.source) (Finset.mem_compl.mpr (by simpa using hy_ne)) e_s)
      omega
    have hD_paths_nil : D.paths = [] := by simpa [W₀] using hW_nil
    have hpa : D.pathAssignment = 0 := by
      rw [PathCycleDecomposition.pathAssignment_def, hD_paths_nil]
      simp
    have hcyc_bal : excessAt D.cycleAssignment N.source = 0 :=
      (isCirculation_iff _).mp D.isCirculation_cycleAssignment N.source
    have htot := congrArg (fun g ↦ excessAt g N.source) D.pathAssignment_add_cycleAssignment
    rw [excessAt_add, hpa, excessAt_zero, zero_add, hcyc_bal] at htot
    omega
  obtain ⟨W', hlen', hW'_ok, hW'_sum⟩ :=
    splice_cycles_into_walks N C₀.length W₀ C₀ rfl hne_imp hW₀_ok hC₀_ok hsum₀
  have hm : W'.length ≤ Fintype.card (Σ u v : V, N.digraph.AdjHom u v) := by
    have hlen1 : W₀.length + C₀.length = D.paths.length + D.cycles.length := by
      simp [W₀, C₀]
    exact hlen'.trans (hlen1 ▸ hlen.trans (Finset.card_filter_le _ _))
  refine ⟨W'.length, hm, ⟨fun i ↦ W'[i.1].1, fun i ↦ W'[i.1].2,
    fun i ↦ (hW'_ok _ (List.getElem_mem i.isLt)).1, ?_⟩, fun i ↦
    ⟨(hW'_ok _ (List.getElem_mem i.isLt)).2.1, (hW'_ok _ (List.getElem_mem i.isLt)).2.2⟩⟩
  ext u v e
  rw [assignment_fin_sum_apply]
  have hs := hW'_sum ⟨u, v, e⟩
  change _ = (N.flow e : ℤ)
  rw [← hs, walkListEdgeCount, list_sum_map_eq_sum_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [walkAssignment_eq_count]

private lemma splice_single_cycle_unit {V : Type*} {D : Digraph V}
    [DecidableEq (Σ u v : V, D.AdjHom u v)] (s t : V) (b : ℕ) (w : ArrowWalk D.AdjHom s t)
    (C : List ((Σ y : V, ArrowWalk D.AdjHom y y) × ℕ)) (hlen : C.length = b + 1)
    (hC_ok : ∀ c ∈ C, 0 < c.2 ∧ ∃ a : Σ u v : V, D.AdjHom u v, a ∈ c.1.2.arrows)
    (hreach : ∀ c ∈ C, ∀ y ∈ c.1.2.vertices,
      ReflTransGen (fun p q ↦ ∃ e : D.AdjHom p q,
        (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ w.arrows ∨
        (∃ c' ∈ C, (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ c'.1.2.arrows)) s y) :
    ∃ (w' : ArrowWalk D.AdjHom s t) (C' : List ((Σ y : V, ArrowWalk D.AdjHom y y) × ℕ)),
      C'.length = b ∧
      (∀ c ∈ C', 0 < c.2 ∧ ∃ a : Σ u v : V, D.AdjHom u v, a ∈ c.1.2.arrows) ∧
      (∀ c ∈ C', ∀ y ∈ c.1.2.vertices,
        ReflTransGen (fun p q ↦ ∃ e : D.AdjHom p q,
          (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ w'.arrows ∨
          (∃ c' ∈ C', (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ c'.1.2.arrows)) s y) ∧
      (∀ a : Σ u v : V, D.AdjHom u v,
        (w'.arrows.count a : ℤ) + cycleListEdgeCount D C' a =
          (w.arrows.count a : ℤ) + cycleListEdgeCount D C a) := by
  have hC_ne : C ≠ [] := by intro h; simp [h] at hlen
  obtain ⟨_, hw₀, c₀, hc₀, y, hyw, hyc⟩ :=
    exists_common_vertex_of_cycles_of_reachable s
      [(⟨s, t, w⟩ : Σ a b : V, ArrowWalk D.AdjHom a b)]
      ⟨⟨s, t, w⟩, List.mem_cons_self, start_mem_vertices w⟩
      (C.map Prod.fst) (fun h ↦ hC_ne (List.map_eq_nil_iff.mp h))
      (fun c hc ↦ by
        obtain ⟨⟨c', m⟩, hmem, rfl⟩ := List.mem_map.mp hc
        exact (hC_ok _ hmem).2)
      (fun c hc z hz ↦ by
        obtain ⟨⟨c', m⟩, hmem, rfl⟩ := List.mem_map.mp hc
        exact (hreach _ hmem z hz).lift (fun x ↦ x) fun p q ⟨e, he⟩ ↦
          ⟨e, by
            rcases he with hew | ⟨c'', hc'', hec''⟩
            · exact .inl ⟨⟨s, t, w⟩, List.mem_cons_self, hew⟩
            · exact .inr ⟨c''.1, List.mem_map.mpr ⟨c'', hc'', rfl⟩, hec''⟩⟩)
  have hw₀_eq : _ = (⟨s, t, w⟩ : Σ a b : V, ArrowWalk D.AdjHom a b) := List.mem_singleton.mp hw₀
  rw [hw₀_eq] at hyw
  dsimp only at hyw
  obtain ⟨⟨c₁, kc⟩, hmemC, rfl⟩ := List.mem_map.mp hc₀
  obtain ⟨kc_pos, _⟩ := hC_ok (c₁, kc) hmemC
  obtain ⟨C_pre, C_post, hC_eq⟩ := List.append_of_mem hmemC
  let C' := C_pre ++ C_post
  have hC'_sub : ∀ c ∈ C', c ∈ C := fun c hc ↦ hC_eq ▸ by
    rcases List.mem_append.mp hc with hc | hc
    · exact List.mem_append_left _ hc
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)
  have hC'_len : C'.length = b := by
    rw [hC_eq, List.length_append, List.length_cons] at hlen
    rw [List.length_append]
    omega
  obtain ⟨c_y, hc_y⟩ := exists_closed_arrowWalk_at_vertex c₁.2 hyc
  obtain ⟨c_rep, hc_rep⟩ := closed_arrowWalk_repeat c_y kc
  obtain ⟨w', hw'⟩ := arrowWalk_splice_at_vertex w hyw c_rep
  have hcov' : ∀ a : Σ u v : V, D.AdjHom u v,
      a ∈ w.arrows ∨ (∃ c' ∈ C, a ∈ c'.1.2.arrows) →
      a ∈ w'.arrows ∨ (∃ c' ∈ C', a ∈ c'.1.2.arrows) := by
    intro a ha
    have hcnt : (w'.arrows.count a : ℤ) + cycleListEdgeCount D C' a =
        (w.arrows.count a : ℤ) + cycleListEdgeCount D C a := by
      have hC_split : cycleListEdgeCount D C a =
          (kc : ℤ) * ((c₁.2.arrows.count a : ℕ) : ℤ) + cycleListEdgeCount D C' a := by
        dsimp only [C']
        rw [hC_eq, cycleListEdgeCount_append, cycleListEdgeCount_cons, cycleListEdgeCount_append]
        ring
      have hw'_eq : (w'.arrows.count a : ℤ) =
          (w.arrows.count a : ℤ) + (kc : ℤ) * ((c₁.2.arrows.count a : ℕ) : ℤ) := by
        simp [hw' a, hc_rep a, hc_y a]
      omega
    have hpos : (0 : ℤ) < (w'.arrows.count a : ℤ) + cycleListEdgeCount D C' a := by
      rw [hcnt]
      have h1 : (0 : ℤ) ≤ (w.arrows.count a : ℤ) := Int.natCast_nonneg _
      have h2 : (0 : ℤ) ≤ cycleListEdgeCount D C a := by
        refine List.sum_nonneg fun x hx ↦ ?_
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      rcases ha with ha | ⟨c', hc', ha⟩
      · have hca : 0 < w.arrows.count a := List.count_pos_iff.mpr ha
        omega
      · have hc'_pos := (hC_ok c' hc').1
        have ha_pos : 0 < c'.1.2.arrows.count a := List.count_pos_iff.mpr ha
        have hle : (c'.2 : ℤ) * ((c'.1.2.arrows.count a : ℕ) : ℤ) ≤ cycleListEdgeCount D C a := by
          obtain ⟨P₁, P₂, hP⟩ := List.append_of_mem hc'
          rw [hP, cycleListEdgeCount_append, cycleListEdgeCount_cons]
          have hp1 : 0 ≤ cycleListEdgeCount D P₁ a := List.sum_nonneg fun x hx ↦ by
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
            exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          have hp2 : 0 ≤ cycleListEdgeCount D P₂ a := List.sum_nonneg fun x hx ↦ by
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
            exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          omega
        have hmul_pos : (0 : ℤ) < (c'.2 : ℤ) * ((c'.1.2.arrows.count a : ℕ) : ℤ) :=
          mul_pos (Int.natCast_pos.mpr hc'_pos) (Int.natCast_pos.mpr ha_pos)
        omega
    by_cases hw_pos : (0 : ℤ) < (w'.arrows.count a : ℤ)
    · left
      exact List.count_pos_iff.mp (Int.ofNat_lt.mp hw_pos)
    · right
      obtain ⟨c', hc', ha'⟩ := mem_cycleList_of_cycleListEdgeCount_pos D C' a (by omega)
      exact ⟨c', hc', ha'⟩
  refine ⟨w', C', hC'_len, fun c hc ↦ hC_ok c (hC'_sub c hc), fun c hc z hz ↦ ?_, fun a ↦ ?_⟩
  · exact (hreach c (hC'_sub c hc) z hz).lift (fun x ↦ x) fun p q ⟨e, he⟩ ↦
      ⟨e, hcov' ⟨p, q, e⟩ he⟩
  · have hC_split : cycleListEdgeCount D C a =
        (kc : ℤ) * ((c₁.2.arrows.count a : ℕ) : ℤ) + cycleListEdgeCount D C' a := by
      dsimp only [C']
      rw [hC_eq, cycleListEdgeCount_append, cycleListEdgeCount_cons, cycleListEdgeCount_append]
      ring
    have hw'_eq : (w'.arrows.count a : ℤ) =
        (w.arrows.count a : ℤ) + (kc : ℤ) * ((c₁.2.arrows.count a : ℕ) : ℤ) := by
      simp [hw' a, hc_rep a, hc_y a]
    omega

private lemma splice_cycles_into_single_walk {V : Type*} {D : Digraph V}
    [DecidableEq (Σ u v : V, D.AdjHom u v)] (s t : V) (b : ℕ) :
    ∀ (w : ArrowWalk D.AdjHom s t)
      (C : List ((Σ y : V, ArrowWalk D.AdjHom y y) × ℕ)),
      C.length = b →
      (∀ c ∈ C, 0 < c.2 ∧ ∃ a : Σ u v : V, D.AdjHom u v, a ∈ c.1.2.arrows) →
      (∀ c ∈ C, ∀ y ∈ c.1.2.vertices,
        ReflTransGen (fun p q ↦ ∃ e : D.AdjHom p q,
          (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ w.arrows ∨
          (∃ c' ∈ C, (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ c'.1.2.arrows)) s y) →
      ∃ w' : ArrowWalk D.AdjHom s t,
        ∀ a : Σ u v : V, D.AdjHom u v,
          (w'.arrows.count a : ℤ) = (w.arrows.count a : ℤ) + cycleListEdgeCount D C a := by
  induction b with
  | zero =>
    intro w C hlen _ _
    obtain rfl : C = [] := List.length_eq_zero_iff.mp hlen
    exact ⟨w, fun a ↦ by simp⟩
  | succ b ih =>
    intro w C hlen hC_ok hreach
    obtain ⟨w', C', hlen', hC', hreach', hsum'⟩ :=
      splice_single_cycle_unit s t b w C hlen hC_ok hreach
    obtain ⟨w'', hw''⟩ := ih w' C' hlen' hC' hreach'
    exact ⟨w'', fun a ↦ by rw [hw'' a, hsum' a]⟩

/-- Any nonnegative integer edge multiplicity assignment `m` whose net vertex excess is `-1` at `s`,
`+1` at `t` (or `0` everywhere if `s = t`), and `0` elsewhere, and whose positive-weight edges are
all reachable from `s` along positive-weight edges, is realized by a single `s`–`t` directed
walk. -/
theorem exists_arrowWalk_of_unit_balance_of_reachable {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {s t : V} (m : Assignment D.AdjHom ℕ)
    (hbal : ∀ v : V, excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (m e : ℤ)) v =
      (if v = s then -1 else 0) + (if v = t then 1 else 0))
    (hreach : ∀ ⦃u v : V⦄ (e : D.AdjHom u v), 0 < m e →
      ReflTransGen (fun x y ↦ ∃ e' : D.AdjHom x y, 0 < m e') s u) :
    ∃ w : ArrowWalk D.AdjHom s t,
      ∀ a : Σ u v : V, D.AdjHom u v, w.arrows.count a = m a.2.2 := by
  let f : Assignment D.AdjHom ℤ := fun ⦃u w⦄ e ↦ (m e : ℤ)
  obtain ⟨P, _, _, _⟩ :=
    exists_pathCycleDecomposition (f := f) ⊤ (fun _ _ _ ↦ Int.natCast_nonneg _)
      fun _ _ _ ↦ AddSubgroup.mem_top _
  have hP0 : ∃ w₀ : ArrowWalk D.AdjHom s t,
      ∀ a : Σ u v : V, D.AdjHom u v, (w₀.arrows.count a : ℤ) = P.pathAssignment a.2.2 := by
    by_cases hst : s = t
    · subst hst
      have hex : ∀ v : V, excessAt f v = 0 := fun v ↦ by
        rw [hbal v]
        split_ifs <;> omega
      have hnil : P.paths = [] := by
        cases hp : P.paths with
        | nil => rfl
        | cons p _ =>
          have hneg := P.excessAt_source_neg p (hp ▸ List.mem_cons_self)
          rw [hex p.source] at hneg
          exact absurd hneg (lt_irrefl 0)
      refine ⟨ArrowWalk.nil s, fun a ↦ ?_⟩
      rw [PathCycleDecomposition.pathAssignment_def, hnil]
      simp
    · have hps : ∀ p ∈ P.paths, p.source = s ∧ p.target = t := by
        intro p hp
        have hs_neg := P.excessAt_source_neg p hp
        have ht_pos := P.excessAt_target_pos p hp
        rw [hbal p.source] at hs_neg
        rw [hbal p.target] at ht_pos
        constructor <;> split_ifs at * <;> omega
      have hex_s := P.excessAt_eq_sum_sub_sum s
      rw [hbal s, ite_eq_left rfl, ite_eq_right hst] at hex_s
      have hf1 : P.paths.filter (fun p ↦ p.target = s) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp heq
        exact hst ((hps p hp).2 ▸ (decide_eq_true_eq.mp heq).symm)
      have hf2 : P.paths.filter (fun p ↦ p.source = s) = P.paths := by
        rw [List.filter_eq_self]
        intro p hp
        exact decide_eq_true (hps p hp).1
      rw [hf1, hf2, List.map_nil, List.sum_nil, zero_sub] at hex_s
      obtain ⟨p₀, hp₀_eq, hp₀_w⟩ : ∃ p₀ : WeightedWalk D.AdjHom ℤ,
          P.paths = [p₀] ∧ p₀.weight = 1 := by
        cases hp : P.paths with
        | nil =>
          rw [hp] at hex_s
          simp at hex_s
        | cons p₀ rest =>
          rw [hp] at hex_s
          have hp₀_pos := P.weight_pos_of_mem_paths p₀ (hp ▸ List.mem_cons_self)
          cases rest with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hex_s
            exact ⟨p₀, rfl, by omega⟩
          | cons p₁ rest' =>
            have hp₁_pos := P.weight_pos_of_mem_paths p₁
              (hp ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            have hrest_nn : 0 ≤ (rest'.map WeightedWalk.weight).sum := by
              refine List.sum_nonneg fun x hx ↦ ?_
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
              exact (P.weight_pos_of_mem_paths q
                (hp ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))).le
            simp only [List.map_cons, List.sum_cons] at hex_s
            omega
      obtain ⟨hsrc, hdst⟩ := hps p₀ (hp₀_eq ▸ List.mem_cons_self)
      refine ⟨hsrc ▸ hdst ▸ p₀.walk, fun a ↦ ?_⟩
      rw [PathCycleDecomposition.pathAssignment_def, hp₀_eq]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [WeightedWalk.assignment_def]
      rcases p₀ with ⟨ps, pt, pw, pwt⟩
      dsimp only at hsrc hdst hp₀_w
      subst hsrc hdst hp₀_w
      rw [walkAssignment_eq_count']
      simp
  obtain ⟨w₀, hw₀⟩ := hP0
  let C₀ : List ((Σ y : V, ArrowWalk D.AdjHom y y) × ℕ) :=
    P.cycles.map fun c ↦ (⟨c.base, c.walk⟩, c.weight.toNat)
  have hC₀_ok : ∀ c ∈ C₀, 0 < c.2 ∧ ∃ a : Σ u v : V, D.AdjHom u v, a ∈ c.1.2.arrows := by
    intro c hc
    obtain ⟨cyc, hcyc, rfl⟩ := List.mem_map.mp hc
    have hw := P.weight_pos_of_mem_cycles cyc hcyc
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (P.isCycle_walk cyc hcyc).arrows_ne_nil
    exact ⟨by omega, a, ha⟩
  have hC₀_sum : ∀ a : Σ u v : V, D.AdjHom u v,
      cycleListEdgeCount D C₀ a = P.cycleAssignment a.2.2 := by
    intro a
    rw [PathCycleDecomposition.cycleAssignment_def, assignment_list_sum_apply]
    simp only [cycleListEdgeCount, C₀, List.map_map]
    congr 1
    refine List.map_congr_left fun cyc hcyc ↦ ?_
    have hw := P.weight_pos_of_mem_cycles cyc hcyc
    simp [WeightedClosedWalk.assignment_def, walkAssignment_eq_count', Int.toNat_of_nonneg hw.le]
  have hsum₀ : ∀ a : Σ u v : V, D.AdjHom u v,
      (w₀.arrows.count a : ℤ) + cycleListEdgeCount D C₀ a = (m a.2.2 : ℤ) := by
    intro a
    rw [hw₀ a, hC₀_sum a]
    exact congrFun (congrFun (congrFun P.pathAssignment_add_cycleAssignment a.1) a.2.1) a.2.2
  have hreach₀ : ∀ c ∈ C₀, ∀ y ∈ c.1.2.vertices,
      ReflTransGen (fun p q ↦ ∃ e : D.AdjHom p q,
        (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ w₀.arrows ∨
        (∃ c' ∈ C₀, (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ c'.1.2.arrows)) s y := by
    have hcov_pos : ∀ ⦃p q : V⦄ (e : D.AdjHom p q), 0 < m e →
        (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ w₀.arrows ∨
        (∃ c' ∈ C₀, (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ c'.1.2.arrows) := by
      intro p q e hm_pos
      have hsa := hsum₀ ⟨p, q, e⟩
      change (w₀.arrows.count ⟨p, q, e⟩ : ℤ) + cycleListEdgeCount D C₀ ⟨p, q, e⟩ = (m e : ℤ)
        at hsa
      by_cases hw_mem : (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ w₀.arrows
      · exact .inl hw_mem
      · rw [List.count_eq_zero.mpr hw_mem, Nat.cast_zero, zero_add] at hsa
        exact .inr (mem_cycleList_of_cycleListEdgeCount_pos D C₀ ⟨p, q, e⟩ (by omega))
    intro c hc y hy
    obtain ⟨cyc, hcyc, rfl⟩ := List.mem_map.mp hc
    have hcyc_walk := (ArrowWalk.isCycle_def _).mp (P.isCycle_walk cyc hcyc)
    obtain ⟨a, b, e', he', hyab⟩ :=
      exists_arrow_mem_of_mem_vertices_of_length_pos cyc.walk hcyc_walk.1 hy
    have he'_pos : 0 < m e' := by
      have hsa := hsum₀ ⟨a, b, e'⟩
      change (w₀.arrows.count ⟨a, b, e'⟩ : ℤ) + cycleListEdgeCount D C₀ ⟨a, b, e'⟩ = (m e' : ℤ)
        at hsa
      have hc_ge : (0 : ℤ) < cycleListEdgeCount D C₀ ⟨a, b, e'⟩ := by
        obtain ⟨P₁, P₂, hP⟩ := List.append_of_mem hc
        rw [hP, cycleListEdgeCount_append, cycleListEdgeCount_cons]
        have hwt : 0 < cyc.weight.toNat := by
          have := P.weight_pos_of_mem_cycles cyc hcyc; omega
        have hcnt : 0 < cyc.walk.arrows.count ⟨a, b, e'⟩ :=
          List.count_pos_iff.mpr he'
        have hp1 : 0 ≤ cycleListEdgeCount D P₁ ⟨a, b, e'⟩ := List.sum_nonneg fun x hx ↦ by
          obtain ⟨c', _, rfl⟩ := List.mem_map.mp hx
          exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have hp2 : 0 ≤ cycleListEdgeCount D P₂ ⟨a, b, e'⟩ := List.sum_nonneg fun x hx ↦ by
          obtain ⟨c', _, rfl⟩ := List.mem_map.mp hx
          exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have hm1 : (0 : ℤ) < ((cyc.weight.toNat : ℕ) : ℤ) *
            ((cyc.walk.arrows.count ⟨a, b, e'⟩ : ℕ) : ℤ) :=
          mul_pos (Int.natCast_pos.mpr hwt) (Int.natCast_pos.mpr hcnt)
        dsimp only at *
        omega
      have hw_nn : (0 : ℤ) ≤ (w₀.arrows.count ⟨a, b, e'⟩ : ℤ) := Int.natCast_nonneg _
      omega
    have hra : ReflTransGen (fun p q ↦ ∃ e : D.AdjHom p q,
        (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ w₀.arrows ∨
        (∃ c' ∈ C₀, (⟨p, q, e⟩ : Σ u v : V, D.AdjHom u v) ∈ c'.1.2.arrows)) s a :=
      (hreach e' he'_pos).lift (fun x ↦ x) fun p q ⟨e₀, he₀⟩ ↦ ⟨e₀, hcov_pos e₀ he₀⟩
    rcases hyab with rfl | rfl
    · exact hra
    · exact hra.tail ⟨e', hcov_pos e' he'_pos⟩
  obtain ⟨w, hw⟩ := splice_cycles_into_single_walk s t C₀.length w₀ C₀ rfl hC₀_ok hreach₀
  refine ⟨w, fun a ↦ ?_⟩
  have h1 := hw a
  have h2 := hsum₀ a
  omega

end Papers.arxiv_2209_00042
