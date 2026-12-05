module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Weilacher, "Computable vs Descriptive
   Combinatorics of Local Problems on Trees", arXiv:2208.06689,
   https://arxiv.org/abs/2208.06689, DOI: https://doi.org/10.1017/jsl.2023.47. Original paper
   copyright (c) 2024 Felix Weilacher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06689.Defs

/-!
# Finite Forest State Operations for the `HCOMP` Diagonalization Construction

This module provides a `Primcodable` finite `Δ`-regular forest representation `FinGraph` together
with primitive-recursive atomic operations (`initFinGraph`, `addLeaf`, `joinVertex`,
`findVirtualWalk`, `uninterestingGraph`) and their regularity, acyclicity, component, and
extension specifications for Proposition `prop:hcconstruction` (repaired to forests).
-/

public section

namespace Papers.arxiv_2208_06689

/-! ### Prefixed Computability & Primitive-Recursion Combinators -/

/-- Unbounded search `Nat.find` for a computable total boolean predicate is computable. -/
lemma hc_computable_nat_find {α : Type*} [Primcodable α] {p : α → ℕ → Bool}
    (hp : Computable₂ p) (h : ∀ a, ∃ n, p a n = true) :
    Computable (fun a ↦ Nat.find (h a)) := by
  have hpart : Partrec (fun a ↦ Nat.rfind (fun n ↦ Part.some (p a n) : ℕ →. Bool)) :=
    Partrec.rfind (show Partrec₂ (fun a n ↦ (Part.some (p a n) : Part Bool)) from hp.partrec)
  refine hpart.of_eq fun a ↦ Part.eq_some_iff.mpr (Nat.mem_rfind.mpr ?_)
  exact ⟨Part.mem_some_iff.mpr (Nat.find_spec (h a)).symm, fun {k} hk ↦
    Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (h a) hk)).symm⟩

lemma hc_primrec_ite_bool {α σ : Type*} [Primcodable α] [Primcodable σ]
    {p : α → Bool} {f g : α → σ} (hp : Primrec p) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a ↦ if p a then f a else g a) :=
  (Primrec.cond hp hf hg).of_eq fun a ↦ by cases p a <;> rfl

lemma hc_primrec_list_replicate {α β : Type*} [Primcodable α] [Primcodable β]
    {fn : α → ℕ} {fx : α → β} (hfn : Primrec fn) (hfx : Primrec fx) :
    Primrec (fun a ↦ List.replicate (fn a) (fx a)) :=
  (Primrec.nat_rec' hfn (Primrec.const ([] : List β))
    (Primrec.list_cons.comp (hfx.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun a ↦ by induction fn a with | zero => rfl | succ n ih => simp [List.replicate_succ, ih]

lemma hc_primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (f a).filter (p a)) :=
  (Primrec.listFilterMap hf
    (hc_primrec_ite_bool hp (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂).of_eq
    fun a ↦ by induction f a with | nil => rfl | cons b l ih => cases hpb : p a b <;> simp [hpb, ih]

lemma hc_primrec_list_find? {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (f a).find? (p a)) := by
  have hfold := Primrec.list_foldl hf (Primrec.const (none : Option β))
    (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
      (hc_primrec_ite_bool (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
        (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const none))
      (Primrec.option_some.comp Primrec.snd).to₂).to₂
  exact hfold.of_eq fun a ↦ by
    suffices ∀ (l : List β) (acc : Option β),
        l.foldl (fun s b ↦ Option.casesOn (motive := fun _ ↦ Option β) s
          (if p a b then some b else none) some) acc =
        match acc with | some x => some x | none => l.find? (p a) from this (f a) none
    intro l; induction l with
    | nil => intro acc; cases acc <;> rfl
    | cons b l ih =>
      intro acc; cases acc with
      | some x => rw [List.foldl_cons]; exact ih (some x)
      | none => rw [List.foldl_cons, List.find?_cons]; cases hpb : p a b <;> simpa [hpb] using ih _

lemma hc_primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (f a).any (p a)) :=
  (Primrec.option_isSome.comp (hc_primrec_list_find? hf hp)).of_eq fun a ↦ by
    cases h : (f a).find? (p a) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq]; by_contra htrue
      obtain ⟨x, hx, hpx⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false htrue)
      exact List.find?_eq_none.mp h x hx hpx
    | some x =>
      exact (List.any_eq_true.mpr ⟨x, List.mem_of_find?_eq_some h, List.find?_some h⟩).symm

lemma hc_primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (f a).all (p a)) :=
  (Primrec.not.comp (hc_primrec_list_any hf (Primrec.not.comp₂ hp))).of_eq fun a ↦ by
    induction f a with | nil => rfl | cons b l ih => cases hpb : p a b <;> simp [hpb, ih]

lemma hc_primrec_nat_lt : Primrec₂ (fun x y : ℕ ↦ decide (x < y)) :=
  (Primrec.nat_le.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).decide

/-! ### Finite `Δ`-Regular Forest State `FinGraph` -/

/-- A finite `Δ`-regular forest with explicit vertex-edge incidence lists `vEdges`,
edge endpoint pairs `eEnds` (`(u, none)` for virtual, `(u, some w)` for true),
and connected-component labels `comp`. -/
structure FinGraph where
  /-- Incident edge list of length `Δ` for each vertex. -/
  vEdges : List (List ℕ)
  /-- Endpoints `(u, none)` (virtual) or `(u, some w)` (true) for each edge. -/
  eEnds : List (ℕ × Option ℕ)
  /-- Connected-component identifier for each vertex. -/
  comp : List ℕ
  deriving DecidableEq

/-- Equivalence between `FinGraph` and its underlying triple of lists for `Primcodable`. -/
def finGraphEquiv : FinGraph ≃ List (List ℕ) × List (ℕ × Option ℕ) × List ℕ where
  toFun g := (g.vEdges, g.eEnds, g.comp)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableFinGraph : Primcodable FinGraph :=
  Primcodable.ofEquiv _ finGraphEquiv

lemma primrec_finGraph_mk {α : Type*} [Primcodable α]
    {f : α → List (List ℕ)} {g : α → List (ℕ × Option ℕ)} {h : α → List ℕ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a ↦ FinGraph.mk (f a) (g a) (h a)) :=
  (Primrec.of_equiv_symm_iff finGraphEquiv).mpr (Primrec.pair hf (Primrec.pair hg hh))

lemma primrec_finGraph_vEdges : Primrec FinGraph.vEdges := Primrec.fst.comp Primrec.of_equiv
lemma primrec_finGraph_eEnds : Primrec FinGraph.eEnds :=
  (Primrec.fst.comp Primrec.snd).comp Primrec.of_equiv
lemma primrec_finGraph_comp : Primrec FinGraph.comp :=
  (Primrec.snd.comp Primrec.snd).comp Primrec.of_equiv

/-- Number of allocated vertices in `g`. -/
abbrev FinGraph.nextV (g : FinGraph) : ℕ := g.vEdges.length

/-- Number of allocated edges in `g`. -/
abbrev FinGraph.nextE (g : FinGraph) : ℕ := g.eEnds.length

lemma primrec_finGraph_nextV : Primrec FinGraph.nextV :=
  Primrec.list_length.comp primrec_finGraph_vEdges
lemma primrec_finGraph_nextE : Primrec FinGraph.nextE :=
  Primrec.list_length.comp primrec_finGraph_eEnds

/-- True-edge adjacency on `ℕ` induced by a `FinGraph`. -/
def FinGraph.Adj (g : FinGraph) (x y : ℕ) : Prop :=
  x ≠ y ∧ ∃ (e : ℕ) (he : e < g.nextE),
    g.eEnds[e] = (x, some y) ∨ g.eEnds[e] = (y, some x)

@[simp] lemma FinGraph.adj_iff (g : FinGraph) {x y : ℕ} :
    g.Adj x y ↔ x ≠ y ∧ ∃ (e : ℕ) (he : e < g.nextE),
      g.eEnds[e] = (x, some y) ∨ g.eEnds[e] = (y, some x) := Iff.rfl

/-- Underlying `SimpleGraph ℕ` of a `FinGraph`. -/
def FinGraph.toSimpleGraph (g : FinGraph) : SimpleGraph ℕ where
  Adj := g.Adj
  symm := ⟨fun _ _ ⟨hne, e, he, h⟩ ↦ ⟨hne.symm, e, he, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp] lemma FinGraph.toSimpleGraph_adj (g : FinGraph) {x y : ℕ} :
    g.toSimpleGraph.Adj x y ↔ g.Adj x y := Iff.rfl

/-- Structural invariants of a finite `Δ`-regular forest `g`. -/
structure FinGraphValid (Δ : ℕ) (g : FinGraph) : Prop where
  comp_len : g.comp.length = g.nextV
  vEdges_len : ∀ v (hv : v < g.nextV), g.vEdges[v].length = Δ
  vEdges_nodup : ∀ v (hv : v < g.nextV), g.vEdges[v].Nodup
  vEdges_lt : ∀ v (hv : v < g.nextV), ∀ e ∈ g.vEdges[v], e < g.nextE
  eEnds_fst_lt : ∀ e (he : e < g.nextE), g.eEnds[e].1 < g.nextV
  eEnds_snd_lt : ∀ e (he : e < g.nextE) w,
    g.eEnds[e].2 = some w → w < g.nextV ∧ w ≠ g.eEnds[e].1
  inc_iff : ∀ v (hv : v < g.nextV) e (he : e < g.nextE),
    e ∈ g.vEdges[v] ↔ g.eEnds[e].1 = v ∨ g.eEnds[e].2 = some v
  unique_edge : ∀ e₁ (h₁ : e₁ < g.nextE) e₂ (h₂ : e₂ < g.nextE) x y, x ≠ y →
    (g.eEnds[e₁] = (x, some y) ∨ g.eEnds[e₁] = (y, some x)) →
    (g.eEnds[e₂] = (x, some y) ∨ g.eEnds[e₂] = (y, some x)) → e₁ = e₂
  comp_adj : ∀ e (he : e < g.nextE) u w, g.eEnds[e] = (u, some w) →
    ∀ (hu : u < g.comp.length) (hw : w < g.comp.length), g.comp[u] = g.comp[w]
  acyclic : g.toSimpleGraph.IsAcyclic

/-- Monotonicity relation between two finite forest stages `g₁` and `g₂`. -/
structure FinGraphExt (g₁ g₂ : FinGraph) : Prop where
  nextV_le : g₁.nextV ≤ g₂.nextV
  nextE_le : g₁.nextE ≤ g₂.nextE
  vEdges_eq : ∀ v (hv : v < g₁.nextV),
    g₂.vEdges[v]'(Nat.lt_of_lt_of_le hv nextV_le) = g₁.vEdges[v]
  eEnds_fst_eq : ∀ e (he : e < g₁.nextE),
    (g₂.eEnds[e]'(Nat.lt_of_lt_of_le he nextE_le)).1 = g₁.eEnds[e].1
  eEnds_snd_mono : ∀ e (he : e < g₁.nextE) w, g₁.eEnds[e].2 = some w →
    (g₂.eEnds[e]'(Nat.lt_of_lt_of_le he nextE_le)).2 = some w

lemma FinGraphExt.refl (g : FinGraph) : FinGraphExt g g :=
  ⟨le_rfl, le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ h ↦ h⟩

lemma FinGraphExt.trans {g₁ g₂ g₃ : FinGraph}
    (h₁₂ : FinGraphExt g₁ g₂) (h₂₃ : FinGraphExt g₂ g₃) : FinGraphExt g₁ g₃ :=
  ⟨h₁₂.nextV_le.trans h₂₃.nextV_le, h₁₂.nextE_le.trans h₂₃.nextE_le,
    fun v hv ↦ (h₂₃.vEdges_eq v (Nat.lt_of_lt_of_le hv h₁₂.nextV_le)).trans (h₁₂.vEdges_eq v hv),
    fun e he ↦ (h₂₃.eEnds_fst_eq e (Nat.lt_of_lt_of_le he h₁₂.nextE_le)).trans
      (h₁₂.eEnds_fst_eq e he),
    fun e he w hw ↦ h₂₃.eEnds_snd_mono e (Nat.lt_of_lt_of_le he h₁₂.nextE_le) w
      (h₁₂.eEnds_snd_mono e he w hw)⟩

lemma FinGraphValid.eEnds_fst_comp_lt {Δ : ℕ} {g : FinGraph} (hg : FinGraphValid Δ g)
    {e u : ℕ} {opt : Option ℕ} (he : e < g.nextE) (h : g.eEnds[e] = (u, opt)) :
    u < g.comp.length := by
  rw [hg.comp_len]; have := hg.eEnds_fst_lt e he; simp only [h] at this; exact this

lemma FinGraphValid.adj_lt {Δ : ℕ} {g : FinGraph} (hg : FinGraphValid Δ g) {x y : ℕ}
    (h : g.toSimpleGraph.Adj x y) : x < g.nextV ∧ y < g.nextV := by
  rcases h with ⟨_, e, he, h1 | h2⟩
  · have hf := hg.eEnds_fst_lt e he; simp only [h1] at hf
    exact ⟨hf, (hg.eEnds_snd_lt e he y (by simp [h1])).1⟩
  · have hf := hg.eEnds_fst_lt e he; simp only [h2] at hf
    exact ⟨(hg.eEnds_snd_lt e he x (by simp [h2])).1, hf⟩

lemma FinGraphValid.comp_eq_of_adj {Δ : ℕ} {g : FinGraph} (hg : FinGraphValid Δ g) {x y : ℕ}
    (h : g.toSimpleGraph.Adj x y) (hx : x < g.comp.length) (hy : y < g.comp.length) :
    g.comp[x] = g.comp[y] := by
  rcases h with ⟨_, e, he, h1 | h2⟩
  · exact hg.comp_adj e he x y h1 hx hy
  · exact (hg.comp_adj e he y x h2 hy hx).symm

lemma FinGraphValid.comp_eq_of_walk {Δ : ℕ} {g : FinGraph} (hg : FinGraphValid Δ g) {x y : ℕ}
    (w : g.toSimpleGraph.Walk x y) (hx : x < g.comp.length) (hy : y < g.comp.length) :
    g.comp[x] = g.comp[y] := by
  induction w with
  | nil => rfl
  | @cons a b c hab rest ih =>
    have hb : b < g.comp.length := hg.comp_len.symm ▸ (hg.adj_lt hab).2
    exact (hg.comp_eq_of_adj hab hx hb).trans (ih hb hy)

/-! ### Cycle Helpers for Adding One Vertex -/

private def walkTransfer {G₁ G₂ : SimpleGraph ℕ} {v : ℕ}
    (hsub : ∀ x y, G₂.Adj x y → x ≠ v → y ≠ v → G₁.Adj x y) :
    ∀ {a b : ℕ} (w : G₂.Walk a b), v ∉ w.support → G₁.Walk a b
  | _, _, .nil, _ => .nil
  | x, _, .cons (v := y) hxy rest, hv =>
    .cons (hsub x y hxy (fun h ↦ hv (by simp [h])) fun h ↦ hv (by
        rw [SimpleGraph.Walk.support_cons]; right; rw [← h]; exact rest.start_mem_support))
      (walkTransfer hsub rest fun h ↦ hv (by
        rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ h))

private lemma walkTransfer_support {G₁ G₂ : SimpleGraph ℕ} {v : ℕ}
    (hsub : ∀ x y, G₂.Adj x y → x ≠ v → y ≠ v → G₁.Adj x y) {a b : ℕ} (w : G₂.Walk a b)
    (hv : v ∉ w.support) : (walkTransfer hsub w hv).support = w.support := by
  induction w with | nil => rfl | cons _ _ ih => simp [walkTransfer, ih]

private lemma walkTransfer_edges {G₁ G₂ : SimpleGraph ℕ} {v : ℕ}
    (hsub : ∀ x y, G₂.Adj x y → x ≠ v → y ≠ v → G₁.Adj x y) {a b : ℕ} (w : G₂.Walk a b)
    (hv : v ∉ w.support) : (walkTransfer hsub w hv).edges = w.edges := by
  induction w with | nil => rfl | cons _ _ ih => simp [walkTransfer, ih]

private lemma walkTransfer_isCycle {G₁ G₂ : SimpleGraph ℕ} {v : ℕ}
    (hsub : ∀ x y, G₂.Adj x y → x ≠ v → y ≠ v → G₁.Adj x y) {a : ℕ} (w : G₂.Walk a a)
    (hcyc : w.IsCycle) (hv : v ∉ w.support) : (walkTransfer hsub w hv).IsCycle := by
  refine ⟨⟨⟨by rw [walkTransfer_edges]; exact hcyc.edges_nodup⟩, fun hnil ↦ ?_⟩,
    by rw [walkTransfer_support]; exact hcyc.support_nodup⟩
  have hlen : (walkTransfer hsub w hv).support.length = w.support.length := by
    rw [walkTransfer_support]
  rw [hnil, SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support,
    SimpleGraph.Walk.length_nil] at hlen
  cases hw : w with
  | nil => exact hcyc.ne_nil hw
  | cons _ _ => rw [hw, SimpleGraph.Walk.length_cons] at hlen; omega

private lemma cycle_split_at_start {G : SimpleGraph ℕ} {v : ℕ} (w : G.Walk v v)
    (hcyc : w.IsCycle) :
    ∃ (a c : ℕ) (_ : G.Adj v a) (_ : G.Adj c v) (p : G.Walk a c), a ≠ c ∧ v ∉ p.support := by
  cases hw : w with
  | nil => exact (hcyc.ne_nil hw).elim
  | @cons _ a _ hva rest =>
    cases hrev : rest.reverse with
    | nil =>
      have h0 : rest.length = 0 := by simpa using congrArg SimpleGraph.Walk.length hrev
      have hlen : w.length = 1 := by rw [hw]; simp [h0]
      have := hcyc.three_le_length; omega
    | @cons _ c _ hvc qrev =>
      have hrest_eq : rest = qrev.reverse.concat hvc.symm := by
        have := congrArg SimpleGraph.Walk.reverse hrev
        rwa [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons,
          ← SimpleGraph.Walk.concat_eq_append] at this
      have hnodup : w.support.tail.Nodup := hcyc.support_nodup
      rw [hw, SimpleGraph.Walk.support_cons, List.tail_cons, hrest_eq,
        SimpleGraph.Walk.support_concat] at hnodup
      refine ⟨a, c, hva, hvc.symm, qrev.reverse, fun heq ↦ ?_, fun hmem ↦
        (List.nodup_append.mp hnodup).2.2 v hmem v (List.mem_singleton_self v) rfl⟩
      have hlen_w : w.length = qrev.reverse.length + 2 := by rw [hw, hrest_eq]; simp
      have hlen3 := hcyc.three_le_length
      have hlen_s : qrev.reverse.support.length = qrev.reverse.length + 1 :=
        SimpleGraph.Walk.length_support _
      have hlast : qrev.reverse.support[qrev.reverse.length]'(by omega) = c := by
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem qrev.reverse le_rfl,
          SimpleGraph.Walk.getVert_length]
      have hidx := (List.Nodup.getElem_inj_iff (List.nodup_append.mp hnodup).1 (i := 0)
        (j := qrev.reverse.length) (hi := by omega) (hj := by omega)).mp (by
          rw [show qrev.reverse.support[0]'(by omega) = a by simp, hlast, heq])
      omega

/-! ### Stage 0: `initFinGraph` -/

/-- Stage-0 finite `Δ`-regular forest: `N₀` isolated vertices in distinct components, each with
`Δ` virtual edges. -/
def initFinGraph (Δ N₀ : ℕ) : FinGraph where
  vEdges := (List.range N₀).map (fun i ↦ (List.range Δ).map (fun j ↦ i * Δ + j))
  eEnds := (List.range (N₀ * Δ)).map (fun e ↦ (e / Δ, none))
  comp := List.range N₀

lemma initFinGraph_nextV (Δ N₀ : ℕ) : (initFinGraph Δ N₀).nextV = N₀ := by
  simp [initFinGraph, FinGraph.nextV]
lemma initFinGraph_nextE (Δ N₀ : ℕ) : (initFinGraph Δ N₀).nextE = N₀ * Δ := by
  simp [initFinGraph, FinGraph.nextE]
lemma initFinGraph_comp_getElem (Δ N₀ i : ℕ) (hi : i < (initFinGraph Δ N₀).comp.length) :
    (initFinGraph Δ N₀).comp[i] = i := by simp [initFinGraph]

lemma initFinGraph_valid {Δ : ℕ} (hΔ : 2 ≤ Δ) (N₀ : ℕ) :
    FinGraphValid Δ (initFinGraph Δ N₀) where
  comp_len := by simp [initFinGraph, FinGraph.nextV]
  vEdges_len v hv := by simp [initFinGraph]
  vEdges_nodup v hv := by
    simp only [initFinGraph, List.getElem_map, List.getElem_range]
    exact List.nodup_range.map (fun _ _ h ↦ by omega)
  vEdges_lt v hv e he := by
    rw [initFinGraph_nextV] at hv; rw [initFinGraph_nextE]
    simp only [initFinGraph, List.getElem_map, List.getElem_range, List.mem_map,
      List.mem_range] at he
    rcases he with ⟨j, hj, rfl⟩
    have hmul : (v + 1) * Δ ≤ N₀ * Δ := Nat.mul_le_mul_right Δ hv
    rw [Nat.add_mul, one_mul] at hmul; omega
  eEnds_fst_lt e he := by
    rw [initFinGraph_nextE] at he; rw [initFinGraph_nextV]
    simp only [initFinGraph, List.getElem_map, List.getElem_range]
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  eEnds_snd_lt _ _ _ hw := by simp [initFinGraph] at hw
  inc_iff v hv e he := by
    rw [initFinGraph_nextV] at hv; rw [initFinGraph_nextE] at he
    simp only [initFinGraph, List.getElem_map, List.getElem_range, List.mem_map,
      List.mem_range, reduceCtorEq, or_false]
    refine ⟨fun ⟨j, hj, h⟩ ↦ ?_, fun hdiv ↦ ⟨e % Δ, Nat.mod_lt e (by omega), ?_⟩⟩
    · subst h; rw [mul_comm v Δ, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
    · have hdm := Nat.div_add_mod e Δ; rw [hdiv, mul_comm] at hdm; exact hdm
  unique_edge _ _ _ _ _ _ _ h := by rcases h with h | h <;> simp [initFinGraph] at h
  comp_adj _ _ _ _ hw := by simp [initFinGraph] at hw
  acyclic _ w hcyc := by
    cases hw : w with
    | nil => exact hcyc.ne_nil hw
    | cons hadj _ => rcases hadj with ⟨_, _, _, h | h⟩ <;> simp [initFinGraph] at h

/-! ### Atomic Operation 1: `addLeaf` -/

/-- Attach one new vertex as the second endpoint of virtual edge `e`, with `Δ - 1` fresh virtual
edges incident to the new vertex. -/
def addLeaf (Δ : ℕ) (g : FinGraph) (e : ℕ) : FinGraph :=
  Option.casesOn (motive := fun _ ↦ FinGraph) (g.eEnds[e]?) g fun ep ↦
    Option.casesOn (motive := fun _ ↦ FinGraph) ep.2
      ⟨g.vEdges ++ [e :: (List.range (Δ - 1)).map (fun j ↦ g.nextE + j)],
       g.eEnds.set e (ep.1, some g.nextV) ++ List.replicate (Δ - 1) (g.nextV, none),
       g.comp ++ [(g.comp[ep.1]?).getD 0]⟩ (fun _ ↦ g)

lemma primrec_addLeaf (Δ : ℕ) : Primrec₂ (addLeaf Δ) := by
  let hg : Primrec (fun q : (FinGraph × ℕ) × (ℕ × Option ℕ) ↦ q.1.1) :=
    Primrec.fst.comp Primrec.fst
  let he : Primrec (fun q : (FinGraph × ℕ) × (ℕ × Option ℕ) ↦ q.1.2) :=
    Primrec.snd.comp Primrec.fst
  let hu : Primrec (fun q : (FinGraph × ℕ) × (ℕ × Option ℕ) ↦ q.2.1) :=
    Primrec.fst.comp Primrec.snd
  let hcp := primrec_finGraph_comp.comp hg
  let hnv := primrec_finGraph_nextV.comp hg
  let hne := primrec_finGraph_nextE.comp hg
  have hbody : Primrec (fun q : (FinGraph × ℕ) × (ℕ × Option ℕ) ↦
      FinGraph.mk (q.1.1.vEdges ++ [q.1.2 :: (List.range (Δ - 1)).map (fun j ↦ q.1.1.nextE + j)])
        (q.1.1.eEnds.set q.1.2 (q.2.1, some q.1.1.nextV) ++
          List.replicate (Δ - 1) (q.1.1.nextV, none))
        (q.1.1.comp ++ [(q.1.1.comp[q.2.1]?).getD 0])) :=
    primrec_finGraph_mk
      (Primrec.list_concat.comp (primrec_finGraph_vEdges.comp hg) (Primrec.list_cons.comp he
        (Primrec.list_map (Primrec.const (List.range (Δ - 1)))
          (Primrec.nat_add.comp (hne.comp Primrec.fst) Primrec.snd).to₂)))
      (Primrec.list_append.comp (Primrec.list_set.comp (primrec_finGraph_eEnds.comp hg)
          (Primrec.pair he (Primrec.pair hu (Primrec.option_some.comp hnv))))
        (hc_primrec_list_replicate (Primrec.const (Δ - 1)) (Primrec.pair hnv (Primrec.const none))))
      (Primrec.list_concat.comp hcp
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp hcp hu) (Primrec.const 0)))
  have hinner : Primrec (fun q : (FinGraph × ℕ) × (ℕ × Option ℕ) ↦
      Option.casesOn (motive := fun _ ↦ FinGraph) q.2.2
        ⟨q.1.1.vEdges ++ [q.1.2 :: (List.range (Δ - 1)).map (fun j ↦ q.1.1.nextE + j)],
         q.1.1.eEnds.set q.1.2 (q.2.1, some q.1.1.nextV) ++
           List.replicate (Δ - 1) (q.1.1.nextV, none),
         q.1.1.comp ++ [(q.1.1.comp[q.2.1]?).getD 0]⟩ (fun _ ↦ q.1.1)) :=
    Primrec.option_casesOn (Primrec.snd.comp Primrec.snd) hbody (hg.comp Primrec.fst).to₂
  exact Primrec.option_casesOn
    (Primrec.list_getElem?.comp (primrec_finGraph_eEnds.comp Primrec.fst) Primrec.snd)
    Primrec.fst hinner.to₂

lemma addLeaf_eq_of_virtual {Δ : ℕ} {g : FinGraph} {e u : ℕ}
    (he : e < g.nextE) (hvirt : g.eEnds[e] = (u, none)) :
    addLeaf Δ g e =
      ⟨g.vEdges ++ [e :: (List.range (Δ - 1)).map (fun j ↦ g.nextE + j)],
       g.eEnds.set e (u, some g.nextV) ++ List.replicate (Δ - 1) (g.nextV, none),
       g.comp ++ [(g.comp[u]?).getD 0]⟩ := by
  simp [addLeaf, List.getElem?_eq_getElem he, hvirt]

lemma addLeaf_nextV {Δ : ℕ} {g : FinGraph} {e u : ℕ} (he : e < g.nextE)
    (hvirt : g.eEnds[e] = (u, none)) : (addLeaf Δ g e).nextV = g.nextV + 1 := by
  rw [FinGraph.nextV, addLeaf_eq_of_virtual he hvirt]; simp

lemma addLeaf_nextE {Δ : ℕ} {g : FinGraph} {e u : ℕ} (he : e < g.nextE)
    (hvirt : g.eEnds[e] = (u, none)) : (addLeaf Δ g e).nextE = g.nextE + (Δ - 1) := by
  rw [FinGraph.nextE, addLeaf_eq_of_virtual he hvirt]; simp

lemma addLeaf_vEdges_old {Δ : ℕ} {g : FinGraph} {e u v : ℕ} (he : e < g.nextE)
    (hvirt : g.eEnds[e] = (u, none)) (hv : v < g.nextV) (hv' : v < (addLeaf Δ g e).nextV) :
    (addLeaf Δ g e).vEdges[v]'hv' = g.vEdges[v] := by
  simp [addLeaf_eq_of_virtual he hvirt, List.getElem_append_left hv]

lemma addLeaf_vEdges_new {Δ : ℕ} {g : FinGraph} {e u : ℕ} (he : e < g.nextE)
    (hvirt : g.eEnds[e] = (u, none)) (hv' : g.nextV < (addLeaf Δ g e).nextV) :
    (addLeaf Δ g e).vEdges[g.nextV]'hv' = e :: (List.range (Δ - 1)).map (fun j ↦ g.nextE + j) := by
  simp [addLeaf_eq_of_virtual he hvirt]

lemma addLeaf_eEnds_self {Δ : ℕ} {g : FinGraph} {e u : ℕ} (he : e < g.nextE)
    (hvirt : g.eEnds[e] = (u, none)) (he' : e < (addLeaf Δ g e).nextE) :
    (addLeaf Δ g e).eEnds[e]'he' = (u, some g.nextV) := by
  simp only [addLeaf_eq_of_virtual he hvirt,
    List.getElem_append_left (show e < (g.eEnds.set e _).length by simp [he]),
    List.getElem_set_self]

lemma addLeaf_eEnds_old {Δ : ℕ} {g : FinGraph} {e u e' : ℕ} (he : e < g.nextE)
    (hvirt : g.eEnds[e] = (u, none)) (he' : e' < g.nextE) (hne : e' ≠ e)
    (h' : e' < (addLeaf Δ g e).nextE) : (addLeaf Δ g e).eEnds[e']'h' = g.eEnds[e'] := by
  simp only [addLeaf_eq_of_virtual he hvirt,
    List.getElem_append_left (show e' < (g.eEnds.set e _).length by simp [he']),
    List.getElem_set_ne (Ne.symm hne)]

lemma addLeaf_eEnds_ge {Δ : ℕ} {g : FinGraph} {e u e' : ℕ} (he : e < g.nextE)
    (hvirt : g.eEnds[e] = (u, none)) (hge : g.nextE ≤ e') (h' : e' < (addLeaf Δ g e).nextE) :
    (addLeaf Δ g e).eEnds[e']'h' = (g.nextV, none) := by
  simp only [addLeaf_eq_of_virtual he hvirt]
  rw [List.getElem_append_right (by simp [hge])]; simp

lemma addLeaf_ext {Δ : ℕ} {g : FinGraph} {e u : ℕ} (he : e < g.nextE)
    (hvirt : g.eEnds[e] = (u, none)) : FinGraphExt g (addLeaf Δ g e) := by
  have hnv := addLeaf_nextV (Δ := Δ) he hvirt
  have hne := addLeaf_nextE (Δ := Δ) he hvirt
  refine ⟨by omega, by omega, fun v hv ↦ addLeaf_vEdges_old he hvirt hv _, fun e' he' ↦ ?_,
    fun e' he' w hw ↦ ?_⟩
  · by_cases h : e' = e
    · subst h; rw [addLeaf_eEnds_self he hvirt]; simp [hvirt]
    · rw [addLeaf_eEnds_old he hvirt he' h]
  · by_cases h : e' = e
    · subst h; simp [hvirt] at hw
    · rw [addLeaf_eEnds_old he hvirt he' h, hw]

lemma addLeaf_comp_old {Δ : ℕ} {g : FinGraph} {e u x : ℕ} (he : e < g.nextE)
    (hvirt : g.eEnds[e] = (u, none)) (hx : x < g.comp.length)
    (hx' : x < (addLeaf Δ g e).comp.length) : (addLeaf Δ g e).comp[x]'hx' = g.comp[x] := by
  simp [addLeaf_eq_of_virtual he hvirt, List.getElem_append_left hx]

lemma addLeaf_comp_new {Δ : ℕ} {g : FinGraph} (hg : FinGraphValid Δ g) {e u : ℕ} (he : e < g.nextE)
    (hvirt : g.eEnds[e] = (u, none)) (h' : g.nextV < (addLeaf Δ g e).comp.length) :
    (addLeaf Δ g e).comp[g.nextV]'h' = g.comp[u]'(hg.eEnds_fst_comp_lt he hvirt) := by
  simp [addLeaf_eq_of_virtual he hvirt, hg.comp_len,
    List.getElem?_eq_getElem (hg.eEnds_fst_comp_lt he hvirt)]

private lemma addLeaf_true_edge_cases {Δ : ℕ} {g : FinGraph} {e u e' x y : ℕ}
    (he : e < g.nextE) (hvirt : g.eEnds[e] = (u, none)) (he' : e' < (addLeaf Δ g e).nextE)
    (hp : (addLeaf Δ g e).eEnds[e'] = (x, some y) ∨ (addLeaf Δ g e).eEnds[e'] = (y, some x)) :
    (e' = e ∧ ((x = u ∧ y = g.nextV) ∨ (y = u ∧ x = g.nextV))) ∨
    ∃ (ho : e' < g.nextE), e' ≠ e ∧
      (g.eEnds[e']'ho = (x, some y) ∨ g.eEnds[e']'ho = (y, some x)) := by
  by_cases heo : e' < g.nextE
  · by_cases h : e' = e
    · subst h; rw [addLeaf_eEnds_self he hvirt] at hp; left; refine ⟨rfl, ?_⟩
      rcases hp with hp | hp <;> simp only [Prod.mk.injEq, Option.some.injEq] at hp
      · exact Or.inl ⟨hp.1.symm, hp.2.symm⟩
      · exact Or.inr ⟨hp.1.symm, hp.2.symm⟩
    · rw [addLeaf_eEnds_old he hvirt heo h] at hp; exact Or.inr ⟨heo, h, hp⟩
  · rw [addLeaf_eEnds_ge he hvirt (Nat.le_of_not_lt heo)] at hp
    rcases hp with hp | hp <;> simp at hp

lemma addLeaf_valid {Δ : ℕ} (hΔ : 2 ≤ Δ) {g : FinGraph} (hg : FinGraphValid Δ g) {e u : ℕ}
    (he : e < g.nextE) (hvirt : g.eEnds[e] = (u, none)) : FinGraphValid Δ (addLeaf Δ g e) := by
  have hu_lt : u < g.nextV := hg.comp_len ▸ hg.eEnds_fst_comp_lt he hvirt
  have hnv : (addLeaf Δ g e).nextV = g.nextV + 1 := addLeaf_nextV he hvirt
  have hne : (addLeaf Δ g e).nextE = g.nextE + (Δ - 1) := addLeaf_nextE he hvirt
  refine ⟨by rw [hnv, addLeaf_eq_of_virtual he hvirt]; simp [hg.comp_len],
    fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv e' he' ↦ ?_, fun e' he' ↦ ?_, fun e' he' w hw ↦ ?_,
    fun v hv e' he' ↦ ?_, fun e₁ h₁ e₂ h₂ x y hxy hp₁ hp₂ ↦ ?_,
    fun e' he' a b hab ha hb ↦ ?_, fun x w hcyc ↦ ?_⟩
  · by_cases hvo : v < g.nextV
    · rw [addLeaf_vEdges_old he hvirt hvo]; exact hg.vEdges_len v hvo
    · obtain rfl : v = g.nextV := by omega
      rw [addLeaf_vEdges_new he hvirt]; simp; omega
  · by_cases hvo : v < g.nextV
    · rw [addLeaf_vEdges_old he hvirt hvo]; exact hg.vEdges_nodup v hvo
    · obtain rfl : v = g.nextV := by omega
      rw [addLeaf_vEdges_new he hvirt]
      simp only [List.nodup_cons, List.mem_map, List.mem_range, not_exists, not_and]
      exact ⟨fun _ _ _ ↦ by omega, List.nodup_range.map (fun _ _ h ↦ by omega)⟩
  · by_cases hvo : v < g.nextV
    · rw [addLeaf_vEdges_old he hvirt hvo] at he'; have := hg.vEdges_lt v hvo e' he'; omega
    · obtain rfl : v = g.nextV := by omega
      rw [addLeaf_vEdges_new he hvirt] at he'
      simp only [List.mem_cons, List.mem_map, List.mem_range] at he'
      rcases he' with rfl | ⟨_, _, rfl⟩ <;> omega
  · by_cases heo : e' < g.nextE
    · by_cases h : e' = e
      · subst h; rw [addLeaf_eEnds_self he hvirt]; dsimp only; omega
      · rw [addLeaf_eEnds_old he hvirt heo h]; have := hg.eEnds_fst_lt e' heo; omega
    · rw [addLeaf_eEnds_ge he hvirt (Nat.le_of_not_lt heo)]; dsimp only; omega
  · by_cases heo : e' < g.nextE
    · by_cases h : e' = e
      · subst h; rw [addLeaf_eEnds_self he hvirt] at hw ⊢
        simp only [Option.some.injEq] at hw; subst hw; exact ⟨by omega, by omega⟩
      · rw [addLeaf_eEnds_old he hvirt heo h] at hw ⊢
        have ⟨h1, h2⟩ := hg.eEnds_snd_lt e' heo w hw; exact ⟨by omega, h2⟩
    · rw [addLeaf_eEnds_ge he hvirt (Nat.le_of_not_lt heo)] at hw; simp at hw
  · by_cases hvo : v < g.nextV
    · rw [addLeaf_vEdges_old he hvirt hvo]; by_cases heo : e' < g.nextE
      · by_cases h : e' = e
        · subst h; rw [addLeaf_eEnds_self he hvirt]
          have hinc := hg.inc_iff v hvo e' he; simp only [hvirt, reduceCtorEq, or_false] at hinc
          simp only [hinc, Option.some.injEq]
          exact ⟨Or.inl, fun h1 ↦ h1.elim id (fun _ ↦ by omega)⟩
        · rw [addLeaf_eEnds_old he hvirt heo h]; exact hg.inc_iff v hvo e' heo
      · rw [addLeaf_eEnds_ge he hvirt (Nat.le_of_not_lt heo)]; simp only [reduceCtorEq, or_false]
        exact ⟨fun hm ↦ by have := hg.vEdges_lt v hvo e' hm; omega, fun _ ↦ by omega⟩
    · obtain rfl : v = g.nextV := by omega
      rw [addLeaf_vEdges_new he hvirt]; simp only [List.mem_cons, List.mem_map, List.mem_range]
      by_cases heo : e' < g.nextE
      · by_cases h : e' = e
        · subst h; rw [addLeaf_eEnds_self he hvirt]; simp
        · rw [addLeaf_eEnds_old he hvirt heo h]
          refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
          · rcases hm with rfl | ⟨_, _, hj⟩; · exact (h rfl).elim
            · omega
          · rcases hm with h1 | h2
            · have := hg.eEnds_fst_lt e' heo; omega
            · have := (hg.eEnds_snd_lt e' heo g.nextV h2).1; omega
      · rw [addLeaf_eEnds_ge he hvirt (Nat.le_of_not_lt heo)]; simp only [true_or, iff_true]
        exact Or.inr ⟨e' - g.nextE, by omega, by omega⟩
  · rcases addLeaf_true_edge_cases he hvirt h₁ hp₁ with ⟨rfl, _⟩ | ⟨ho₁, _, hgp₁⟩ <;>
      rcases addLeaf_true_edge_cases he hvirt h₂ hp₂ with ⟨rfl, _⟩ | ⟨ho₂, _, hgp₂⟩
    · rfl
    · have := hg.adj_lt ⟨hxy, e₂, ho₂, hgp₂⟩; omega
    · have := hg.adj_lt ⟨hxy, e₁, ho₁, hgp₁⟩; omega
    · exact hg.unique_edge e₁ ho₁ e₂ ho₂ x y hxy hgp₁ hgp₂
  · by_cases heo : e' < g.nextE
    · by_cases h : e' = e
      · subst h; rw [addLeaf_eEnds_self he hvirt] at hab
        simp only [Prod.mk.injEq, Option.some.injEq] at hab; rcases hab with ⟨rfl, rfl⟩
        rw [addLeaf_comp_old he hvirt (hg.eEnds_fst_comp_lt he hvirt), addLeaf_comp_new hg he hvirt]
      · rw [addLeaf_eEnds_old he hvirt heo h] at hab
        have ha' := hg.eEnds_fst_comp_lt heo hab
        have hb' : b < g.comp.length :=
          hg.comp_len.symm ▸ (hg.eEnds_snd_lt e' heo b (by simp [hab])).1
        rw [addLeaf_comp_old he hvirt ha', addLeaf_comp_old he hvirt hb']
        exact hg.comp_adj e' heo a b hab ha' hb'
    · rw [addLeaf_eEnds_ge he hvirt (Nat.le_of_not_lt heo)] at hab; simp at hab
  · have hadj_ne : ∀ a b, (addLeaf Δ g e).toSimpleGraph.Adj a b →
        a ≠ g.nextV → b ≠ g.nextV → g.toSimpleGraph.Adj a b := fun a b ⟨hneq, e', he', hp⟩ ha hb ↦
      match addLeaf_true_edge_cases he hvirt he' hp with
      | .inl ⟨_, .inl ⟨_, h⟩⟩ => (hb h).elim
      | .inl ⟨_, .inr ⟨_, h⟩⟩ => (ha h).elim
      | .inr ⟨ho, _, hgp⟩ => ⟨hneq, e', ho, hgp⟩
    by_cases hv : g.nextV ∈ w.support
    · obtain ⟨a, c, hva, hcv, _, hac, _⟩ := cycle_split_at_start (w.rotate _ hv) (hcyc.rotate hv)
      have huniq : ∀ z, (addLeaf Δ g e).toSimpleGraph.Adj g.nextV z → z = u := by
        intro z ⟨hneq, e', he', hp⟩
        rcases addLeaf_true_edge_cases he hvirt he' hp with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨ho, _, hgp⟩
        · omega
        · exact h
        · have := hg.adj_lt ⟨hneq, e', ho, hgp⟩; omega
      exact hac ((huniq a hva).trans (huniq c hcv.symm).symm)
    · exact hg.acyclic _ (walkTransfer_isCycle hadj_ne w hcyc hv)

/-! ### Atomic Operation 2: `joinVertex` -/

/-- Raw body of `joinVertex` given decoded endpoints `u₁`, `u₂`. -/
private def joinVertexRaw (Δ : ℕ) (g : FinGraph) (e₁ e₂ u₁ u₂ : ℕ) : FinGraph :=
  ⟨g.vEdges ++ [e₁ :: e₂ :: (List.range (Δ - 2)).map (fun j ↦ g.nextE + j)],
   (g.eEnds.set e₁ (u₁, some g.nextV)).set e₂ (u₂, some g.nextV) ++
     List.replicate (Δ - 2) (g.nextV, none),
   g.comp.map (fun c ↦ if c == (g.comp[u₂]?).getD 0 then (g.comp[u₁]?).getD 0 else c) ++
     [(g.comp[u₁]?).getD 0]⟩

/-- Attach one new degree-`2` vertex joining two virtual edges `e₁`, `e₂` from distinct components,
plus `Δ - 2` fresh virtual edges, merging `comp[u₂]` into `comp[u₁]`. -/
def joinVertex (Δ : ℕ) (g : FinGraph) (e₁ e₂ : ℕ) : FinGraph :=
  Option.casesOn (motive := fun _ ↦ FinGraph) (g.eEnds[e₁]?) g fun ep₁ ↦
    Option.casesOn (motive := fun _ ↦ FinGraph) ep₁.2
      (Option.casesOn (motive := fun _ ↦ FinGraph) (g.eEnds[e₂]?) g fun ep₂ ↦
        Option.casesOn (motive := fun _ ↦ FinGraph) ep₂.2
          (joinVertexRaw Δ g e₁ e₂ ep₁.1 ep₂.1) (fun _ ↦ g)) (fun _ ↦ g)

private lemma primrec_joinVertexRaw (Δ : ℕ) :
    Primrec (fun p : ((FinGraph × ℕ × ℕ) × (ℕ × Option ℕ)) × (ℕ × Option ℕ) ↦
      joinVertexRaw Δ p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.2.1) := by
  let hg : Primrec (fun p : ((FinGraph × ℕ × ℕ) × (ℕ × Option ℕ)) × (ℕ × Option ℕ) ↦ p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let he₁ : Primrec (fun p : ((FinGraph × ℕ × ℕ) × (ℕ × Option ℕ)) × (ℕ × Option ℕ) ↦
      p.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  let he₂ : Primrec (fun p : ((FinGraph × ℕ × ℕ) × (ℕ × Option ℕ)) × (ℕ × Option ℕ) ↦
      p.1.1.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  let hu₁ : Primrec (fun p : ((FinGraph × ℕ × ℕ) × (ℕ × Option ℕ)) × (ℕ × Option ℕ) ↦
      p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  let hu₂ : Primrec (fun p : ((FinGraph × ℕ × ℕ) × (ℕ × Option ℕ)) × (ℕ × Option ℕ) ↦
      p.2.1) := Primrec.fst.comp Primrec.snd
  let hcp := primrec_finGraph_comp.comp hg
  let hnv := primrec_finGraph_nextV.comp hg
  let hne := primrec_finGraph_nextE.comp hg
  let hc₁ := Primrec.option_getD.comp (Primrec.list_getElem?.comp hcp hu₁) (Primrec.const 0)
  let hc₂ := Primrec.option_getD.comp (Primrec.list_getElem?.comp hcp hu₂) (Primrec.const 0)
  exact primrec_finGraph_mk
    (Primrec.list_concat.comp (primrec_finGraph_vEdges.comp hg)
      (Primrec.list_cons.comp he₁ (Primrec.list_cons.comp he₂
        (Primrec.list_map (Primrec.const (List.range (Δ - 2)))
          (Primrec.nat_add.comp (hne.comp Primrec.fst) Primrec.snd).to₂))))
    (Primrec.list_append.comp (Primrec.list_set.comp
        (Primrec.list_set.comp (primrec_finGraph_eEnds.comp hg)
          (Primrec.pair he₁ (Primrec.pair hu₁ (Primrec.option_some.comp hnv))))
        (Primrec.pair he₂ (Primrec.pair hu₂ (Primrec.option_some.comp hnv))))
      (hc_primrec_list_replicate (Primrec.const (Δ - 2)) (Primrec.pair hnv (Primrec.const none))))
    (Primrec.list_concat.comp (Primrec.list_map hcp (hc_primrec_ite_bool
        (Primrec.beq.comp Primrec.snd (hc₂.comp Primrec.fst))
        (hc₁.comp Primrec.fst) Primrec.snd).to₂) hc₁)

lemma primrec_joinVertex (Δ : ℕ) :
    Primrec (fun q : FinGraph × ℕ × ℕ ↦ joinVertex Δ q.1 q.2.1 q.2.2) := by
  have hinner2 : Primrec (fun p : ((FinGraph × ℕ × ℕ) × (ℕ × Option ℕ)) × (ℕ × Option ℕ) ↦
      Option.casesOn (motive := fun _ ↦ FinGraph) p.2.2
        (joinVertexRaw Δ p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.2.1) (fun _ ↦ p.1.1.1)) :=
    Primrec.option_casesOn (Primrec.snd.comp Primrec.snd) (primrec_joinVertexRaw Δ)
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).comp Primrec.fst).to₂
  have hmid : Primrec (fun r : (FinGraph × ℕ × ℕ) × (ℕ × Option ℕ) ↦
      Option.casesOn (motive := fun _ ↦ FinGraph) (r.1.1.eEnds[r.1.2.2]?) r.1.1 fun ep₂ ↦
        Option.casesOn (motive := fun _ ↦ FinGraph) ep₂.2
          (joinVertexRaw Δ r.1.1 r.1.2.1 r.1.2.2 r.2.1 ep₂.1) (fun _ ↦ r.1.1)) :=
    Primrec.option_casesOn
      (Primrec.list_getElem?.comp (primrec_finGraph_eEnds.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.fst.comp Primrec.fst) hinner2.to₂
  have hinner1 : Primrec (fun r : (FinGraph × ℕ × ℕ) × (ℕ × Option ℕ) ↦
      Option.casesOn (motive := fun _ ↦ FinGraph) r.2.2
        (Option.casesOn (motive := fun _ ↦ FinGraph) (r.1.1.eEnds[r.1.2.2]?) r.1.1 fun ep₂ ↦
          Option.casesOn (motive := fun _ ↦ FinGraph) ep₂.2
            (joinVertexRaw Δ r.1.1 r.1.2.1 r.1.2.2 r.2.1 ep₂.1) (fun _ ↦ r.1.1))
        (fun _ ↦ r.1.1)) :=
    Primrec.option_casesOn (Primrec.snd.comp Primrec.snd) hmid
      ((Primrec.fst.comp Primrec.fst).comp Primrec.fst).to₂
  exact Primrec.option_casesOn
    (Primrec.list_getElem?.comp (primrec_finGraph_eEnds.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)) Primrec.fst hinner1.to₂

private lemma joinVertex_eq_of_virtual {Δ : ℕ} {g : FinGraph} {e₁ e₂ u₁ u₂ : ℕ}
    (h₁ : e₁ < g.nextE) (h₂ : e₂ < g.nextE)
    (hv₁ : g.eEnds[e₁] = (u₁, none)) (hv₂ : g.eEnds[e₂] = (u₂, none)) :
    joinVertex Δ g e₁ e₂ = joinVertexRaw Δ g e₁ e₂ u₁ u₂ := by
  simp [joinVertex, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, hv₁, hv₂]

lemma joinVertex_nextV {Δ : ℕ} {g : FinGraph} {e₁ e₂ u₁ u₂ : ℕ} (h₁ : e₁ < g.nextE)
    (h₂ : e₂ < g.nextE) (hv₁ : g.eEnds[e₁] = (u₁, none)) (hv₂ : g.eEnds[e₂] = (u₂, none)) :
    (joinVertex Δ g e₁ e₂).nextV = g.nextV + 1 := by
  rw [FinGraph.nextV, joinVertex_eq_of_virtual h₁ h₂ hv₁ hv₂]; simp [joinVertexRaw]

lemma joinVertex_nextE {Δ : ℕ} {g : FinGraph} {e₁ e₂ u₁ u₂ : ℕ} (h₁ : e₁ < g.nextE)
    (h₂ : e₂ < g.nextE) (hv₁ : g.eEnds[e₁] = (u₁, none)) (hv₂ : g.eEnds[e₂] = (u₂, none)) :
    (joinVertex Δ g e₁ e₂).nextE = g.nextE + (Δ - 2) := by
  rw [FinGraph.nextE, joinVertex_eq_of_virtual h₁ h₂ hv₁ hv₂]; simp [joinVertexRaw]

lemma joinVertex_vEdges_old {Δ : ℕ} {g : FinGraph} {e₁ e₂ u₁ u₂ v : ℕ} (h₁ : e₁ < g.nextE)
    (h₂ : e₂ < g.nextE) (hv₁ : g.eEnds[e₁] = (u₁, none)) (hv₂ : g.eEnds[e₂] = (u₂, none))
    (hv : v < g.nextV) (hv' : v < (joinVertex Δ g e₁ e₂).nextV) :
    (joinVertex Δ g e₁ e₂).vEdges[v]'hv' = g.vEdges[v] := by
  simp [joinVertex_eq_of_virtual h₁ h₂ hv₁ hv₂, joinVertexRaw, List.getElem_append_left hv]

lemma joinVertex_vEdges_new {Δ : ℕ} {g : FinGraph} {e₁ e₂ u₁ u₂ : ℕ} (h₁ : e₁ < g.nextE)
    (h₂ : e₂ < g.nextE) (hv₁ : g.eEnds[e₁] = (u₁, none)) (hv₂ : g.eEnds[e₂] = (u₂, none))
    (hv' : g.nextV < (joinVertex Δ g e₁ e₂).nextV) :
    (joinVertex Δ g e₁ e₂).vEdges[g.nextV]'hv' =
      e₁ :: e₂ :: (List.range (Δ - 2)).map (fun j ↦ g.nextE + j) := by
  simp [joinVertex_eq_of_virtual h₁ h₂ hv₁ hv₂, joinVertexRaw]

lemma joinVertex_eEnds_left {Δ : ℕ} {g : FinGraph} {e₁ e₂ u₁ u₂ : ℕ} (h₁ : e₁ < g.nextE)
    (h₂ : e₂ < g.nextE) (hv₁ : g.eEnds[e₁] = (u₁, none)) (hv₂ : g.eEnds[e₂] = (u₂, none))
    (hne : e₁ ≠ e₂) (h' : e₁ < (joinVertex Δ g e₁ e₂).nextE) :
    (joinVertex Δ g e₁ e₂).eEnds[e₁]'h' = (u₁, some g.nextV) := by
  simp only [joinVertex_eq_of_virtual h₁ h₂ hv₁ hv₂, joinVertexRaw,
    List.getElem_append_left (show e₁ < ((g.eEnds.set e₁ _).set e₂ _).length by simp [h₁]),
    List.getElem_set_ne hne.symm, List.getElem_set_self]

lemma joinVertex_eEnds_right {Δ : ℕ} {g : FinGraph} {e₁ e₂ u₁ u₂ : ℕ} (h₁ : e₁ < g.nextE)
    (h₂ : e₂ < g.nextE) (hv₁ : g.eEnds[e₁] = (u₁, none)) (hv₂ : g.eEnds[e₂] = (u₂, none))
    (h' : e₂ < (joinVertex Δ g e₁ e₂).nextE) :
    (joinVertex Δ g e₁ e₂).eEnds[e₂]'h' = (u₂, some g.nextV) := by
  simp only [joinVertex_eq_of_virtual h₁ h₂ hv₁ hv₂, joinVertexRaw,
    List.getElem_append_left (show e₂ < ((g.eEnds.set e₁ _).set e₂ _).length by simp [h₂]),
    List.getElem_set_self]

lemma joinVertex_eEnds_old {Δ : ℕ} {g : FinGraph} {e₁ e₂ u₁ u₂ e' : ℕ} (h₁ : e₁ < g.nextE)
    (h₂ : e₂ < g.nextE) (hv₁ : g.eEnds[e₁] = (u₁, none)) (hv₂ : g.eEnds[e₂] = (u₂, none))
    (he' : e' < g.nextE) (hne₁ : e' ≠ e₁) (hne₂ : e' ≠ e₂)
    (h' : e' < (joinVertex Δ g e₁ e₂).nextE) :
    (joinVertex Δ g e₁ e₂).eEnds[e']'h' = g.eEnds[e'] := by
  simp only [joinVertex_eq_of_virtual h₁ h₂ hv₁ hv₂, joinVertexRaw,
    List.getElem_append_left (show e' < ((g.eEnds.set e₁ _).set e₂ _).length by simp [he']),
    List.getElem_set_ne (Ne.symm hne₂), List.getElem_set_ne (Ne.symm hne₁)]

lemma joinVertex_eEnds_ge {Δ : ℕ} {g : FinGraph} {e₁ e₂ u₁ u₂ e' : ℕ} (h₁ : e₁ < g.nextE)
    (h₂ : e₂ < g.nextE) (hv₁ : g.eEnds[e₁] = (u₁, none)) (hv₂ : g.eEnds[e₂] = (u₂, none))
    (hge : g.nextE ≤ e') (h' : e' < (joinVertex Δ g e₁ e₂).nextE) :
    (joinVertex Δ g e₁ e₂).eEnds[e']'h' = (g.nextV, none) := by
  simp only [joinVertex_eq_of_virtual h₁ h₂ hv₁ hv₂, joinVertexRaw]
  rw [List.getElem_append_right (by simp [hge])]; simp

lemma joinVertex_ext {Δ : ℕ} {g : FinGraph} {e₁ e₂ u₁ u₂ : ℕ} (h₁ : e₁ < g.nextE)
    (h₂ : e₂ < g.nextE) (hv₁ : g.eEnds[e₁] = (u₁, none)) (hv₂ : g.eEnds[e₂] = (u₂, none))
    (hne : e₁ ≠ e₂) : FinGraphExt g (joinVertex Δ g e₁ e₂) := by
  have hnv := joinVertex_nextV (Δ := Δ) h₁ h₂ hv₁ hv₂
  have hneE := joinVertex_nextE (Δ := Δ) h₁ h₂ hv₁ hv₂
  refine ⟨by omega, by omega, fun v hv ↦ joinVertex_vEdges_old h₁ h₂ hv₁ hv₂ hv _, fun e' he' ↦ ?_,
    fun e' he' w hw ↦ ?_⟩
  · by_cases h1' : e' = e₁
    · subst h1'; rw [joinVertex_eEnds_left h₁ h₂ hv₁ hv₂ hne]; simp [hv₁]
    · by_cases h2' : e' = e₂
      · subst h2'; rw [joinVertex_eEnds_right h₁ h₂ hv₁ hv₂]; simp [hv₂]
      · rw [joinVertex_eEnds_old h₁ h₂ hv₁ hv₂ he' h1' h2']
  · by_cases h1' : e' = e₁
    · subst h1'; simp [hv₁] at hw
    · by_cases h2' : e' = e₂
      · subst h2'; simp [hv₂] at hw
      · rw [joinVertex_eEnds_old h₁ h₂ hv₁ hv₂ he' h1' h2', hw]

lemma joinVertex_comp_old {Δ : ℕ} {g : FinGraph} (hg : FinGraphValid Δ g) {e₁ e₂ u₁ u₂ x : ℕ}
    (h₁ : e₁ < g.nextE) (h₂ : e₂ < g.nextE) (hv₁ : g.eEnds[e₁] = (u₁, none))
    (hv₂ : g.eEnds[e₂] = (u₂, none)) (hx : x < g.comp.length)
    (hx' : x < (joinVertex Δ g e₁ e₂).comp.length) :
    (joinVertex Δ g e₁ e₂).comp[x]'hx' =
      if g.comp[x] == g.comp[u₂]'(hg.eEnds_fst_comp_lt h₂ hv₂)
      then g.comp[u₁]'(hg.eEnds_fst_comp_lt h₁ hv₁) else g.comp[x] := by
  simp only [joinVertex_eq_of_virtual h₁ h₂ hv₁ hv₂, joinVertexRaw]
  rw [List.getElem_append_left (by simp [hx])]
  simp [List.getElem?_eq_getElem (hg.eEnds_fst_comp_lt h₁ hv₁),
    List.getElem?_eq_getElem (hg.eEnds_fst_comp_lt h₂ hv₂)]

lemma joinVertex_comp_new {Δ : ℕ} {g : FinGraph} (hg : FinGraphValid Δ g) {e₁ e₂ u₁ u₂ : ℕ}
    (h₁ : e₁ < g.nextE) (h₂ : e₂ < g.nextE) (hv₁ : g.eEnds[e₁] = (u₁, none))
    (hv₂ : g.eEnds[e₂] = (u₂, none)) (h' : g.nextV < (joinVertex Δ g e₁ e₂).comp.length) :
    (joinVertex Δ g e₁ e₂).comp[g.nextV]'h' = g.comp[u₁]'(hg.eEnds_fst_comp_lt h₁ hv₁) := by
  simp [joinVertex_eq_of_virtual h₁ h₂ hv₁ hv₂, joinVertexRaw, hg.comp_len,
    List.getElem?_eq_getElem (hg.eEnds_fst_comp_lt h₁ hv₁)]

private lemma joinVertex_true_edge_cases {Δ : ℕ} {g : FinGraph} {e₁ e₂ u₁ u₂ e' x y : ℕ}
    (h₁ : e₁ < g.nextE) (h₂ : e₂ < g.nextE) (hv₁ : g.eEnds[e₁] = (u₁, none))
    (hv₂ : g.eEnds[e₂] = (u₂, none)) (hne : e₁ ≠ e₂) (he' : e' < (joinVertex Δ g e₁ e₂).nextE)
    (hp : (joinVertex Δ g e₁ e₂).eEnds[e'] = (x, some y) ∨
      (joinVertex Δ g e₁ e₂).eEnds[e'] = (y, some x)) :
    (e' = e₁ ∧ ((x = u₁ ∧ y = g.nextV) ∨ (y = u₁ ∧ x = g.nextV))) ∨
    (e' = e₂ ∧ ((x = u₂ ∧ y = g.nextV) ∨ (y = u₂ ∧ x = g.nextV))) ∨
    ∃ (ho : e' < g.nextE), e' ≠ e₁ ∧ e' ≠ e₂ ∧
      (g.eEnds[e']'ho = (x, some y) ∨ g.eEnds[e']'ho = (y, some x)) := by
  by_cases heo : e' < g.nextE
  · by_cases h1' : e' = e₁
    · subst h1'; rw [joinVertex_eEnds_left h₁ h₂ hv₁ hv₂ hne] at hp; left; refine ⟨rfl, ?_⟩
      rcases hp with hp | hp <;> simp only [Prod.mk.injEq, Option.some.injEq] at hp
      · exact Or.inl ⟨hp.1.symm, hp.2.symm⟩
      · exact Or.inr ⟨hp.1.symm, hp.2.symm⟩
    · by_cases h2' : e' = e₂
      · subst h2'; rw [joinVertex_eEnds_right h₁ h₂ hv₁ hv₂] at hp; right; left; refine ⟨rfl, ?_⟩
        rcases hp with hp | hp <;> simp only [Prod.mk.injEq, Option.some.injEq] at hp
        · exact Or.inl ⟨hp.1.symm, hp.2.symm⟩
        · exact Or.inr ⟨hp.1.symm, hp.2.symm⟩
      · rw [joinVertex_eEnds_old h₁ h₂ hv₁ hv₂ heo h1' h2'] at hp
        exact Or.inr (Or.inr ⟨heo, h1', h2', hp⟩)
  · rw [joinVertex_eEnds_ge h₁ h₂ hv₁ hv₂ (Nat.le_of_not_lt heo)] at hp
    rcases hp with hp | hp <;> simp at hp

lemma joinVertex_valid {Δ : ℕ} (hΔ : 2 ≤ Δ) {g : FinGraph} (hg : FinGraphValid Δ g)
    {e₁ e₂ u₁ u₂ : ℕ} (h₁ : e₁ < g.nextE) (h₂ : e₂ < g.nextE)
    (hv₁ : g.eEnds[e₁] = (u₁, none)) (hv₂ : g.eEnds[e₂] = (u₂, none))
    (hcomp_ne : g.comp[u₁]'(hg.eEnds_fst_comp_lt h₁ hv₁) ≠
      g.comp[u₂]'(hg.eEnds_fst_comp_lt h₂ hv₂)) : FinGraphValid Δ (joinVertex Δ g e₁ e₂) := by
  have hu₁ : u₁ < g.nextV := hg.comp_len ▸ hg.eEnds_fst_comp_lt h₁ hv₁
  have hu₂ : u₂ < g.nextV := hg.comp_len ▸ hg.eEnds_fst_comp_lt h₂ hv₂
  have hu_ne : u₁ ≠ u₂ := fun h ↦ hcomp_ne (by congr 1)
  have he_ne : e₁ ≠ e₂ := fun h ↦ by subst h; rw [hv₁] at hv₂; exact hu_ne (Prod.mk.inj hv₂).1
  have hnv : (joinVertex Δ g e₁ e₂).nextV = g.nextV + 1 := joinVertex_nextV h₁ h₂ hv₁ hv₂
  have hne : (joinVertex Δ g e₁ e₂).nextE = g.nextE + (Δ - 2) := joinVertex_nextE h₁ h₂ hv₁ hv₂
  refine ⟨by rw [hnv, joinVertex_eq_of_virtual h₁ h₂ hv₁ hv₂]; simp [joinVertexRaw, hg.comp_len],
    fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv e' he' ↦ ?_, fun e' he' ↦ ?_, fun e' he' w hw ↦ ?_,
    fun v hv e' he' ↦ ?_, fun ea ha eb hb x y hxy hpa hpb ↦ ?_,
    fun e' he' a b hab ha hb ↦ ?_, fun x w hcyc ↦ ?_⟩
  · by_cases hvo : v < g.nextV
    · rw [joinVertex_vEdges_old h₁ h₂ hv₁ hv₂ hvo]; exact hg.vEdges_len v hvo
    · obtain rfl : v = g.nextV := by omega
      rw [joinVertex_vEdges_new h₁ h₂ hv₁ hv₂]; simp; omega
  · by_cases hvo : v < g.nextV
    · rw [joinVertex_vEdges_old h₁ h₂ hv₁ hv₂ hvo]; exact hg.vEdges_nodup v hvo
    · obtain rfl : v = g.nextV := by omega
      rw [joinVertex_vEdges_new h₁ h₂ hv₁ hv₂]
      simp only [List.nodup_cons, List.mem_cons, List.mem_map, List.mem_range, not_or,
        not_exists, not_and]
      exact ⟨⟨he_ne, fun _ _ _ ↦ by omega⟩, fun _ _ _ ↦ by omega,
        List.nodup_range.map (fun _ _ h ↦ by omega)⟩
  · by_cases hvo : v < g.nextV
    · rw [joinVertex_vEdges_old h₁ h₂ hv₁ hv₂ hvo] at he'; have := hg.vEdges_lt v hvo e' he'; omega
    · obtain rfl : v = g.nextV := by omega
      rw [joinVertex_vEdges_new h₁ h₂ hv₁ hv₂] at he'
      simp only [List.mem_cons, List.mem_map, List.mem_range] at he'
      rcases he' with rfl | rfl | ⟨_, _, rfl⟩ <;> omega
  · by_cases heo : e' < g.nextE
    · by_cases ha : e' = e₁
      · subst ha; rw [joinVertex_eEnds_left h₁ h₂ hv₁ hv₂ he_ne]; dsimp only; omega
      · by_cases hb : e' = e₂
        · subst hb; rw [joinVertex_eEnds_right h₁ h₂ hv₁ hv₂]; dsimp only; omega
        · rw [joinVertex_eEnds_old h₁ h₂ hv₁ hv₂ heo ha hb]; have := hg.eEnds_fst_lt e' heo; omega
    · rw [joinVertex_eEnds_ge h₁ h₂ hv₁ hv₂ (Nat.le_of_not_lt heo)]; dsimp only; omega
  · by_cases heo : e' < g.nextE
    · by_cases ha : e' = e₁
      · subst ha; rw [joinVertex_eEnds_left h₁ h₂ hv₁ hv₂ he_ne] at hw ⊢
        simp only [Option.some.injEq] at hw; subst hw; exact ⟨by omega, by omega⟩
      · by_cases hb : e' = e₂
        · subst hb; rw [joinVertex_eEnds_right h₁ h₂ hv₁ hv₂] at hw ⊢
          simp only [Option.some.injEq] at hw; subst hw; exact ⟨by omega, by omega⟩
        · rw [joinVertex_eEnds_old h₁ h₂ hv₁ hv₂ heo ha hb] at hw ⊢
          have ⟨h1', h2'⟩ := hg.eEnds_snd_lt e' heo w hw; exact ⟨by omega, h2'⟩
    · rw [joinVertex_eEnds_ge h₁ h₂ hv₁ hv₂ (Nat.le_of_not_lt heo)] at hw; simp at hw
  · by_cases hvo : v < g.nextV
    · rw [joinVertex_vEdges_old h₁ h₂ hv₁ hv₂ hvo]; by_cases heo : e' < g.nextE
      · by_cases ha : e' = e₁
        · subst ha; rw [joinVertex_eEnds_left h₁ h₂ hv₁ hv₂ he_ne]
          have hinc := hg.inc_iff v hvo e' h₁; simp only [hv₁, reduceCtorEq, or_false] at hinc
          simp only [hinc, Option.some.injEq]; exact ⟨Or.inl, fun h ↦ h.elim id (fun _ ↦ by omega)⟩
        · by_cases hb : e' = e₂
          · subst hb; rw [joinVertex_eEnds_right h₁ h₂ hv₁ hv₂]
            have hinc := hg.inc_iff v hvo e' h₂; simp only [hv₂, reduceCtorEq, or_false] at hinc
            simp only [hinc, Option.some.injEq]
            exact ⟨Or.inl, fun h ↦ h.elim id (fun _ ↦ by omega)⟩
          · rw [joinVertex_eEnds_old h₁ h₂ hv₁ hv₂ heo ha hb]; exact hg.inc_iff v hvo e' heo
      · rw [joinVertex_eEnds_ge h₁ h₂ hv₁ hv₂ (Nat.le_of_not_lt heo)]
        simp only [reduceCtorEq, or_false]
        exact ⟨fun hm ↦ by have := hg.vEdges_lt v hvo e' hm; omega, fun _ ↦ by omega⟩
    · obtain rfl : v = g.nextV := by omega
      rw [joinVertex_vEdges_new h₁ h₂ hv₁ hv₂]
      simp only [List.mem_cons, List.mem_map, List.mem_range]
      by_cases heo : e' < g.nextE
      · by_cases ha : e' = e₁
        · subst ha; rw [joinVertex_eEnds_left h₁ h₂ hv₁ hv₂ he_ne]; simp
        · by_cases hb : e' = e₂
          · subst hb; rw [joinVertex_eEnds_right h₁ h₂ hv₁ hv₂]; simp
          · rw [joinVertex_eEnds_old h₁ h₂ hv₁ hv₂ heo ha hb]
            refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
            · rcases hm with rfl | rfl | ⟨_, _, hj⟩
              · exact (ha rfl).elim
              · exact (hb rfl).elim
              · omega
            · rcases hm with h1' | h2'
              · have := hg.eEnds_fst_lt e' heo; omega
              · have := (hg.eEnds_snd_lt e' heo g.nextV h2').1; omega
      · rw [joinVertex_eEnds_ge h₁ h₂ hv₁ hv₂ (Nat.le_of_not_lt heo)]; simp only [true_or, iff_true]
        exact Or.inr (Or.inr ⟨e' - g.nextE, by omega, by omega⟩)
  · rcases joinVertex_true_edge_cases h₁ h₂ hv₁ hv₂ he_ne ha hpa with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨ho₁, _, _, hgp₁⟩ <;>
      rcases joinVertex_true_edge_cases h₁ h₂ hv₁ hv₂ he_ne hb hpb with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨ho₂, _, _, hgp₂⟩
    · rfl
    · omega
    · have := hg.adj_lt ⟨hxy, eb, ho₂, hgp₂⟩; omega
    · omega
    · rfl
    · have := hg.adj_lt ⟨hxy, eb, ho₂, hgp₂⟩; omega
    · have := hg.adj_lt ⟨hxy, ea, ho₁, hgp₁⟩; omega
    · have := hg.adj_lt ⟨hxy, ea, ho₁, hgp₁⟩; omega
    · exact hg.unique_edge ea ho₁ eb ho₂ x y hxy hgp₁ hgp₂
  · by_cases heo : e' < g.nextE
    · by_cases h1' : e' = e₁
      · subst h1'; rw [joinVertex_eEnds_left h₁ h₂ hv₁ hv₂ he_ne] at hab
        simp only [Prod.mk.injEq, Option.some.injEq] at hab; rcases hab with ⟨rfl, rfl⟩
        rw [joinVertex_comp_old hg h₁ h₂ hv₁ hv₂ (hg.eEnds_fst_comp_lt h₁ hv₁),
          joinVertex_comp_new hg h₁ h₂ hv₁ hv₂, beq_false_of_ne hcomp_ne]; rfl
      · by_cases h2' : e' = e₂
        · subst h2'; rw [joinVertex_eEnds_right h₁ h₂ hv₁ hv₂] at hab
          simp only [Prod.mk.injEq, Option.some.injEq] at hab; rcases hab with ⟨rfl, rfl⟩
          rw [joinVertex_comp_old hg h₁ h₂ hv₁ hv₂ (hg.eEnds_fst_comp_lt h₂ hv₂),
            joinVertex_comp_new hg h₁ h₂ hv₁ hv₂]; simp
        · rw [joinVertex_eEnds_old h₁ h₂ hv₁ hv₂ heo h1' h2'] at hab
          have ha' := hg.eEnds_fst_comp_lt heo hab
          have hb' : b < g.comp.length :=
            hg.comp_len.symm ▸ (hg.eEnds_snd_lt e' heo b (by simp [hab])).1
          rw [joinVertex_comp_old hg h₁ h₂ hv₁ hv₂ ha', joinVertex_comp_old hg h₁ h₂ hv₁ hv₂ hb',
            hg.comp_adj e' heo a b hab ha' hb']
    · rw [joinVertex_eEnds_ge h₁ h₂ hv₁ hv₂ (Nat.le_of_not_lt heo)] at hab; simp at hab
  · have hadj_ne : ∀ a b, (joinVertex Δ g e₁ e₂).toSimpleGraph.Adj a b →
        a ≠ g.nextV → b ≠ g.nextV → g.toSimpleGraph.Adj a b := fun a b ⟨hneq, e', he', hp⟩ ha hb ↦
      match joinVertex_true_edge_cases h₁ h₂ hv₁ hv₂ he_ne he' hp with
      | .inl ⟨_, .inl ⟨_, h⟩⟩ | .inr (.inl ⟨_, .inl ⟨_, h⟩⟩) => (hb h).elim
      | .inl ⟨_, .inr ⟨_, h⟩⟩ | .inr (.inl ⟨_, .inr ⟨_, h⟩⟩) => (ha h).elim
      | .inr (.inr ⟨ho, _, _, hgp⟩) => ⟨hneq, e', ho, hgp⟩
    by_cases hv : g.nextV ∈ w.support
    · obtain ⟨a, c, hva, hcv, p, hac, hvp⟩ := cycle_split_at_start (w.rotate _ hv) (hcyc.rotate hv)
      have hnbr : ∀ z, (joinVertex Δ g e₁ e₂).toSimpleGraph.Adj g.nextV z → z = u₁ ∨ z = u₂ := by
        intro z ⟨hneq, e', he', hp⟩
        rcases joinVertex_true_edge_cases h₁ h₂ hv₁ hv₂ he_ne he' hp with
          ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨ho, _, _, hgp⟩
        · omega
        · exact Or.inl h
        · omega
        · exact Or.inr h
        · have := hg.adj_lt ⟨hneq, e', ho, hgp⟩; omega
      have p_old : g.toSimpleGraph.Walk a c := walkTransfer hadj_ne p hvp
      rcases hnbr a hva with rfl | rfl <;> rcases hnbr c hcv.symm with rfl | rfl
      · exact hac rfl
      · exact hcomp_ne (hg.comp_eq_of_walk p_old (hg.eEnds_fst_comp_lt h₁ hv₁)
          (hg.eEnds_fst_comp_lt h₂ hv₂))
      · exact hcomp_ne (hg.comp_eq_of_walk p_old (hg.eEnds_fst_comp_lt h₂ hv₂)
          (hg.eEnds_fst_comp_lt h₁ hv₁)).symm
      · exact hac rfl
    · exact hg.acyclic _ (walkTransfer_isCycle hadj_ne w hcyc hv)

/-! ### Non-Backtracking Virtual-Edge Walk (`findVirtualWalk`) -/

/-- State of the non-backtracking walk searching for a virtual edge. -/
structure WalkState where
  /-- Vertices visited along the walk so far. -/
  verts : List ℕ
  /-- Edges traversed along the walk so far. -/
  edges : List ℕ
  /-- Current vertex at the frontier of the walk. -/
  curV : ℕ
  /-- Current incident edge being followed from `curV`. -/
  curE : ℕ
  /-- Termination flag indicating whether a virtual edge has been reached. -/
  done : Bool
  deriving DecidableEq

/-- Equivalence between `WalkState` and its tuple representation for `Primcodable`. -/
def walkStateEquiv : WalkState ≃ List ℕ × List ℕ × ℕ × ℕ × Bool where
  toFun s := (s.verts, s.edges, s.curV, s.curE, s.done)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableWalkState : Primcodable WalkState :=
  Primcodable.ofEquiv _ walkStateEquiv

lemma primrec_walkState_mk {α : Type*} [Primcodable α]
    {f₁ f₂ : α → List ℕ} {f₃ f₄ : α → ℕ} {f₅ : α → Bool}
    (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) (h₅ : Primrec f₅) :
    Primrec (fun a ↦ WalkState.mk (f₁ a) (f₂ a) (f₃ a) (f₄ a) (f₅ a)) :=
  (Primrec.of_equiv_symm_iff walkStateEquiv).mpr
    (Primrec.pair h₁ (Primrec.pair h₂ (Primrec.pair h₃ (Primrec.pair h₄ h₅))))

/-- One step of the non-backtracking walk starting from `(v, e₀)` searching for a virtual edge. -/
def walkStep (g : FinGraph) (st : WalkState) : WalkState :=
  if st.done then st
  else Option.casesOn (motive := fun _ ↦ WalkState) (g.eEnds[st.curE]?)
    ⟨st.verts, st.edges, st.curV, st.curE, true⟩ fun ep ↦
    Option.casesOn (motive := fun _ ↦ WalkState) ep.2
      ⟨st.verts, st.edges, st.curV, st.curE, true⟩ fun b ↦
      let nxtV := if ep.1 == st.curV then b else ep.1
      let nxtE := (((g.vEdges[nxtV]?).getD []).find? (fun e' ↦ !(e' == st.curE))).getD 0
      ⟨st.verts ++ [nxtV], st.edges ++ [st.curE], nxtV, nxtE, false⟩

/-- Starting at vertex `v` along incident edge `e₀`, follow a non-backtracking path in `g` until
hitting a virtual edge `e_end`, returning `(verts, edges, e_end)`. -/
def findVirtualWalk (g : FinGraph) (v e₀ : ℕ) : List ℕ × List ℕ × ℕ :=
  let res := Nat.rec (motive := fun _ ↦ WalkState)
    ⟨[v], [], v, e₀, false⟩ (fun _ st ↦ walkStep g st) g.nextV
  (res.verts, res.edges, res.curE)

lemma primrec_walkStep : Primrec₂ walkStep := by
  let hvs : Primrec (fun s : WalkState ↦ s.verts) := Primrec.fst.comp Primrec.of_equiv
  let hes : Primrec (fun s : WalkState ↦ s.edges) :=
    (Primrec.fst.comp Primrec.snd).comp Primrec.of_equiv
  let hcv : Primrec (fun s : WalkState ↦ s.curV) :=
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.of_equiv
  let hce : Primrec (fun s : WalkState ↦ s.curE) :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.of_equiv
  let hdn : Primrec (fun s : WalkState ↦ s.done) :=
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.of_equiv
  let hstop : Primrec (fun p : FinGraph × WalkState ↦
      WalkState.mk p.2.verts p.2.edges p.2.curV p.2.curE true) :=
    primrec_walkState_mk (hvs.comp Primrec.snd) (hes.comp Primrec.snd)
      (hcv.comp Primrec.snd) (hce.comp Primrec.snd) (Primrec.const true)
  let hg : Primrec (fun q : ((FinGraph × WalkState) × (ℕ × Option ℕ)) × ℕ ↦ q.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let hst : Primrec (fun q : ((FinGraph × WalkState) × (ℕ × Option ℕ)) × ℕ ↦ q.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let ha : Primrec (fun q : ((FinGraph × WalkState) × (ℕ × Option ℕ)) × ℕ ↦ q.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  let hnxtV := hc_primrec_ite_bool (Primrec.beq.comp ha (hcv.comp hst)) Primrec.snd ha
  let hvList := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (primrec_finGraph_vEdges.comp hg) hnxtV)
    (Primrec.const ([] : List ℕ))
  let hnxtE := Primrec.option_getD.comp
    (hc_primrec_list_find? hvList
      (Primrec.not.comp (Primrec.beq.comp Primrec.snd ((hce.comp hst).comp Primrec.fst))).to₂)
    (Primrec.const 0)
  have hstep : Primrec (fun q : ((FinGraph × WalkState) × (ℕ × Option ℕ)) × ℕ ↦
      let nxtV := if q.1.2.1 == q.1.1.2.curV then q.2 else q.1.2.1
      let nxtE :=
        (((q.1.1.1.vEdges[nxtV]?).getD []).find? (fun e' ↦ !(e' == q.1.1.2.curE))).getD 0
      WalkState.mk (q.1.1.2.verts ++ [nxtV]) (q.1.1.2.edges ++ [q.1.1.2.curE])
        nxtV nxtE false) :=
    primrec_walkState_mk (Primrec.list_concat.comp (hvs.comp hst) hnxtV)
      (Primrec.list_concat.comp (hes.comp hst) (hce.comp hst)) hnxtV hnxtE (Primrec.const false)
  have hinner : Primrec (fun r : (FinGraph × WalkState) × (ℕ × Option ℕ) ↦
      Option.casesOn (motive := fun _ ↦ WalkState) r.2.2
        ⟨r.1.2.verts, r.1.2.edges, r.1.2.curV, r.1.2.curE, true⟩ fun b ↦
        let nxtV := if r.2.1 == r.1.2.curV then b else r.2.1
        let nxtE :=
          (((r.1.1.vEdges[nxtV]?).getD []).find? (fun e' ↦ !(e' == r.1.2.curE))).getD 0
        ⟨r.1.2.verts ++ [nxtV], r.1.2.edges ++ [r.1.2.curE], nxtV, nxtE, false⟩) :=
    Primrec.option_casesOn (Primrec.snd.comp Primrec.snd) (hstop.comp Primrec.fst) hstep.to₂
  exact hc_primrec_ite_bool (hdn.comp Primrec.snd) Primrec.snd
    (Primrec.option_casesOn
      (Primrec.list_getElem?.comp (primrec_finGraph_eEnds.comp Primrec.fst) (hce.comp Primrec.snd))
      hstop hinner.to₂)

lemma primrec_findVirtualWalk :
    Primrec (fun q : FinGraph × ℕ × ℕ ↦ findVirtualWalk q.1 q.2.1 q.2.2) := by
  let hrec := Primrec.nat_rec'
    (primrec_finGraph_nextV.comp Primrec.fst)
    (primrec_walkState_mk
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
      (Primrec.const []) (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd) (Primrec.const false))
    (primrec_walkStep.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).to₂
  let hvs : Primrec (fun s : WalkState ↦ s.verts) := Primrec.fst.comp Primrec.of_equiv
  let hes : Primrec (fun s : WalkState ↦ s.edges) :=
    (Primrec.fst.comp Primrec.snd).comp Primrec.of_equiv
  let hce : Primrec (fun s : WalkState ↦ s.curE) :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.of_equiv
  exact Primrec.pair (hvs.comp hrec) (Primrec.pair (hes.comp hrec) (hce.comp hrec))

private structure WalkInv (g : FinGraph) (v e₀ k : ℕ) (st : WalkState) : Prop where
  verts_len : st.verts.length = st.edges.length + 1
  verts_nodup : st.verts.Nodup
  verts_lt : ∀ x ∈ st.verts, x < g.nextV
  verts_head : st.verts[0]'(by omega) = v
  curV_eq : st.curV = st.verts[st.edges.length]'(by omega)
  edges_lt : ∀ e ∈ st.edges, e < g.nextE
  edges_adj : ∀ j (hj : j < st.edges.length),
    g.eEnds[st.edges[j]]'(edges_lt _ (List.getElem_mem hj)) =
      (st.verts[j]'(by omega), some (st.verts[j + 1]'(by omega))) ∨
    g.eEnds[st.edges[j]]'(edges_lt _ (List.getElem_mem hj)) =
      (st.verts[j + 1]'(by omega), some (st.verts[j]'(by omega)))
  curE_lt : st.curE < g.nextE
  curE_inc : st.curE ∈ g.vEdges[st.curV]'(curV_eq.symm ▸ verts_lt _ (List.getElem_mem _))
  first_edge : if h : 0 < st.edges.length then st.edges[0]'h = e₀ else st.curE = e₀
  curE_ne_last : ∀ h : 0 < st.edges.length, st.curE ≠ st.edges[st.edges.length - 1]'(by omega)
  done_spec : st.done = true → g.eEnds[st.curE]'curE_lt = (st.curV, none)
  not_done_len : st.done = false → st.edges.length = k

private lemma build_walk_from_list {g : FinGraph} {vs es : List ℕ}
    (hlen : vs.length = es.length + 1) (hnodup : vs.Nodup) (helt : ∀ e ∈ es, e < g.nextE)
    (hadj : ∀ j (hj : j < es.length),
      g.eEnds[es[j]]'(helt _ (List.getElem_mem hj)) =
        (vs[j]'(by omega), some (vs[j + 1]'(by omega))) ∨
      g.eEnds[es[j]]'(helt _ (List.getElem_mem hj)) =
        (vs[j + 1]'(by omega), some (vs[j]'(by omega))))
    {i j : ℕ} (hij : i ≤ j) (hj : j < vs.length) :
    ∃ w : g.toSimpleGraph.Walk (vs[i]'(by omega)) (vs[j]'hj),
      w.support = (vs.drop i).take (j - i + 1) := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    refine ⟨SimpleGraph.Walk.nil, List.ext_getElem (by simp; omega) fun k hk₁ _ ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.length_singleton] at hk₁
    obtain rfl : k = 0 := by omega
    simp
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h
      refine ⟨SimpleGraph.Walk.nil, List.ext_getElem (by simp; omega) fun k hk₁ _ ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.length_singleton] at hk₁
      obtain rfl : k = 0 := by omega
      simp
    · obtain ⟨w, hw⟩ := ih (by omega) (by omega)
      have hne : vs[j]'(by omega) ≠ vs[j + 1]'hj := fun heq ↦ by
        have := (List.Nodup.getElem_inj_iff hnodup).mp heq; omega
      have hadj_j : g.toSimpleGraph.Adj (vs[j]'(by omega)) (vs[j + 1]'hj) :=
        ⟨hne, es[j]'(by omega), helt _ (List.getElem_mem (by omega)), hadj j (by omega)⟩
      refine ⟨w.concat hadj_j, ?_⟩
      rw [SimpleGraph.Walk.support_concat, hw]
      refine List.ext_getElem (by simp; omega) fun k hk₁ _ ↦ ?_
      simp only [List.length_append, List.length_take, List.length_drop,
        List.length_singleton] at hk₁
      by_cases hkl : k < j - i + 1
      · rw [List.getElem_append_left (by simp; omega)]; simp [List.getElem_take, List.getElem_drop]
      · obtain rfl : k = j - i + 1 := by omega
        have hlen_t : ((vs.drop i).take (j - i + 1)).length = j - i + 1 := by simp; omega
        rw [List.getElem_append_right (by omega)]
        simp [hlen_t, List.getElem_take, List.getElem_drop,
          show i + (j - i + 1) = j + 1 by omega]

private lemma walkStep_preserves {Δ : ℕ} (hΔ : 2 ≤ Δ) {g : FinGraph} (hg : FinGraphValid Δ g)
    {v e₀ k : ℕ} {st : WalkState} (hinv : WalkInv g v e₀ k st) :
    WalkInv g v e₀ (k + 1) (walkStep g st) := by
  rcases st with ⟨vs, es, cv, ce, done⟩
  have hvlen : vs.length = es.length + 1 := hinv.verts_len
  have hcurV : cv = vs[es.length]'(by omega) := hinv.curV_eq
  cases done with
  | true =>
    simp only [walkStep, ↓reduceIte]
    exact ⟨hinv.verts_len, hinv.verts_nodup, hinv.verts_lt, hinv.verts_head, hinv.curV_eq,
      hinv.edges_lt, hinv.edges_adj, hinv.curE_lt, hinv.curE_inc, hinv.first_edge,
      hinv.curE_ne_last, hinv.done_spec, by simp⟩
  | false =>
    simp only [walkStep, Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hinv.curE_lt]
    have hcv_lt : cv < g.nextV := by rw [hcurV]; exact hinv.verts_lt _ (List.getElem_mem _)
    have hinc_cur := (hg.inc_iff cv hcv_lt ce hinv.curE_lt).mp hinv.curE_inc
    rcases heq : g.eEnds[ce]'hinv.curE_lt with ⟨a, opt⟩
    cases opt with
    | none =>
      refine ⟨hinv.verts_len, hinv.verts_nodup, hinv.verts_lt, hinv.verts_head, hinv.curV_eq,
        hinv.edges_lt, hinv.edges_adj, hinv.curE_lt, hinv.curE_inc, hinv.first_edge,
        hinv.curE_ne_last, ?_, by simp⟩
      intro _; rw [heq] at hinc_cur ⊢; simp only [reduceCtorEq, or_false] at hinc_cur; rw [hinc_cur]
    | some b =>
      dsimp only
      have hab_ne : b ≠ a := by
        simpa [heq] using (hg.eEnds_snd_lt ce hinv.curE_lt b (by rw [heq])).2
      have ha_lt : a < g.nextV := by
        have := hg.eEnds_fst_lt ce hinv.curE_lt; simp only [heq] at this; exact this
      have hb_lt : b < g.nextV := (hg.eEnds_snd_lt ce hinv.curE_lt b (by rw [heq])).1
      rw [heq] at hinc_cur; simp only [Option.some.injEq] at hinc_cur
      set nxtV := if a == cv then b else a
      have hnxt_eq : (a = cv ∧ nxtV = b) ∨ (b = cv ∧ nxtV = a) := by
        rcases hinc_cur with ha | hb
        · exact Or.inl ⟨ha, by simp [nxtV, ha]⟩
        · exact Or.inr ⟨hb, by simp [nxtV, beq_false_of_ne (fun h ↦ hab_ne (hb.trans h.symm))]⟩
      have hnxt_lt : nxtV < g.nextV := by rcases hnxt_eq with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      have hce_pair : g.eEnds[ce]'hinv.curE_lt = (cv, some nxtV) ∨
          g.eEnds[ce]'hinv.curE_lt = (nxtV, some cv) := by
        rcases hnxt_eq with ⟨ha, hn⟩ | ⟨hb, hn⟩
        · exact Or.inl (by rw [heq, ha, hn])
        · exact Or.inr (by rw [heq, hb, hn])
      have hcur_ne_nxt : cv ≠ nxtV := by
        rcases hnxt_eq with ⟨ha, hn⟩ | ⟨hb, hn⟩
        · rw [← ha, hn]; exact hab_ne.symm
        · rw [← hb, hn]; exact hab_ne
      have hnxt_notMem : nxtV ∉ vs := by
        intro hmem; obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hmem
        have hj_ne_last : j ≠ es.length := fun heqj ↦ hcur_ne_nxt (hcurV.trans (heqj ▸ hj_eq))
        have hj_le : j < es.length := by omega
        by_cases hj_prev : j + 1 = es.length
        · have hadj_prev := hinv.edges_adj j hj_le
          have hcv_j1 : vs[j + 1]'(by omega) = cv := by rw [hcurV]; congr 1
          change g.eEnds[es[j]'hj_le]'_ = (vs[j]'hj_lt, some (vs[j + 1]'(by omega))) ∨
            g.eEnds[es[j]'hj_le]'_ = (vs[j + 1]'(by omega), some (vs[j]'hj_lt)) at hadj_prev
          rw [hj_eq, hcv_j1] at hadj_prev
          have heq_e := hg.unique_edge ce hinv.curE_lt (es[j]'hj_le)
            (hinv.edges_lt _ (List.getElem_mem hj_le)) cv nxtV hcur_ne_nxt hce_pair hadj_prev.symm
          have hsub : es[es.length - 1]'(by omega) = es[j]'hj_le := by congr 1; omega
          exact hinv.curE_ne_last (Nat.zero_lt_of_lt hj_le) (heq_e.trans hsub.symm)
        · obtain ⟨w, hw_supp⟩ := build_walk_from_list hvlen hinv.verts_nodup
            hinv.edges_lt hinv.edges_adj (i := j) (j := es.length) (by omega) (by omega)
          have hadj_back : g.toSimpleGraph.Adj (vs[es.length]'(by omega)) (vs[j]'hj_lt) := by
            rw [← hcurV, hj_eq]; exact ⟨hcur_ne_nxt, ce, hinv.curE_lt, hce_pair⟩
          let cyc := w.concat hadj_back
          have hlen_w : w.length = es.length - j := by
            have := congrArg List.length hw_supp
            rw [SimpleGraph.Walk.length_support, List.length_take, List.length_drop] at this; omega
          have hnodup_vs : vs.Nodup := hinv.verts_nodup
          have hdrop_sub : ((vs.drop j).take (es.length - j + 1)).Nodup :=
            (hnodup_vs.sublist (List.drop_sublist j vs)).sublist (List.take_sublist _ _)
          have hsupp_nodup : cyc.support.tail.Nodup := by
            rw [SimpleGraph.Walk.support_concat,
              List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil w), hw_supp]
            have hhead_eq : (vs.drop j).take (es.length - j + 1) =
                vs[j]'hj_lt :: ((vs.drop j).take (es.length - j + 1)).tail := by
              cases h : (vs.drop j).take (es.length - j + 1) with
              | nil =>
                have h0 := congrArg List.length h
                simp only [List.length_take, List.length_drop, List.length_nil, hvlen] at h0
                omega
              | cons hd tl =>
                have h0 : ((vs.drop j).take (es.length - j + 1))[0]'(by rw [h]; simp) = hd := by
                  simp [h]
                simp only [List.getElem_take, List.getElem_drop, add_zero] at h0; rw [h0]; rfl
            rw [hhead_eq, List.nodup_cons] at hdrop_sub
            exact List.nodup_append.mpr ⟨hdrop_sub.2, List.nodup_singleton _,
              fun a ha b hb hab ↦ by
                rw [List.mem_singleton] at hb; subst hb; subst hab; exact hdrop_sub.1 ha⟩
          refine hg.acyclic _ ⟨⟨⟨?_⟩, ?_⟩, hsupp_nodup⟩
          · have hpath : w.IsPath := SimpleGraph.Walk.IsPath.mk' (hw_supp ▸ hdrop_sub)
            rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.nodup_append]
            refine ⟨hpath.isTrail.edges_nodup, List.nodup_singleton _, fun e₁ he₁ e₂ he₂ heq_e ↦ ?_⟩
            rw [List.mem_singleton] at he₂; subst he₂; subst heq_e
            obtain ⟨k', hk', hk'_eq⟩ := List.getElem_of_mem he₁
            have hk'_lt : k' < w.length := by simpa using hk'
            rw [SimpleGraph.Walk.getElem_edges hk'] at hk'_eq
            have hgv : ∀ t (ht : t ≤ es.length - j), w.getVert t = vs[j + t]'(by omega) := by
              intro t ht
              rw [SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)]
              simp [hw_supp, List.getElem_take, List.getElem_drop]
            rw [hgv k' (by omega), hgv (k' + 1) (by omega), Sym2.eq_iff] at hk'_eq
            rcases hk'_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              have := (List.Nodup.getElem_inj_iff hnodup_vs).mp h1 <;>
              have := (List.Nodup.getElem_inj_iff hnodup_vs).mp h2 <;> omega
          · intro hnil; have := congrArg SimpleGraph.Walk.length hnil; simp [cyc] at this
      have hfind : ∃ e', (g.vEdges[nxtV]'hnxt_lt).find? (fun e' ↦ !(e' == ce)) = some e' := by
        have hlen_v := hg.vEdges_len nxtV hnxt_lt
        have hnodup_v := hg.vEdges_nodup nxtV hnxt_lt
        have hex : ∃ e' ∈ g.vEdges[nxtV]'hnxt_lt, (!(e' == ce)) = true := by
          have h0 : 0 < (g.vEdges[nxtV]'hnxt_lt).length := by omega
          have h1 : 1 < (g.vEdges[nxtV]'hnxt_lt).length := by omega
          by_cases hne0 : (g.vEdges[nxtV]'hnxt_lt)[0]'h0 = ce
          · refine ⟨(g.vEdges[nxtV]'hnxt_lt)[1]'h1, List.getElem_mem h1, ?_⟩
            have hne01 : (g.vEdges[nxtV]'hnxt_lt)[1]'h1 ≠ (g.vEdges[nxtV]'hnxt_lt)[0]'h0 :=
              fun h ↦ by have := (List.Nodup.getElem_inj_iff hnodup_v).mp h; omega
            rw [hne0] at hne01; simp [beq_false_of_ne hne01]
          · exact ⟨(g.vEdges[nxtV]'hnxt_lt)[0]'h0, List.getElem_mem h0,
              by simp [beq_false_of_ne hne0]⟩
        obtain ⟨e', he'_mem, he'_p⟩ := hex
        cases hf : (g.vEdges[nxtV]'hnxt_lt).find? (fun e' ↦ !(e' == ce)) with
        | none => exact (List.find?_eq_none.mp hf e' he'_mem he'_p).elim
        | some r => exact ⟨r, rfl⟩
      obtain ⟨nxtE, hnxtE_find⟩ := hfind
      have hnxtE_mem : nxtE ∈ g.vEdges[nxtV]'hnxt_lt := List.mem_of_find?_eq_some hnxtE_find
      have hnxtE_ne : nxtE ≠ ce := fun h ↦ by
        have hp := List.find?_some hnxtE_find; subst h; simp at hp
      have hnxtE_eq : (((g.vEdges[nxtV]?).getD []).find? (fun e' ↦ !(e' == ce))).getD 0 = nxtE := by
        rw [List.getElem?_eq_getElem hnxt_lt]; simp [hnxtE_find]
      rw [hnxtE_eq]
      refine ⟨by simp [hvlen], ?_, ?_, ?_, ?_, ?_, ?_,
        hg.vEdges_lt nxtV hnxt_lt nxtE hnxtE_mem, hnxtE_mem, ?_, ?_, by simp,
        fun _ ↦ by simp [hinv.not_done_len rfl]⟩
      · exact List.nodup_append.mpr ⟨hinv.verts_nodup, List.nodup_singleton _,
          fun x hx y hy hxy ↦ by
            rw [List.mem_singleton] at hy; subst hy; subst hxy; exact hnxt_notMem hx⟩
      · intro x hx; rcases List.mem_append.mp hx with hx | hx
        · exact hinv.verts_lt x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hnxt_lt
      · change (vs ++ [nxtV])[0]'_ = v
        rw [List.getElem_append_left (show 0 < vs.length by omega)]; exact hinv.verts_head
      · change nxtV = (vs ++ [nxtV])[(es ++ [ce]).length]'_
        simp only [List.length_append, List.length_singleton]
        rw [List.getElem_append_right (by omega)]; simp [hvlen]
      · intro e he; rcases List.mem_append.mp he with he | he
        · exact hinv.edges_lt e he
        · rw [List.mem_singleton] at he; subst he; exact hinv.curE_lt
      · intro j hj; change j < (es ++ [ce]).length at hj
        simp only [List.length_append, List.length_singleton] at hj
        change g.eEnds[(es ++ [ce])[j]'_]'_ =
            ((vs ++ [nxtV])[j]'_, some ((vs ++ [nxtV])[j + 1]'_)) ∨
          g.eEnds[(es ++ [ce])[j]'_]'_ =
            ((vs ++ [nxtV])[j + 1]'_, some ((vs ++ [nxtV])[j]'_))
        by_cases hjo : j < es.length
        · simp only [List.getElem_append_left hjo,
            List.getElem_append_left (show j < vs.length by omega),
            List.getElem_append_left (show j + 1 < vs.length by omega)]
          exact hinv.edges_adj j hjo
        · obtain rfl : j = es.length := by omega
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
            List.getElem_append_left (show es.length < vs.length by omega)]
          rw [show (vs ++ [nxtV])[es.length + 1]'(by simp; omega) = nxtV by
            rw [List.getElem_append_right (by omega)]; simp [hvlen], ← hcurV]
          exact hce_pair
      · simp only [List.length_append, List.length_singleton, Nat.zero_lt_succ, ↓reduceDIte]
        by_cases hes : 0 < es.length
        · rw [List.getElem_append_left hes]
          have hf := hinv.first_edge; simp only [hes, ↓reduceDIte] at hf; exact hf
        · have he0 : es.length = 0 := by omega
          have hf := hinv.first_edge; simp only [hes, ↓reduceDIte] at hf
          rw [List.getElem_append_right (by omega)]; simp [he0, hf]
      · intro _; simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
        rw [List.getElem_append_right le_rfl]; simpa using hnxtE_ne

/-- Specification of `findVirtualWalk`: on any valid `Δ`-regular forest (`Δ ≥ 2`), starting at
vertex `v` along incident edge `e₀`, it returns a simple path `(verts, edges)` in `comp[v]`
ending at a virtual edge `e_end` incident to `verts[edges.length]`. -/
lemma findVirtualWalk_spec {Δ : ℕ} (hΔ : 2 ≤ Δ) {g : FinGraph} (hg : FinGraphValid Δ g)
    {v e₀ : ℕ} (hv : v < g.nextV) (he₀ : e₀ ∈ g.vEdges[v]) :
    let vs := (findVirtualWalk g v e₀).1
    let es := (findVirtualWalk g v e₀).2.1
    let eEnd := (findVirtualWalk g v e₀).2.2
    vs.length = es.length + 1 ∧ vs.Nodup ∧ (∀ x ∈ vs, x < g.nextV) ∧
    (∀ h0 : 0 < vs.length, vs[0]'h0 = v) ∧ (∀ e ∈ es, e < g.nextE) ∧
    (∀ j (hj : j < es.length) (hv1 : j < vs.length) (hv2 : j + 1 < vs.length)
      (he : es[j] < g.nextE),
      g.eEnds[es[j]]'he = (vs[j]'hv1, some (vs[j + 1]'hv2)) ∨
      g.eEnds[es[j]]'he = (vs[j + 1]'hv2, some (vs[j]'hv1))) ∧
    (∃ (heEnd : eEnd < g.nextE) (hlast : es.length < vs.length),
      g.eEnds[eEnd]'heEnd = (vs[es.length]'hlast, none)) ∧
    (if h : 0 < es.length then es[0]'h = e₀ else eEnd = e₀) ∧
    (∀ x ∈ vs, ∀ (hx : x < g.comp.length) (hv' : v < g.comp.length), g.comp[x] = g.comp[v]) := by
  have hinv : ∀ k, WalkInv g v e₀ k
      (Nat.rec (motive := fun _ ↦ WalkState)
        ⟨[v], [], v, e₀, false⟩ (fun _ st ↦ walkStep g st) k) := by
    intro k; induction k with
    | zero =>
      refine ⟨rfl, List.nodup_singleton v, fun x hx ↦ by
          have : x = v := List.mem_singleton.mp hx; subst this; exact hv,
        rfl, rfl, fun _ h ↦ (List.not_mem_nil h).elim, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim,
        hg.vEdges_lt v hv e₀ he₀, he₀, rfl, fun h ↦ (Nat.not_lt_zero _ h).elim,
        by simp, fun _ ↦ rfl⟩
    | succ k ih => exact walkStep_preserves hΔ hg ih
  dsimp only [findVirtualWalk]
  set st := Nat.rec (motive := fun _ ↦ WalkState)
    ⟨[v], [], v, e₀, false⟩ (fun _ st ↦ walkStep g st) g.nextV
  have hst : WalkInv g v e₀ g.nextV st := hinv g.nextV
  have hvlen : st.verts.length = st.edges.length + 1 := hst.verts_len
  have hdone : st.done = true := by
    by_contra hnd
    have hlen_vs : st.verts.length = g.nextV + 1 := by
      rw [hvlen, hst.not_done_len (Bool.eq_false_iff.mpr hnd)]
    have hsub : st.verts.toFinset ⊆ Finset.range g.nextV := fun x hx ↦
      Finset.mem_range.mpr (hst.verts_lt x (List.mem_toFinset.mp hx))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hst.verts_nodup, Finset.card_range, hlen_vs] at hcard; omega
  refine ⟨hvlen, hst.verts_nodup, hst.verts_lt, fun _ ↦ hst.verts_head, hst.edges_lt,
    fun j hj _ _ _ ↦ hst.edges_adj j hj,
    ⟨hst.curE_lt, by omega, hst.curV_eq ▸ hst.done_spec hdone⟩, hst.first_edge, ?_⟩
  intro x hx hx' hv'
  obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨w, _⟩ := build_walk_from_list hvlen hst.verts_nodup hst.edges_lt
    hst.edges_adj (i := 0) (j := j) (Nat.zero_le j) hj_lt
  have hv0 : st.verts[0]'(by omega) = v := hst.verts_head
  have hwalk := hg.comp_eq_of_walk w (by rw [hv0]; exact hv') hx'
  simpa only [hv0] using hwalk.symm

/-- Every nonempty valid `Δ`-regular forest (`Δ ≥ 2`) has at least one virtual edge. -/
lemma exists_virtual_edge {Δ : ℕ} (hΔ : 2 ≤ Δ) {g : FinGraph} (hg : FinGraphValid Δ g)
    (hne : 0 < g.nextV) : ∃ (e : ℕ) (he : e < g.nextE), g.eEnds[e].2 = none := by
  have hlen : 0 < g.vEdges[0].length := by rw [hg.vEdges_len 0 hne]; omega
  obtain ⟨heEnd, _, hEnd⟩ :=
    (findVirtualWalk_spec hΔ hg hne (List.getElem_mem hlen)).2.2.2.2.2.2.1
  exact ⟨(findVirtualWalk g 0 (g.vEdges[0][0]'hlen)).2.2, heEnd, by simp [hEnd]⟩

/-! ### Uninteresting Stage Operation (`uninterestingGraph`) -/

/-- Uninteresting stage update: attach one new vertex to every currently virtual edge. -/
def uninterestingGraph (Δ : ℕ) (g : FinGraph) : FinGraph :=
  let virts := (List.range g.nextE).filter fun e ↦
    Option.casesOn (motive := fun _ ↦ Bool) (g.eEnds[e]?) false (fun ep ↦ !(ep.2.isSome))
  virts.foldl (fun acc e ↦ addLeaf Δ acc e) g

lemma primrec_uninterestingGraph (Δ : ℕ) : Primrec (uninterestingGraph Δ) := by
  have hpred : Primrec₂ (fun (g : FinGraph) (e : ℕ) ↦
      Option.casesOn (motive := fun _ ↦ Bool) (g.eEnds[e]?) false (fun ep ↦ !(ep.2.isSome))) :=
    Primrec.option_casesOn
      (Primrec.list_getElem?.comp (primrec_finGraph_eEnds.comp Primrec.fst) Primrec.snd)
      (Primrec.const false)
      (Primrec.not.comp (Primrec.option_isSome.comp (Primrec.snd.comp Primrec.snd))).to₂
  have hvirts := hc_primrec_list_filter (Primrec.list_range.comp primrec_finGraph_nextE) hpred
  exact Primrec.list_foldl hvirts Primrec.id
    ((primrec_addLeaf Δ).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private lemma foldl_addLeaf_spec {Δ : ℕ} (hΔ : 2 ≤ Δ) (es : List ℕ) (hnodup : es.Nodup) :
    ∀ g : FinGraph, FinGraphValid Δ g →
      (∀ e ∈ es, ∃ he : e < g.nextE, g.eEnds[e].2 = none) →
      let g' := es.foldl (fun acc e ↦ addLeaf Δ acc e) g
      FinGraphValid Δ g' ∧ FinGraphExt g g' ∧
      g'.nextV = g.nextV + es.length ∧ g'.nextE = g.nextE + es.length * (Δ - 1) ∧
      (∀ e ∈ es, ∀ (he : e < g'.nextE), (g'.eEnds[e]).2.isSome) ∧
      (∀ x (hx : x < g.comp.length) (hx' : x < g'.comp.length), g'.comp[x]'hx' = g.comp[x]) := by
  induction es with
  | nil =>
    intro g hg _
    exact ⟨hg, FinGraphExt.refl g, by simp, by simp,
      fun _ h ↦ (List.not_mem_nil h).elim, fun _ _ _ ↦ rfl⟩
  | cons e rest ih =>
    intro g hg hvirts; rw [List.nodup_cons] at hnodup
    obtain ⟨he_lt, he_none⟩ := hvirts e (List.mem_cons_self ..)
    have hvirt_e : g.eEnds[e] = (g.eEnds[e].1, none) := Prod.ext rfl he_none
    have hg₁_val := addLeaf_valid hΔ hg he_lt hvirt_e
    have hg₁_ext := addLeaf_ext (Δ := Δ) he_lt hvirt_e
    have hg₁_v := addLeaf_nextV (Δ := Δ) he_lt hvirt_e
    have hg₁_e := addLeaf_nextE (Δ := Δ) he_lt hvirt_e
    have hrest : ∀ e' ∈ rest, ∃ he' : e' < (addLeaf Δ g e).nextE,
        (addLeaf Δ g e).eEnds[e'].2 = none := by
      intro e' he'
      obtain ⟨he'_lt, he'_none⟩ := hvirts e' (List.mem_cons_of_mem _ he')
      have hne : e' ≠ e := fun h ↦ hnodup.1 (h ▸ he')
      exact ⟨by omega, by rw [addLeaf_eEnds_old he_lt hvirt_e he'_lt hne]; exact he'_none⟩
    obtain ⟨hval, hext, hv, he, hsome, hcomp⟩ := ih hnodup.2 (addLeaf Δ g e) hg₁_val hrest
    refine ⟨hval, hg₁_ext.trans hext,
      by simp only [List.foldl_cons, List.length_cons, hv, hg₁_v]; omega,
      by simp only [List.foldl_cons, List.length_cons, he, hg₁_e, Nat.succ_mul]; omega, ?_, ?_⟩
    · intro e' he' he'_lt
      simp only [List.foldl_cons] at he'_lt ⊢
      rcases List.mem_cons.mp he' with rfl | he'
      · have h1 := addLeaf_eEnds_self (Δ := Δ) he_lt hvirt_e (by omega)
        have h2 := hext.eEnds_snd_mono e' (by omega) g.nextV (by rw [h1])
        simp [h2]
      · exact hsome e' he' he'_lt
    · intro x hx hx'
      simp only [List.foldl_cons] at hx' ⊢
      have hx₁ : x < (addLeaf Δ g e).comp.length := by
        rw [hg₁_val.comp_len, hg₁_v]; rw [hg.comp_len] at hx; omega
      rw [hcomp x hx₁ hx', addLeaf_comp_old he_lt hvirt_e hx hx₁]

lemma uninterestingGraph_spec {Δ : ℕ} (hΔ : 2 ≤ Δ) {g : FinGraph} (hg : FinGraphValid Δ g)
    (hne : 0 < g.nextV) :
    let g' := uninterestingGraph Δ g
    FinGraphValid Δ g' ∧ FinGraphExt g g' ∧
    g.nextV + 1 ≤ g'.nextV ∧ g.nextE + 1 ≤ g'.nextE ∧
    (∀ e (_ : e < g.nextE) (he' : e < g'.nextE), (g'.eEnds[e]'he').2.isSome) ∧
    (∀ x (hx : x < g.comp.length) (hx' : x < g'.comp.length), g'.comp[x]'hx' = g.comp[x]) := by
  dsimp only [uninterestingGraph]
  set virts := (List.range g.nextE).filter fun e ↦
    Option.casesOn (motive := fun _ ↦ Bool) (g.eEnds[e]?) false (fun ep ↦ !(ep.2.isSome))
  have hvirts_spec : ∀ e ∈ virts, ∃ he : e < g.nextE, g.eEnds[e].2 = none := by
    intro e he; simp only [virts, List.mem_filter, List.mem_range] at he
    have he_lt : e < g.nextE := he.1
    refine ⟨he_lt, ?_⟩
    have h2 := he.2; rw [List.getElem?_eq_getElem he_lt] at h2
    cases hopt : (g.eEnds[e]'he_lt).2 with | none => rfl | some _ => simp [hopt] at h2
  obtain ⟨hval, hext, hv, he, hsome, hcomp⟩ :=
    foldl_addLeaf_spec hΔ virts (List.nodup_range.filter _) g hg hvirts_spec
  obtain ⟨e₀, he₀, he₀_none⟩ := exists_virtual_edge hΔ hg hne
  have hmem_virts : ∀ e (he_lt : e < g.nextE), g.eEnds[e].2 = none → e ∈ virts := by
    intro e he_lt h2
    simp only [virts, List.mem_filter, List.mem_range, List.getElem?_eq_getElem he_lt]
    exact ⟨he_lt, by simp [h2]⟩
  have hvirts_pos : 1 ≤ virts.length := List.length_pos_of_mem (hmem_virts e₀ he₀ he₀_none)
  have hmul_pos : 1 ≤ virts.length * (Δ - 1) :=
    calc 1 = 1 * 1 := rfl
      _ ≤ virts.length * (Δ - 1) := Nat.mul_le_mul hvirts_pos (by omega)
  refine ⟨hval, hext, by omega, by omega, ?_, hcomp⟩
  intro e he_lt he'
  cases h2 : g.eEnds[e].2 with
  | none => exact hsome e (hmem_virts e he_lt h2) he'
  | some w => rw [hext.eEnds_snd_mono e he_lt w h2]; rfl

end Papers.arxiv_2208_06689
