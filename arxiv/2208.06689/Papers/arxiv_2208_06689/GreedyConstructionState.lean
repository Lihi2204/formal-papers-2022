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
# Staged State Machine for the Non-Greedy Computable Forest Construction

This module implements the primitive-recursive staged state machine underlying the contrapositive
direction of Theorem `thm:ciffgreedy` in Felix Weilacher's *Computable vs Descriptive Combinatorics
of Local Problems on Trees* (`arXiv:2208.06689`), proving primitive recursiveness, graph
regularity/acyclicity invariants, component-disjointness invariants, slice-growth bounds, and the
frozen-slice lemma under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_06689

open Set

/-! ### Primitive-Recursive Combinators and Subset Coding -/

private lemma primrec_option_casesOn' {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → Option β} {g : α → σ} {h : α → β → σ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec (fun p : α × β ↦ h p.1 p.2)) :
    Primrec (fun a ↦ Option.casesOn (motive := fun _ ↦ σ) (f a) (g a) (h a)) :=
  Primrec.option_casesOn hf hg (Primrec.to₂ hh)

private lemma primrec_list_foldl' {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec (fun p : α × σ × β ↦ h p.1 p.2)) :
    Primrec (fun a ↦ (f a).foldl (fun s b ↦ h a (s, b)) (g a)) :=
  Primrec.list_foldl hf hg (Primrec.to₂ hh)

private lemma primrec_option_isSome {α : Type*} [Primcodable α] :
    Primrec (Option.isSome : Option α → Bool) :=
  (primrec_option_casesOn' Primrec.id (Primrec.const false)
    (h := fun _ _ ↦ true) (Primrec.const true)).of_eq fun o ↦ by cases o <;> rfl

private lemma primrec_option_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} {d : α → β} (hf : Primrec f) (hd : Primrec d) :
    Primrec (fun a ↦ (f a).getD (d a)) :=
  (primrec_option_casesOn' hf hd Primrec.snd).of_eq fun a ↦ by cases f a <;> rfl

private lemma primrec_option_map {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → Option β} {g : α → β → γ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a ↦ (f a).map (g a)) :=
  (primrec_option_casesOn' hf (Primrec.const none) (Primrec.option_some.comp hg)).of_eq fun a ↦ by
    cases f a <;> rfl

private lemma primrec_ite_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Bool} {f g : α → β} (hp : Primrec p) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a ↦ if p a then f a else g a) :=
  (Primrec.cond hp hf hg).of_eq fun a ↦ by cases p a <;> rfl

private lemma primrec_bool_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a ↦ f a && g a) :=
  (Primrec.cond hf hg (Primrec.const false)).of_eq fun a ↦ by cases f a <;> rfl

private lemma primrec_bool_not {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : Primrec f) : Primrec (fun a ↦ !(f a)) :=
  (Primrec.cond hf (Primrec.const false) (Primrec.const true)).of_eq fun a ↦ by cases f a <;> rfl

private lemma primrec_beq {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun x y : α ↦ decide (x = y)) :=
  Primrec.eq.decide

private lemma primrec_nat_beq : Primrec₂ (fun x y : ℕ ↦ x == y) :=
  (Primrec.eq (α := ℕ)).decide.of_eq fun a b ↦ by
    by_cases h : a = b <;> simp [h]

private lemma primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (f a).filter (p a)) := by
  have hfm : Primrec (fun a ↦ (f a).flatMap fun b ↦ if p a b then [b] else []) :=
    Primrec.list_flatMap hf
      (Primrec.to₂ (primrec_ite_bool hp (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
        (Primrec.const [])))
  refine hfm.of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons b l ih => cases h : p a b <;> simp [h, ih]

private lemma primrec_list_find? {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (f a).find? (p a)) := by
  have h := Primrec.list_head?.comp (primrec_list_filter hf hp)
  refine h.of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons b l ih => cases hpb : p a b <;> simp [hpb, ih]

private lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (f a).any (p a)) := by
  have h := primrec_option_isSome.comp (primrec_list_find? hf hp)
  refine h.of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons b l ih => cases hpb : p a b <;> simp [hpb, ih]

private lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (f a).all (p a)) := by
  have h := primrec_bool_not (primrec_list_any hf (Primrec.to₂ (primrec_bool_not hp)))
  refine h.of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons b l ih => cases hpb : p a b <;> simp [hpb, ih]

private lemma primrec_list_mem {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a ↦ decide (f a ∈ g a)) := by
  have h := primrec_list_any hg
    (Primrec.to₂ (primrec_beq.comp (hf.comp Primrec.fst) Primrec.snd))
  refine h.of_eq fun a ↦ ?_
  by_cases hm : f a ∈ g a
  · simp [hm]
  · simp only [hm, decide_false, List.any_eq_false, decide_eq_true_eq]
    intro x hx hfx
    exact hm (hfx ▸ hx)

/-- Any function `ℕ → β` into a `Primcodable` type that is constant from `M` onward is primitive
recursive. -/
theorem primrec_of_finite_support {β : Type*} [Primcodable β]
    (g : ℕ → β) (M : ℕ) (hconst : ∀ x, M ≤ x → g x = g M) : Primrec g := by
  induction M generalizing g with
  | zero =>
    exact (Primrec.const (g 0)).of_eq fun x ↦ (hconst x (Nat.zero_le x)).symm
  | succ M ih =>
    let g' : ℕ → β := fun x ↦ if M ≤ x then g (M + 1) else g x
    have hg' : Primrec g' := ih g' fun x hx ↦ by simp [g', hx]
    refine (primrec_ite_bool (primrec_beq.comp Primrec.id (Primrec.const M))
      (Primrec.const (g M)) hg').of_eq fun x ↦ ?_
    by_cases hx : x = M
    · simp [hx]
    · simp only [id_eq, hx, decide_false, Bool.false_eq_true, ↓reduceIte, g']
      by_cases hle : M ≤ x
      · simp only [hle, ↓reduceIte]
        exact (hconst x (by omega)).symm
      · simp [hle]

/-- Binary code of the intersection of a list `L : List ℕ` with `{0, ..., q - 1}`. -/
def subsetCode (q : ℕ) (L : List ℕ) : ℕ :=
  (List.range q).foldl (fun acc c ↦ acc * 2 + if decide (c ∈ L) then 1 else 0) 0

lemma subsetCode_def (q : ℕ) (L : List ℕ) :
    subsetCode q L =
      (List.range q).foldl (fun acc c ↦ acc * 2 + if decide (c ∈ L) then 1 else 0) 0 := by rfl

lemma primrec_subsetCode (q : ℕ) : Primrec (subsetCode q) := by
  have hstep : Primrec (fun p : List ℕ × ℕ × ℕ ↦
      p.2.1 * 2 + if decide (p.2.2 ∈ p.1) then 1 else 0) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2))
      (primrec_ite_bool
        (primrec_list_mem (Primrec.snd.comp Primrec.snd) Primrec.fst)
        (Primrec.const 1) (Primrec.const 0))
  exact primrec_list_foldl' (h := fun L q ↦ q.1 * 2 + if decide (q.2 ∈ L) then 1 else 0)
    (Primrec.const (List.range q)) (Primrec.const 0) hstep

private lemma foldl_base2_lt : ∀ (L : List ℕ) (acc : ℕ) (f : ℕ → ℕ),
    (∀ x ∈ L, f x < 2) →
    L.foldl (fun a c ↦ a * 2 + f c) acc < (acc + 1) * 2 ^ L.length
  | [], acc, _, _ => by simp
  | x :: L, acc, f, hf => by
    simp only [List.foldl_cons, List.length_cons]
    have hx : f x < 2 := hf x (by simp)
    have hL : ∀ y ∈ L, f y < 2 := fun y hy ↦ hf y (by simp [hy])
    have hlt := foldl_base2_lt L (acc * 2 + f x) f hL
    have hle : acc * 2 + f x + 1 ≤ (acc + 1) * 2 := by omega
    calc L.foldl (fun a c ↦ a * 2 + f c) (acc * 2 + f x)
        < (acc * 2 + f x + 1) * 2 ^ L.length := hlt
      _ ≤ (acc + 1) * 2 * 2 ^ L.length := Nat.mul_le_mul_right _ hle
      _ = (acc + 1) * 2 ^ (L.length + 1) := by rw [pow_succ']; ring

lemma subsetCode_lt (q : ℕ) (L : List ℕ) : subsetCode q L < 2 ^ q := by
  have h := foldl_base2_lt (List.range q) 0 (fun c ↦ if decide (c ∈ L) then 1 else 0) (by
    intro x _; split_ifs <;> omega)
  simpa [subsetCode] using h

private lemma foldl_base2_shift : ∀ (L : List ℕ) (acc : ℕ) (f : ℕ → ℕ),
    L.foldl (fun a c ↦ a * 2 + f c) acc =
      acc * 2 ^ L.length + L.foldl (fun a c ↦ a * 2 + f c) 0
  | [], acc, _ => by simp
  | x :: L, acc, f => by
    simp only [List.foldl_cons, List.length_cons, zero_mul, zero_add]
    rw [foldl_base2_shift L (acc * 2 + f x) f, foldl_base2_shift L (f x) f, pow_succ']
    ring

private lemma foldl_base2_inj : ∀ (L : List ℕ) (f g : ℕ → ℕ),
    (∀ x ∈ L, f x < 2) → (∀ x ∈ L, g x < 2) →
    L.foldl (fun a c ↦ a * 2 + f c) 0 = L.foldl (fun a c ↦ a * 2 + g c) 0 →
    ∀ x ∈ L, f x = g x
  | [], _, _, _, _, _, x, hx => by simp at hx
  | a :: L, f, g, hf, hg, heq, x, hx => by
    simp only [List.foldl_cons, zero_mul, zero_add] at heq
    rw [foldl_base2_shift L (f a) f, foldl_base2_shift L (g a) g] at heq
    have hL1 := foldl_base2_lt L 0 f (fun y hy ↦ hf y (by simp [hy]))
    have hL2 := foldl_base2_lt L 0 g (fun y hy ↦ hg y (by simp [hy]))
    simp only [zero_add, one_mul] at hL1 hL2
    have hpos : 0 < 2 ^ L.length := pow_pos (by omega) _
    have hfa : f a = g a := by
      have h1 : (f a * 2 ^ L.length + L.foldl (fun b c ↦ b * 2 + f c) 0) / 2 ^ L.length = f a := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hL1, zero_add]
      have h2 : (g a * 2 ^ L.length + L.foldl (fun b c ↦ b * 2 + g c) 0) / 2 ^ L.length = g a := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hL2, zero_add]
      rw [← h1, heq, h2]
    rw [hfa] at heq
    have htail : L.foldl (fun b c ↦ b * 2 + f c) 0 = L.foldl (fun b c ↦ b * 2 + g c) 0 := by omega
    rcases List.mem_cons.mp hx with rfl | hxL
    · exact hfa
    · exact foldl_base2_inj L f g (fun y hy ↦ hf y (by simp [hy]))
        (fun y hy ↦ hg y (by simp [hy])) htail x hxL

lemma subsetCode_eq_iff {q : ℕ} {L₁ L₂ : List ℕ} :
    subsetCode q L₁ = subsetCode q L₂ ↔ ∀ c < q, c ∈ L₁ ↔ c ∈ L₂ := by
  constructor
  · intro heq c hc
    have hbit := foldl_base2_inj (List.range q)
      (fun x ↦ if decide (x ∈ L₁) then 1 else 0)
      (fun x ↦ if decide (x ∈ L₂) then 1 else 0)
      (fun _ _ ↦ by split_ifs <;> omega) (fun _ _ ↦ by split_ifs <;> omega)
      heq c (List.mem_range.mpr hc)
    by_cases h1 : c ∈ L₁ <;> by_cases h2 : c ∈ L₂ <;> simp [h1, h2] at hbit ⊢
  · intro hiff
    simp only [subsetCode]
    have hcongr : ∀ (L : List ℕ) (acc : ℕ), (∀ c ∈ L, c < q) →
        L.foldl (fun a c ↦ a * 2 + if decide (c ∈ L₁) then 1 else 0) acc =
        L.foldl (fun a c ↦ a * 2 + if decide (c ∈ L₂) then 1 else 0) acc := by
      intro L
      induction L with
      | nil => intro acc _; rfl
      | cons c L ih =>
        intro acc hL
        simp only [List.foldl_cons]
        have hc : c ∈ L₁ ↔ c ∈ L₂ := hiff c (hL c (by simp))
        have hbit : (if decide (c ∈ L₁) then 1 else 0) = if decide (c ∈ L₂) then 1 else 0 := by
          simp [hc]
        rw [hbit]
        exact ih _ fun y hy ↦ hL y (by simp [hy])
    exact hcongr (List.range q) 0 (fun c hc ↦ List.mem_range.mp hc)

/-! ### Single-Edge Gluing Preserving Acyclicity and Component Separation -/

/-- Add a single undirected edge `{u, v}` to a simple graph on `ℕ`. -/
def addEdge (G : SimpleGraph ℕ) (u v : ℕ) : SimpleGraph ℕ :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

lemma addEdge_adj {G : SimpleGraph ℕ} {u v x y : ℕ} :
    (addEdge G u v).Adj x y ↔ G.Adj x y ∨ (x ≠ y ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) := by
  simp only [addEdge, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]
  tauto

lemma addEdge_le {G : SimpleGraph ℕ} {u v : ℕ} : G ≤ addEdge G u v := le_sup_left

private lemma walk_lift_of_not_mem_edges {G : SimpleGraph ℕ} {u v a b : ℕ}
    (w : (addEdge G u v).Walk a b) (hnot : s(u, v) ∉ w.edges) : G.Reachable a b := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hG : G.Adj x y := by
      rcases addEdge_adj.mp hxy with h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h
      · exact False.elim (hnot.1 rfl)
      · exact False.elim (hnot.1 Sym2.eq_swap)
    exact (SimpleGraph.Adj.reachable hG).trans (ih hnot.2)

private lemma addEdge_reachable_iff {G : SimpleGraph ℕ} {u v x y : ℕ} (huv : u ≠ v) :
    (addEdge G u v).Reachable x y ↔
      G.Reachable x y ∨ (G.Reachable x u ∧ G.Reachable v y) ∨
        (G.Reachable x v ∧ G.Reachable u y) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hab rest ih =>
      rcases addEdge_adj.mp hab with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ((SimpleGraph.Adj.reachable hG).trans h)
        · exact Or.inr (Or.inl ⟨(SimpleGraph.Adj.reachable hG).trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨(SimpleGraph.Adj.reachable hG).trans h1, h2⟩)
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
        · exact Or.inl h2
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h⟩)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
  · have hmono : ∀ {a b}, G.Reachable a b → (addEdge G u v).Reachable a b := by
      intro a b ⟨w⟩
      exact ⟨w.map (SimpleGraph.Hom.ofLE le_sup_left)⟩
    have hedge : (addEdge G u v).Adj u v := addEdge_adj.mpr (Or.inr ⟨huv, Or.inl ⟨rfl, rfl⟩⟩)
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hmono h
    · exact (hmono h1).trans ((SimpleGraph.Adj.reachable hedge).trans (hmono h2))
    · exact (hmono h1).trans ((SimpleGraph.Adj.reachable hedge.symm).trans (hmono h2))

private lemma addEdge_isAcyclic {G : SimpleGraph ℕ} (hacyc : G.IsAcyclic) {u v : ℕ}
    (hnot : ¬ G.Reachable u v) : (addEdge G u v).IsAcyclic := by
  intro a c hc
  by_cases hmem : s(u, v) ∈ c.edges
  · have hfirst : ∃ (x y : ℕ) (w : (addEdge G u v).Walk x x),
        w.IsCycle ∧ s(x, y) = s(u, v) ∧
        ∃ hxy : (addEdge G u v).Adj x y, ∃ rest : (addEdge G u v).Walk y x,
          w = SimpleGraph.Walk.cons hxy rest := by
      have hu_mem : u ∈ c.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges c hmem
      let w' := c.rotate u hu_mem
      have hw'_cyc : w'.IsCycle := hc.rotate hu_mem
      have hmem' : s(u, v) ∈ w'.edges :=
        ((SimpleGraph.Walk.rotate_edges c u hu_mem).perm.mem_iff).mpr hmem
      cases hw'eq : w' with
      | nil => exact False.elim (hw'_cyc.ne_nil hw'eq)
      | @cons _ b _ hub rest =>
        by_cases hbv : b = v
        · subst hbv
          exact ⟨u, b, w', hw'_cyc, rfl, hub, rest, hw'eq⟩
        · cases hrev : w'.reverse with
          | nil => exact False.elim (hw'_cyc.reverse.ne_nil hrev)
          | @cons _ d _ hud rest' =>
            by_cases hdv : d = v
            · subst hdv
              exact ⟨u, d, w'.reverse, hw'_cyc.reverse, rfl, hud, rest', hrev⟩
            · exfalso
              have hnodup : w'.support.tail.Nodup := hw'_cyc.support_nodup
              rw [hw'eq] at hmem' hnodup
              simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem'
              rcases hmem' with h1 | hrest_mem
              · rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
                · exact hbv rfl
                · exact hub.ne rfl
              · have hrev_eq : w'.reverse = rest.reverse.concat hub.symm := by
                  rw [hw'eq, SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.concat_eq_append]
                have hlast_edge : ∀ {x y : ℕ} (p : (addEdge G u v).Walk x y),
                    y = u → p.support.Nodup → s(u, v) ∈ p.edges →
                    ∃ hvu : (addEdge G u v).Adj v y, ∃ q : (addEdge G u v).Walk x v,
                      p = q.concat hvu := by
                  intro x y p
                  induction p with
                  | nil => intro _ _ hp_mem; simp at hp_mem
                  | @cons x' y' z' hxy q ih =>
                    intro hzu hp_nd hp_mem
                    subst hzu
                    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hp_mem
                    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hp_nd
                    rcases hp_mem with h1 | hq_mem
                    · have hne_xz : x' ≠ z' :=
                        fun h ↦ hp_nd.1 (h ▸ SimpleGraph.Walk.end_mem_support q)
                      rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact False.elim (hne_xz rfl)
                      · cases q with
                        | nil => exact ⟨hxy, SimpleGraph.Walk.nil, rfl⟩
                        | cons hyw q' =>
                          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hp_nd
                          exact False.elim (hp_nd.2.1 (SimpleGraph.Walk.end_mem_support q'))
                    · obtain ⟨hvu, q', rfl⟩ := ih rfl hp_nd.2 hq_mem
                      exact ⟨hvu, SimpleGraph.Walk.cons hxy q', rfl⟩
                obtain ⟨hvu, q, hrest_concat⟩ := hlast_edge rest rfl hnodup hrest_mem
                rw [hrest_concat, SimpleGraph.Walk.reverse_concat,
                  SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.cons_append] at hrev_eq
                rw [hrev] at hrev_eq
                have hd_eq : d = v := by
                  have h1 := congrArg (fun p : (addEdge G u v).Walk u u ↦ p.getVert 1) hrev_eq
                  simp only [SimpleGraph.Walk.getVert_cons_succ,
                    SimpleGraph.Walk.getVert_zero] at h1
                  exact h1
                exact hdv hd_eq
    obtain ⟨x, y, w, hw_cyc, hsym, hxy, rest, hw_eq⟩ := hfirst
    have hnot_rest : s(u, v) ∉ rest.edges := by
      have hnd := hw_cyc.edges_nodup
      rw [hw_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons, hsym] at hnd
      exact hnd.1
    have hreach : G.Reachable y x := walk_lift_of_not_mem_edges rest hnot_rest
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot hreach.symm
    · exact hnot hreach
  · have hlift : ∀ {x y : ℕ} (w : (addEdge G u v).Walk x y),
        s(u, v) ∉ w.edges → ∃ w' : G.Walk x y, w'.support = w.support ∧ w'.edges = w.edges := by
      intro x y w
      induction w with
      | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
      | @cons a b d hab rest ih =>
        intro hn
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hn
        have hG : G.Adj a b := by
          rcases addEdge_adj.mp hab with h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact h
          · exact False.elim (hn.1 rfl)
          · exact False.elim (hn.1 Sym2.eq_swap)
        obtain ⟨rest', hsupp, hedges⟩ := ih hn.2
        exact ⟨SimpleGraph.Walk.cons hG rest', by simp [hsupp], by simp [hedges]⟩
    obtain ⟨c', hsupp, hedges⟩ := hlift c hmem
    have hc' : c'.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [hedges]; exact hc.edges_nodup
      · intro hnil
        have hlen := congrArg List.length hsupp
        rw [hnil] at hlen
        have h3 := hc.three_le_length
        simp only [SimpleGraph.Walk.length_support, SimpleGraph.Walk.support_nil,
          List.length_singleton] at hlen
        omega
      · rw [hsupp]; exact hc.support_nodup
    exact hacyc c' hc'

private lemma addEdge_pairwise_not_reachable {G : SimpleGraph ℕ} {v u : ℕ} {rest : List ℕ}
    (hpw : (v :: u :: rest).Pairwise (fun a b ↦ ¬ G.Reachable a b)) :
    (v :: rest).Pairwise (fun a b ↦ ¬ (addEdge G v u).Reachable a b) := by
  have hvu_nr : ¬ G.Reachable v u := (List.pairwise_cons.mp hpw).1 u (by simp)
  have hvu_ne : v ≠ u := fun h ↦ hvu_nr (h ▸ SimpleGraph.Reachable.refl _)
  have hv_rest : ∀ r ∈ rest, ¬ G.Reachable v r :=
    fun r hr ↦ (List.pairwise_cons.mp hpw).1 r (by simp [hr])
  have hu_rest : ∀ r ∈ rest, ¬ G.Reachable u r :=
    fun r hr ↦ (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 r hr
  have hrest_pw : rest.Pairwise (fun a b ↦ ¬ G.Reachable a b) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2
  rw [List.pairwise_cons]
  refine ⟨fun r hr hreach ↦ ?_, ?_⟩
  · rcases (addEdge_reachable_iff hvu_ne).mp hreach with h | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hv_rest r hr h
    · exact hu_rest r hr h2
    · exact hv_rest r hr h2
  · refine hrest_pw.imp_of_mem fun {a b} ha hb hab hreach ↦ ?_
    rcases (addEdge_reachable_iff hvu_ne).mp hreach with h | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h
    · exact hv_rest a ha h1.symm
    · exact hu_rest a ha h1.symm

/-! ### State Machine Definitions and Primitive Recursiveness -/

/-- Per-slice bookkeeping data for Turing machine index `t`. -/
structure GCSliceData where
  /-- Accumulated list of forbidden virtual-edge colors `Σ'`. -/
  sPrime : List ℕ
  /-- Active star-center vertices `x_i` for the current stage. -/
  xs : List ℕ
  /-- Per-color pools of witness virtual half-edges `(y_i^α, e_i^α)`. -/
  ys : List (List (ℕ × ℕ))

/-- Global state of the staged construction. -/
structure GCState where
  /-- Incident edge list for each vertex created so far. -/
  vEdges : List (List ℕ)
  /-- First endpoint vertex of each edge created so far. -/
  eFirst : List ℕ
  /-- Second-endpoint attachments `(e, v)` turning virtual edges into true edges. -/
  eSecond : List (ℕ × ℕ)
  /-- Association list mapping slice index `t` to its current `GCSliceData`. -/
  slices : List (ℕ × GCSliceData)

private def gcSliceDataEquiv : GCSliceData ≃ List ℕ × List ℕ × List (List (ℕ × ℕ)) where
  toFun s := (s.sPrime, s.xs, s.ys)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private local instance instPrimcodableGCSliceData : Primcodable GCSliceData :=
  Primcodable.ofEquiv _ gcSliceDataEquiv

private def gcStateEquiv :
    GCState ≃ List (List ℕ) × List ℕ × List (ℕ × ℕ) × List (ℕ × GCSliceData) where
  toFun s := (s.vEdges, s.eFirst, s.eSecond, s.slices)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private local instance instPrimcodableGCState : Primcodable GCState :=
  Primcodable.ofEquiv _ gcStateEquiv

private lemma primrec_gcSliceData_mk :
    Primrec (fun p : List ℕ × List ℕ × List (List (ℕ × ℕ)) ↦ GCSliceData.mk p.1 p.2.1 p.2.2) :=
  Primrec.of_equiv_symm (e := gcSliceDataEquiv)

private lemma primrec_gcSliceData_sPrime : Primrec GCSliceData.sPrime :=
  Primrec.fst.comp (Primrec.of_equiv (e := gcSliceDataEquiv))

private lemma primrec_gcSliceData_xs : Primrec GCSliceData.xs :=
  (Primrec.fst.comp Primrec.snd).comp (Primrec.of_equiv (e := gcSliceDataEquiv))

private lemma primrec_gcSliceData_ys : Primrec GCSliceData.ys :=
  (Primrec.snd.comp Primrec.snd).comp (Primrec.of_equiv (e := gcSliceDataEquiv))

private lemma primrec_gcState_mk :
    Primrec (fun p : List (List ℕ) × List ℕ × List (ℕ × ℕ) × List (ℕ × GCSliceData) ↦
      GCState.mk p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  Primrec.of_equiv_symm (e := gcStateEquiv)

private lemma primrec_gcState_vEdges : Primrec GCState.vEdges :=
  Primrec.fst.comp (Primrec.of_equiv (e := gcStateEquiv))

private lemma primrec_gcState_eFirst : Primrec GCState.eFirst :=
  (Primrec.fst.comp Primrec.snd).comp (Primrec.of_equiv (e := gcStateEquiv))

private lemma primrec_gcState_eSecond : Primrec GCState.eSecond :=
  (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp (Primrec.of_equiv (e := gcStateEquiv))

private lemma primrec_gcState_slices : Primrec GCState.slices :=
  (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp (Primrec.of_equiv (e := gcStateEquiv))

/-- Boolean check whether edge `e` currently has no second endpoint in `st`. -/
def gcIsVirtual (st : GCState) (e : ℕ) : Bool :=
  !(st.eSecond.any fun p ↦ p.1 == e)

lemma gcIsVirtual_def (st : GCState) (e : ℕ) :
    gcIsVirtual st e = !(st.eSecond.any fun p ↦ p.1 == e) := by rfl

lemma gcIsVirtual_eq_true_iff (st : GCState) (e : ℕ) :
    gcIsVirtual st e = true ↔ ∀ v, (e, v) ∉ st.eSecond := by
  simp only [gcIsVirtual, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
  constructor
  · intro h v hv; exact h (e, v) hv rfl
  · intro h ⟨e', v⟩ hm heq; subst heq; exact h v hm

private lemma primrec_gcIsVirtual : Primrec₂ gcIsVirtual :=
  Primrec.to₂ (primrec_bool_not (primrec_list_any (primrec_gcState_eSecond.comp Primrec.fst)
    (Primrec.to₂ (primrec_nat_beq.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.fst)))))

/-- Look up the most recent `GCSliceData` for slice `t`. -/
def gcLookupSlice (st : GCState) (t : ℕ) : Option GCSliceData :=
  (st.slices.find? fun p ↦ p.1 == t).map Prod.snd

lemma gcLookupSlice_def (st : GCState) (t : ℕ) :
    gcLookupSlice st t = (st.slices.find? fun p ↦ p.1 == t).map Prod.snd := by rfl

lemma gcLookupSlice_cons (st : GCState) (t t' : ℕ) (sl : GCSliceData) :
    gcLookupSlice { st with slices := (t, sl) :: st.slices } t' =
      if t == t' then some sl else gcLookupSlice st t' := by
  simp only [gcLookupSlice, List.find?_cons]
  cases t == t' <;> rfl

private lemma primrec_gcLookupSlice : Primrec₂ gcLookupSlice :=
  Primrec.to₂ (primrec_option_map
    (primrec_list_find? (primrec_gcState_slices.comp Primrec.fst)
      (Primrec.to₂ (primrec_nat_beq.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst))))
    (Primrec.to₂ (Primrec.snd.comp Primrec.snd)))

/-- Add one new vertex attached to the existing virtual edges `gs` together with `Δ - gs.length`
fresh virtual edges. -/
def gcAddJoinedVertex (Δ : ℕ) (st : GCState) (gs : List ℕ) : GCState :=
  let v := st.vEdges.length
  let e0 := st.eFirst.length
  let m := Δ - gs.length
  let newVirt := (List.range m).map (e0 + ·)
  { vEdges := st.vEdges ++ [gs ++ newVirt]
    eFirst := st.eFirst ++ (List.range m).map fun _ ↦ v
    eSecond := (gs.map fun g ↦ (g, v)) ++ st.eSecond
    slices := st.slices }

private lemma primrec_gcAddJoinedVertex (Δ : ℕ) : Primrec₂ (gcAddJoinedVertex Δ) := by
  have hv : Primrec (fun p : GCState × List ℕ ↦ p.1.vEdges.length) :=
    Primrec.list_length.comp (primrec_gcState_vEdges.comp Primrec.fst)
  have he0 : Primrec (fun p : GCState × List ℕ ↦ p.1.eFirst.length) :=
    Primrec.list_length.comp (primrec_gcState_eFirst.comp Primrec.fst)
  have hm : Primrec (fun p : GCState × List ℕ ↦ Δ - p.2.length) :=
    Primrec.nat_sub.comp (Primrec.const Δ) (Primrec.list_length.comp Primrec.snd)
  have hnewVirt : Primrec (fun p : GCState × List ℕ ↦
      (List.range (Δ - p.2.length)).map (p.1.eFirst.length + ·)) :=
    Primrec.list_map (Primrec.list_range.comp hm)
      (Primrec.to₂ (Primrec.nat_add.comp (he0.comp Primrec.fst) Primrec.snd))
  have hvEdges' : Primrec (fun p : GCState × List ℕ ↦
      p.1.vEdges ++ [p.2 ++ (List.range (Δ - p.2.length)).map (p.1.eFirst.length + ·)]) :=
    Primrec.list_concat.comp (primrec_gcState_vEdges.comp Primrec.fst)
      (Primrec.list_append.comp Primrec.snd hnewVirt)
  have heFirst' : Primrec (fun p : GCState × List ℕ ↦
      p.1.eFirst ++ (List.range (Δ - p.2.length)).map fun _ ↦ p.1.vEdges.length) :=
    Primrec.list_append.comp (primrec_gcState_eFirst.comp Primrec.fst)
      (Primrec.list_map (Primrec.list_range.comp hm) (Primrec.to₂ (hv.comp Primrec.fst)))
  have heSecond' : Primrec (fun p : GCState × List ℕ ↦
      (p.2.map fun g ↦ (g, p.1.vEdges.length)) ++ p.1.eSecond) :=
    Primrec.list_append.comp
      (Primrec.list_map Primrec.snd (Primrec.to₂ (Primrec.pair Primrec.snd (hv.comp Primrec.fst))))
      (primrec_gcState_eSecond.comp Primrec.fst)
  have hslices' : Primrec (fun p : GCState × List ℕ ↦ p.1.slices) :=
    primrec_gcState_slices.comp Primrec.fst
  exact Primrec.to₂ (primrec_gcState_mk.comp
    (hvEdges'.pair (heFirst'.pair (heSecond'.pair hslices'))))

lemma gcAddJoinedVertex_def (Δ : ℕ) (st : GCState) (gs : List ℕ) :
    gcAddJoinedVertex Δ st gs =
      { vEdges := st.vEdges ++ [gs ++ (List.range (Δ - gs.length)).map (st.eFirst.length + ·)]
        eFirst := st.eFirst ++ (List.range (Δ - gs.length)).map fun _ ↦ st.vEdges.length
        eSecond := (gs.map fun g ↦ (g, st.vEdges.length)) ++ st.eSecond
        slices := st.slices } := by rfl

/-- Iteratively add one new vertex per edge-list in `gss`. -/
def gcAddJoinedVertices (Δ : ℕ) (st : GCState) (gss : List (List ℕ)) : GCState :=
  gss.foldl (gcAddJoinedVertex Δ) st

lemma gcAddJoinedVertices_def (Δ : ℕ) (st : GCState) (gss : List (List ℕ)) :
    gcAddJoinedVertices Δ st gss = gss.foldl (gcAddJoinedVertex Δ) st := by rfl

lemma gcAddJoinedVertices_nil (Δ : ℕ) (st : GCState) :
    gcAddJoinedVertices Δ st [] = st := by rfl

lemma gcAddJoinedVertices_cons (Δ : ℕ) (st : GCState) (gs : List ℕ) (gss : List (List ℕ)) :
    gcAddJoinedVertices Δ st (gs :: gss) =
      gcAddJoinedVertices Δ (gcAddJoinedVertex Δ st gs) gss := by rfl

private lemma primrec_gcAddJoinedVertices (Δ : ℕ) : Primrec₂ (gcAddJoinedVertices Δ) :=
  Primrec.to₂ (primrec_list_foldl' (h := fun (_ : GCState × List (List ℕ)) q ↦
      gcAddJoinedVertex Δ q.1 q.2) Primrec.snd Primrec.fst
    ((primrec_gcAddJoinedVertex Δ).comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)))

/-- Search vertex `x`'s incident edges for a currently virtual edge `f` where `evaln m` of code `t`
on `(x, f)` returns a color `c < q` outside `sPrime`. -/
def gcFindFreshVirt (q : ℕ) (st : GCState) (t m : ℕ) (sPrime : List ℕ) (x : ℕ) :
    Option (ℕ × ℕ) :=
  let es := (st.vEdges[x]?).getD []
  let pred : ℕ → Bool := fun f ↦
    gcIsVirtual st f &&
    match (Denumerable.ofNat Nat.Partrec.Code t).evaln m (Nat.pair x f) with
    | none => false
    | some c => decide (c < q) && !(decide (c ∈ sPrime))
  match es.find? pred with
  | none => none
  | some f =>
    match (Denumerable.ofNat Nat.Partrec.Code t).evaln m (Nat.pair x f) with
    | none => none
    | some c => some (f, c)

lemma gcFindFreshVirt_eq_some_iff {q : ℕ} {st : GCState} {t m : ℕ} {sPrime : List ℕ} {x f c : ℕ} :
    gcFindFreshVirt q st t m sPrime x = some (f, c) →
      f ∈ (st.vEdges[x]?).getD [] ∧
      gcIsVirtual st f = true ∧
      (Denumerable.ofNat Nat.Partrec.Code t).evaln m (Nat.pair x f) = some c ∧
      c < q ∧ c ∉ sPrime := by
  intro h
  unfold gcFindFreshVirt at h
  dsimp only at h
  cases hfind : ((st.vEdges[x]?).getD []).find? _ with
  | none =>
    rw [hfind] at h
    simp at h
  | some f' =>
    rw [hfind] at h
    dsimp only at h
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true] at hpred
    cases heval : (Denumerable.ofNat Nat.Partrec.Code t).evaln m (Nat.pair x f') with
    | none =>
      rw [heval] at h
      simp at h
    | some c' =>
      rw [heval] at h hpred
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at hpred
      exact ⟨hmem, hpred.1, heval, hpred.2.1, hpred.2.2⟩

lemma gcFindFreshVirt_isSome_of_exists {q : ℕ} {st : GCState} {t m : ℕ} {sPrime : List ℕ}
    {x f c : ℕ} (hf : f ∈ (st.vEdges[x]?).getD []) (hvirt : gcIsVirtual st f = true)
    (heval : (Denumerable.ofNat Nat.Partrec.Code t).evaln m (Nat.pair x f) = some c)
    (hcq : c < q) (hcn : c ∉ sPrime) :
    (gcFindFreshVirt q st t m sPrime x).isSome = true := by
  unfold gcFindFreshVirt
  dsimp only
  have hex : ∃ f' ∈ (st.vEdges[x]?).getD [],
      (gcIsVirtual st f' &&
        match (Denumerable.ofNat Nat.Partrec.Code t).evaln m (Nat.pair x f') with
        | none => false
        | some c' => decide (c' < q) && !(decide (c' ∈ sPrime))) = true :=
    ⟨f, hf, by simp [hvirt, heval, hcq, hcn]⟩
  obtain ⟨f', hf'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  rw [hf']
  dsimp only
  have hpred := List.find?_some hf'
  simp only [Bool.and_eq_true] at hpred
  cases hev : (Denumerable.ofNat Nat.Partrec.Code t).evaln m (Nat.pair x f') with
  | none =>
    rw [hev] at hpred
    exact Bool.noConfusion hpred.2
  | some c' =>
    rfl

private def gcEval (t m x f : ℕ) : Option ℕ :=
  (Denumerable.ofNat Nat.Partrec.Code t).evaln m (Nat.pair x f)

private lemma primrec_gcEval :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ gcEval p.1.1 p.1.2 p.2.1 p.2.2) :=
  Nat.Partrec.Code.primrec_evaln.comp
    ((Primrec.pair (Primrec.snd.comp Primrec.fst)
      ((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.fst))).pair
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

private def gcFreshEdgePred (q : ℕ) (p : ((GCState × ℕ × ℕ) × List ℕ) × ℕ) (f : ℕ) : Bool :=
  gcIsVirtual p.1.1.1 f &&
    Option.casesOn (motive := fun _ ↦ Bool) (gcEval p.1.1.2.1 p.1.1.2.2 p.2 f) false
      (fun c ↦ decide (c < q) && !(decide (c ∈ p.1.2)))

private lemma primrec_gcFreshEdgePred (q : ℕ) : Primrec₂ (gcFreshEdgePred q) := by
  let A := ((GCState × ℕ × ℕ) × List ℕ) × ℕ
  have hst : Primrec (fun p : A ↦ p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ht : Primrec (fun p : A ↦ p.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hm : Primrec (fun p : A ↦ p.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hsP : Primrec (fun p : A ↦ p.1.2) := Primrec.snd.comp Primrec.fst
  have hx : Primrec (fun p : A ↦ p.2) := Primrec.snd
  have heval : Primrec (fun r : A × ℕ ↦ gcEval r.1.1.1.2.1 r.1.1.1.2.2 r.1.2 r.2) :=
    (primrec_gcEval.comp
      (((ht.comp Primrec.fst).pair (hm.comp Primrec.fst)).pair
        ((hx.comp Primrec.fst).pair Primrec.snd))).of_eq fun _ ↦ rfl
  have hcheck : Primrec (fun z : (A × ℕ) × ℕ ↦
      decide (z.2 < q) && !(decide (z.2 ∈ z.1.1.1.2))) :=
    (primrec_bool_and
      (Primrec.nat_lt.decide.comp Primrec.snd (Primrec.const q))
      (primrec_bool_not (primrec_list_mem Primrec.snd
        (hsP.comp (Primrec.fst.comp Primrec.fst))))).of_eq fun _ ↦ rfl
  have hopt : Primrec (fun r : A × ℕ ↦
      Option.casesOn (motive := fun _ ↦ Bool) (gcEval r.1.1.1.2.1 r.1.1.1.2.2 r.1.2 r.2)
        false (fun c ↦ decide (c < q) && !(decide (c ∈ r.1.1.2)))) :=
    primrec_option_casesOn' heval (Primrec.const false) hcheck
  have hcomb : Primrec (fun r : A × ℕ ↦ gcFreshEdgePred q r.1 r.2) :=
    (primrec_bool_and (primrec_gcIsVirtual.comp (hst.comp Primrec.fst) Primrec.snd) hopt).of_eq
      fun _ ↦ rfl
  exact Primrec.to₂ hcomb

private def gcFindFreshVirtBranch (p : ((GCState × ℕ × ℕ) × List ℕ) × ℕ) (f : ℕ) :
    Option (ℕ × ℕ) :=
  Option.casesOn (motive := fun _ ↦ Option (ℕ × ℕ))
    (gcEval p.1.1.2.1 p.1.1.2.2 p.2 f) none fun c ↦ some (f, c)

private def gcFindFreshVirtAux (q : ℕ) (p : ((GCState × ℕ × ℕ) × List ℕ) × ℕ) : Option (ℕ × ℕ) :=
  Option.casesOn (motive := fun _ ↦ Option (ℕ × ℕ))
    (((p.1.1.1.vEdges[p.2]?).getD []).find? (gcFreshEdgePred q p)) none
    (gcFindFreshVirtBranch p)

private lemma gcFindFreshVirtAux_eq (q : ℕ) (p : ((GCState × ℕ × ℕ) × List ℕ) × ℕ) :
    gcFindFreshVirtAux q p = gcFindFreshVirt q p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2 := by
  have hpred_eq : gcFreshEdgePred q p = fun f ↦
      gcIsVirtual p.1.1.1 f &&
      match (Denumerable.ofNat Nat.Partrec.Code p.1.1.2.1).evaln p.1.1.2.2 (Nat.pair p.2 f) with
      | none => false
      | some c => decide (c < q) && !(decide (c ∈ p.1.2)) := by
    funext f
    unfold gcFreshEdgePred gcEval
    cases (Denumerable.ofNat Nat.Partrec.Code p.1.1.2.1).evaln p.1.1.2.2 (Nat.pair p.2 f) <;> rfl
  unfold gcFindFreshVirtAux gcFindFreshVirtBranch gcFindFreshVirt
  dsimp only
  rw [hpred_eq]
  cases ((p.1.1.1.vEdges[p.2]?).getD []).find? _ with
  | none => rfl
  | some f =>
    dsimp only [gcEval]
    cases (Denumerable.ofNat Nat.Partrec.Code p.1.1.2.1).evaln p.1.1.2.2 (Nat.pair p.2 f) <;> rfl

private lemma primrec_gcFindFreshVirt (q : ℕ) :
    Primrec (fun p : ((GCState × ℕ × ℕ) × List ℕ) × ℕ ↦
      gcFindFreshVirt q p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) := by
  let A := ((GCState × ℕ × ℕ) × List ℕ) × ℕ
  have hst : Primrec (fun p : A ↦ p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ht : Primrec (fun p : A ↦ p.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hm : Primrec (fun p : A ↦ p.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hx : Primrec (fun p : A ↦ p.2) := Primrec.snd
  have hes : Primrec (fun p : A ↦ (p.1.1.1.vEdges[p.2]?).getD []) :=
    (primrec_option_getD (Primrec.list_getElem?.comp (primrec_gcState_vEdges.comp hst) hx)
      (Primrec.const [])).of_eq fun _ ↦ rfl
  have hfind : Primrec (fun p : A ↦ ((p.1.1.1.vEdges[p.2]?).getD []).find? (gcFreshEdgePred q p)) :=
    primrec_list_find? hes (primrec_gcFreshEdgePred q)
  have heval : Primrec (fun r : A × ℕ ↦ gcEval r.1.1.1.2.1 r.1.1.1.2.2 r.1.2 r.2) :=
    (primrec_gcEval.comp
      (((ht.comp Primrec.fst).pair (hm.comp Primrec.fst)).pair
        ((hx.comp Primrec.fst).pair Primrec.snd))).of_eq fun _ ↦ rfl
  have hinner : Primrec (fun r : A × ℕ ↦ gcFindFreshVirtBranch r.1 r.2) :=
    (primrec_option_casesOn' (h := fun (r : A × ℕ) (c : ℕ) ↦ some (r.2, c))
      heval (Primrec.const none)
      (Primrec.option_some.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).of_eq
      fun _ ↦ rfl
  have houter : Primrec (gcFindFreshVirtAux q) :=
    (primrec_option_casesOn' (h := gcFindFreshVirtBranch)
      hfind (Primrec.const (none : Option (ℕ × ℕ))) hinner).of_eq fun _ ↦ rfl
  exact houter.of_eq (gcFindFreshVirtAux_eq q)

/-- Trigger predicate for the interesting case at `(t, m + 1)`: every active vertex `x ∈ sl.xs` has
a currently virtual edge with an `evaln m` color `< q` outside `sl.sPrime`. -/
def gcInterestingTrigger (q : ℕ) (st : GCState) (t m : ℕ) (sl : GCSliceData) : Bool :=
  sl.xs.all fun x ↦ (gcFindFreshVirt q st t m sl.sPrime x).isSome

lemma gcInterestingTrigger_def (q : ℕ) (st : GCState) (t m : ℕ) (sl : GCSliceData) :
    gcInterestingTrigger q st t m sl =
      sl.xs.all fun x ↦ (gcFindFreshVirt q st t m sl.sPrime x).isSome := by rfl

private lemma primrec_gcInterestingTrigger (q : ℕ) :
    Primrec (fun p : (GCState × ℕ × ℕ) × GCSliceData ↦
      gcInterestingTrigger q p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  primrec_list_all (primrec_gcSliceData_xs.comp Primrec.snd)
    (Primrec.to₂ (primrec_option_isSome.comp ((primrec_gcFindFreshVirt q).comp
      (Primrec.pair
        (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (primrec_gcSliceData_sPrime.comp (Primrec.snd.comp Primrec.fst)))
        Primrec.snd))))

/-- Triples `(x, f, c)` of fresh virtual edge and color for each active vertex `x ∈ sl.xs`. -/
def gcXTriples (q : ℕ) (p : (GCState × ℕ × ℕ) × GCSliceData) : List (ℕ × ℕ × ℕ) :=
  p.2.xs.map fun x ↦
    let r := (gcFindFreshVirt q p.1.1 p.1.2.1 p.1.2.2 p.2.sPrime x).getD (0, 0)
    (x, r.1, r.2)

lemma gcXTriples_def (q : ℕ) (p : (GCState × ℕ × ℕ) × GCSliceData) :
    gcXTriples q p = p.2.xs.map fun x ↦
      let r := (gcFindFreshVirt q p.1.1 p.1.2.1 p.1.2.2 p.2.sPrime x).getD (0, 0)
      (x, r.1, r.2) := by rfl

private lemma primrec_gcXTriples (q : ℕ) : Primrec (gcXTriples q) :=
  Primrec.list_map (primrec_gcSliceData_xs.comp Primrec.snd)
    (Primrec.to₂ (Primrec.pair Primrec.snd
      (primrec_option_getD
        ((primrec_gcFindFreshVirt q).comp
          (Primrec.pair
            (Primrec.pair (Primrec.fst.comp Primrec.fst)
              (primrec_gcSliceData_sPrime.comp (Primrec.snd.comp Primrec.fst)))
            Primrec.snd))
        (Primrec.const (0, 0)))))

/-- Active `(x, f)` pairs whose fresh virtual edge received color `c`. -/
def gcBucket (q : ℕ) (p : (GCState × ℕ × ℕ) × GCSliceData) (c : ℕ) : List (ℕ × ℕ) :=
  ((gcXTriples q p).filter fun r ↦ r.2.2 == c).map fun r ↦ (r.1, r.2.1)

lemma gcBucket_def (q : ℕ) (p : (GCState × ℕ × ℕ) × GCSliceData) (c : ℕ) :
    gcBucket q p c = ((gcXTriples q p).filter fun r ↦ r.2.2 == c).map fun r ↦ (r.1, r.2.1) := by rfl

private lemma primrec_gcBucket (q : ℕ) : Primrec₂ (gcBucket q) :=
  Primrec.to₂ (Primrec.list_map
    (primrec_list_filter ((primrec_gcXTriples q).comp Primrec.fst)
      (Primrec.to₂ (primrec_nat_beq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))))
    (Primrec.to₂ (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))

/-- Most frequent fresh color `< q` among the active vertices of a slice. -/
def gcBestColor (q : ℕ) (p : (GCState × ℕ × ℕ) × GCSliceData) : ℕ :=
  (List.range q).foldl
    (fun best c ↦ if (gcBucket q p best).length < (gcBucket q p c).length then c else best) 0

lemma gcBestColor_def (q : ℕ) (p : (GCState × ℕ × ℕ) × GCSliceData) :
    gcBestColor q p = (List.range q).foldl
      (fun best c ↦ if (gcBucket q p best).length < (gcBucket q p c).length then c else best)
      0 := by
  rfl

private lemma primrec_gcBestColor (q : ℕ) : Primrec (gcBestColor q) := by
  have hstep : Primrec (fun r : ((GCState × ℕ × ℕ) × GCSliceData) × ℕ × ℕ ↦
      if (gcBucket q r.1 r.2.1).length < (gcBucket q r.1 r.2.2).length then r.2.2 else r.2.1) :=
    (primrec_ite_bool
      (Primrec.nat_lt.decide.comp
        (Primrec.list_length.comp ((primrec_gcBucket q).comp Primrec.fst
          (Primrec.fst.comp Primrec.snd)))
        (Primrec.list_length.comp ((primrec_gcBucket q).comp Primrec.fst
          (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd)).of_eq fun r ↦ by simp
  exact primrec_list_foldl'
    (h := fun p r ↦ if (gcBucket q p r.1).length < (gcBucket q p r.2).length then r.2 else r.1)
    (Primrec.const (List.range q)) (Primrec.const 0) hstep

/-- Pool of virtual half-edges `(z, g)` of color `α` available for the interesting-case update. -/
def gcPool (q : ℕ) (p : (GCState × ℕ × ℕ) × GCSliceData) (α : ℕ) : List (ℕ × ℕ) :=
  if α == gcBestColor q p then gcBucket q p (gcBestColor q p) else (p.2.ys[α]?).getD []

lemma gcPool_def (q : ℕ) (p : (GCState × ℕ × ℕ) × GCSliceData) (α : ℕ) :
    gcPool q p α =
      if α == gcBestColor q p then gcBucket q p (gcBestColor q p) else (p.2.ys[α]?).getD [] := by
  rfl

private lemma primrec_gcPool (q : ℕ) : Primrec₂ (gcPool q) :=
  Primrec.to₂ (primrec_ite_bool
    (primrec_nat_beq.comp Primrec.snd ((primrec_gcBestColor q).comp Primrec.fst))
    ((primrec_gcBucket q).comp Primrec.fst ((primrec_gcBestColor q).comp Primrec.fst))
    (primrec_option_getD
      (Primrec.list_getElem?.comp ((primrec_gcSliceData_ys.comp Primrec.snd).comp Primrec.fst)
        Primrec.snd)
      (Primrec.const [])))

/-- Perform the interesting-case update for slice `t` at `(t, m + 1)`. -/
def gcInterestingUpdate (Δ q : ℕ) (badTab : ℕ → List ℕ) (st : GCState) (t m : ℕ)
    (sl : GCSliceData) : GCState :=
  let p := ((st, t, m), sl)
  let β := gcBestColor q p
  let newSPrime := β :: sl.sPrime
  let αs := badTab (subsetCode q newSPrime)
  let M' := sl.xs.length / ((Δ + 1) * q)
  let gss := (List.range M').map fun i ↦
    (List.range αs.length).map fun j ↦
      (((gcPool q p ((αs[j]?).getD 0))[j * M' + i]?).getD (0, 0)).2
  let newXs := (List.range M').map (st.vEdges.length + ·)
  let newYs := (List.range q).map fun α ↦
    if decide (α ∈ newSPrime) then ((gcPool q p α).drop (Δ * M')).take M' else []
  let st' := gcAddJoinedVertices Δ st gss
  { st' with slices := (t, ⟨newSPrime, newXs, newYs⟩) :: st'.slices }

lemma gcInterestingUpdate_def (Δ q : ℕ) (badTab : ℕ → List ℕ) (st : GCState) (t m : ℕ)
    (sl : GCSliceData) :
    gcInterestingUpdate Δ q badTab st t m sl =
      let p := ((st, t, m), sl)
      let β := gcBestColor q p
      let newSPrime := β :: sl.sPrime
      let αs := badTab (subsetCode q newSPrime)
      let M' := sl.xs.length / ((Δ + 1) * q)
      let gss := (List.range M').map fun i ↦
        (List.range αs.length).map fun j ↦
          (((gcPool q p ((αs[j]?).getD 0))[j * M' + i]?).getD (0, 0)).2
      let newXs := (List.range M').map (st.vEdges.length + ·)
      let newYs := (List.range q).map fun α ↦
        if decide (α ∈ newSPrime) then ((gcPool q p α).drop (Δ * M')).take M' else []
      let st' := gcAddJoinedVertices Δ st gss
      { st' with slices := (t, ⟨newSPrime, newXs, newYs⟩) :: st'.slices } := by rfl

private lemma primrec_gcInterestingUpdate (Δ q : ℕ) {badTab : ℕ → List ℕ}
    (hbad : Primrec badTab) :
    Primrec (fun p : (GCState × ℕ × ℕ) × GCSliceData ↦
      gcInterestingUpdate Δ q badTab p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let A := (GCState × ℕ × ℕ) × GCSliceData
  have hst : Primrec (fun p : A ↦ p.1.1) := Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun p : A ↦ p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hsP : Primrec (fun p : A ↦ p.2.sPrime) := primrec_gcSliceData_sPrime.comp Primrec.snd
  have hxs : Primrec (fun p : A ↦ p.2.xs) := primrec_gcSliceData_xs.comp Primrec.snd
  have hnewSPrime : Primrec (fun p : A ↦ gcBestColor q p :: p.2.sPrime) :=
    Primrec.list_cons.comp (primrec_gcBestColor q) hsP
  have hαs : Primrec (fun p : A ↦ badTab (subsetCode q (gcBestColor q p :: p.2.sPrime))) :=
    hbad.comp ((primrec_subsetCode q).comp hnewSPrime)
  have hM' : Primrec (fun p : A ↦ p.2.xs.length / ((Δ + 1) * q)) :=
    Primrec.nat_div.comp (Primrec.list_length.comp hxs) (Primrec.const ((Δ + 1) * q))
  have hgss : Primrec (fun p : A ↦
      (List.range (p.2.xs.length / ((Δ + 1) * q))).map fun i ↦
        (List.range (badTab (subsetCode q (gcBestColor q p :: p.2.sPrime))).length).map fun j ↦
          (((gcPool q p (((badTab (subsetCode q (gcBestColor q p :: p.2.sPrime)))[j]?).getD 0))[
              j * (p.2.xs.length / ((Δ + 1) * q)) + i]?).getD (0, 0)).2) :=
    Primrec.list_map (Primrec.list_range.comp hM')
      (Primrec.to₂ (Primrec.list_map
        (Primrec.list_range.comp (Primrec.list_length.comp (hαs.comp Primrec.fst)))
        (Primrec.to₂ (Primrec.snd.comp (primrec_option_getD
          (Primrec.list_getElem?.comp
            ((primrec_gcPool q).comp (Primrec.fst.comp Primrec.fst)
              (primrec_option_getD
                (Primrec.list_getElem?.comp (hαs.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
                (Primrec.const 0)))
            (Primrec.nat_add.comp
              (Primrec.nat_mul.comp Primrec.snd (hM'.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.snd.comp Primrec.fst)))
          (Primrec.const (0, 0)))))))
  have hnewXs : Primrec (fun p : A ↦
      (List.range (p.2.xs.length / ((Δ + 1) * q))).map (p.1.1.vEdges.length + ·)) :=
    Primrec.list_map (Primrec.list_range.comp hM')
      (Primrec.to₂ (Primrec.nat_add.comp
        ((Primrec.list_length.comp (primrec_gcState_vEdges.comp hst)).comp Primrec.fst)
        Primrec.snd))
  have hnewYs : Primrec (fun p : A ↦
      (List.range q).map fun α ↦
        if decide (α ∈ gcBestColor q p :: p.2.sPrime) then
          ((gcPool q p α).drop (Δ * (p.2.xs.length / ((Δ + 1) * q)))).take
            (p.2.xs.length / ((Δ + 1) * q))
        else []) :=
    Primrec.list_map (Primrec.const (List.range q))
      (Primrec.to₂ (primrec_ite_bool
        (primrec_list_mem Primrec.snd (hnewSPrime.comp Primrec.fst))
        (Primrec.list_take.comp (hM'.comp Primrec.fst)
          (Primrec.list_drop.comp
            (Primrec.nat_mul.comp (Primrec.const Δ) (hM'.comp Primrec.fst))
            (primrec_gcPool q)))
        (Primrec.const [])))
  have hst' := (primrec_gcAddJoinedVertices Δ).comp hst hgss
  have hnewSl := primrec_gcSliceData_mk.comp (hnewSPrime.pair (hnewXs.pair hnewYs))
  exact (primrec_gcState_mk.comp
    ((primrec_gcState_vEdges.comp hst').pair
      ((primrec_gcState_eFirst.comp hst').pair
        ((primrec_gcState_eSecond.comp hst').pair
          (Primrec.list_cons.comp (ht.pair hnewSl) (primrec_gcState_slices.comp hst')))))).of_eq
    fun _ ↦ rfl

/-- Single global stage `n` of the construction (`Nat.unpair n = (t, s)`). -/
def gcStep (Δ q : ℕ) (badTab : ℕ → List ℕ) (n : ℕ) (st : GCState) : GCState :=
  let ts := Nat.unpair n
  let t := ts.1
  let s := ts.2
  if s == 0 then
    let N0 := ((Δ + 1) * q) ^ q
    let newXs := (List.range N0).map (st.vEdges.length + ·)
    let newYs := (List.range q).map fun _ ↦ ([] : List (ℕ × ℕ))
    let st' := gcAddJoinedVertices Δ st ((List.range N0).map fun _ ↦ ([] : List ℕ))
    { st' with slices := (t, ⟨[], newXs, newYs⟩) :: st'.slices }
  else
    let m := s - 1
    match gcLookupSlice st t with
    | none => st
    | some sl =>
      if gcInterestingTrigger q st t m sl then
        gcInterestingUpdate Δ q badTab st t m sl
      else
        st

lemma gcStep_def (Δ q : ℕ) (badTab : ℕ → List ℕ) (n : ℕ) (st : GCState) :
    gcStep Δ q badTab n st =
      let ts := Nat.unpair n
      let t := ts.1
      let s := ts.2
      if s == 0 then
        let N0 := ((Δ + 1) * q) ^ q
        let newXs := (List.range N0).map (st.vEdges.length + ·)
        let newYs := (List.range q).map fun _ ↦ ([] : List (ℕ × ℕ))
        let st' := gcAddJoinedVertices Δ st ((List.range N0).map fun _ ↦ ([] : List ℕ))
        { st' with slices := (t, ⟨[], newXs, newYs⟩) :: st'.slices }
      else
        let m := s - 1
        match gcLookupSlice st t with
        | none => st
        | some sl =>
          if gcInterestingTrigger q st t m sl then
            gcInterestingUpdate Δ q badTab st t m sl
          else
            st := by rfl

/-- Run the construction for `n` stages starting from the empty state. -/
def gcRun (Δ q : ℕ) (badTab : ℕ → List ℕ) : ℕ → GCState
  | 0 => ⟨[], [], [], []⟩
  | n + 1 => gcStep Δ q badTab n (gcRun Δ q badTab n)

lemma gcRun_zero (Δ q : ℕ) (badTab : ℕ → List ℕ) :
    gcRun Δ q badTab 0 = ⟨[], [], [], []⟩ := by rfl

lemma gcRun_succ (Δ q : ℕ) (badTab : ℕ → List ℕ) (n : ℕ) :
    gcRun Δ q badTab (n + 1) = gcStep Δ q badTab n (gcRun Δ q badTab n) := by rfl

private lemma primrec_gcRun (Δ q : ℕ) {badTab : ℕ → List ℕ} (hbad : Primrec badTab) :
    Primrec (gcRun Δ q badTab) := by
  have hstep : Primrec₂ (gcStep Δ q badTab) := by
    have ht : Primrec (fun p : ℕ × GCState ↦ (Nat.unpair p.1).1) :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
    have hs : Primrec (fun p : ℕ × GCState ↦ (Nat.unpair p.1).2) :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
    let N0 := ((Δ + 1) * q) ^ q
    have hinit : Primrec (fun p : ℕ × GCState ↦
        let newXs := (List.range N0).map (p.2.vEdges.length + ·)
        let newYs := (List.range q).map fun _ ↦ ([] : List (ℕ × ℕ))
        let st' := gcAddJoinedVertices Δ p.2 ((List.range N0).map fun _ ↦ ([] : List ℕ))
        { st' with slices := ((Nat.unpair p.1).1, ⟨[], newXs, newYs⟩) :: st'.slices }) := by
      have hst' : Primrec (fun p : ℕ × GCState ↦
          gcAddJoinedVertices Δ p.2 ((List.range N0).map fun _ ↦ ([] : List ℕ))) :=
        (primrec_gcAddJoinedVertices Δ).comp Primrec.snd
          (Primrec.const ((List.range N0).map fun _ ↦ ([] : List ℕ)))
      have hnewXs : Primrec (fun p : ℕ × GCState ↦ (List.range N0).map (p.2.vEdges.length + ·)) :=
        Primrec.list_map (Primrec.const (List.range N0))
          (Primrec.to₂ (Primrec.nat_add.comp
            ((Primrec.list_length.comp (primrec_gcState_vEdges.comp Primrec.snd)).comp Primrec.fst)
            Primrec.snd))
      have hsl : Primrec (fun p : ℕ × GCState ↦
          GCSliceData.mk [] ((List.range N0).map (p.2.vEdges.length + ·))
            ((List.range q).map fun _ ↦ ([] : List (ℕ × ℕ)))) :=
        primrec_gcSliceData_mk.comp
          ((Primrec.const []).pair (hnewXs.pair
            (Primrec.const ((List.range q).map fun _ ↦ ([] : List (ℕ × ℕ))))))
      exact primrec_gcState_mk.comp
        ((primrec_gcState_vEdges.comp hst').pair
          ((primrec_gcState_eFirst.comp hst').pair
            ((primrec_gcState_eSecond.comp hst').pair
              (Primrec.list_cons.comp (ht.pair hsl) (primrec_gcState_slices.comp hst')))))
    have hm : Primrec (fun p : ℕ × GCState ↦ (Nat.unpair p.1).2 - 1) :=
      Primrec.nat_sub.comp hs (Primrec.const 1)
    have harg : Primrec (fun r : (ℕ × GCState) × GCSliceData ↦
        ((r.1.2, (Nat.unpair r.1.1).1, (Nat.unpair r.1.1).2 - 1), r.2)) :=
      ((Primrec.snd.comp Primrec.fst).pair ((ht.comp Primrec.fst).pair (hm.comp Primrec.fst))).pair
        Primrec.snd
    have hsucc : Primrec (fun p : ℕ × GCState ↦
        Option.casesOn (motive := fun _ ↦ GCState) (gcLookupSlice p.2 (Nat.unpair p.1).1) p.2
          fun sl ↦
            if gcInterestingTrigger q p.2 (Nat.unpair p.1).1 ((Nat.unpair p.1).2 - 1) sl then
              gcInterestingUpdate Δ q badTab p.2 (Nat.unpair p.1).1 ((Nat.unpair p.1).2 - 1) sl
            else p.2) :=
      primrec_option_casesOn' (primrec_gcLookupSlice.comp Primrec.snd ht) Primrec.snd
        (primrec_ite_bool
          ((primrec_gcInterestingTrigger q).comp harg)
          ((primrec_gcInterestingUpdate Δ q hbad).comp harg)
          (Primrec.snd.comp Primrec.fst))
    have hcomb : Primrec (fun p : ℕ × GCState ↦ gcStep Δ q badTab p.1 p.2) :=
      (primrec_ite_bool (primrec_nat_beq.comp hs (Primrec.const 0)) hinit hsucc).of_eq
        fun ⟨n, st⟩ ↦ by
          unfold gcStep
          dsimp only
          cases h0 : (Nat.unpair n).2 == 0
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases gcLookupSlice st (Nat.unpair n).1 <;> rfl
          · simp only [↓reduceIte, N0]
    exact Primrec.to₂ hcomb
  have hrec := Primrec.nat_rec₁ (⟨[], [], [], []⟩ : GCState) hstep
  refine hrec.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [gcRun, ← ih]

/-- The vertex-incidence table `n ↦ (gcRun Δ q badTab n).vEdges` is primitive recursive whenever
`badTab` is primitive recursive. -/
theorem primrec_gcRun_vEdges (Δ q : ℕ) {badTab : ℕ → List ℕ} (hbad : Primrec badTab) :
    Primrec (fun n ↦ (gcRun Δ q badTab n).vEdges) :=
  primrec_gcState_vEdges.comp (primrec_gcRun Δ q hbad)

/-! ### Graph View and Ghost Slice Ownership -/

/-- Underlying simple graph of `st` on `ℕ`: vertices `x ≠ y` are adjacent iff there is a true edge
`(e, max)` with endpoints `x` and `y`. -/
def gcSimpleGraph (st : GCState) : SimpleGraph ℕ where
  Adj x y := x ≠ y ∧ ∃ e, ∃ (he : e < st.eFirst.length),
    (st.eFirst[e]'he = x ∧ (e, y) ∈ st.eSecond) ∨ (st.eFirst[e]'he = y ∧ (e, x) ∈ st.eSecond)
  symm := ⟨fun _ _ ⟨hne, e, he, h⟩ ↦ ⟨hne.symm, e, he, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma gcSimpleGraph_adj_iff (st : GCState) {x y : ℕ} :
    (gcSimpleGraph st).Adj x y ↔
      x ≠ y ∧ ∃ e, ∃ (he : e < st.eFirst.length),
        (st.eFirst[e]'he = x ∧ (e, y) ∈ st.eSecond) ∨
        (st.eFirst[e]'he = y ∧ (e, x) ∈ st.eSecond) := Iff.rfl

/-- Ghost slice-owner function: each vertex created at global stage `k` belongs to slice
`(Nat.unpair k).1`. -/
def gcOwner (Δ q : ℕ) (badTab : ℕ → List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, v =>
    if v < (gcRun Δ q badTab n).vEdges.length then gcOwner Δ q badTab n v else (Nat.unpair n).1

lemma gcOwner_zero (Δ q : ℕ) (badTab : ℕ → List ℕ) (v : ℕ) :
    gcOwner Δ q badTab 0 v = 0 := by rfl

lemma gcOwner_succ (Δ q : ℕ) (badTab : ℕ → List ℕ) (n v : ℕ) :
    gcOwner Δ q badTab (n + 1) v =
      if v < (gcRun Δ q badTab n).vEdges.length then gcOwner Δ q badTab n v
      else (Nat.unpair n).1 := by rfl

/-- Flat list of all active vertices (both `xs` and every `y` in `ys[α]` for `α ∈ sPrime`) of a
slice. -/
def gcSliceActiveVerts (sl : GCSliceData) : List ℕ :=
  sl.xs ++ (sl.sPrime.flatMap fun α ↦ ((sl.ys[α]?).getD []).map Prod.fst)

lemma gcSliceActiveVerts_def (sl : GCSliceData) :
    gcSliceActiveVerts sl =
      sl.xs ++ (sl.sPrime.flatMap fun α ↦ ((sl.ys[α]?).getD []).map Prod.fst) := by rfl

/-- Per-slice invariant maintained at every stage. -/
structure GCSliceInv (Δ q : ℕ) (badTab : ℕ → List ℕ) (st : GCState) (owner : ℕ → ℕ)
    (t : ℕ) (sl : GCSliceData) : Prop where
  sPrime_nodup : sl.sPrime.Nodup
  sPrime_lt : ∀ a ∈ sl.sPrime, a < q
  sPrime_len : sl.sPrime.length ≤ q
  xs_len : sl.xs.length = ((Δ + 1) * q) ^ (q - sl.sPrime.length)
  xs_lt : ∀ x ∈ sl.xs, x < st.vEdges.length ∧ owner x = t
  ys_len : sl.ys.length = q
  ys_bucket_len : ∀ α ∈ sl.sPrime,
    ((sl.ys[α]?).getD []).length = ((Δ + 1) * q) ^ (q - sl.sPrime.length)
  ys_spec : ∀ α ∈ sl.sPrime, ∀ p ∈ (sl.ys[α]?).getD [],
    ∃ (hy : p.1 < st.vEdges.length),
      owner p.1 = t ∧
      p.2 ∈ st.vEdges[p.1]'hy ∧
      gcIsVirtual st p.2 = true ∧
      (Denumerable.ofNat Nat.Partrec.Code t).eval (Nat.pair p.1 p.2) = Part.some α
  active_disj : (gcSliceActiveVerts sl).Pairwise (fun u v ↦ ¬ (gcSimpleGraph st).Reachable u v)
  xs_star : ∀ x ∈ sl.xs, ∃ (hx : x < st.vEdges.length),
    (sl.sPrime = [] → ∀ e ∈ st.vEdges[x]'hx, gcIsVirtual st e = true) ∧
    (sl.sPrime ≠ [] →
      let αs := badTab (subsetCode q sl.sPrime)
      (∀ j (hj : j < αs.length),
        ∃ (hje : j < (st.vEdges[x]'hx).length) (hg : (st.vEdges[x]'hx)[j]'hje < st.eFirst.length),
          let g := (st.vEdges[x]'hx)[j]'hje
          let z := st.eFirst[g]'hg
          (g, x) ∈ st.eSecond ∧
          (Denumerable.ofNat Nat.Partrec.Code t).eval (Nat.pair z g) = Part.some (αs[j]'hj)) ∧
      (∀ j (hj : j < (st.vEdges[x]'hx).length), αs.length ≤ j →
        gcIsVirtual st ((st.vEdges[x]'hx)[j]'hj) = true))

/-- Graph-structural core invariant maintained at every intermediate step of `gcAddJoinedVertices`
and at every stage of `gcRun`. -/
structure GCStateCoreInv (Δ : ℕ) (st : GCState) (owner : ℕ → ℕ) : Prop where
  vEdges_len : ∀ v (hv : v < st.vEdges.length), (st.vEdges[v]'hv).length = Δ
  vEdges_nodup : ∀ v (hv : v < st.vEdges.length), (st.vEdges[v]'hv).Nodup
  vEdges_lt : ∀ v (hv : v < st.vEdges.length), ∀ e ∈ st.vEdges[v]'hv, e < st.eFirst.length
  eFirst_lt : ∀ e (he : e < st.eFirst.length), st.eFirst[e]'he < st.vEdges.length
  eFirst_inc : ∀ e (he : e < st.eFirst.length), e ∈ st.vEdges[st.eFirst[e]'he]'(eFirst_lt e he)
  eSecond_fst_nodup : (st.eSecond.map Prod.fst).Nodup
  eSecond_lt : ∀ p ∈ st.eSecond, p.1 < st.eFirst.length ∧ p.2 < st.vEdges.length
  eSecond_gt : ∀ p (hp : p ∈ st.eSecond), st.eFirst[p.1]'(eSecond_lt p hp).1 < p.2
  eSecond_inc : ∀ p (hp : p ∈ st.eSecond), p.1 ∈ st.vEdges[p.2]'(eSecond_lt p hp).2
  eSecond_unique_pair : ∀ p₁ (hp₁ : p₁ ∈ st.eSecond) p₂ (hp₂ : p₂ ∈ st.eSecond),
    p₁.2 = p₂.2 →
    st.eFirst[p₁.1]'(eSecond_lt p₁ hp₁).1 = st.eFirst[p₂.1]'(eSecond_lt p₂ hp₂).1 →
    p₁ = p₂
  inc_iff : ∀ v (hv : v < st.vEdges.length) e (he : e < st.eFirst.length),
    e ∈ st.vEdges[v]'hv ↔ st.eFirst[e]'he = v ∨ (e, v) ∈ st.eSecond
  acyclic : (gcSimpleGraph st).IsAcyclic
  eSecond_same_owner : ∀ p (hp : p ∈ st.eSecond),
    owner (st.eFirst[p.1]'(eSecond_lt p hp).1) = owner p.2

/-- Full global invariant maintained by `gcRun`. -/
structure GCStateInv (Δ q : ℕ) (badTab : ℕ → List ℕ) (st : GCState) (owner : ℕ → ℕ) : Prop where
  core : GCStateCoreInv Δ st owner
  slice_inv : ∀ t sl, gcLookupSlice st t = some sl → GCSliceInv Δ q badTab st owner t sl

/-! ### Invariant Preservation under `gcAddJoinedVertex` and `gcAddJoinedVertices` -/

lemma gcSimpleGraph_adj_lt {Δ : ℕ} {st : GCState} {owner : ℕ → ℕ}
    (hinv : GCStateCoreInv Δ st owner) {x y : ℕ} (hadj : (gcSimpleGraph st).Adj x y) :
    x < st.vEdges.length ∧ y < st.vEdges.length ∧ owner x = owner y := by
  rcases (gcSimpleGraph_adj_iff st).mp hadj with ⟨_, e, he, ⟨rfl, hy⟩ | ⟨rfl, hx⟩⟩
  · exact ⟨hinv.eFirst_lt e he, (hinv.eSecond_lt (e, y) hy).2,
      hinv.eSecond_same_owner (e, y) hy⟩
  · exact ⟨(hinv.eSecond_lt (e, x) hx).2, hinv.eFirst_lt e he,
      (hinv.eSecond_same_owner (e, x) hx).symm⟩

lemma gcSimpleGraph_reachable_same_owner {Δ : ℕ} {st : GCState} {owner : ℕ → ℕ}
    (hinv : GCStateCoreInv Δ st owner) {x y : ℕ} (hreach : (gcSimpleGraph st).Reachable x y) :
    owner x = owner y := by
  rcases hreach with ⟨w⟩
  induction w with
  | nil => rfl
  | @cons a b c hab _ ih => exact (gcSimpleGraph_adj_lt hinv hab).2.2.trans ih

lemma gcSimpleGraph_not_reachable_of_ge {Δ : ℕ} {st : GCState} {owner : ℕ → ℕ}
    (hinv : GCStateCoreInv Δ st owner) {x y : ℕ}
    (hx : st.vEdges.length ≤ x) (hxy : x ≠ y) : ¬ (gcSimpleGraph st).Reachable x y := by
  rintro ⟨w⟩
  cases w with
  | nil => exact hxy rfl
  | @cons _ b _ hxb _ =>
    have hlt := (gcSimpleGraph_adj_lt hinv hxb).1
    omega

lemma gcAddJoinedVertex_graph_eq {st : GCState} {Δ : ℕ} {gs : List ℕ}
    (hgs_lt : ∀ g ∈ gs, g < st.eFirst.length)
    (heSecond_lt : ∀ p ∈ st.eSecond, p.1 < st.eFirst.length) :
    gcSimpleGraph (gcAddJoinedVertex Δ st gs) =
      gs.foldl (fun G g ↦
        if hg : g < st.eFirst.length then addEdge G st.vEdges.length (st.eFirst[g]'hg) else G)
        (gcSimpleGraph st) := by
  have hfold_adj : ∀ (L : List ℕ) (G : SimpleGraph ℕ) (x y : ℕ),
      (∀ g ∈ L, g < st.eFirst.length) →
      ((L.foldl (fun H g ↦
        if hg : g < st.eFirst.length then addEdge H st.vEdges.length (st.eFirst[g]'hg) else H)
        G).Adj x y ↔
      G.Adj x y ∨
        (x ≠ y ∧ ∃ g, ∃ (hg : g < st.eFirst.length), g ∈ L ∧
          ((x = st.vEdges.length ∧ y = st.eFirst[g]'hg) ∨
           (x = st.eFirst[g]'hg ∧ y = st.vEdges.length)))) := by
    intro L
    induction L with
    | nil =>
      intro G x y _
      simp
    | cons g L ih =>
      intro G x y hL
      have hg : g < st.eFirst.length := hL g (by simp)
      simp only [List.foldl_cons, dite_eq_left hg]
      rw [ih _ x y (fun g' hg' ↦ hL g' (by simp [hg'])), addEdge_adj]
      constructor
      · rintro ((hG | ⟨hne, hxy⟩) | ⟨hne, g', hg', hmem, hxy⟩)
        · exact Or.inl hG
        · exact Or.inr ⟨hne, g, hg, by simp, hxy⟩
        · exact Or.inr ⟨hne, g', hg', by simp [hmem], hxy⟩
      · rintro (hG | ⟨hne, g', hg', hmem, hxy⟩)
        · exact Or.inl (Or.inl hG)
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact Or.inl (Or.inr ⟨hne, hxy⟩)
          · exact Or.inr ⟨hne, g', hg', hmem', hxy⟩
  ext x y
  rw [hfold_adj gs (gcSimpleGraph st) x y hgs_lt, gcSimpleGraph_adj_iff, gcSimpleGraph_adj_iff]
  simp only [gcAddJoinedVertex, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨hne, e, he, ⟨hef, hs⟩ | ⟨hef, hs⟩⟩
    · rcases hs with ⟨g, hg_mem, hpair⟩ | hs_old
      · simp only [Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩
        have hg_lt : g < st.eFirst.length := hgs_lt g hg_mem
        rw [List.getElem_append_left hg_lt] at hef
        exact Or.inr ⟨hne, g, hg_lt, hg_mem, Or.inr ⟨hef.symm, rfl⟩⟩
      · have he_old : e < st.eFirst.length := heSecond_lt (e, y) hs_old
        rw [List.getElem_append_left he_old] at hef
        exact Or.inl ⟨hne, e, he_old, Or.inl ⟨hef, hs_old⟩⟩
    · rcases hs with ⟨g, hg_mem, hpair⟩ | hs_old
      · simp only [Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩
        have hg_lt : g < st.eFirst.length := hgs_lt g hg_mem
        rw [List.getElem_append_left hg_lt] at hef
        exact Or.inr ⟨hne, g, hg_lt, hg_mem, Or.inl ⟨rfl, hef.symm⟩⟩
      · have he_old : e < st.eFirst.length := heSecond_lt (e, x) hs_old
        rw [List.getElem_append_left he_old] at hef
        exact Or.inl ⟨hne, e, he_old, Or.inr ⟨hef, hs_old⟩⟩
  · let nE := (st.eFirst ++ (List.range (Δ - gs.length)).map fun _ ↦ st.vEdges.length).length
    rintro (⟨hne, e, he, ⟨hef, hs⟩ | ⟨hef, hs⟩⟩ | ⟨hne, g, hg, hg_mem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · have he' : e < nE := by dsimp only [nE]; simp; omega
      refine ⟨hne, e, he', Or.inl ⟨?_, Or.inr hs⟩⟩
      rwa [List.getElem_append_left he]
    · have he' : e < nE := by dsimp only [nE]; simp; omega
      refine ⟨hne, e, he', Or.inr ⟨?_, Or.inr hs⟩⟩
      rwa [List.getElem_append_left he]
    · have hg' : g < nE := by dsimp only [nE]; simp; omega
      refine ⟨hne, g, hg', Or.inr ⟨?_, Or.inl ⟨g, hg_mem, rfl⟩⟩⟩
      rw [List.getElem_append_left hg]
    · have hg' : g < nE := by dsimp only [nE]; simp; omega
      refine ⟨hne, g, hg', Or.inl ⟨?_, Or.inl ⟨g, hg_mem, rfl⟩⟩⟩
      rw [List.getElem_append_left hg]

/-- Folding `addEdge` over a list `gs` connecting fresh vertex `v` to pairwise-unreachable vertices
`eFirst[g]` preserves acyclicity and component separation from `rest`. -/
lemma foldl_addEdge_acyclic_and_disj {G : SimpleGraph ℕ} {eFirst : List ℕ} {v : ℕ}
    {gs : List ℕ} {rest : List ℕ}
    (hacyc : G.IsAcyclic)
    (hgs_lt : ∀ g ∈ gs, g < eFirst.length)
    (hpw : (v :: gs.map (fun g ↦ if hg : g < eFirst.length then eFirst[g]'hg else 0) ++
      rest).Pairwise (fun a b ↦ ¬ G.Reachable a b)) :
    let G' := gs.foldl (fun H g ↦
      if hg : g < eFirst.length then addEdge H v (eFirst[g]'hg) else H) G
    G'.IsAcyclic ∧ (v :: rest).Pairwise (fun a b ↦ ¬ G'.Reachable a b) := by
  induction gs generalizing G with
  | nil =>
    exact ⟨hacyc, by simpa using hpw⟩
  | cons g gs ih =>
    have hg : g < eFirst.length := hgs_lt g (by simp)
    have hgs' : ∀ g' ∈ gs, g' < eFirst.length := fun g' hg' ↦ hgs_lt g' (by simp [hg'])
    simp only [List.foldl_cons, dite_eq_left hg]
    simp only [List.map_cons, dite_eq_left hg, List.cons_append] at hpw
    have hnot : ¬ G.Reachable v (eFirst[g]'hg) := (List.pairwise_cons.mp hpw).1 _ (by simp)
    have hacyc1 : (addEdge G v (eFirst[g]'hg)).IsAcyclic := addEdge_isAcyclic hacyc hnot
    have hpw1 := addEdge_pairwise_not_reachable hpw
    exact ih hacyc1 hgs' hpw1

/-- Lift `GCSliceInv` for a slice `t' ≠ t` across an update that only appends `vEdges`, appends
`eFirst`, prepends `eSecond` entries whose first endpoints are owned by `t`, and preserves
reachability among vertices owned by `≠ t`. -/
theorem gcSliceInv_lift_other {Δ q : ℕ} {badTab : ℕ → List ℕ} {st st' : GCState}
    {owner owner' : ℕ → ℕ} {t t' : ℕ} {sl : GCSliceData}
    (hinv : GCStateCoreInv Δ st owner)
    (hsl : GCSliceInv Δ q badTab st owner t' sl)
    (ht' : t' ≠ t)
    (hv_len : st.vEdges.length ≤ st'.vEdges.length)
    (he_len : st.eFirst.length ≤ st'.eFirst.length)
    (hv_eq : ∀ v (hv : v < st.vEdges.length), st'.vEdges[v]'(by omega) = st.vEdges[v]'hv)
    (he_eq : ∀ e (he : e < st.eFirst.length), st'.eFirst[e]'(by omega) = st.eFirst[e]'he)
    (hs_sub : ∀ p ∈ st.eSecond, p ∈ st'.eSecond)
    (hs_new_own : ∀ p ∈ st'.eSecond, p ∉ st.eSecond →
      ∃ hp : p.1 < st.eFirst.length, owner (st.eFirst[p.1]'hp) = t)
    (hown_eq : ∀ v < st.vEdges.length, owner' v = owner v)
    (hreach_eq : ∀ x y, x < st.vEdges.length → y < st.vEdges.length → owner x ≠ t →
      ((gcSimpleGraph st').Reachable x y ↔ (gcSimpleGraph st).Reachable x y)) :
    GCSliceInv Δ q badTab st' owner' t' sl := by
  have hvirt_pres : ∀ v (hv : v < st.vEdges.length), owner v = t' → ∀ e ∈ st.vEdges[v]'hv,
      gcIsVirtual st e = true → gcIsVirtual st' e = true := by
    intro v hv hov e he hvirt
    rw [gcIsVirtual_eq_true_iff] at hvirt ⊢
    intro w hw
    by_cases hw_old : (e, w) ∈ st.eSecond
    · exact hvirt w hw_old
    · obtain ⟨he_old, hown_e⟩ := hs_new_own (e, w) hw hw_old
      have hinc := (hinv.inc_iff v hv e he_old).mp he
      rcases hinc with hfe | hsec
      · rw [hfe, hov] at hown_e
        exact ht' hown_e
      · exact hvirt v hsec
  refine
    { sPrime_nodup := hsl.sPrime_nodup
      sPrime_lt := hsl.sPrime_lt
      sPrime_len := hsl.sPrime_len
      xs_len := hsl.xs_len
      xs_lt := fun x hx ↦ by
        obtain ⟨hlt, hown⟩ := hsl.xs_lt x hx
        exact ⟨by omega, (hown_eq x hlt).trans hown⟩
      ys_len := hsl.ys_len
      ys_bucket_len := hsl.ys_bucket_len
      ys_spec := fun α hα p hp ↦ by
        obtain ⟨hy, hown, hinc, hvirt, heval⟩ := hsl.ys_spec α hα p hp
        refine ⟨by omega, (hown_eq p.1 hy).trans hown, ?_, hvirt_pres p.1 hy hown p.2 hinc hvirt,
          heval⟩
        rw [hv_eq p.1 hy]
        exact hinc
      active_disj := ?_
      xs_star := fun x hx ↦ by
        obtain ⟨hxlt, hnil, hcons⟩ := hsl.xs_star x hx
        have hown := (hsl.xs_lt x hx).2
        refine ⟨by omega, ?_, ?_⟩
        · intro hemp e he
          rw [hv_eq x hxlt] at he
          exact hvirt_pres x hxlt hown e he (hnil hemp e he)
        · intro hne
          obtain ⟨hpart1, hpart2⟩ := hcons hne
          refine ⟨fun j hj ↦ ?_, fun j hj hge ↦ ?_⟩
          · obtain ⟨hje, hg, hsec, heval⟩ := hpart1 j hj
            have hje' : j < (st'.vEdges[x]'(by omega)).length := by
              rw [hv_eq x hxlt]; exact hje
            have hg_eq : (st'.vEdges[x]'(by omega))[j]'hje' = (st.vEdges[x]'hxlt)[j]'hje := by
              simp [hv_eq x hxlt]
            have hg' : (st'.vEdges[x]'(by omega))[j]'hje' < st'.eFirst.length := by
              rw [hg_eq]; omega
            refine ⟨hje', hg', ?_, ?_⟩
            · rw [hg_eq]; exact hs_sub _ hsec
            · rw [show st'.eFirst[(st'.vEdges[x]'(by omega))[j]'hje']'hg' =
                st.eFirst[(st.vEdges[x]'hxlt)[j]'hje]'hg by
                simp only [hg_eq]; exact he_eq _ hg]
              rw [hg_eq]
              exact heval
          · have hj_old : j < (st.vEdges[x]'hxlt).length := by
              rw [hv_eq x hxlt] at hj; exact hj
            have he_eq' : (st'.vEdges[x]'(by omega))[j]'hj = (st.vEdges[x]'hxlt)[j]'hj_old := by
              simp [hv_eq x hxlt]
            rw [he_eq']
            exact hvirt_pres x hxlt hown _ (List.getElem_mem hj_old) (hpart2 j hj_old hge) }
  have hact_mem : ∀ u ∈ gcSliceActiveVerts sl, u < st.vEdges.length ∧ owner u = t' := by
    intro u hu
    simp only [gcSliceActiveVerts, List.mem_append, List.mem_flatMap, List.mem_map] at hu
    rcases hu with hux | ⟨α, hα, p, hp, rfl⟩
    · exact hsl.xs_lt u hux
    · obtain ⟨hy, hown, _, _, _⟩ := hsl.ys_spec α hα p hp
      exact ⟨hy, hown⟩
  refine hsl.active_disj.imp_of_mem fun {u v} hu hv hnr hreach ↦ ?_
  obtain ⟨hult, huo⟩ := hact_mem u hu
  obtain ⟨hvlt, _⟩ := hact_mem v hv
  exact hnr ((hreach_eq u v hult hvlt (huo ▸ ht')).mp hreach)

end Papers.arxiv_2208_06689
