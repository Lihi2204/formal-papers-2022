module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Euler.Circuit
import Mathlib.Tactic.Linarith

/-!
# Indexed Cyclic-Walk Slicing into Maximal Box Runs and Alternating Child Blocks

Pure combinatorial machinery for decomposing a cyclic Eulerian walk into maximal runs inside a
predicate `inB : α → Bool` and splitting each run (or a fully-contained cycle) into alternating
`child1`/`child2` sub-runs across a shared boundary wall:

- `cycEdges`, `cycIdxEdges`, `IsEdgeChain`, `IsCyclicChain`: directed edge chains with unique
  integer step indices (`0, ..., m - 1`) to disambiguate multi-edges.
- `BoxRun`, `extractRunsGo`, `extractRuns`: linear-time extraction of maximal `inB`-runs with exact
  boundary-crossing partition, inner-edge partition, vertex coverage, and rotation invariance.
- `splitRunBlocksGo`, `splitRunBlocks`: unified splitter decomposing both an open `inB`-run (into
  alternating `child1`/`child2` runs forming a path chain) and a fully-contained cycle crossing both
  children (into alternating `child1`/`child2` runs forming a single cycle).
-/

public section

namespace Papers.arxiv_2209_05520

open Cslib.Algorithms.Lean.Euler

/-! ### Indexed Cyclic Edge Chains -/

/-- Cyclic consecutive directed edges of a list `cyc` (`[]` on `[]`,
`(v₀ :: vs ++ [v₀]).consecutivePairs` on `v₀ :: vs`). -/
@[expose] def cycEdges {α : Type*} : List α → List (α × α)
  | [] => []
  | v₀ :: vs => (v₀ :: vs ++ [v₀]).consecutivePairs

/-- Indexed cyclic edges `(idx, (u, v))` with unique step tags `idx ∈ {0, ..., cyc.length - 1}`. -/
@[expose] def cycIdxEdges {α : Type*} (cyc : List α) : List (ℕ × (α × α)) :=
  (cycEdges cyc).zipIdx.map Prod.swap

/-- Directed connectivity invariant: consecutive indexed edges match destination to source. -/
@[expose] def IsEdgeChain {α : Type*} : List (ℕ × (α × α)) → Prop
  | [] => True
  | [_] => True
  | t₁ :: t₂ :: ts => t₁.2.2 = t₂.2.1 ∧ IsEdgeChain (t₂ :: ts)

/-- Nonempty cyclic directed edge chain whose last destination equals its first source. -/
@[expose] def IsCyclicChain {α : Type*} (es : List (ℕ × (α × α))) : Prop :=
  ∃ t₀ ts, es = t₀ :: ts ∧ IsEdgeChain (t₀ :: ts) ∧
    ((t₀ :: ts).getLast (List.cons_ne_nil t₀ ts)).2.2 = t₀.2.1

theorem isEdgeChain_append {α : Type*} :
    ∀ {l₁ l₂ : List (ℕ × (α × α))},
      IsEdgeChain l₁ → IsEdgeChain l₂ →
      (∀ (h1 : l₁ ≠ []) (h2 : l₂ ≠ []), (l₁.getLast h1).2.2 = (l₂.head h2).2.1) →
      IsEdgeChain (l₁ ++ l₂)
  | [], _, _, h2, _ => h2
  | [x], [], _, _, _ => trivial
  | [x], y :: ys, _, h2, hlink =>
    ⟨hlink (List.cons_ne_nil _ _) (List.cons_ne_nil _ _), h2⟩
  | x :: y :: xs, l₂, h1, h2, hlink => by
    refine ⟨h1.1, isEdgeChain_append h1.2 h2 fun _ h2ne => ?_⟩
    have := hlink (List.cons_ne_nil _ _) h2ne
    simpa [List.getLast_cons_cons] using this

theorem isEdgeChain_of_append_left {α : Type*} :
    ∀ {l₁ l₂ : List (ℕ × (α × α))}, IsEdgeChain (l₁ ++ l₂) → IsEdgeChain l₁
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: _ :: _, _, h => ⟨h.1, isEdgeChain_of_append_left h.2⟩

theorem isEdgeChain_of_append_right {α : Type*} :
    ∀ {l₁ l₂ : List (ℕ × (α × α))}, IsEdgeChain (l₁ ++ l₂) → IsEdgeChain l₂
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], _ :: _, h => h.2
  | _ :: b :: xs, _, h => isEdgeChain_of_append_right (l₁ := b :: xs) h.2

theorem isEdgeChain_append_link {α : Type*} :
    ∀ {l₁ l₂ : List (ℕ × (α × α))},
      IsEdgeChain (l₁ ++ l₂) →
      ∀ (h1 : l₁ ≠ []) (h2 : l₂ ≠ []), (l₁.getLast h1).2.2 = (l₂.head h2).2.1
  | [], _, _, h1, _ => absurd rfl h1
  | [_], [], _, _, h2 => absurd rfl h2
  | [_], _ :: _, h, _, _ => h.1
  | _ :: _ :: _, l₂, h, _, h2 => by
    have := isEdgeChain_append_link h.2 (List.cons_ne_nil _ _) h2
    simpa [List.getLast_cons_cons] using this

private theorem isEdgeChain_acc_src {α : Type*} {tIn t : ℕ × (α × α)}
    {acc ts : List (ℕ × (α × α))} {q : α → Bool} {c : Bool}
    (hch : IsEdgeChain (tIn :: acc ++ t :: ts))
    (hIn : q tIn.2.2 = c) (hacc : ∀ e ∈ acc, q e.2.2 = c) :
    q t.2.1 = c := by
  cases acc with
  | nil => rw [← hch.1]; exact hIn
  | cons a as =>
    have hlink := isEdgeChain_append_link (l₁ := tIn :: a :: as) (l₂ := t :: ts)
      (by simpa using hch) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil a as)] at hlink
    rw [← hlink]; exact hacc _ (List.getLast_mem _)

theorem isCyclicChain_rotate {α : Type*} {l₁ l₂ : List (ℕ × (α × α))}
    (hc : IsCyclicChain (l₁ ++ l₂)) : IsCyclicChain (l₂ ++ l₁) := by
  cases l₁ with
  | nil => simpa using hc
  | cons a as =>
    cases l₂ with
    | nil => simpa using hc
    | cons b bs =>
      obtain ⟨t₀, ts, heq, hch, hlast⟩ := hc
      have ha_eq : a = t₀ ∧ as ++ b :: bs = ts := by
        simpa [List.cons_append] using heq
      obtain ⟨h1, h2⟩ := ha_eq
      subst h1; subst h2
      have hch_orig : IsEdgeChain ((a :: as) ++ (b :: bs)) := by simpa using hch
      have hch1 := isEdgeChain_of_append_left hch_orig
      have hch2 := isEdgeChain_of_append_right hch_orig
      have hlink_ab : ((a :: as).getLast (List.cons_ne_nil _ _)).2.2 = b.2.1 :=
        isEdgeChain_append_link hch_orig (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      have hlast_b : ((b :: bs).getLast (List.cons_ne_nil _ _)).2.2 = a.2.1 := by
        simpa [List.getLast_append_of_ne_nil] using hlast
      have hch_rot : IsEdgeChain ((b :: bs) ++ (a :: as)) :=
        isEdgeChain_append hch2 hch1 fun _ _ => hlast_b
      refine ⟨b, bs ++ a :: as, rfl, by simpa using hch_rot, ?_⟩
      simpa [List.getLast_append_of_ne_nil] using hlink_ab

theorem exists_rotate_start_pred {α : Type*} {es : List (ℕ × (α × α))}
    (hc : IsCyclicChain es) {p : ℕ × (α × α) → Bool} (hex : ∃ t ∈ es, p t = true) :
    ∃ es', es'.Perm es ∧ IsCyclicChain es' ∧ ∃ t₀ ts, es' = t₀ :: ts ∧ p t₀ = true := by
  obtain ⟨t, ht, hpt⟩ := hex
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ht
  refine ⟨t :: (l₂ ++ l₁), ?_, ?_, t, l₂ ++ l₁, rfl, hpt⟩
  · exact (List.perm_append_comm (l₁ := t :: l₂) (l₂ := l₁))
  · exact isCyclicChain_rotate hc

theorem isCyclicChain_exists_transition {α : Type*} {es : List (ℕ × (α × α))}
    (hc : IsCyclicChain es) {q : α → Bool}
    (hF : ∃ t ∈ es, q t.2.1 = false) (hT : ∃ t ∈ es, q t.2.1 = true) :
    ∃ t ∈ es, q t.2.1 = false ∧ q t.2.2 = true := by
  obtain ⟨es', hperm, hc', t₀, ts, rfl, ht₀⟩ :=
    exists_rotate_start_pred hc (p := fun t => !q t.2.1)
      (by obtain ⟨t, ht, hqt⟩ := hF; exact ⟨t, ht, by simp [hqt]⟩)
  have hq0 : q t₀.2.1 = false := by simpa using ht₀
  have hT' : ∃ t ∈ t₀ :: ts, q t.2.1 = true := by
    obtain ⟨t, ht, hqt⟩ := hT
    exact ⟨t, hperm.symm.mem_iff.mp ht, hqt⟩
  obtain ⟨t₁, ts₁, heq, hch, _⟩ := hc'
  injection heq with h1 h2; subst h1; subst h2
  suffices h : ∀ (l : List (ℕ × (α × α))), IsEdgeChain l →
      (∀ (hne : l ≠ []), q (l.head hne).2.1 = false) →
      (∃ t ∈ l, q t.2.1 = true) →
      ∃ t ∈ l, q t.2.1 = false ∧ q t.2.2 = true by
    obtain ⟨t, ht, hqt⟩ := h (t₀ :: ts) hch (fun _ => hq0) hT'
    exact ⟨t, hperm.mem_iff.mp ht, hqt⟩
  intro l
  induction l with
  | nil => intro _ _ ⟨_, h, _⟩; simp at h
  | cons a as ih =>
    intro hch_l hq_a hEx
    have ha_f : q a.2.1 = false := hq_a (List.cons_ne_nil _ _)
    cases hqa2 : q a.2.2 with
    | true => exact ⟨a, List.mem_cons_self, ha_f, hqa2⟩
    | false =>
      cases as with
      | nil =>
        obtain ⟨t, ht, hqt⟩ := hEx
        rw [List.mem_singleton] at ht; subst ht; rw [ha_f] at hqt; simp at hqt
      | cons b bs =>
        have hEx' : ∃ t ∈ b :: bs, q t.2.1 = true := by
          obtain ⟨t, ht, hqt⟩ := hEx
          rcases List.mem_cons.mp ht with rfl | ht'
          · rw [ha_f] at hqt; simp at hqt
          · exact ⟨t, ht', hqt⟩
        have hb_f : q b.2.1 = false := by rw [← hch_l.1]; exact hqa2
        obtain ⟨t, ht, hqt⟩ := ih hch_l.2 (fun _ => hb_f) hEx'
        exact ⟨t, List.mem_cons_of_mem a ht, hqt⟩

theorem cycIdxEdges_map_snd {α : Type*} (cyc : List α) :
    (cycIdxEdges cyc).map Prod.snd = cycEdges cyc := by
  unfold cycIdxEdges
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

theorem cycIdxEdges_nodup_ids {α : Type*} (cyc : List α) :
    ((cycIdxEdges cyc).map Prod.fst).Nodup := by
  unfold cycIdxEdges
  rw [List.map_map]
  have hcomp : (Prod.fst ∘ Prod.swap : (α × α) × ℕ → ℕ) = Prod.snd := rfl
  rw [hcomp]
  have h2 : ((cycEdges cyc).zipIdx.map Prod.snd) = List.range (cycEdges cyc).length := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [h2]; exact List.nodup_range

private theorem isEdgeChain_consecutivePairs_zipIdx {α : Type*} :
    ∀ (l : List α) (k : ℕ),
      IsEdgeChain ((l.consecutivePairs.zipIdx k).map Prod.swap)
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | a :: b :: c :: rest, k => by
    have hcp : (a :: b :: c :: rest).consecutivePairs =
        (a, b) :: (b, c) :: (c :: rest).consecutivePairs := rfl
    rw [hcp]
    simp only [List.zipIdx_cons, List.map_cons, Prod.swap]
    refine ⟨rfl, ?_⟩
    simpa [List.consecutivePairs] using isEdgeChain_consecutivePairs_zipIdx (b :: c :: rest) (k + 1)

theorem cycIdxEdges_isCyclicChain {α : Type*} {cyc : List α} (hne : cyc ≠ []) :
    IsCyclicChain (cycIdxEdges cyc) := by
  cases cyc with
  | nil => exact absurd rfl hne
  | cons v₀ vs =>
    set es := cycIdxEdges (v₀ :: vs)
    have hmap : es.map Prod.snd = (v₀ :: vs ++ [v₀]).consecutivePairs :=
      cycIdxEdges_map_snd (v₀ :: vs)
    have hne_cp : (v₀ :: vs ++ [v₀]).consecutivePairs ≠ [] := by
      cases vs <;> simp [List.consecutivePairs]
    have hne_es : es ≠ [] := fun h => hne_cp (by rw [← hmap, h]; simp)
    have hch : IsEdgeChain es := isEdgeChain_consecutivePairs_zipIdx (v₀ :: vs ++ [v₀]) 0
    have hcp_head : ((v₀ :: vs ++ [v₀]).consecutivePairs.head hne_cp).1 = v₀ := by
      cases vs <;> simp [List.consecutivePairs]
    have hcp_last : ∀ (a : α) (l : List α),
        ((a :: l ++ [v₀]).consecutivePairs.getLast
          (by cases l <;> simp [List.consecutivePairs])).2 = v₀ := by
      intro a l
      induction l generalizing a with
      | nil => simp [List.consecutivePairs]
      | cons b bs ih =>
        have hcp : (a :: b :: bs ++ [v₀]).consecutivePairs =
            (a, b) :: (b :: bs ++ [v₀]).consecutivePairs := rfl
        have hne' : (b :: bs ++ [v₀]).consecutivePairs ≠ [] := by
          cases bs <;> simp [List.consecutivePairs]
        simp only [hcp, List.getLast_cons hne']
        exact ih b
    obtain ⟨t₀, ts, hEq⟩ := List.exists_cons_of_ne_nil hne_es
    have hhead : t₀.2.1 = v₀ := by
      have h1 := congrArg (fun l => l.head?) hmap
      rw [hEq, List.map_cons, List.head?_cons, List.head?_eq_some_head hne_cp] at h1
      have := Option.some.inj h1
      rw [this]; exact hcp_head
    have hlast : ((t₀ :: ts).getLast (List.cons_ne_nil t₀ ts)).2.2 = v₀ := by
      have h1 := congrArg (fun l => l.getLast?) hmap
      rw [hEq, List.getLast?_eq_some_getLast (by simp),
        List.getLast?_eq_some_getLast hne_cp] at h1
      have h2 := Option.some.inj h1
      rw [List.getLast_map] at h2
      rw [h2]; exact hcp_last v₀ vs
    refine ⟨t₀, ts, hEq, hEq ▸ hch, hlast.trans hhead.symm⟩

theorem cycIdxEdges_mem_verts_iff {α : Type*} {cyc : List α} (hne : cyc ≠ []) (v : α) :
    v ∈ cyc ↔ ∃ t ∈ cycIdxEdges cyc, t.2.2 = v := by
  cases cyc with
  | nil => exact absurd rfl hne
  | cons v₀ vs =>
    have hmap := cycIdxEdges_map_snd (v₀ :: vs)
    constructor
    · intro hv
      have hex : ∃ e ∈ cycEdges (v₀ :: vs), e.2 = v := by
        unfold cycEdges
        suffices h : ∀ (a : α) (l : List α), v ∈ l → ∃ e ∈ (a :: l).consecutivePairs, e.2 = v by
          exact h v₀ (vs ++ [v₀]) (by
            rcases List.mem_cons.mp hv with rfl | hv'
            · simp
            · exact List.mem_append_left _ hv')
        intro a l
        induction l generalizing a with
        | nil => intro h; simp at h
        | cons b bs ih =>
          intro h
          have hcp : (a :: b :: bs).consecutivePairs = (a, b) :: (b :: bs).consecutivePairs := rfl
          rw [hcp]
          rcases List.mem_cons.mp h with heq | h'
          · exact ⟨(a, b), List.mem_cons_self, heq.symm⟩
          · obtain ⟨e, he, hv'⟩ := ih b h'
            exact ⟨e, List.mem_cons_of_mem _ he, hv'⟩
      obtain ⟨e, he, rfl⟩ := hex
      rw [← hmap, List.mem_map] at he
      obtain ⟨t, ht, rfl⟩ := he
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have he : t.2 ∈ cycEdges (v₀ :: vs) := hmap ▸ List.mem_map_of_mem ht
      have hm := (mem_of_mem_consecutivePairs he).2
      rcases List.mem_cons.mp hm with h1 | h2
      · rw [h1]; exact List.mem_cons_self
      · rcases List.mem_append.mp h2 with h2a | h2b
        · exact List.mem_cons_of_mem _ h2a
        · rw [List.mem_singleton] at h2b; rw [h2b]; exact List.mem_cons_self

/-! ### Maximal Runs Inside a Box (`BoxRun` and `extractRuns`) -/

/-- A maximal contiguous run of an indexed walk inside a predicate `inB`, delimited by its unique
entry edge `inEdge` (from outside to inside) and exit edge `outEdge` (from inside to outside). -/
structure BoxRun (α : Type*) where
  /-- Indexed edge entering the box from outside to inside. -/
  inEdge : ℕ × (α × α)
  /-- Contiguous sequence of indexed edges strictly inside the box. -/
  innerEdges : List (ℕ × (α × α))
  /-- Indexed edge exiting the box from inside to outside. -/
  outEdge : ℕ × (α × α)

/-- All indexed edges belonging to a run `R` in walk order: `inEdge`, `innerEdges`, `outEdge`. -/
@[expose] def BoxRun.allEdges {α : Type*} (R : BoxRun α) : List (ℕ × (α × α)) :=
  R.inEdge :: (R.innerEdges ++ [R.outEdge])

/-- Structural-recursion accumulator extracting maximal `inB`-runs from an indexed edge chain. -/
@[expose] def extractRunsGo {α : Type*} (inB : α → Bool) :
    Option ((ℕ × (α × α)) × List (ℕ × (α × α))) →
    List (ℕ × (α × α)) → List (BoxRun α)
  | none, [] => []
  | some _, [] => []
  | none, t :: ts =>
    if !inB t.2.1 && inB t.2.2 then extractRunsGo inB (some (t, [])) ts
    else extractRunsGo inB none ts
  | some (tIn, acc), t :: ts =>
    if inB t.2.2 then extractRunsGo inB (some (tIn, acc ++ [t])) ts
    else ⟨tIn, acc, t⟩ :: extractRunsGo inB none ts

/-- Extracts all maximal `inB`-runs from an indexed edge chain starting and ending outside `inB`. -/
@[expose] def extractRuns {α : Type*} (inB : α → Bool) (es : List (ℕ × (α × α))) :
    List (BoxRun α) :=
  extractRunsGo inB none es

/-- Invariant carried by the `extractRunsGo` accumulator along an edge chain. -/
private def RunAccInv {α : Type*} (inB : α → Bool) :
    Option ((ℕ × (α × α)) × List (ℕ × (α × α))) → List (ℕ × (α × α)) → Prop
  | none, [] => True
  | none, t :: _ => inB t.2.1 = false
  | some _, [] => False
  | some (tIn, acc), t :: _ =>
    inB tIn.2.1 = false ∧ inB tIn.2.2 = true ∧
    (∀ e ∈ acc, inB e.2.1 = true ∧ inB e.2.2 = true) ∧
    IsEdgeChain (tIn :: acc ++ [t])

private theorem tail_ne_nil_of_true_last {α : Type*} {inB : α → Bool}
    {t : ℕ × (α × α)} {ts : List (ℕ × (α × α))} (ht2 : inB t.2.2 = true)
    (hlast : ∀ (hne : t :: ts ≠ []), inB ((t :: ts).getLast hne).2.2 = false) : ts ≠ [] := by
  intro hnil; subst hnil
  have := hlast (List.cons_ne_nil t []); simp [ht2] at this

private theorem runAccInv_step_false {α : Type*} {inB : α → Bool}
    {t : ℕ × (α × α)} {ts : List (ℕ × (α × α))}
    (hch : IsEdgeChain (t :: ts)) (ht2 : inB t.2.2 = false) :
    RunAccInv inB none ts := by
  cases ts with
  | nil => trivial
  | cons t' ts' => dsimp only [RunAccInv]; rw [← hch.1]; exact ht2

private theorem runAccInv_step_some_true {α : Type*} {inB : α → Bool}
    {tIn t : ℕ × (α × α)} {acc ts : List (ℕ × (α × α))}
    (hch : IsEdgeChain (t :: ts))
    (hinv : RunAccInv inB (some (tIn, acc)) (t :: ts))
    (ht2 : inB t.2.2 = true)
    (hlast : ∀ (hne : t :: ts ≠ []), inB ((t :: ts).getLast hne).2.2 = false) :
    inB t.2.1 = true ∧ RunAccInv inB (some (tIn, acc ++ [t])) ts := by
  obtain ⟨hIn1, hIn2, hacc_in, hch_acc⟩ := hinv
  have ht1 : inB t.2.1 = true :=
    isEdgeChain_acc_src (ts := []) hch_acc hIn2 (fun e he => (hacc_in e he).2)
  refine ⟨ht1, ?_⟩
  have hts_ne : ts ≠ [] := tail_ne_nil_of_true_last ht2 hlast
  cases ts with
  | nil => exact absurd rfl hts_ne
  | cons t' ts' =>
    refine ⟨hIn1, hIn2, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he1 | he2
      · exact hacc_in e he1
      · rw [List.mem_singleton] at he2; subst he2; exact ⟨ht1, ht2⟩
    · have h1 : IsEdgeChain ((tIn :: acc ++ [t]) ++ [t']) :=
        isEdgeChain_append hch_acc trivial fun _ _ => by
          simpa [List.getLast_append_of_ne_nil] using hch.1
      simpa [List.append_assoc] using h1

private theorem extractRunsGo_spec {α : Type*} (inB : α → Bool) :
    ∀ (es : List (ℕ × (α × α))) (cur : Option ((ℕ × (α × α)) × List (ℕ × (α × α)))),
      IsEdgeChain es →
      RunAccInv inB cur es →
      (∀ (hne : es ≠ []), inB (es.getLast hne).2.2 = false) →
      let runs := extractRunsGo inB cur es
      (runs.flatMap fun R => [R.inEdge, R.outEdge]) =
        (match cur with | none => [] | some (tIn, _) => [tIn]) ++
          es.filter (fun t => inB t.2.1 != inB t.2.2) ∧
      (runs.flatMap BoxRun.innerEdges) =
        (match cur with | none => [] | some (_, acc) => acc) ++
          es.filter (fun t => inB t.2.1 && inB t.2.2) ∧
      (∀ R ∈ runs, IsEdgeChain R.allEdges ∧
        inB R.inEdge.2.1 = false ∧ inB R.inEdge.2.2 = true ∧
        inB R.outEdge.2.1 = true ∧ inB R.outEdge.2.2 = false ∧
        ∀ e ∈ R.innerEdges, inB e.2.1 = true ∧ inB e.2.2 = true) ∧
      (∀ t ∈ es, inB t.2.2 = true →
        ∃ R ∈ runs, t.2.2 = R.inEdge.2.2 ∨ ∃ e ∈ R.innerEdges, t.2.2 = e.2.2) := by
  intro es
  induction es with
  | nil =>
    intro cur _ hinv _
    cases cur with
    | none => simp [extractRunsGo]
    | some p => exact False.elim hinv
  | cons t ts ih =>
    intro cur hch hinv hlast
    have hch_ts : IsEdgeChain ts := isEdgeChain_of_append_right (l₁ := [t]) hch
    have hlast_ts : ∀ (hne : ts ≠ []), inB (ts.getLast hne).2.2 = false := by
      intro hne
      have := hlast (List.cons_ne_nil t ts)
      simpa [List.getLast_cons hne] using this
    cases cur with
    | none =>
      have ht1 : inB t.2.1 = false := hinv
      cases ht2 : inB t.2.2 with
      | false =>
        have hinv' : RunAccInv inB none ts := by
          cases ts with
          | nil => trivial
          | cons t' ts' => dsimp only [RunAccInv]; rw [← hch.1]; exact ht2
        obtain ⟨h1, h2, h3, h4⟩ := ih none hch_ts hinv' hlast_ts
        have hstep : extractRunsGo inB none (t :: ts) = extractRunsGo inB none ts := by
          simp [extractRunsGo, ht1, ht2]
        rw [hstep]
        refine ⟨?_, ?_, h3, ?_⟩
        · simpa [List.filter_cons, ht1, ht2] using h1
        · simpa [List.filter_cons, ht1, ht2] using h2
        · intro e he he2
          rcases List.mem_cons.mp he with heq | he'
          · rw [heq, ht2] at he2; simp at he2
          · exact h4 e he' he2
      | true =>
        have hts_ne : ts ≠ [] := tail_ne_nil_of_true_last ht2 hlast
        have hinv' : RunAccInv inB (some (t, [])) ts := by
          cases ts with
          | nil => exact absurd rfl hts_ne
          | cons t' ts' => exact ⟨ht1, ht2, by simp, ⟨hch.1, trivial⟩⟩
        obtain ⟨h1, h2, h3, h4⟩ := ih (some (t, [])) hch_ts hinv' hlast_ts
        have hstep : extractRunsGo inB none (t :: ts) = extractRunsGo inB (some (t, [])) ts := by
          simp [extractRunsGo, ht1, ht2]
        rw [hstep]
        refine ⟨?_, ?_, h3, ?_⟩
        · simpa [List.filter_cons, ht1, ht2] using h1
        · simpa [List.filter_cons, ht1, ht2] using h2
        · intro e he he2
          rcases List.mem_cons.mp he with heq | he'
          · subst heq
            have ht_mem : e ∈ (extractRunsGo inB (some (e, [])) ts).flatMap
                fun R => [R.inEdge, R.outEdge] := by
              rw [h1]; simp
            obtain ⟨R, hR, htin⟩ := List.mem_flatMap.mp ht_mem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at htin
            rcases htin with h | h
            · exact ⟨R, hR, Or.inl (by rw [h])⟩
            · exfalso; have := (h3 R hR).2.2.2.2.1; rw [← h, ht2] at this; simp at this
          · exact h4 e he' he2
    | some p =>
      rcases p with ⟨tIn, acc⟩
      obtain ⟨hIn1, hIn2, hacc_in, hch_acc⟩ := hinv
      have ht1 : inB t.2.1 = true :=
        isEdgeChain_acc_src (ts := []) hch_acc hIn2 (fun e he => (hacc_in e he).2)
      cases ht2 : inB t.2.2 with
      | true =>
        have ⟨_, hinv'⟩ :=
          runAccInv_step_some_true hch ⟨hIn1, hIn2, hacc_in, hch_acc⟩ ht2 hlast
        obtain ⟨h1, h2, h3, h4⟩ := ih (some (tIn, acc ++ [t])) hch_ts hinv' hlast_ts
        have hstep : extractRunsGo inB (some (tIn, acc)) (t :: ts) =
            extractRunsGo inB (some (tIn, acc ++ [t])) ts := by
          simp [extractRunsGo, ht2]
        rw [hstep]
        refine ⟨?_, ?_, h3, ?_⟩
        · simpa [List.filter_cons, ht1, ht2] using h1
        · simpa [List.filter_cons, ht1, ht2, List.append_assoc] using h2
        · intro e he he2
          rcases List.mem_cons.mp he with heq | he'
          · subst heq
            have ht_mem : e ∈ (extractRunsGo inB (some (tIn, acc ++ [e])) ts).flatMap
                BoxRun.innerEdges := by
              rw [h2]; simp
            obtain ⟨R, hR, htin⟩ := List.mem_flatMap.mp ht_mem
            exact ⟨R, hR, Or.inr ⟨e, htin, rfl⟩⟩
          · exact h4 e he' he2
      | false =>
        have hinv' : RunAccInv inB none ts := by
          cases ts with
          | nil => trivial
          | cons t' ts' => dsimp only [RunAccInv]; rw [← hch.1]; exact ht2
        obtain ⟨h1, h2, h3, h4⟩ := ih none hch_ts hinv' hlast_ts
        have hstep : extractRunsGo inB (some (tIn, acc)) (t :: ts) =
            ⟨tIn, acc, t⟩ :: extractRunsGo inB none ts := by
          simp [extractRunsGo, ht2]
        rw [hstep]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [List.filter_cons, ht1, ht2] using h1
        · simpa [List.filter_cons, ht1, ht2] using h2
        · intro R hR
          rcases List.mem_cons.mp hR with rfl | hR'
          · exact ⟨hch_acc, hIn1, hIn2, ht1, ht2, hacc_in⟩
          · exact h3 R hR'
        · intro e he he2
          rcases List.mem_cons.mp he with heq | he'
          · rw [heq, ht2] at he2; simp at he2
          · obtain ⟨R, hR, hvis⟩ := h4 e he' he2
            exact ⟨R, List.mem_cons_of_mem _ hR, hvis⟩

/-- Master specification of `extractRuns` on any edge chain starting and ending outside `inB`. -/
theorem extractRuns_spec {α : Type*} (inB : α → Bool) {es : List (ℕ × (α × α))}
    (hch : IsEdgeChain es)
    (hstart : ∀ (hne : es ≠ []), inB (es.head hne).2.1 = false)
    (hlast : ∀ (hne : es ≠ []), inB (es.getLast hne).2.2 = false) :
    let runs := extractRuns inB es
    (runs.flatMap fun R => [R.inEdge, R.outEdge]) = es.filter (fun t => inB t.2.1 != inB t.2.2) ∧
    (runs.flatMap BoxRun.innerEdges) = es.filter (fun t => inB t.2.1 && inB t.2.2) ∧
    (∀ R ∈ runs, IsEdgeChain R.allEdges ∧
      inB R.inEdge.2.1 = false ∧ inB R.inEdge.2.2 = true ∧
      inB R.outEdge.2.1 = true ∧ inB R.outEdge.2.2 = false ∧
      ∀ e ∈ R.innerEdges, inB e.2.1 = true ∧ inB e.2.2 = true) ∧
    (∀ t ∈ es, inB t.2.2 = true →
      ∃ R ∈ runs, t.2.2 = R.inEdge.2.2 ∨ ∃ e ∈ R.innerEdges, t.2.2 = e.2.2) := by
  have hinv : RunAccInv inB none es := by
    cases es with
    | nil => trivial
    | cons t ts => exact hstart (List.cons_ne_nil t ts)
  simpa [extractRuns] using extractRunsGo_spec inB es none hch hinv hlast

theorem extractRuns_append {α : Type*} (inB : α → Bool) :
    ∀ {es₁ es₂ : List (ℕ × (α × α))},
      IsEdgeChain es₁ →
      (∀ (hne : es₁ ≠ []), inB (es₁.head hne).2.1 = false) →
      (∀ (hne : es₁ ≠ []), inB (es₁.getLast hne).2.2 = false) →
      extractRuns inB (es₁ ++ es₂) = extractRuns inB es₁ ++ extractRuns inB es₂ := by
  have hgen : ∀ (es₁ es₂ : List (ℕ × (α × α)))
      (cur : Option ((ℕ × (α × α)) × List (ℕ × (α × α)))),
      IsEdgeChain es₁ →
      RunAccInv inB cur es₁ →
      (∀ (hne : es₁ ≠ []), inB (es₁.getLast hne).2.2 = false) →
      extractRunsGo inB cur (es₁ ++ es₂) =
        extractRunsGo inB cur es₁ ++ extractRunsGo inB none es₂ := by
    intro es₁ es₂
    induction es₁ with
    | nil =>
      intro cur _ hinv _
      cases cur with
      | none => simp [extractRunsGo]
      | some _ => exact False.elim hinv
    | cons t ts ih =>
      intro cur hch hinv hlast
      have hch_ts := isEdgeChain_of_append_right (l₁ := [t]) hch
      have hlast_ts : ∀ (hne : ts ≠ []), inB (ts.getLast hne).2.2 = false := fun hne => by
        have := hlast (List.cons_ne_nil t ts); simpa [List.getLast_cons hne] using this
      cases cur with
      | none =>
        have ht1 : inB t.2.1 = false := hinv
        cases ht2 : inB t.2.2 with
        | false =>
          have hinv' : RunAccInv inB none ts := by
            cases ts with
            | nil => trivial
            | cons t' ts' => dsimp only [RunAccInv]; rw [← hch.1]; exact ht2
          simp only [List.cons_append, extractRunsGo, ht1, ht2, Bool.not_false, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          exact ih none hch_ts hinv' hlast_ts
        | true =>
          have hts_ne : ts ≠ [] := tail_ne_nil_of_true_last ht2 hlast
          have hinv' : RunAccInv inB (some (t, [])) ts := by
            cases ts with
            | nil => exact absurd rfl hts_ne
            | cons t' ts' => exact ⟨ht1, ht2, by simp, ⟨hch.1, trivial⟩⟩
          simp only [List.cons_append, extractRunsGo, ht1, ht2, Bool.not_false, Bool.and_self,
            ↓reduceIte]
          exact ih (some (t, [])) hch_ts hinv' hlast_ts
      | some p =>
        cases p with
        | mk tIn acc =>
        cases ht2 : inB t.2.2 with
        | true =>
          have ⟨_, hinv'⟩ := runAccInv_step_some_true hch hinv ht2 hlast
          simp only [List.cons_append, extractRunsGo, ht2, ↓reduceIte]
          exact ih (some (tIn, acc ++ [t])) hch_ts hinv' hlast_ts
        | false =>
          simp only [List.cons_append, extractRunsGo, ht2, Bool.false_eq_true, ↓reduceIte]
          congr 1
          exact ih none hch_ts (runAccInv_step_false hch ht2) hlast_ts
  intro es₁ es₂ hch hst hlt
  have hinv : RunAccInv inB none es₁ := by
    cases es₁ with
    | nil => trivial
    | cons t ts => exact hst (List.cons_ne_nil t ts)
  exact hgen es₁ es₂ none hch hinv hlt

theorem extractRuns_rotate_perm {α : Type*} (inB : α → Bool) {es₁ es₂ : List (ℕ × (α × α))}
    (hc : IsCyclicChain (es₁ ++ es₂))
    (h1 : ∀ (hne : es₁ ≠ []), inB (es₁.head hne).2.1 = false)
    (h2 : ∀ (hne : es₂ ≠ []), inB (es₂.head hne).2.1 = false) :
    (extractRuns inB (es₂ ++ es₁)).Perm (extractRuns inB (es₁ ++ es₂)) := by
  cases es₁ with
  | nil => simp
  | cons a as =>
    cases es₂ with
    | nil => simp
    | cons b bs =>
      obtain ⟨t₀, ts, heq, hch, hlast⟩ := hc
      have hch' : IsEdgeChain ((a :: as) ++ (b :: bs)) := by rw [heq]; exact hch
      have hch1 := isEdgeChain_of_append_left hch'
      have hch2 := isEdgeChain_of_append_right hch'
      have hlink := isEdgeChain_append_link hch' (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      simp only [List.head_cons] at hlink
      have hlast2 : ((b :: bs).getLast (List.cons_ne_nil _ _)).2.2 = a.2.1 := by
        have ha_eq : a = t₀ ∧ as ++ b :: bs = ts := by simpa [List.cons_append] using heq
        obtain ⟨h1', h2'⟩ := ha_eq; subst h1'; subst h2'
        simpa [List.getLast_append_of_ne_nil] using hlast
      have h1_last : ∀ (hne : a :: as ≠ []), inB ((a :: as).getLast hne).2.2 = false := fun _ => by
        rw [hlink]; exact h2 (List.cons_ne_nil _ _)
      have h2_last : ∀ (hne : b :: bs ≠ []), inB ((b :: bs).getLast hne).2.2 = false := fun _ => by
        rw [hlast2]; exact h1 (List.cons_ne_nil _ _)
      rw [extractRuns_append inB hch1 h1 h1_last, extractRuns_append inB hch2 h2 h2_last]
      exact List.perm_append_comm

theorem extractRuns_flatMap_allEdges {α : Type*} (inB inC : α → Bool)
    (hsub : ∀ v, inB v = false → inC v = false) :
    ∀ {es : List (ℕ × (α × α))},
      IsEdgeChain es →
      (∀ (hne : es ≠ []), inB (es.head hne).2.1 = false) →
      (∀ (hne : es ≠ []), inB (es.getLast hne).2.2 = false) →
      ((extractRuns inB es).flatMap fun R => extractRuns inC R.allEdges) = extractRuns inC es := by
  have hgen : ∀ (es : List (ℕ × (α × α)))
      (curB : Option ((ℕ × (α × α)) × List (ℕ × (α × α)))),
      IsEdgeChain es →
      RunAccInv inB curB es →
      (∀ (hne : es ≠ []), inB (es.getLast hne).2.2 = false) →
      ((extractRunsGo inB curB es).flatMap fun R => extractRuns inC R.allEdges) =
        extractRuns inC ((match curB with | none => [] | some (tIn, acc) => tIn :: acc) ++ es) := by
    intro es
    induction es with
    | nil =>
      intro curB _ hinv _
      cases curB with
      | none => simp [extractRunsGo, extractRuns]
      | some _ => exact False.elim hinv
    | cons t ts ih =>
      intro curB hch hinv hlast
      have hch_ts := isEdgeChain_of_append_right (l₁ := [t]) hch
      have hlast_ts : ∀ (hne : ts ≠ []), inB (ts.getLast hne).2.2 = false := fun hne => by
        have := hlast (List.cons_ne_nil t ts); simpa [List.getLast_cons hne] using this
      cases curB with
      | none =>
        have ht1 : inB t.2.1 = false := hinv
        cases ht2 : inB t.2.2 with
        | false =>
          have hinv' : RunAccInv inB none ts := by
            cases ts with
            | nil => trivial
            | cons t' ts' => dsimp only [RunAccInv]; rw [← hch.1]; exact ht2
          have hrec := ih none hch_ts hinv' hlast_ts
          have hc1 : inC t.2.1 = false := hsub _ ht1
          have hc2 : inC t.2.2 = false := hsub _ ht2
          simpa [extractRunsGo, extractRuns, ht1, ht2, hc1, hc2] using hrec
        | true =>
          have hts_ne : ts ≠ [] := tail_ne_nil_of_true_last ht2 hlast
          have hinv' : RunAccInv inB (some (t, [])) ts := by
            cases ts with
            | nil => exact absurd rfl hts_ne
            | cons t' ts' => exact ⟨ht1, ht2, by simp, ⟨hch.1, trivial⟩⟩
          have hrec := ih (some (t, [])) hch_ts hinv' hlast_ts
          simpa [extractRunsGo, ht1, ht2] using hrec
      | some p =>
        cases p with
        | mk tIn acc =>
        cases ht2 : inB t.2.2 with
        | true =>
          have ⟨_, hinv'⟩ := runAccInv_step_some_true hch hinv ht2 hlast
          have hrec := ih (some (tIn, acc ++ [t])) hch_ts hinv' hlast_ts
          simpa [extractRunsGo, ht2, List.append_assoc] using hrec
        | false =>
          obtain ⟨hIn1, _, _, hch_acc⟩ := hinv
          have hrec := ih none hch_ts (runAccInv_step_false hch ht2) hlast_ts
          have hsplit := extractRuns_append inC (es₁ := tIn :: (acc ++ [t])) (es₂ := ts)
            hch_acc
            (fun _ => hsub _ hIn1)
            (fun _ => by simpa [List.getLast_append_of_ne_nil] using hsub _ ht2)
          simp only [extractRunsGo, ht2, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
          rw [hrec]
          simpa [BoxRun.allEdges, List.append_assoc, List.cons_append] using hsplit.symm
  intro es hch hst hlt
  have hinv : RunAccInv inB none es := by
    cases es with
    | nil => trivial
    | cons t ts => exact hst (List.cons_ne_nil t ts)
  simpa [extractRuns] using hgen es none hch hinv hlt

/-! ### Unified Alternating Child-Block Splitter (`splitRunBlocksGo`) -/

/-- Splits a contiguous sequence of edges inside `b = child1 ⊎ child2` into alternating maximal
blocks `(isChild1, subRun)`. Used both for splitting an open `BoxRun` (Case 2) and for splitting
a fully-contained cycle starting at a `child2 → child1` wall crossing (Case 1c). -/
@[expose] def splitRunBlocksGo {α : Type*} (inC1 : α → Bool) :
    Bool → (ℕ × (α × α)) → List (ℕ × (α × α)) → (ℕ × (α × α)) →
    List (ℕ × (α × α)) → List (Bool × BoxRun α)
  | curSide, curIn, curAcc, finalOut, [] =>
    [(curSide, ⟨curIn, curAcc, finalOut⟩)]
  | curSide, curIn, curAcc, finalOut, t :: ts =>
    if inC1 t.2.2 == curSide then
      splitRunBlocksGo inC1 curSide curIn (curAcc ++ [t]) finalOut ts
    else
      (curSide, ⟨curIn, curAcc, t⟩) ::
        splitRunBlocksGo inC1 (!curSide) t [] finalOut ts

/-- Splits an open `inB`-run `R` into alternating `(isChild1, subRun)` blocks. -/
@[expose] def splitRunBlocks {α : Type*} (inC1 : α → Bool) (R : BoxRun α) :
    List (Bool × BoxRun α) :=
  splitRunBlocksGo inC1 (inC1 R.inEdge.2.2) R.inEdge [] R.outEdge R.innerEdges

/-- Adjacent block alternation and shared-edge linkage invariant on a nonempty block list. -/
@[expose] def IsAltBlocks {α : Type*} (inC1 : α → Bool) : List (Bool × BoxRun α) → Prop
  | [] => True
  | [_] => True
  | b₁ :: b₂ :: bs =>
    b₁.1 ≠ b₂.1 ∧ b₁.2.outEdge = b₂.2.inEdge ∧
    inC1 b₁.2.outEdge.2.1 = b₁.1 ∧ inC1 b₁.2.outEdge.2.2 = b₂.1 ∧
    IsAltBlocks inC1 (b₂ :: bs)

theorem splitRunBlocksGo_chain_props {α : Type*} (inC1 : α → Bool) :
    ∀ (ts : List (ℕ × (α × α))) (curSide : Bool) (curIn : ℕ × (α × α))
      (curAcc : List (ℕ × (α × α))) (finalOut : ℕ × (α × α)),
      IsEdgeChain (curIn :: curAcc ++ ts) →
      inC1 curIn.2.2 = curSide →
      (∀ e ∈ curAcc, inC1 e.2.2 = curSide) →
      let blocks := splitRunBlocksGo inC1 curSide curIn curAcc finalOut ts
      ∃ (hd : Bool × BoxRun α) (tl : List (Bool × BoxRun α)),
        blocks = hd :: tl ∧
        hd.1 = curSide ∧ hd.2.inEdge = curIn ∧
        ((hd :: tl).getLast (List.cons_ne_nil _ _)).2.outEdge = finalOut ∧
        ((hd :: tl).getLast (List.cons_ne_nil _ _)).1 =
          (match ts.getLast? with | none => curSide | some tLast => inC1 tLast.2.2) ∧
        IsAltBlocks inC1 (hd :: tl) := by
  intro ts
  induction ts with
  | nil =>
    intro curSide curIn curAcc finalOut _ _ _
    exact ⟨(curSide, ⟨curIn, curAcc, finalOut⟩), [], rfl, rfl, rfl, rfl, rfl, trivial⟩
  | cons t ts ih =>
    intro curSide curIn curAcc finalOut hch hIn hacc
    have ht1 : inC1 t.2.1 = curSide := isEdgeChain_acc_src hch hIn hacc
    have hch_next : IsEdgeChain (curIn :: (curAcc ++ [t]) ++ ts) := by
      simpa [List.append_assoc] using hch
    have hch_t : IsEdgeChain (t :: ts) := isEdgeChain_of_append_right (l₁ := curIn :: curAcc) hch
    cases heq : (inC1 t.2.2 == curSide) with
    | true =>
      have ht2 : inC1 t.2.2 = curSide := eq_of_beq heq
      have hacc' : ∀ e ∈ curAcc ++ [t], inC1 e.2.2 = curSide := fun e he => by
        rcases List.mem_append.mp he with he1 | he2
        · exact hacc e he1
        · rw [List.mem_singleton] at he2; subst he2; exact ht2
      obtain ⟨hd, tl, hbl, hhd1, hhdIn, hlastOut, hlastSide, halt⟩ :=
        ih curSide curIn (curAcc ++ [t]) finalOut hch_next hIn hacc'
      have hstep : splitRunBlocksGo inC1 curSide curIn curAcc finalOut (t :: ts) =
          splitRunBlocksGo inC1 curSide curIn (curAcc ++ [t]) finalOut ts := by
        simp [splitRunBlocksGo, heq]
      rw [hstep, hbl]
      refine ⟨hd, tl, rfl, hhd1, hhdIn, hlastOut, ?_, halt⟩
      rw [hlastSide]
      cases ts with
      | nil => simp [ht2]
      | cons _ _ => simp
    | false =>
      have ht2 : inC1 t.2.2 = !curSide := by
        cases h1 : inC1 t.2.2 <;> cases curSide <;> simp_all
      obtain ⟨hd, tl, hbl, hhd1, hhdIn, hlastOut, hlastSide, halt⟩ :=
        ih (!curSide) t [] finalOut hch_t ht2 (by simp)
      have hstep : splitRunBlocksGo inC1 curSide curIn curAcc finalOut (t :: ts) =
          (curSide, ⟨curIn, curAcc, t⟩) :: (hd :: tl) := by
        simp [splitRunBlocksGo, heq, hbl]
      rw [hstep]
      refine ⟨(curSide, ⟨curIn, curAcc, t⟩), hd :: tl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · simpa [List.getLast_cons (List.cons_ne_nil hd tl)] using hlastOut
      · rw [List.getLast_cons (List.cons_ne_nil hd tl), hlastSide]
        cases ts with
        | nil => simp [ht2]
        | cons u us =>
          simp only [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil u us)]
      · refine ⟨?_, hhdIn.symm, ht1, ?_, halt⟩
        · rw [hhd1]; cases curSide <;> simp
        · rw [hhd1]; exact ht2

private theorem splitRunBlocksGo_filter_eq_append {α : Type*} (inC1 inT : α → Bool)
    (target : Bool) :
    ∀ (ts : List (ℕ × (α × α))) (curSide : Bool) (curIn : ℕ × (α × α))
      (curAcc : List (ℕ × (α × α))) (finalOut : ℕ × (α × α)),
      IsEdgeChain (curIn :: curAcc ++ ts) →
      inC1 curIn.2.2 = curSide →
      (∀ e ∈ curAcc, inC1 e.2.2 = curSide) →
      (inC1 curIn.2.2 == target) = inT curIn.2.2 →
      (∀ e ∈ curAcc, (inC1 e.2.2 == target) = inT e.2.2) →
      (∀ e ∈ ts, (inC1 e.2.1 == target) = inT e.2.1 ∧ (inC1 e.2.2 == target) = inT e.2.2) →
      inT finalOut.2.2 = false →
      ((splitRunBlocksGo inC1 curSide curIn curAcc finalOut ts).filter
          (fun b => b.1 == target)).map Prod.snd =
        extractRunsGo inT (if curSide == target then some (curIn, curAcc) else none)
          (ts ++ [finalOut]) := by
  intro ts
  induction ts with
  | nil =>
    intro curSide curIn curAcc finalOut _ _ _ _ _ _ hfin
    cases hst : (curSide == target) <;> simp [splitRunBlocksGo, extractRunsGo, hst, hfin]
  | cons t ts ih =>
    intro curSide curIn curAcc finalOut hch hIn hacc hmIn hmAcc hmTs hfin
    have ht1 : inC1 t.2.1 = curSide := isEdgeChain_acc_src hch hIn hacc
    have ht1T : inT t.2.1 = (curSide == target) := by
      rw [← (hmTs t List.mem_cons_self).1, ht1]
    have ht2T : inT t.2.2 = (inC1 t.2.2 == target) := (hmTs t List.mem_cons_self).2.symm
    have hch_next : IsEdgeChain (curIn :: (curAcc ++ [t]) ++ ts) := by
      simpa [List.append_assoc] using hch
    have hch_t : IsEdgeChain (t :: ts) := isEdgeChain_of_append_right (l₁ := curIn :: curAcc) hch
    have hmTs' : ∀ e ∈ ts, (inC1 e.2.1 == target) = inT e.2.1 ∧
        (inC1 e.2.2 == target) = inT e.2.2 := fun e he => hmTs e (List.mem_cons_of_mem t he)
    cases heq : (inC1 t.2.2 == curSide) with
    | true =>
      have ht2 : inC1 t.2.2 = curSide := eq_of_beq heq
      have hacc' : ∀ e ∈ curAcc ++ [t], inC1 e.2.2 = curSide := fun e he => by
        rcases List.mem_append.mp he with he1 | he2
        · exact hacc e he1
        · rw [List.mem_singleton] at he2; rw [he2]; exact ht2
      have hmAcc' : ∀ e ∈ curAcc ++ [t], (inC1 e.2.2 == target) = inT e.2.2 := fun e he => by
        rcases List.mem_append.mp he with he1 | he2
        · exact hmAcc e he1
        · rw [List.mem_singleton] at he2; rw [he2]; exact (hmTs t List.mem_cons_self).2
      have hrec :=
        ih curSide curIn (curAcc ++ [t]) finalOut hch_next hIn hacc' hmIn hmAcc' hmTs' hfin
      simp only [splitRunBlocksGo, heq, ↓reduceIte, List.cons_append]
      rw [hrec]
      cases hst : (curSide == target)
      · simp only [Bool.false_eq_true, ↓reduceIte, extractRunsGo, ht1T, ht2T, ht2, hst,
          Bool.not_false, Bool.and_false]
      · simp only [↓reduceIte, extractRunsGo, ht2T, ht2, hst]
    | false =>
      have ht2 : inC1 t.2.2 = !curSide := by
        revert heq; generalize inC1 t.2.2 = a; generalize curSide = c
        cases a <;> cases c <;> decide
      have hrec := ih (!curSide) t [] finalOut hch_t ht2 (by simp)
        (hmTs t List.mem_cons_self).2 (by simp) hmTs' hfin
      simp only [splitRunBlocksGo, heq, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
        List.cons_append]
      cases hst : (curSide == target) with
      | true =>
        have hnst : ((!curSide) == target) = false := by
          revert hst; generalize curSide = c; generalize target = g; cases c <;> cases g <;> decide
        simp only [↓reduceIte, List.map_cons]
        rw [hrec]
        simp only [hnst, Bool.false_eq_true, ↓reduceIte, extractRunsGo, ht2T, ht2]
      | false =>
        have hnst : ((!curSide) == target) = true := by
          revert hst; generalize curSide = c; generalize target = g; cases c <;> cases g <;> decide
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hrec]
        simp only [hnst, ↓reduceIte, extractRunsGo, ht1T, ht2T, ht2, hst, Bool.not_false,
          Bool.and_self]

private theorem splitRunBlocksGo_filter_eq_nil {α : Type*} (inC1 : α → Bool) (target : Bool) :
    ∀ (ts : List (ℕ × (α × α))) (curSide : Bool) (curIn : ℕ × (α × α))
      (curAcc : List (ℕ × (α × α))) (finalOut : ℕ × (α × α)),
      IsEdgeChain (curIn :: curAcc ++ ts) →
      inC1 curIn.2.2 = curSide →
      (∀ e ∈ curAcc, inC1 e.2.2 = curSide) →
      ((match ts.getLast? with | none => curSide | some tLast => inC1 tLast.2.2) == target) =
        false →
      let inT : α → Bool := fun v => inC1 v == target
      ((splitRunBlocksGo inC1 curSide curIn curAcc finalOut ts).filter
          (fun b => b.1 == target)).map Prod.snd =
        extractRunsGo inT (if curSide == target then some (curIn, curAcc) else none) ts := by
  intro ts
  induction ts with
  | nil =>
    intro curSide curIn curAcc finalOut _ _ _ hlast
    simp only [List.getLast?_nil] at hlast
    simp only [splitRunBlocksGo, List.filter_cons, List.filter_nil, hlast, Bool.false_eq_true,
      ↓reduceIte, List.map_nil, extractRunsGo]
  | cons t ts ih =>
    intro curSide curIn curAcc finalOut hch hIn hacc hlast
    have ht1 : inC1 t.2.1 = curSide := isEdgeChain_acc_src hch hIn hacc
    have hch_next : IsEdgeChain (curIn :: (curAcc ++ [t]) ++ ts) := by
      simpa [List.append_assoc] using hch
    have hch_t : IsEdgeChain (t :: ts) := isEdgeChain_of_append_right (l₁ := curIn :: curAcc) hch
    cases heq : (inC1 t.2.2 == curSide) with
    | true =>
      have ht2 : inC1 t.2.2 = curSide := eq_of_beq heq
      have hacc' : ∀ e ∈ curAcc ++ [t], inC1 e.2.2 = curSide := fun e he => by
        rcases List.mem_append.mp he with he1 | he2
        · exact hacc e he1
        · rw [List.mem_singleton] at he2; rw [he2]; exact ht2
      have hlast' : ((match ts.getLast? with | none => curSide | some tLast => inC1 tLast.2.2) ==
          target) = false := by
        cases ts with
        | nil => simpa [ht2] using hlast
        | cons u us =>
          simp only [List.getLast?_cons_cons,
            List.getLast?_eq_some_getLast (List.cons_ne_nil u us)] at hlast ⊢
          exact hlast
      have hrec := ih curSide curIn (curAcc ++ [t]) finalOut hch_next hIn hacc' hlast'
      simp only [splitRunBlocksGo, heq, ↓reduceIte]
      rw [hrec]
      cases hst : (curSide == target)
      · simp only [Bool.false_eq_true, ↓reduceIte, extractRunsGo, ht1, ht2, hst, Bool.not_false,
          Bool.and_false]
      · simp only [↓reduceIte, extractRunsGo, ht2, hst]
    | false =>
      have ht2 : inC1 t.2.2 = !curSide := by
        revert heq; generalize inC1 t.2.2 = a; generalize curSide = c
        cases a <;> cases c <;> decide
      have hlast' : ((match ts.getLast? with | none => !curSide | some tLast => inC1 tLast.2.2) ==
          target) = false := by
        cases ts with
        | nil => simpa [ht2] using hlast
        | cons u us =>
          simp only [List.getLast?_cons_cons,
            List.getLast?_eq_some_getLast (List.cons_ne_nil u us)] at hlast ⊢
          exact hlast
      have hrec := ih (!curSide) t [] finalOut hch_t ht2 (by simp) hlast'
      simp only [splitRunBlocksGo, heq, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      cases hst : (curSide == target) with
      | true =>
        have hnst : ((!curSide) == target) = false := by
          revert hst; generalize curSide = c; generalize target = g; cases c <;> cases g <;> decide
        simp only [↓reduceIte, List.map_cons]
        rw [hrec]
        simp only [hnst, Bool.false_eq_true, ↓reduceIte, extractRunsGo, ht2]
      | false =>
        have hnst : ((!curSide) == target) = true := by
          revert hst; generalize curSide = c; generalize target = g; cases c <;> cases g <;> decide
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hrec]
        simp only [hnst, ↓reduceIte, extractRunsGo, ht1, ht2, hst, Bool.not_false, Bool.and_self]

/-- Open-run splitting theorem (Case 2): splitting a valid `inB`-run `R` via `splitRunBlocks inC1 R`
produces a nonempty alternating block list whose `true`-blocks equal `extractRuns inC1 R.allEdges`
and whose `false`-blocks equal `extractRuns inC2 R.allEdges`. -/
theorem splitRunBlocks_open_spec {α : Type*} (inB inC1 inC2 : α → Bool)
    (hpart : ∀ v, (inB v = true → inC1 v = !inC2 v) ∧
      (inB v = false → inC1 v = false ∧ inC2 v = false))
    {R : BoxRun α}
    (hch : IsEdgeChain R.allEdges)
    (hIn1 : inB R.inEdge.2.1 = false) (hIn2 : inB R.inEdge.2.2 = true)
    (hOut2 : inB R.outEdge.2.2 = false)
    (hInn : ∀ e ∈ R.innerEdges, inB e.2.1 = true ∧ inB e.2.2 = true) :
    let blocks := splitRunBlocks inC1 R
    (∃ hd tl, blocks = hd :: tl ∧
      hd.2.inEdge = R.inEdge ∧
      ((hd :: tl).getLast (List.cons_ne_nil _ _)).2.outEdge = R.outEdge ∧
      IsAltBlocks inC1 (hd :: tl)) ∧
    (blocks.filter Prod.fst).map Prod.snd = extractRuns inC1 R.allEdges ∧
    (blocks.filter fun b => !b.1).map Prod.snd = extractRuns inC2 R.allEdges := by
  have hch_pre : IsEdgeChain (R.inEdge :: [] ++ R.innerEdges) := by
    have := isEdgeChain_of_append_left (l₁ := R.inEdge :: R.innerEdges) (l₂ := [R.outEdge])
      (by simpa [BoxRun.allEdges] using hch)
    simpa using this
  obtain ⟨hd, tl, hbl, _, hhdIn, hlastOut, _, halt⟩ :=
    splitRunBlocksGo_chain_props inC1 R.innerEdges (inC1 R.inEdge.2.2) R.inEdge [] R.outEdge
      hch_pre rfl (by simp)
  have h1 : ((splitRunBlocks inC1 R).filter Prod.fst).map Prod.snd =
      extractRuns inC1 R.allEdges := by
    have hfilt := splitRunBlocksGo_filter_eq_append inC1 inC1 true R.innerEdges
      (inC1 R.inEdge.2.2) R.inEdge [] R.outEdge hch_pre rfl (by simp)
      (by simp) (by simp) (fun e _ => by simp) (hpart _ |>.2 hOut2).1
    have hbeq : (fun b : Bool × BoxRun α => b.1 == true) = Prod.fst := by
      funext b; cases b.1 <;> rfl
    rw [hbeq] at hfilt
    unfold splitRunBlocks
    rw [hfilt]
    unfold extractRuns BoxRun.allEdges
    have hInC1_1 : inC1 R.inEdge.2.1 = false := (hpart _).2 hIn1 |>.1
    have hft : (false == true) = false := rfl
    cases hInC1_2 : inC1 R.inEdge.2.2 <;>
      simp only [hInC1_1, hInC1_2, extractRunsGo, Bool.not_false, Bool.and_false, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hft]
  have h2 : ((splitRunBlocks inC1 R).filter fun b => !b.1).map Prod.snd =
      extractRuns inC2 R.allEdges := by
    have hm : ∀ v, inB v = true → (inC1 v == false) = inC2 v := fun v hv => by
      have := (hpart v).1 hv; cases h1 : inC1 v <;> cases h2 : inC2 v <;> simp_all
    have hfilt := splitRunBlocksGo_filter_eq_append inC1 inC2 false R.innerEdges
      (inC1 R.inEdge.2.2) R.inEdge [] R.outEdge hch_pre rfl (by simp)
      (hm _ hIn2) (by simp)
      (fun e he => ⟨hm _ (hInn e he).1, hm _ (hInn e he).2⟩)
      (hpart _ |>.2 hOut2).2
    have hbeq : (fun b : Bool × BoxRun α => b.1 == false) = (fun b => !b.1) := by
      funext b; cases b.1 <;> rfl
    rw [hbeq] at hfilt
    unfold splitRunBlocks
    rw [hfilt]
    unfold extractRuns BoxRun.allEdges
    have hInC2_1 : inC2 R.inEdge.2.1 = false := (hpart _).2 hIn1 |>.2
    have hInC2_2 := hm _ hIn2
    have htf : (true == false) = false := rfl
    cases hInC1_2 : inC1 R.inEdge.2.2
    · rw [hInC1_2] at hInC2_2
      simp only [beq_self_eq_true, ↓reduceIte, extractRunsGo, hInC2_1, ← hInC2_2,
        Bool.not_false, Bool.and_self]
    · rw [hInC1_2] at hInC2_2
      simp only [htf, Bool.false_eq_true, ↓reduceIte, extractRunsGo, hInC2_1, ← hInC2_2,
        Bool.not_false, Bool.and_false]
  exact ⟨⟨hd, tl, hbl, hhdIn, hlastOut, halt⟩, h1, h2⟩

/-- Full-cycle splitting theorem (Case 1c): splitting a cyclic chain `t₀ :: ts` contained in
`child1 ⊎ child2` starting at a `child2 → child1` wall crossing `t₀` produces an alternating cycle
of blocks whose `true`-blocks equal `extractRuns inC1 (t₀ :: ts)` and whose `false`-blocks equal
`extractRuns inC2 (ts ++ [t₀])`. -/
theorem splitRunBlocks_cycle_spec {α : Type*} (inC1 inC2 : α → Bool)
    {t₀ : ℕ × (α × α)} {ts : List (ℕ × (α × α))}
    (hc : IsCyclicChain (t₀ :: ts))
    (hcomp : ∀ t ∈ t₀ :: ts, inC1 t.2.1 = !inC2 t.2.1 ∧ inC1 t.2.2 = !inC2 t.2.2)
    (ht1 : inC1 t₀.2.1 = false) (ht2 : inC1 t₀.2.2 = true) :
    let blocks := splitRunBlocksGo inC1 true t₀ [] t₀ ts
    (∃ hd tl, blocks = hd :: tl ∧ tl ≠ [] ∧
      hd.1 = true ∧ hd.2.inEdge = t₀ ∧
      ((hd :: tl).getLast (List.cons_ne_nil _ _)).1 = false ∧
      ((hd :: tl).getLast (List.cons_ne_nil _ _)).2.outEdge = t₀ ∧
      IsAltBlocks inC1 (hd :: tl)) ∧
    (blocks.filter Prod.fst).map Prod.snd = extractRuns inC1 (t₀ :: ts) ∧
    (blocks.filter fun b => !b.1).map Prod.snd = extractRuns inC2 (ts ++ [t₀]) := by
  obtain ⟨t₁, ts₁, heq, hch, hlast⟩ := hc
  injection heq with h1 h2; subst h1; subst h2
  have hts_ne : ts ≠ [] := by
    intro hnil; subst hnil
    simp only [List.getLast_singleton] at hlast
    rw [hlast, ht1] at ht2; exact Bool.noConfusion ht2
  have hts_last : (match ts.getLast? with | none => true | some tL => inC1 tL.2.2) = false := by
    rw [List.getLast?_eq_some_getLast hts_ne]
    simpa [List.getLast_cons hts_ne, ht1] using congrArg inC1 hlast
  obtain ⟨hd, tl, hbl, hhd1, hhdIn, hlastOut, hlastSide, halt⟩ :=
    splitRunBlocksGo_chain_props inC1 ts true t₀ [] t₀ (by simpa using hch) ht2 (by simp)
  have hlastF : ((hd :: tl).getLast (List.cons_ne_nil _ _)).1 = false := by
    rw [hlastSide]; exact hts_last
  have htl_ne : tl ≠ [] := by
    intro hnil; subst hnil; simp [hhd1] at hlastF
  have h1 : ((splitRunBlocksGo inC1 true t₀ [] t₀ ts).filter Prod.fst).map Prod.snd =
      extractRuns inC1 (t₀ :: ts) := by
    have hfilt := splitRunBlocksGo_filter_eq_nil inC1 true ts true t₀ [] t₀
      (by simpa using hch) ht2 (by simp) (by rw [hts_last]; rfl)
    have hbeq : (fun b : Bool × BoxRun α => b.1 == true) = Prod.fst := by
      funext b; cases b.1 <;> rfl
    have hinT : (fun v : α => inC1 v == true) = inC1 := by funext v; cases inC1 v <;> rfl
    rw [hbeq, hinT] at hfilt
    rw [hfilt]
    simp only [extractRuns, extractRunsGo, ht1, ht2, Bool.not_false, Bool.and_self,
      beq_self_eq_true, ↓reduceIte]
  have h2 : ((splitRunBlocksGo inC1 true t₀ [] t₀ ts).filter fun b => !b.1).map Prod.snd =
      extractRuns inC2 (ts ++ [t₀]) := by
    have hm : ∀ v, inC1 v = !inC2 v → (inC1 v == false) = inC2 v := fun v hv => by
      cases h1 : inC1 v <;> cases h2 : inC2 v <;> simp_all
    have ht2_c2 : inC2 t₀.2.2 = false := by
      have h := (hcomp t₀ List.mem_cons_self).2
      rw [ht2] at h
      revert h; generalize inC2 t₀.2.2 = c; cases c <;> decide
    have hfilt := splitRunBlocksGo_filter_eq_append inC1 inC2 false ts true t₀ [] t₀
      (by simpa using hch) ht2 (by simp)
      (hm _ (hcomp t₀ List.mem_cons_self).2) (by simp)
      (fun e he => ⟨hm _ (hcomp e (List.mem_cons_of_mem _ he)).1,
        hm _ (hcomp e (List.mem_cons_of_mem _ he)).2⟩)
      ht2_c2
    have hbeq : (fun b : Bool × BoxRun α => b.1 == false) = (fun b => !b.1) := by
      funext b; cases b.1 <;> rfl
    rw [hbeq] at hfilt
    have htf : (true == false) = false := rfl
    simpa only [extractRuns, htf, Bool.false_eq_true, ↓reduceIte] using hfilt
  exact ⟨⟨hd, tl, hbl, htl_ne, hhd1, hhdIn, hlastF, hlastOut, halt⟩, h1, h2⟩

end Papers.arxiv_2209_05520
