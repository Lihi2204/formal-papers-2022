module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Euler dynamic H-trails in edge-colored graphs", arXiv:2207.03623,
   https://arxiv.org/abs/2207.03623. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03623.Defs

/-!
# Cyclic Dart Representation of Closed Dynamic H-Trails

This module formalizes the cyclic dart representation of closed dynamic `H`-trails modulo cyclic
rotation for Galeana-Sánchez and Vilchis-Alfaro, "Euler dynamic H-trails in edge-colored graphs":
dart step relations, valid cyclic dart sequences, grouping into maximal constant-endpoint dart
runs, round-trip conversions (`toDartSeq`, `ofDartSeq`), and the bijection
`closedDynamicHTrailClassEquivDartCycle` between cyclic equivalence classes.

## Main declarations

* `DynamicStep`, `IsValidDartCycle`: step adjacency between consecutive directed darts and
  validity conditions for a cyclic dart sequence.
* `DynamicDartSeq`, `DynamicDartSeq.edges`, `DynamicDartSeq.IsEuler`: valid cyclic dart sequences
  and their Euler predicate.
* `toDartSeq`, `groupDartRuns`, `runsToBlocks`, `ofDartSeqRes`, `ofDartSeq`: conversions between
  closed dynamic `H`-trails and valid cyclic dart sequences.
* `closedDynamicHTrailSetoid`, `ClosedDynamicHTrailClass`, `dynamicDartCycleSetoid`,
  `DynamicDartCycleClass`, `closedDynamicHTrailClassEquivDartCycle`: quotient classes modulo cyclic
  rotation and their equivalence.

## Source correspondence

Source: `main.tex` (arXiv:2207.03623v1):

* Section 3 (cyclic representation of closed dynamic `H`-trails): `DynamicStep`,
  `IsValidDartCycle`, `DynamicDartSeq`, `toDartSeq`, `ofDartSeq`, `ClosedDynamicHTrailClass`,
  `DynamicDartCycleClass`, `closedDynamicHTrailClassEquivDartCycle`.

## Formalization Notes

None.
-/

@[expose] public section

open Graph Set
open scoped Graph

namespace Papers.arxiv_2207_03623

variable {α β γ δ : Type*}

/-! ### Cyclic Dart Representation and Equivalence -/

section DartCycle
variable {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}

/-- Step relation between consecutive darts `d₁, d₂ : α × α × β` of a closed dynamic `H`-walk:
either `d₁` and `d₂` traverse parallel edges in the same orientation `(u, v)`, or `d₁` terminates
at the start vertex of `d₂` (`d₁.2.1 = d₂.1`) with `H`-adjacent edge colors. -/
def DynamicStep (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (d₁ d₂ : α × α × β) : Prop :=
  (d₁.1 = d₂.1 ∧ d₁.2.1 = d₂.2.1) ∨ (d₁.2.1 = d₂.1 ∧ ∀ (h₁ : d₁.2.2 ∈ E(G)) (h₂ : d₂.2.2 ∈ E(G)),
    H.Adj (c ⟨d₁.2.2, h₁⟩).1 (c ⟨d₂.2.2, h₂⟩).1)
theorem dynamicStep_def (d₁ d₂ : α × α × β) : DynamicStep G H c d₁ d₂ ↔
    (d₁.1 = d₂.1 ∧ d₁.2.1 = d₂.2.1) ∨ (d₁.2.1 = d₂.1 ∧ ∀ (h₁ : d₁.2.2 ∈ E(G)) (h₂ : d₂.2.2 ∈ E(G)),
      H.Adj (c ⟨d₁.2.2, h₁⟩).1 (c ⟨d₂.2.2, h₂⟩).1) := Iff.rfl

/-- Validity predicate for a cyclic dart list representing a closed dynamic `H`-trail. -/
def IsValidDartCycle (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (D : List (α × α × β)) : Prop :=
  2 ≤ D.length ∧ (D.map (·.2.2)).Nodup ∧ (∀ d ∈ D, G.IsLink d.2.2 d.1 d.2.1) ∧
    D.IsChain (DynamicStep G H c) ∧
    ∀ (hne : D ≠ []), DynamicStep G H c (D.getLast hne) (D.head hne)
theorem isValidDartCycle_def (D : List (α × α × β)) : IsValidDartCycle G H c D ↔
    2 ≤ D.length ∧ (D.map (·.2.2)).Nodup ∧ (∀ d ∈ D, G.IsLink d.2.2 d.1 d.2.1) ∧
      D.IsChain (DynamicStep G H c) ∧
      ∀ (hne : D ≠ []), DynamicStep G H c (D.getLast hne) (D.head hne) := Iff.rfl

private theorem cyclicChain_rotate_one {X : Type*} (R : X → X → Prop) {l : List X}
    (h : l.IsChain R ∧ ∀ hne : l ≠ [], R (l.getLast hne) (l.head hne)) :
    (l.rotate 1).IsChain R ∧
      ∀ hne : l.rotate 1 ≠ [], R ((l.rotate 1).getLast hne) ((l.rotate 1).head hne) := by
  rcases l with _ | ⟨a, tl⟩
  · simp
  · rcases eq_or_ne tl [] with rfl | htl
    · simpa using h
    · have hlast : R (tl.getLast htl) a := by simpa [List.getLast_cons htl] using h.2 (by simp)
      have hstep := (List.isChain_cons.mp h.1).1
      simp only [List.head?_eq_some_head htl, Option.mem_some_iff] at hstep
      refine ⟨?_, fun _ ↦ ?_⟩
      · simpa using (List.isChain_cons.mp h.1).2.append (by simp) fun x hx y hy ↦ by
          rw [List.getLast?_eq_some_getLast htl, Option.mem_some_iff] at hx
          simp only [List.head?_cons, Option.mem_some_iff] at hy; subst x y; exact hlast
      · simp only [List.rotate_cons_succ, List.rotate_zero, List.getLast_append_singleton,
          List.head_append_of_ne_nil htl]; exact hstep _ rfl

private theorem cyclicChain_rotate {X : Type*} (R : X → X → Prop) {l : List X} (n : ℕ)
    (h : l.IsChain R ∧ ∀ hne : l ≠ [], R (l.getLast hne) (l.head hne)) :
    (l.rotate n).IsChain R ∧
      ∀ hne : l.rotate n ≠ [], R ((l.rotate n).getLast hne) ((l.rotate n).head hne) := by
  induction n generalizing l with | zero => simpa using h | succ n ih =>
    rw [Nat.add_comm n 1, ← List.rotate_rotate]; exact ih (cyclicChain_rotate_one R h)

theorem isValidDartCycle_isRotated {D₁ D₂ : List (α × α × β)} (hrot : D₁.IsRotated D₂) :
    IsValidDartCycle G H c D₁ ↔ IsValidDartCycle G H c D₂ := by
  have imp {A B : List (α × α × β)} (h : A.IsRotated B) (hA : IsValidDartCycle G H c A) :
      IsValidDartCycle G H c B := by
    obtain ⟨n, rfl⟩ := h
    have hc := cyclicChain_rotate (DynamicStep G H c) n ⟨hA.2.2.2.1, hA.2.2.2.2⟩
    exact ⟨by simpa [(List.IsRotated.forall A n).perm.length_eq] using hA.1,
      ((List.IsRotated.forall A n).map (·.2.2)).nodup_iff.mpr hA.2.1,
      fun d hd ↦ hA.2.2.1 d ((List.IsRotated.forall A n).mem_iff.mp hd), hc.1, hc.2⟩
  exact ⟨imp hrot, imp hrot.symm⟩

/-- Valid cyclic dart sequence representing a closed dynamic `H`-trail up to starting position. -/
@[ext]
structure DynamicDartSeq (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) where
  /-- Cyclic sequence of directed darts `(fst, snd, edge)`. -/
  darts : List (α × α × β)
  /-- Validity conditions of the cyclic dart sequence. -/
  valid : IsValidDartCycle G H c darts

/-- The list of edge identifiers traversed by a cyclic dart sequence. -/
def DynamicDartSeq.edges (D : DynamicDartSeq G H c) : List β := D.darts.map (·.2.2)
theorem DynamicDartSeq.edges_def (D : DynamicDartSeq G H c) :
    D.edges = D.darts.map (·.2.2) := rfl
/-- A cyclic dart sequence is Euler if it traverses every edge of `G`. -/
def DynamicDartSeq.IsEuler (D : DynamicDartSeq G H c) : Prop := ∀ e ∈ E(G), e ∈ D.edges
theorem DynamicDartSeq.isEuler_def (D : DynamicDartSeq G H c) :
    D.IsEuler ↔ ∀ e ∈ E(G), e ∈ D.edges := Iff.rfl

private theorem isChain_darts_const (u v : α) :
    ∀ l : List β, (l.map fun e ↦ (u, v, e)).IsChain (DynamicStep G H c)
  | [] => List.isChain_nil
  | [_] => List.isChain_singleton _
  | _ :: f :: tl => (isChain_darts_const u v (f :: tl)).cons fun _ hy ↦ by
      simp only [List.map_cons, List.head?_cons, Option.mem_some_iff] at hy
      subst hy; exact Or.inl ⟨rfl, rfl⟩
private theorem head_blocks_darts (bs : List (ParallelBlock G)) (hbs : bs ≠ [])
    (hne : (bs.flatMap ParallelBlock.darts) ≠ []) : (bs.flatMap ParallelBlock.darts).head hne =
      ((bs.head hbs).fst, (bs.head hbs).snd, (bs.head hbs).headEdge) := by
  rw [DynamicHWalk.head_flatMap_of_ne_nil ParallelBlock.darts bs hbs fun b _ ↦ b.darts_ne_nil]
  simp [ParallelBlock.darts_def, ParallelBlock.headEdge_def, List.head_map]
private theorem getLast_blocks_darts (bs : List (ParallelBlock G)) (hbs : bs ≠ [])
    (hne : (bs.flatMap ParallelBlock.darts) ≠ []) : (bs.flatMap ParallelBlock.darts).getLast hne =
      ((bs.getLast hbs).fst, (bs.getLast hbs).snd, (bs.getLast hbs).lastEdge) := by
  rw [DynamicHWalk.getLast_flatMap_of_ne_nil ParallelBlock.darts bs hbs fun b _ ↦ b.darts_ne_nil]
  simp [ParallelBlock.darts_def, ParallelBlock.lastEdge_def, List.getLast_map]

private theorem isChain_darts_blocks :
    ∀ (bs : List (ParallelBlock G)), bs.IsChain (fun b₁ b₂ ↦ b₁.snd = b₂.fst ∧
      ∀ (h₁ : b₁.lastEdge ∈ E(G)) (h₂ : b₂.headEdge ∈ E(G)),
        H.Adj (c ⟨b₁.lastEdge, h₁⟩).1 (c ⟨b₂.headEdge, h₂⟩).1) →
      (bs.flatMap ParallelBlock.darts).IsChain (DynamicStep G H c)
  | [], _ => by simp
  | [b], _ => by simpa [ParallelBlock.darts_def] using isChain_darts_const b.fst b.snd b.edges
  | b₁ :: b₂ :: rest, hch => by
    have ih := isChain_darts_blocks (b₂ :: rest) (List.isChain_cons.mp hch).2
    have hrel := (List.isChain_cons_cons.mp hch).1
    refine (isChain_darts_const b₁.fst b₁.snd b₁.edges).append ih fun x hx y hy ↦ ?_
    change x ∈ b₁.darts.getLast? at hx
    rw [List.getLast?_eq_some_getLast b₁.darts_ne_nil, Option.mem_some_iff] at hx
    have hne : (b₂ :: rest).flatMap ParallelBlock.darts ≠ [] := by simp [ParallelBlock.darts_ne_nil]
    change y ∈ ((b₂ :: rest).flatMap ParallelBlock.darts).head? at hy
    rw [List.head?_eq_some_head hne, Option.mem_some_iff] at hy
    rw [← hx, ← hy, head_blocks_darts (b₂ :: rest) (List.cons_ne_nil _ _) hne]
    simp only [ParallelBlock.darts_def, List.getLast_map, List.head_cons]
    exact Or.inr ⟨hrel.1, hrel.2⟩

/-- Convert a closed dynamic `H`-trail into its cyclic dart sequence. -/
def toDartSeq (W : DynamicHWalk G H c) (htr : W.IsTrail) (hcl : W.IsClosed) :
    DynamicDartSeq G H c where
  darts := W.darts
  valid := by
    rw [DynamicHWalk.isClosed_def] at hcl
    rw [DynamicHWalk.isTrail_def] at htr
    refine ⟨by simpa using hcl.1, by rw [DynamicHWalk.map_darts_edge]; exact htr,
      fun _ hd ↦ W.isLink_of_mem_darts hd, isChain_darts_blocks W.blocks W.chain_adj, fun hne ↦ ?_⟩
    rw [DynamicHWalk.list_head_eq_of_eq (DynamicHWalk.darts_eq_flatMap_darts W) hne,
      DynamicHWalk.list_getLast_eq_of_eq (DynamicHWalk.darts_eq_flatMap_darts W) hne,
      head_blocks_darts W.blocks W.blocks_ne_nil hne,
      getLast_blocks_darts W.blocks W.blocks_ne_nil hne]
    rcases hcl.2 with ⟨hfst, hadj⟩ | ⟨hsnd, hpar⟩
    · rw [DynamicHWalk.fst_def, DynamicHWalk.snd_def, DynamicHWalk.headBlock_def,
        DynamicHWalk.lastBlock_def] at hfst
      rw [DynamicHWalk.lastEdge_def, DynamicHWalk.firstEdge_def, DynamicHWalk.headBlock_def,
        DynamicHWalk.lastBlock_def] at hadj
      exact Or.inr ⟨hfst.symm, hadj⟩
    · exact Or.inl ⟨DynamicHWalk.isClosed_b_fst_eq W hsnd hpar, hsnd.symm⟩

@[simp] theorem toDartSeq_darts (W : DynamicHWalk G H c) (htr : W.IsTrail) (hcl : W.IsClosed) :
    (toDartSeq W htr hcl).darts = W.darts := rfl
theorem toDartSeq_isEuler_iff (W : DynamicHWalk G H c) (htr : W.IsTrail) (hcl : W.IsClosed) :
    (toDartSeq W htr hcl).IsEuler ↔ W.IsEuler := by
  simp [DynamicDartSeq.isEuler_def, DynamicDartSeq.edges_def, DynamicHWalk.isEuler_def, htr]

/-- Partition a list of darts into maximal contiguous runs with constant endpoint pair. -/
noncomputable def groupDartRuns : List (α × α × β) → List (List (α × α × β))
  | [] => []
  | d :: ds => match groupDartRuns ds with
    | [] => [[d]]
    | r :: rs => by
      classical
      exact if ∃ h : r ≠ [], d.1 = (r.head h).1 ∧ d.2.1 = (r.head h).2.1 then
        (d :: r) :: rs else [d] :: r :: rs

theorem groupDartRuns_flatten : ∀ l : List (α × α × β), (groupDartRuns l).flatten = l
  | [] => rfl
  | _ :: ds => by
    have ih := groupDartRuns_flatten ds; dsimp [groupDartRuns]
    match hm : groupDartRuns ds with
    | [] => rw [hm] at ih; simp only [List.flatten_nil] at ih; simp [ih]
    | _ :: _ =>
      dsimp; split_ifs
      · rw [List.flatten_cons, List.cons_append, ← List.flatten_cons, ← hm, ih]
      · rw [List.flatten_cons, ← hm, ih]; rfl

theorem groupDartRuns_ne_nil_mem :
    ∀ {l : List (α × α × β)} {r : List (α × α × β)}, r ∈ groupDartRuns l → r ≠ []
  | [], _, h => by simp [groupDartRuns] at h
  | _ :: ds, _, hr => by
    dsimp [groupDartRuns] at hr; match hm : groupDartRuns ds with
    | [] => rw [hm] at hr; simp_all
    | _ :: _ =>
      rw [hm] at hr; dsimp at hr; split_ifs at hr
      · exact (List.mem_cons.mp hr).elim (fun h ↦ by simp [h])
          fun h ↦ groupDartRuns_ne_nil_mem (hm ▸ List.mem_cons_of_mem _ h)
      · exact (List.mem_cons.mp hr).elim (fun h ↦ by simp [h])
          fun h ↦ groupDartRuns_ne_nil_mem (hm ▸ h)

theorem groupDartRuns_const :
    ∀ {l : List (α × α × β)} {r : List (α × α × β)} (_hr : r ∈ groupDartRuns l) (hne : r ≠ []),
      ∀ d ∈ r, d.1 = (r.head hne).1 ∧ d.2.1 = (r.head hne).2.1
  | [], _, hr, _ => by simp [groupDartRuns] at hr
  | _ :: ds, _, hr, hne => by
    dsimp [groupDartRuns] at hr; match hm : groupDartRuns ds with
    | [] => rw [hm] at hr; obtain rfl := List.mem_singleton.mp hr
            intro _ hx; simp [List.mem_singleton.mp hx]
    | _ :: _ =>
      rw [hm] at hr; dsimp at hr; split_ifs at hr with hc
      · rcases List.mem_cons.mp hr with rfl | hr'
        · intro _ hx; exact (List.mem_cons.mp hx).elim (fun h ↦ by simp [h]) fun hx' ↦
            let h0 := groupDartRuns_const (hm ▸ List.mem_cons_self) hc.1 _ hx'
            ⟨h0.1.trans hc.2.1.symm, h0.2.trans hc.2.2.symm⟩
        · exact groupDartRuns_const (hm ▸ List.mem_cons_of_mem _ hr') hne
      · exact (List.mem_cons.mp hr).elim (fun h _ hx ↦ by simp_all)
          fun h ↦ groupDartRuns_const (hm ▸ h) hne

theorem groupDartRuns_chain :
    ∀ {l : List (α × α × β)}, l.IsChain (DynamicStep G H c) →
      (groupDartRuns l).IsChain fun r₁ r₂ ↦ ∃ (h1 : r₁ ≠ []) (h2 : r₂ ≠ []),
        (r₁.getLast h1).2.1 = (r₂.head h2).1 ∧
        ∀ (h₁ : (r₁.getLast h1).2.2 ∈ E(G)) (h₂ : (r₂.head h2).2.2 ∈ E(G)),
          H.Adj (c ⟨(r₁.getLast h1).2.2, h₁⟩).1 (c ⟨(r₂.head h2).2.2, h₂⟩).1
  | [], _ => by simp [groupDartRuns]
  | d :: ds, hch => by
    have ih := groupDartRuns_chain (List.isChain_cons.mp hch).2; dsimp [groupDartRuns]
    match hm : groupDartRuns ds with
    | [] => simp
    | r0 :: rs =>
      have hr0 : r0 ≠ [] := groupDartRuns_ne_nil_mem (hm ▸ List.mem_cons_self)
      have hstep0 := (List.isChain_cons.mp hch).1
      rw [show ds = r0 ++ rs.flatten by simpa [hm] using (groupDartRuns_flatten ds).symm,
        List.head?_append_of_ne_nil _ hr0, List.head?_eq_some_head hr0] at hstep0
      have hst := hstep0 _ rfl; dsimp; split_ifs with hc
      · rw [hm] at ih; rcases List.isChain_cons.mp ih with ⟨hhead, htail⟩
        refine htail.cons fun r₁ hr₁ ↦ ?_; obtain ⟨_, h2, hrel⟩ := hhead r₁ hr₁
        exact ⟨List.cons_ne_nil _ _, h2, by simpa [List.getLast_cons hr0] using hrel⟩
      · have hnot : ¬ (d.1 = (r0.head hr0).1 ∧ d.2.1 = (r0.head hr0).2.1) := fun h ↦ hc ⟨hr0, h⟩
        refine (hm ▸ ih).cons fun r₁ hr₁ ↦ ?_
        rw [Option.mem_def, List.head?_cons, Option.some.injEq] at hr₁; subst r₁
        exact ⟨List.cons_ne_nil _ _, hr0, by simpa using hst.resolve_left hnot⟩

private theorem ParallelBlock.darts_injective :
    Function.Injective (ParallelBlock.darts : ParallelBlock G → List (α × α × β)) := by
  intro b₁ b₂ h
  have he : b₁.edges = b₂.edges := by
    simpa [ParallelBlock.darts_def, Function.comp_def] using congrArg (List.map (·.2.2)) h
  have hd := DynamicHWalk.list_head_eq_of_eq h b₁.darts_ne_nil
  simp only [ParallelBlock.darts_def, List.head_map, Prod.mk.injEq] at hd
  exact ParallelBlock.ext hd.1 hd.2.1 he

/-- Convert a list of maximal constant-endpoint dart runs into a chain of parallel blocks. -/
noncomputable def runsToBlocks :
    ∀ (rs : List (List (α × α × β))) (_hne : ∀ r ∈ rs, r ≠ [])
      (_hconst : ∀ r ∈ rs, ∀ h : r ≠ [], ∀ d ∈ r, d.1 = (r.head h).1 ∧ d.2.1 = (r.head h).2.1)
      (_hlink : ∀ r ∈ rs, ∀ d ∈ r, G.IsLink d.2.2 d.1 d.2.1)
      (_hchain : rs.IsChain fun r₁ r₂ ↦ ∃ (h1 : r₁ ≠ []) (h2 : r₂ ≠ []),
        (r₁.getLast h1).2.1 = (r₂.head h2).1 ∧
        ∀ (h₁ : (r₁.getLast h1).2.2 ∈ E(G)) (h₂ : (r₂.head h2).2.2 ∈ E(G)),
          H.Adj (c ⟨(r₁.getLast h1).2.2, h₁⟩).1 (c ⟨(r₂.head h2).2.2, h₂⟩).1),
      { bs : List (ParallelBlock G) // bs.map ParallelBlock.darts = rs ∧
        bs.IsChain fun b₁ b₂ ↦ b₁.snd = b₂.fst ∧
          ∀ (h₁ : b₁.lastEdge ∈ E(G)) (h₂ : b₂.headEdge ∈ E(G)),
            H.Adj (c ⟨b₁.lastEdge, h₁⟩).1 (c ⟨b₂.headEdge, h₂⟩).1 }
  | [], _, _, _, _ => ⟨[], rfl, by simp⟩
  | r :: rs, hne, hconst, hlink, hchain =>
    have hr : r ≠ [] := hne r (by simp)
    let b : ParallelBlock G :=
      { fst := (r.head hr).1, snd := (r.head hr).2.1, edges := r.map (·.2.2)
        edges_ne_nil := by simp [hr]
        isLink_mem := fun _ he ↦ by
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
          have hc := hconst r (by simp) hr d hd; rw [← hc.1, ← hc.2]; exact hlink r (by simp) d hd }
    have hbd : b.darts = r := by
      simp only [b, ParallelBlock.darts_def, List.map_map]
      conv_rhs => rw [← List.map_id r]
      exact List.map_congr_left fun d hd ↦
        let hc := hconst r (by simp) hr d hd; Prod.ext hc.1.symm (Prod.ext hc.2.symm rfl)
    let rest := runsToBlocks rs (fun _ h ↦ hne _ (.tail _ h)) (fun _ h ↦ hconst _ (.tail _ h))
      (fun _ h ↦ hlink _ (.tail _ h)) (List.isChain_cons.mp hchain).2
    ⟨b :: rest.1, by simp [hbd, rest.2.1], by
      refine rest.2.2.cons fun b₂ hb₂ ↦ ?_
      match hrs : rs, hrest : rest.1 with
      | [], [] => simp [hrest] at hb₂
      | [], _ :: _ | _ :: _, [] => have hm := rest.2.1; simp [hrs, hrest] at hm
      | r₂ :: _, b₂' :: _ =>
        rw [hrest, Option.mem_def, List.head?_cons, Option.some.injEq] at hb₂; subst b₂'
        have hm := rest.2.1; simp only [hrest, hrs, List.map_cons, List.cons.injEq] at hm
        have hstep := (List.isChain_cons.mp hchain).1
        simp only [hrs, List.head?_cons, Option.mem_some_iff] at hstep
        obtain ⟨h1, h2, hvh, hadj⟩ := hstep r₂ rfl
        have hhd_opt : b₂.darts.head? = r₂.head? := congrArg List.head? hm.1
        simp only [ParallelBlock.darts_def, List.head?_map,
          List.head?_eq_some_head b₂.edges_ne_nil,
          List.head?_eq_some_head h2, Option.map_some, Option.some.injEq] at hhd_opt
        refine ⟨(hconst r (by simp) hr (r.getLast h1) (List.getLast_mem h1)).2.symm.trans
            (hvh.trans (congrArg (·.1) hhd_opt).symm), fun h₁ h₂ ↦ ?_⟩
        simp only [show b.lastEdge = (r.getLast h1).2.2 by
            simp [b, ParallelBlock.lastEdge_def, List.getLast_map],
          show b₂.headEdge = (r₂.head h2).2.2 from
            congrArg (·.2.2) hhd_opt] at h₁ h₂ ⊢; exact hadj h₁ h₂⟩

/-- Helper bundling the block decomposition of a valid cyclic dart sequence with its chain and
dart-reconstruction proofs. -/
noncomputable def ofDartSeqRes (D : DynamicDartSeq G H c) :=
  runsToBlocks (groupDartRuns D.darts) (fun _ h ↦ groupDartRuns_ne_nil_mem h)
    (fun _ h ↦ groupDartRuns_const h) (fun _ h d hd ↦ D.valid.2.2.1 d
      (groupDartRuns_flatten D.darts ▸ List.mem_flatten.mpr ⟨_, h, hd⟩))
    (groupDartRuns_chain D.valid.2.2.2.1)

/-- Reconstruct a closed dynamic `H`-trail from a valid cyclic dart sequence. -/
noncomputable def ofDartSeq (D : DynamicDartSeq G H c) : DynamicHWalk G H c where
  blocks := (ofDartSeqRes D).1
  blocks_ne_nil := fun h0 ↦ by
    have hf := congrArg List.flatten (ofDartSeqRes D).2.1
    rw [h0, List.map_nil, List.flatten_nil, groupDartRuns_flatten] at hf
    have hlen := D.valid.1; rw [← hf] at hlen; simp at hlen
  chain_adj := (ofDartSeqRes D).2.2

private theorem flatMap_darts_eq_flatten_map (bs : List (ParallelBlock G)) :
    bs.flatMap ParallelBlock.darts = (bs.map ParallelBlock.darts).flatten := by
  induction bs <;> simp [*]

theorem ofDartSeq_darts (D : DynamicDartSeq G H c) : (ofDartSeq D).darts = D.darts := by
  rw [DynamicHWalk.darts_eq_flatMap_darts, flatMap_darts_eq_flatten_map]
  change ((ofDartSeqRes D).1.map ParallelBlock.darts).flatten = D.darts
  rw [(ofDartSeqRes D).2.1, groupDartRuns_flatten]
theorem ofDartSeq_edges (D : DynamicDartSeq G H c) : (ofDartSeq D).edges = D.edges := by
  rw [← (ofDartSeq D).map_darts_edge, ofDartSeq_darts, DynamicDartSeq.edges_def]
theorem ofDartSeq_isTrail (D : DynamicDartSeq G H c) : (ofDartSeq D).IsTrail := by
  rw [DynamicHWalk.isTrail_def, ofDartSeq_edges]; exact D.valid.2.1
theorem ofDartSeq_isEuler_iff (D : DynamicDartSeq G H c) : (ofDartSeq D).IsEuler ↔ D.IsEuler := by
  simp [DynamicHWalk.isEuler_def, DynamicDartSeq.isEuler_def, ofDartSeq_isTrail, ofDartSeq_edges]

theorem ofDartSeq_isClosed (D : DynamicDartSeq G H c) : (ofDartSeq D).IsClosed := by
  have hne : D.darts ≠ [] := fun h0 ↦ by have := D.valid.1; simp [h0] at this
  have hneW : (ofDartSeq D).darts ≠ [] := (ofDartSeq_darts D).symm ▸ hne
  rw [DynamicHWalk.isClosed_def]
  refine ⟨by simpa [ofDartSeq_edges, DynamicDartSeq.edges_def] using D.valid.1, ?_⟩
  have hstep := D.valid.2.2.2.2 hne
  rw [DynamicHWalk.list_getLast_eq_of_eq (ofDartSeq_darts D).symm hne,
    DynamicHWalk.list_head_eq_of_eq (ofDartSeq_darts D).symm hne,
    DynamicHWalk.list_getLast_eq_of_eq (DynamicHWalk.darts_eq_flatMap_darts _) hneW,
    DynamicHWalk.list_head_eq_of_eq (DynamicHWalk.darts_eq_flatMap_darts _) hneW,
    getLast_blocks_darts (ofDartSeq D).blocks (ofDartSeq D).blocks_ne_nil hneW,
    head_blocks_darts (ofDartSeq D).blocks (ofDartSeq D).blocks_ne_nil hneW] at hstep
  rcases hstep with ⟨hfst, hsnd⟩ | ⟨hsnd, hadj⟩
  · rw [← DynamicHWalk.lastBlock_def, ← DynamicHWalk.headBlock_def] at hfst hsnd
    dsimp only at hfst hsnd
    rw [DynamicHWalk.lastEdge_def, DynamicHWalk.firstEdge_def]
    refine Or.inr ⟨hsnd.symm, ⟨(ofDartSeq D).lastBlock.fst, (ofDartSeq D).lastBlock.snd,
      (ofDartSeq D).lastBlock.lastEdge_isLink, ?_⟩⟩
    rw [hfst, hsnd]; exact (ofDartSeq D).headBlock.headEdge_isLink
  · dsimp only at hsnd hadj
    rw [DynamicHWalk.fst_def, DynamicHWalk.snd_def, DynamicHWalk.lastEdge_def,
      DynamicHWalk.firstEdge_def, DynamicHWalk.lastBlock_def, DynamicHWalk.headBlock_def]
    exact Or.inl ⟨hsnd.symm, hadj⟩

private theorem groupDartRuns_append_of_const {l₁ l₂ : List (α × α × β)} (hl1 : l₁ ≠ [])
    (u v : α) (hc : ∀ d ∈ l₁, d.1 = u ∧ d.2.1 = v)
    (hne : l₂ = [] ∨ ∃ h2 : l₂ ≠ [], ¬ (u = (l₂.head h2).1 ∧ v = (l₂.head h2).2.1)) :
    groupDartRuns (l₁ ++ l₂) = l₁ :: groupDartRuns l₂ := by
  induction l₁ with
  | nil => exact (hl1 rfl).elim
  | cons d tl ih =>
    rcases eq_or_ne tl [] with rfl | htl
    · rcases hne with rfl | ⟨h2, hn⟩
      · simp [groupDartRuns]
      · dsimp [groupDartRuns]; match hm : groupDartRuns l₂ with
        | [] => exact absurd (by simpa [hm] using groupDartRuns_flatten l₂ : [] = l₂) h2.symm
        | r :: rs =>
          have hr : r ≠ [] := groupDartRuns_ne_nil_mem (hm ▸ List.mem_cons_self)
          have hfl : l₂ = r ++ rs.flatten := by simpa [hm] using (groupDartRuns_flatten l₂).symm
          have hhd : l₂.head h2 = r.head hr := by simp [hfl, List.head_append_of_ne_nil hr]
          have hd := hc d (by simp); dsimp; split_ifs with h
          · exact (hn ⟨hd.1.symm.trans (h.2.1.trans (congrArg (·.1) hhd).symm),
              hd.2.symm.trans (h.2.2.trans (congrArg (·.2.1) hhd).symm)⟩).elim
          · rfl
    · have ih' := ih htl fun x hx ↦ hc x (.tail _ hx)
      rcases List.exists_cons_of_ne_nil htl with ⟨d', _, htl'⟩
      have hd := hc d (by simp); have hd' := hc d' (by simp [htl'])
      change groupDartRuns (d :: (tl ++ l₂)) = _; dsimp [groupDartRuns]; rw [ih']; dsimp
      split_ifs with h <;>
        [exact rfl; exact (h ⟨htl, by simp [htl', hd.1, hd.2, hd'.1, hd'.2]⟩).elim]

private theorem groupDartRuns_blocks [G.Loopless] :
    ∀ (bs : List (ParallelBlock G)), bs.IsChain (fun b₁ b₂ ↦ b₁.snd = b₂.fst ∧
      ∀ (h₁ : b₁.lastEdge ∈ E(G)) (h₂ : b₂.headEdge ∈ E(G)),
        H.Adj (c ⟨b₁.lastEdge, h₁⟩).1 (c ⟨b₂.headEdge, h₂⟩).1) →
      groupDartRuns (bs.flatMap ParallelBlock.darts) = bs.map ParallelBlock.darts
  | [], _ => by simp [groupDartRuns]
  | b :: bs, hch => by
    have ih := groupDartRuns_blocks bs (List.isChain_cons.mp hch).2
    rw [List.flatMap_cons, List.map_cons, ← ih]
    refine groupDartRuns_append_of_const b.darts_ne_nil b.fst b.snd (fun d hd ↦ by
      simp only [ParallelBlock.darts_def, List.mem_map] at hd
      obtain ⟨_, _, rfl⟩ := hd; exact ⟨rfl, rfl⟩) ?_
    rcases bs with _ | ⟨b₂, bs'⟩
    · exact Or.inl rfl
    · have hne2 : ((b₂ :: bs').flatMap ParallelBlock.darts) ≠ [] := by
        simp [ParallelBlock.darts_ne_nil]
      refine Or.inr ⟨hne2, fun ⟨hf, _⟩ ↦ ?_⟩
      rw [head_blocks_darts (b₂ :: bs') (List.cons_ne_nil _ _) hne2] at hf
      have hrel := (List.isChain_cons_cons.mp hch).1
      exact G.not_isLoopAt b.headEdge b.fst ((hf.trans hrel.1.symm) ▸ b.headEdge_isLink)

theorem ofDartSeq_toDartSeq [G.Loopless] (W : DynamicHWalk G H c)
    (htr : W.IsTrail) (hcl : W.IsClosed) : ofDartSeq (toDartSeq W htr hcl) = W := by
  ext1; have hm := (ofDartSeqRes (toDartSeq W htr hcl)).2.1
  change (ofDartSeq (toDartSeq W htr hcl)).blocks.map ParallelBlock.darts = _ at hm
  rw [toDartSeq_darts, DynamicHWalk.darts_eq_flatMap_darts,
    groupDartRuns_blocks W.blocks W.chain_adj] at hm
  exact ParallelBlock.darts_injective.list_map hm

theorem toDartSeq_ofDartSeq (D : DynamicDartSeq G H c) :
    toDartSeq (ofDartSeq D) (ofDartSeq_isTrail D) (ofDartSeq_isClosed D) = D :=
  DynamicDartSeq.ext (ofDartSeq_darts D)

/-- Setoid on closed dynamic `H`-trails modulo cyclic rotation of their dart sequences. -/
def closedDynamicHTrailSetoid (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) :
    Setoid { W : DynamicHWalk G H c // W.IsTrail ∧ W.IsClosed } where
  r W₁ W₂ := W₁.1.darts.IsRotated W₂.1.darts
  iseqv := ⟨fun _ ↦ .refl _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
@[simp] theorem closedDynamicHTrailSetoid_r
    (W₁ W₂ : { W : DynamicHWalk G H c // W.IsTrail ∧ W.IsClosed }) :
    (closedDynamicHTrailSetoid G H c).r W₁ W₂ ↔ W₁.1.darts.IsRotated W₂.1.darts := Iff.rfl
/-- Equivalence classes of closed dynamic `H`-trails modulo cyclic rotation. -/
abbrev ClosedDynamicHTrailClass (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) : Type _ :=
  Quotient (closedDynamicHTrailSetoid G H c)
/-- Setoid on valid cyclic dart sequences modulo cyclic rotation. -/
def dynamicDartCycleSetoid (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) :
    Setoid (DynamicDartSeq G H c) where
  r D₁ D₂ := D₁.darts.IsRotated D₂.darts
  iseqv := ⟨fun _ ↦ .refl _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
@[simp] theorem dynamicDartCycleSetoid_r (D₁ D₂ : DynamicDartSeq G H c) :
    (dynamicDartCycleSetoid G H c).r D₁ D₂ ↔ D₁.darts.IsRotated D₂.darts := Iff.rfl
/-- Equivalence classes of valid cyclic dart sequences modulo cyclic rotation. -/
abbrev DynamicDartCycleClass (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) : Type _ :=
  Quotient (dynamicDartCycleSetoid G H c)

/-- Closed dynamic `H`-trails up to cyclic rotation are in bijection with valid cyclic dart
sequences up to cyclic rotation. -/
noncomputable def closedDynamicHTrailClassEquivDartCycle
    (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) :
    ClosedDynamicHTrailClass G H c ≃ DynamicDartCycleClass G H c where
  toFun := Quotient.map (fun W ↦ toDartSeq W.1 W.2.1 W.2.2) (fun _ _ h ↦ h)
  invFun := Quotient.map (fun D ↦ ⟨ofDartSeq D, ofDartSeq_isTrail D, ofDartSeq_isClosed D⟩)
    fun D₁ D₂ h ↦ by
      change (ofDartSeq D₁).darts.IsRotated (ofDartSeq D₂).darts
      rw [ofDartSeq_darts, ofDartSeq_darts]; exact h
  left_inv := Quotient.ind fun W ↦ Quotient.sound <| by
    change (ofDartSeq (toDartSeq W.1 W.2.1 W.2.2)).darts.IsRotated W.1.darts
    rw [ofDartSeq_darts]; rfl
  right_inv := Quotient.ind fun D ↦ Quotient.sound <| by
    change (toDartSeq (ofDartSeq D) _ _).darts.IsRotated D.darts
    rw [toDartSeq_darts, ofDartSeq_darts]

@[simp] theorem closedDynamicHTrailClassEquivDartCycle_mk
    (W : { W : DynamicHWalk G H c // W.IsTrail ∧ W.IsClosed }) :
    closedDynamicHTrailClassEquivDartCycle G H c (Quotient.mk (closedDynamicHTrailSetoid G H c) W) =
      Quotient.mk (dynamicDartCycleSetoid G H c) (toDartSeq W.1 W.2.1 W.2.2) := rfl

@[simp] theorem closedDynamicHTrailClassEquivDartCycle_symm_mk (D : DynamicDartSeq G H c) :
    (closedDynamicHTrailClassEquivDartCycle G H c).symm
        (Quotient.mk (dynamicDartCycleSetoid G H c) D) =
      Quotient.mk (closedDynamicHTrailSetoid G H c)
        ⟨ofDartSeq D, ofDartSeq_isTrail D, ofDartSeq_isClosed D⟩ := rfl

end DartCycle
end Papers.arxiv_2207_03623
