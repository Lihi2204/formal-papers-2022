module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norman Danner, James S. Royer, "General
   Ramified Recurrence and Polynomial-time Completeness", arXiv:2205.10348,
   https://arxiv.org/abs/2205.10348. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10348.Types
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Value Term Graphs, Bisimilarity, and Size Bounds

This module formalizes Section 3.4 (Value Term Graphs, Bisimilarity `d:bisim`, Size `d:size`,
Lemma `l:size:bnd`, and Tree/Compressed Size `d:sizes`) of Danner and Royer (`arXiv:2205.10348`).

## Main definitions

- `ValTree`: unfolded finite value trees (canonical representatives of bisimilarity classes).
- `VNode`, `Heap`, `Vtg`: explicitly typed rooted DAGs (value term graphs) with sharing.
- `Vtg.Bisim`: bisimilarity `v ~ v̂` (Definition `d:bisim`, `ms.tex:1272-1291`).
- `Vtg.size`: count of constructor vertices `size(v)` (Definition `d:size`, `ms.tex:1299`).
- `Vtg.ts`, `Vtg.cs`: tree size and compressed size (Definition `d:sizes`, `ms.tex:1320-1331`).

## Main results

- `vtg_bisim_iff`: recursive characterization matching Definition `d:bisim`.
- `vtg_vertex_count_bound`: Lemma `l:size:bnd` (`ms.tex:1310-1317`).
- `Heap.size_le_unfold_cSize`, `Heap.unfold_compressedSize_le_size`: upper and lower bounds on
  `size(v)` by `ts(v)` and `cs(v)`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Unfolded Value Trees -/

/-- Unfolded finite value tree corresponding to a bisimilarity equivalence class of VTGs. -/
inductive ValTree : Type
  /-- Unit value `()`. -/
  | unit : ValTree
  /-- Coproduct injection `ι_j(v)` (`left = true` for `ι₁`, `false` for `ι₂`). -/
  | inj (left : Bool) (t₁ t₂ : NormTy) (child : ValTree) : ValTree
  /-- Product pair `(v₁, v₂)`. -/
  | pair (t₁ t₂ : NormTy) (fst snd : ValTree) : ValTree
  /-- Data-type constructor `c_{μP}(v)`. -/
  | constr (P : PolyF) (child : ValTree) : ValTree
  deriving DecidableEq, Repr

/-- Well-typing predicate for unfolded value trees. -/
inductive ValTree.HasType : ValTree → NormTy → Prop
  | unit : ValTree.HasType .unit .unit
  | inj_left {t₁ t₂ v} : ValTree.HasType v t₁ → ValTree.HasType (.inj true t₁ t₂ v) (.sum t₁ t₂)
  | inj_right {t₁ t₂ v} : ValTree.HasType v t₂ → ValTree.HasType (.inj false t₁ t₂ v) (.sum t₁ t₂)
  | pair {t₁ t₂ v₁ v₂} : ValTree.HasType v₁ t₁ → ValTree.HasType v₂ t₂ →
      ValTree.HasType (.pair t₁ t₂ v₁ v₂) (.prod t₁ t₂)
  | constr {P v} : ValTree.HasType v (P.applyNorm (.mu P)) →
      ValTree.HasType (.constr P v) (.mu P)

/-- Whether the root of a `ValTree` is a data-type constructor `c_{μP}`. -/
@[expose] def ValTree.isConstr : ValTree → Bool
  | .constr _ _ => true
  | _ => false

/-- Number of data-type constructor nodes in a `ValTree` (equals `ts(v)`). -/
@[expose] def ValTree.cSize : ValTree → ℕ
  | .unit => 0
  | .inj _ _ _ c => c.cSize
  | .pair _ _ l r => l.cSize + r.cSize
  | .constr _ c => 1 + c.cSize

/-- Finite set of all subtrees of a `ValTree` (including the tree itself). -/
@[expose] def ValTree.subtrees : ValTree → Finset ValTree
  | .unit => {.unit}
  | .inj b t₁ t₂ c => insert (.inj b t₁ t₂ c) c.subtrees
  | .pair t₁ t₂ l r => insert (.pair t₁ t₂ l r) (l.subtrees ∪ r.subtrees)
  | .constr P c => insert (.constr P c) c.subtrees

/-- Finite set of distinct constructor-rooted subtrees of a `ValTree`. -/
@[expose] def ValTree.constrSubtrees (t : ValTree) : Finset ValTree :=
  t.subtrees.filter (fun s ↦ s.isConstr)

/-- Number of distinct constructor-rooted subtrees of a `ValTree` (equals `cs(v)`). -/
@[expose] def ValTree.compressedSize (t : ValTree) : ℕ :=
  t.constrSubtrees.card

/-- Every tree belongs to its own `subtrees`. -/
theorem ValTree.mem_subtrees_self (t : ValTree) : t ∈ t.subtrees := by
  cases t <;> simp [subtrees]

/-- Transitivity of `ValTree.subtrees`. -/
theorem ValTree.subtrees_subset_of_mem {t s : ValTree} (h : s ∈ t.subtrees) :
    s.subtrees ⊆ t.subtrees := by
  induction t with
  | unit =>
    simp only [subtrees, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl
  | inj b t₁ t₂ c ih =>
    simp only [subtrees, Finset.mem_insert] at h
    rcases h with rfl | hc
    · exact Finset.Subset.rfl
    · exact Finset.Subset.trans (ih hc) (Finset.subset_insert _ _)
  | pair t₁ t₂ l r ihl ihr =>
    simp only [subtrees, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hl | hr
    · exact Finset.Subset.rfl
    · exact Finset.Subset.trans (ihl hl)
        (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _))
    · exact Finset.Subset.trans (ihr hr)
        (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _))
  | constr P c ih =>
    simp only [subtrees, Finset.mem_insert] at h
    rcases h with rfl | hc
    · exact Finset.Subset.rfl
    · exact Finset.Subset.trans (ih hc) (Finset.subset_insert _ _)

/-- Uniqueness of `ValTree.HasType`. -/
theorem ValTree.HasType.unique {v : ValTree} {t₁ t₂ : NormTy}
    (h₁ : v.HasType t₁) (h₂ : v.HasType t₂) : t₁ = t₂ := by
  cases h₁ <;> cases h₂ <;> rfl

/-- Construct a canonical inhabitant of any inhabited normal ground type. -/
def ValTree.defaultOfInhabited : (t : NormTy) → t.isInhabited = true → ValTree
  | .unit, _ => .unit
  | .sum t₁ t₂, h =>
    have h₁ : t₁.isInhabited = true := (Bool.and_eq_true _ _ ▸ h).1
    .inj true t₁ t₂ (defaultOfInhabited t₁ h₁)
  | .prod t₁ t₂, h =>
    have h₁ : t₁.isInhabited = true := (Bool.and_eq_true _ _ ▸ h).1
    have h₂ : t₂.isInhabited = true := (Bool.and_eq_true _ _ ▸ h).2
    .pair t₁ t₂ (defaultOfInhabited t₁ h₁) (defaultOfInhabited t₂ h₂)
  | .mu P, h =>
    have hstep : P.inhabitedStep = true := (Bool.and_eq_true _ _ ▸ h).1
    have hconsts : P.constsInhabited = true := (Bool.and_eq_true _ _ ▸ h).2
    .constr P (defaultPoly P (.mu P) hstep hconsts)
where
  /-- Helper constructing a base-case inhabitant of `P(x)` when `P(∅) ≠ ∅`. -/
  defaultPoly : (P : PolyF) → (x : NormTy) →
      P.inhabitedStep = true → P.constsInhabited = true → ValTree
    | .id, _, h, _ => by simp at h
    | .const t, _, _, hc => defaultOfInhabited t hc
    | .sum P₁ P₂, x, hs, hc =>
      have hc₁ : P₁.constsInhabited = true := (Bool.and_eq_true _ _ ▸ hc).1
      have hc₂ : P₂.constsInhabited = true := (Bool.and_eq_true _ _ ▸ hc).2
      if h₁ : P₁.inhabitedStep = true then
        .inj true (P₁.applyNorm x) (P₂.applyNorm x) (defaultPoly P₁ x h₁ hc₁)
      else
        have h₂ : P₂.inhabitedStep = true := by
          simp only [PolyF.inhabitedStep_sum, Bool.or_eq_true] at hs
          exact hs.resolve_left h₁
        .inj false (P₁.applyNorm x) (P₂.applyNorm x) (defaultPoly P₂ x h₂ hc₂)
    | .prod P₁ P₂, x, hs, hc =>
      have hs₁ : P₁.inhabitedStep = true := (Bool.and_eq_true _ _ ▸ hs).1
      have hs₂ : P₂.inhabitedStep = true := (Bool.and_eq_true _ _ ▸ hs).2
      have hc₁ : P₁.constsInhabited = true := (Bool.and_eq_true _ _ ▸ hc).1
      have hc₂ : P₂.constsInhabited = true := (Bool.and_eq_true _ _ ▸ hc).2
      .pair (P₁.applyNorm x) (P₂.applyNorm x)
        (defaultPoly P₁ x hs₁ hc₁) (defaultPoly P₂ x hs₂ hc₂)

/-- `ValTree.defaultOfInhabited` is well-typed at `t`. -/
theorem ValTree.hasType_defaultOfInhabited (t : NormTy) (h : t.isInhabited = true) :
    (ValTree.defaultOfInhabited t h).HasType t := by
  refine NormTy.rec
    (motive_1 := fun t => ∀ (h : t.isInhabited = true),
      (ValTree.defaultOfInhabited t h).HasType t)
    (motive_2 := fun P => ∀ (x : NormTy) (hs : P.inhabitedStep = true)
      (hc : P.constsInhabited = true),
      (ValTree.defaultOfInhabited.defaultPoly P x hs hc).HasType (P.applyNorm x))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t h
  · intro _; exact .unit
  · intro P ihP hmu; exact .constr (ihP (.mu P) _ _)
  · intro t₁ t₂ ih₁ _ hsum; exact .inj_left (ih₁ _)
  · intro t₁ t₂ ih₁ ih₂ hprod; exact .pair (ih₁ _) (ih₂ _)
  · intro _ hs _; simp at hs
  · intro c ihc _ _ hc; exact ihc hc
  · intro P₁ P₂ ih₁ ih₂ x hs hc
    unfold ValTree.defaultOfInhabited.defaultPoly
    split_ifs with h₁
    · exact .inj_left (ih₁ x h₁ _)
    · exact .inj_right (ih₂ x _ _)
  · intro P₁ P₂ ih₁ ih₂ x hs hc; exact .pair (ih₁ x _ _) (ih₂ x _ _)

/-- Unary numeral `m̄ : tyNat` as a `ValTree`. -/
@[expose] def ValTree.ofNat : ℕ → ValTree
  | 0 => .constr polyNat (.inj true .unit tyNat .unit)
  | n + 1 => .constr polyNat (.inj false .unit tyNat (ofNat n))

/-- `ValTree.ofNat n` has type `tyNat`. -/
theorem ValTree.hasType_ofNat (n : ℕ) : (ValTree.ofNat n).HasType tyNat := by
  induction n with
  | zero => exact .constr (.inj_left .unit)
  | succ n ih => exact .constr (.inj_right ih)

/-- `ValTree.ofNat n` has `cSize = n + 1`. -/
@[simp] theorem ValTree.cSize_ofNat (n : ℕ) : (ValTree.ofNat n).cSize = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ofNat, cSize, ih]; omega

/-- Encode a Boolean as a `tyBool` value tree (`true ↦ ι₁ ()`, `false ↦ ι₂ ()`). -/
@[expose] def ValTree.ofBool (b : Bool) : ValTree :=
  .inj b .unit .unit .unit

/-- Encode a list of value trees as a `tyList g` value tree. -/
@[expose] def ValTree.ofList (g : NormTy) : List ValTree → ValTree
  | [] => .constr (polyList g) (.inj true .unit (.prod g (tyList g)) .unit)
  | x :: xs =>
    .constr (polyList g) (.inj false .unit (.prod g (tyList g))
      (.pair g (tyList g) x (ofList g xs)))

/-- Encode a list of Booleans as a `tyString` value tree. -/
@[expose] def ValTree.ofBits (bs : List Bool) : ValTree :=
  ValTree.ofList tyBool (bs.map ValTree.ofBool)

/-- Decode a `tyNat` value tree back to `ℕ`. -/
@[expose] def ValTree.toNat : ValTree → Option ℕ
  | .constr P (.inj true .unit _ .unit) => if P = polyNat then some 0 else none
  | .constr P (.inj false .unit _ t) =>
    if P = polyNat then (toNat t).map (· + 1) else none
  | _ => none

@[simp] theorem ValTree.toNat_ofNat (n : ℕ) : (ValTree.ofNat n).toNat = some n := by
  induction n with
  | zero => simp [ofNat, toNat]
  | succ n ih => simp [ofNat, toNat, ih]

/-- Every well-typed `tyNat` value tree is `ValTree.ofNat n` for a unique `n`. -/
theorem ValTree.eq_ofNat_of_hasType : ∀ {t : ValTree}, t.HasType tyNat →
    ∃ n : ℕ, t = ValTree.ofNat n
  | .constr _ (.inj true .unit _ .unit), ht => by
    cases ht with | constr hc => cases hc; exact ⟨0, rfl⟩
  | .constr _ (.inj false .unit _ _), ht => by
    cases ht with
    | constr hc =>
      cases hc with
      | inj_right hv =>
        obtain ⟨n, rfl⟩ := eq_ofNat_of_hasType hv
        exact ⟨n + 1, rfl⟩
  | .unit, ht => by cases ht
  | .inj _ _ _ _, ht => by cases ht
  | .pair _ _ _ _, ht => by cases ht
  | .constr _ .unit, ht => by cases ht with | constr hc => cases hc
  | .constr _ (.pair _ _ _ _), ht => by cases ht with | constr hc => cases hc
  | .constr _ (.constr _ _), ht => by cases ht with | constr hc => cases hc
  | .constr _ (.inj true (.mu _) _ _), ht => by cases ht with | constr hc => cases hc
  | .constr _ (.inj true (.sum _ _) _ _), ht => by cases ht with | constr hc => cases hc
  | .constr _ (.inj true (.prod _ _) _ _), ht => by cases ht with | constr hc => cases hc
  | .constr _ (.inj true .unit _ (.inj _ _ _ _)), ht => by
    cases ht with | constr hc => cases hc with | inj_left hu => cases hu
  | .constr _ (.inj true .unit _ (.pair _ _ _ _)), ht => by
    cases ht with | constr hc => cases hc with | inj_left hu => cases hu
  | .constr _ (.inj true .unit _ (.constr _ _)), ht => by
    cases ht with | constr hc => cases hc with | inj_left hu => cases hu
  | .constr _ (.inj false (.mu _) _ _), ht => by cases ht with | constr hc => cases hc
  | .constr _ (.inj false (.sum _ _) _ _), ht => by cases ht with | constr hc => cases hc
  | .constr _ (.inj false (.prod _ _) _ _), ht => by cases ht with | constr hc => cases hc

/-! ### Value Term Graphs (`Heap` and `Vtg`) -/

/-- A single vertex in a value term graph carrying its explicit type tag and child vertex IDs. -/
inductive VNode : Type
  /-- Unit vertex `()^unit` (out-degree 0). -/
  | unit : VNode
  /-- Injection vertex `ι_j^{t₁ + t₂}` (`left = true` for `ι₁`, `false` for `ι₂`, out-degree 1). -/
  | inj (left : Bool) (t₁ t₂ : NormTy) (child : ℕ) : VNode
  /-- Pair vertex `(,)^{t₁ × t₂}` with ordered `π₁`, `π₂` out-edges (out-degree 2). -/
  | pair (t₁ t₂ : NormTy) (fst snd : ℕ) : VNode
  /-- Data-type constructor vertex `c_{μP}` (out-degree 1). -/
  | constr (P : PolyF) (child : ℕ) : VNode
  deriving DecidableEq, Repr

/-- Outgoing child vertex identifiers of a `VNode`. -/
@[expose] def VNode.children : VNode → List ℕ
  | .unit => []
  | .inj _ _ _ c => [c]
  | .pair _ _ c₁ c₂ => [c₁, c₂]
  | .constr _ c => [c]

/-- Whether a `VNode` is a data-type constructor vertex `c_{μP}` (Definition `d:size`). -/
@[expose] def VNode.isConstr : VNode → Bool
  | .constr _ _ => true
  | _ => false

/-- The ground type tag of a `VNode`. -/
@[expose] def VNode.ty : VNode → NormTy
  | .unit => .unit
  | .inj _ t₁ t₂ _ => .sum t₁ t₂
  | .pair t₁ t₂ _ _ => .prod t₁ t₂
  | .constr P _ => .mu P

/-- Acyclic heap of labeled vertices for value term graphs (`child < parent`). -/
@[ext]
structure Heap : Type where
  /-- Vertex table indexed by vertex identifier `0, ..., nodes.length - 1`. -/
  nodes : List VNode
  /-- Every outgoing edge targets a strictly smaller vertex identifier, ensuring acyclicity. -/
  acyclic : ∀ (i : ℕ) (hi : i < nodes.length) (c : ℕ), c ∈ (nodes[i]).children → c < i

/-- Empty heap with zero vertices. -/
@[expose] def Heap.empty : Heap where
  nodes := []
  acyclic := by intro i hi; simp at hi

/-- Number of allocated vertices in a heap. -/
abbrev Heap.len (H : Heap) : ℕ := H.nodes.length

/-- Allocate a fresh vertex at `H.len` whose children all lie in `H`. -/
@[expose] def Heap.push (H : Heap) (nd : VNode) (h : ∀ c ∈ nd.children, c < H.len) : Heap where
  nodes := H.nodes ++ [nd]
  acyclic := by
    intro i hi c hc
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < H.nodes.length
    · rw [List.getElem_append_left hlt] at hc
      exact H.acyclic i hlt c hc
    · have heq : i = H.nodes.length := by omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)] at hc
      simp only [Nat.sub_self, List.getElem_cons_zero] at hc
      exact h c hc

/-- Heap prefix ordering: `H₁.Prefix H₂` means `H₂` extends `H₁` by allocating fresh vertices. -/
abbrev Heap.Prefix (H₁ H₂ : Heap) : Prop :=
  H₁.nodes <+: H₂.nodes

theorem Heap.prefix_refl (H : Heap) : H.Prefix H := List.prefix_refl _

theorem Heap.prefix_trans {H₁ H₂ H₃ : Heap} (h₁ : H₁.Prefix H₂) (h₂ : H₂.Prefix H₃) :
    H₁.Prefix H₃ :=
  List.IsPrefix.trans h₁ h₂

theorem Heap.prefix_push (H : Heap) (nd : VNode) (h : ∀ c ∈ nd.children, c < H.len) :
    H.Prefix (H.push nd h) :=
  ⟨[nd], rfl⟩

theorem Heap.Prefix.len_le {H₁ H₂ : Heap} (h : H₁.Prefix H₂) : H₁.len ≤ H₂.len :=
  List.IsPrefix.length_le h

theorem Heap.Prefix.getElem_eq {H₁ H₂ : Heap} (h : H₁.Prefix H₂) {i : ℕ} (hi : i < H₁.len) :
    H₂.nodes[i]'(Nat.lt_of_lt_of_le hi h.len_le) = H₁.nodes[i]'hi := by
  have hle := h.len_le
  obtain ⟨ext, hext⟩ := h
  have hi' : i < H₁.nodes.length := hi
  have h1 : i < (H₁.nodes ++ ext).length := by rw [List.length_append]; omega
  have h2 : H₂.nodes[i]'(Nat.lt_of_lt_of_le hi hle) = (H₁.nodes ++ ext)[i]'h1 := by
    cases H₂ with
    | mk nds _ =>
      simp only at hext ⊢
      subst hext
      rfl
  rw [h2, List.getElem_append_left hi']

theorem Heap.Prefix.getElem?_eq {H₁ H₂ : Heap} (h : H₁.Prefix H₂) {i : ℕ} (hi : i < H₁.len) :
    H₂.nodes[i]? = H₁.nodes[i]? := by
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi h.len_le),
    List.getElem?_eq_getElem hi, h.getElem_eq hi]

@[simp] theorem Heap.len_empty : Heap.empty.len = 0 := rfl

@[simp] theorem Heap.len_push (H : Heap) (nd : VNode) (h : ∀ c ∈ nd.children, c < H.len) :
    (H.push nd h).len = H.len + 1 := by
  simp [Heap.push, Heap.len]

theorem Heap.lt_len_push (H : Heap) (nd : VNode) (h : ∀ c ∈ nd.children, c < H.len) :
    H.len < (H.push nd h).len := by
  rw [Heap.len_push]; exact Nat.lt_succ_self _

@[simp] theorem Heap.getElem_push_self (H : Heap) (nd : VNode)
    (h : ∀ c ∈ nd.children, c < H.len) :
    (H.push nd h).nodes[H.len]'(H.lt_len_push nd h) = nd := by
  simp [Heap.push, Heap.len]

/-- Whether vertex `u` in `H` is a data-type constructor vertex. -/
@[expose] def Heap.isConstr (H : Heap) (u : ℕ) : Bool :=
  match H.nodes[u]? with
  | some nd => nd.isConstr
  | none => false

/-- Well-typing of vertex `r` in heap `H` at normal ground type `τ`. -/
def Heap.HasType (H : Heap) (r : ℕ) (τ : NormTy) : Prop :=
  if hr : r < H.nodes.length then
    match hnd : H.nodes[r] with
    | .unit => τ = .unit
    | .inj left t₁ t₂ c =>
      τ = .sum t₁ t₂ ∧ H.HasType c (if left then t₁ else t₂)
    | .pair t₁ t₂ c₁ c₂ =>
      τ = .prod t₁ t₂ ∧ H.HasType c₁ t₁ ∧ H.HasType c₂ t₂
    | .constr P c =>
      τ = .mu P ∧ H.HasType c (P.applyNorm (.mu P))
  else False
termination_by r
decreasing_by
  all_goals
    exact H.acyclic r hr _ (by simp [hnd, VNode.children])

/-- Non-dependent unfolding equation for `Heap.HasType`. -/
theorem Heap.hasType_eq {H : Heap} {r : ℕ} (hr : r < H.len) (τ : NormTy) :
    H.HasType r τ ↔
      match H.nodes[r]'hr with
      | .unit => τ = .unit
      | .inj left t₁ t₂ c =>
        τ = .sum t₁ t₂ ∧ H.HasType c (if left then t₁ else t₂)
      | .pair t₁ t₂ c₁ c₂ =>
        τ = .prod t₁ t₂ ∧ H.HasType c₁ t₁ ∧ H.HasType c₂ t₂
      | .constr P c =>
        τ = .mu P ∧ H.HasType c (P.applyNorm (.mu P)) := by
  conv_lhs => unfold Heap.HasType
  rw [dite_eq_left hr]
  split <;> rename_i h <;> rw [h]

/-- Any well-typed vertex lies in bounds of the heap. -/
theorem Heap.HasType.lt_len {H : Heap} {r : ℕ} {τ : NormTy} (h : H.HasType r τ) :
    r < H.len := by
  unfold Heap.HasType at h
  split_ifs at h with hr
  · exact hr

/-- The node tag of a well-typed vertex equals its type. -/
theorem Heap.HasType.node_ty {H : Heap} {r : ℕ} {τ : NormTy} (h : H.HasType r τ) :
    (H.nodes[r]'h.lt_len).ty = τ := by
  have hlt := h.lt_len
  rw [H.hasType_eq hlt] at h
  cases hnd : H.nodes[r]'hlt with
  | unit => rw [hnd] at h; simp [VNode.ty, h]
  | inj b t₁ t₂ c => rw [hnd] at h; simp [VNode.ty, h.1]
  | pair t₁ t₂ c₁ c₂ => rw [hnd] at h; simp [VNode.ty, h.1]
  | constr P c => rw [hnd] at h; simp [VNode.ty, h.1]

/-- Uniqueness of vertex typing in a heap. -/
theorem Heap.HasType.unique {H : Heap} {r : ℕ} {τ₁ τ₂ : NormTy}
    (h₁ : H.HasType r τ₁) (h₂ : H.HasType r τ₂) : τ₁ = τ₂ := by
  rw [← h₁.node_ty, ← h₂.node_ty]

/-- Heap well-typing is preserved by heap extension. -/
theorem Heap.HasType.mono {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) {r : ℕ} {τ : NormTy}
    (h : H₁.HasType r τ) : H₂.HasType r τ := by
  induction r using Nat.strong_induction_on generalizing τ with
  | ind r ih =>
    have hlt₁ := h.lt_len
    have hlt₂ : r < H₂.len := Nat.lt_of_lt_of_le hlt₁ hp.len_le
    rw [H₁.hasType_eq hlt₁] at h
    rw [H₂.hasType_eq hlt₂, hp.getElem_eq hlt₁]
    cases hnd : H₁.nodes[r]'hlt₁ with
    | unit => rw [hnd] at h; exact h
    | inj b t₁ t₂ c =>
      rw [hnd] at h
      have hc : c < r := H₁.acyclic r hlt₁ c (by simp [hnd, VNode.children])
      exact ⟨h.1, ih c hc h.2⟩
    | pair t₁ t₂ c₁ c₂ =>
      rw [hnd] at h
      have hc₁ : c₁ < r := H₁.acyclic r hlt₁ c₁ (by simp [hnd, VNode.children])
      have hc₂ : c₂ < r := H₁.acyclic r hlt₁ c₂ (by simp [hnd, VNode.children])
      exact ⟨h.1, ih c₁ hc₁ h.2.1, ih c₂ hc₂ h.2.2⟩
    | constr P c =>
      rw [hnd] at h
      have hc : c < r := H₁.acyclic r hlt₁ c (by simp [hnd, VNode.children])
      exact ⟨h.1, ih c hc h.2⟩

/-- Set of vertices reachable from `r` in heap `H`. -/
def Heap.reach (H : Heap) (r : ℕ) : Finset ℕ :=
  if hr : r < H.nodes.length then
    match hnd : H.nodes[r] with
    | .unit => {r}
    | .inj _ _ _ c => insert r (H.reach c)
    | .pair _ _ c₁ c₂ => insert r (H.reach c₁ ∪ H.reach c₂)
    | .constr _ c => insert r (H.reach c)
  else ∅
termination_by r
decreasing_by
  all_goals
    exact H.acyclic r hr _ (by simp [hnd, VNode.children])

/-- Non-dependent unfolding equation for `Heap.reach`. -/
theorem Heap.reach_eq {H : Heap} {r : ℕ} (hr : r < H.len) :
    H.reach r =
      match H.nodes[r]'hr with
      | .unit => {r}
      | .inj _ _ _ c => insert r (H.reach c)
      | .pair _ _ c₁ c₂ => insert r (H.reach c₁ ∪ H.reach c₂)
      | .constr _ c => insert r (H.reach c) := by
  conv_lhs => unfold Heap.reach
  rw [dite_eq_left hr]
  split <;> rename_i h <;> rw [h]

/-- `H.reach r = ∅` when `r` is out of bounds. -/
theorem Heap.reach_of_ge {H : Heap} {r : ℕ} (hr : ¬ r < H.len) : H.reach r = ∅ := by
  unfold Heap.reach
  exact dite_eq_right hr

/-- Unfold vertex `r` in heap `H` to a finite `ValTree`. -/
def Heap.unfold (H : Heap) (r : ℕ) : ValTree :=
  if hr : r < H.nodes.length then
    match hnd : H.nodes[r] with
    | .unit => .unit
    | .inj b t₁ t₂ c => .inj b t₁ t₂ (H.unfold c)
    | .pair t₁ t₂ c₁ c₂ => .pair t₁ t₂ (H.unfold c₁) (H.unfold c₂)
    | .constr P c => .constr P (H.unfold c)
  else .unit
termination_by r
decreasing_by
  all_goals
    exact H.acyclic r hr _ (by simp [hnd, VNode.children])

/-- Non-dependent unfolding equation for `Heap.unfold`. -/
theorem Heap.unfold_eq {H : Heap} {r : ℕ} (hr : r < H.len) :
    H.unfold r =
      match H.nodes[r]'hr with
      | .unit => .unit
      | .inj b t₁ t₂ c => .inj b t₁ t₂ (H.unfold c)
      | .pair t₁ t₂ c₁ c₂ => .pair t₁ t₂ (H.unfold c₁) (H.unfold c₂)
      | .constr P c => .constr P (H.unfold c) := by
  conv_lhs => unfold Heap.unfold
  rw [dite_eq_left hr]
  split <;> rename_i h <;> rw [h]

/-- Constructor vertices reachable from `r` in heap `H`. -/
@[expose] def Heap.cVerts (H : Heap) (r : ℕ) : Finset ℕ :=
  (H.reach r).filter (fun u ↦ H.isConstr u)

/-- Size of the value term graph rooted at `r` in `H` (Definition `d:size`, `ms.tex:1299`). -/
@[expose] def Heap.size (H : Heap) (r : ℕ) : ℕ :=
  (H.cVerts r).card

/-- Every vertex reachable from `r` satisfies `u ≤ r`. -/
theorem Heap.reach_le {H : Heap} {r u : ℕ} (hu : u ∈ H.reach r) : u ≤ r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases lt_or_ge r H.len with hr | hge
    · rw [H.reach_eq hr] at hu
      cases hnd : H.nodes[r]'hr with
      | unit =>
        rw [hnd] at hu
        simp only [Finset.mem_singleton] at hu
        omega
      | inj b t₁ t₂ c =>
        rw [hnd] at hu
        simp only [Finset.mem_insert] at hu
        have hc : c < r := H.acyclic r hr c (by simp [hnd, VNode.children])
        rcases hu with rfl | hcu
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih c hc hcu) hc)
      | pair t₁ t₂ c₁ c₂ =>
        rw [hnd] at hu
        simp only [Finset.mem_insert, Finset.mem_union] at hu
        have hc₁ : c₁ < r := H.acyclic r hr c₁ (by simp [hnd, VNode.children])
        have hc₂ : c₂ < r := H.acyclic r hr c₂ (by simp [hnd, VNode.children])
        rcases hu with rfl | h₁ | h₂
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih c₁ hc₁ h₁) hc₁)
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih c₂ hc₂ h₂) hc₂)
      | constr P c =>
        rw [hnd] at hu
        simp only [Finset.mem_insert] at hu
        have hc : c < r := H.acyclic r hr c (by simp [hnd, VNode.children])
        rcases hu with rfl | hcu
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih c hc hcu) hc)
    · rw [H.reach_of_ge (Nat.not_lt.mpr hge)] at hu; simp at hu

/-- `r ∈ H.reach r` whenever `r < H.len`. -/
theorem Heap.mem_reach_self {H : Heap} {r : ℕ} (hr : r < H.len) : r ∈ H.reach r := by
  rw [H.reach_eq hr]
  cases H.nodes[r]'hr <;> simp

/-- Every vertex reachable from `r < H.len` is `< H.len`. -/
theorem Heap.reach_lt_len {H : Heap} {r u : ℕ} (hr : r < H.len) (hu : u ∈ H.reach r) :
    u < H.len :=
  Nat.lt_of_le_of_lt (H.reach_le hu) hr

/-- Every child of a reachable vertex in `H` is reachable. -/
theorem Heap.child_mem_reach {H : Heap} {r u c : ℕ} (hu : u ∈ H.reach r)
    (hlt : u < H.len) (hc : c ∈ (H.nodes[u]'hlt).children) : c ∈ H.reach r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r < H.len
    · rw [H.reach_eq hr] at hu ⊢
      cases hnd : H.nodes[r]'hr with
      | unit =>
        rw [hnd] at hu
        simp only [Finset.mem_singleton] at hu
        subst hu
        simp [hnd, VNode.children] at hc
      | inj b t₁ t₂ d =>
        rw [hnd] at hu
        simp only [Finset.mem_insert] at hu ⊢
        have hd : d < r := H.acyclic r hr d (by simp [hnd, VNode.children])
        rcases hu with rfl | hu'
        · simp only [hnd, VNode.children, List.mem_singleton] at hc
          subst hc
          exact Or.inr (H.mem_reach_self (Nat.lt_trans hd hr))
        · exact Or.inr (ih d hd hu')
      | pair t₁ t₂ d₁ d₂ =>
        rw [hnd] at hu
        simp only [Finset.mem_insert, Finset.mem_union] at hu ⊢
        have hd₁ : d₁ < r := H.acyclic r hr d₁ (by simp [hnd, VNode.children])
        have hd₂ : d₂ < r := H.acyclic r hr d₂ (by simp [hnd, VNode.children])
        rcases hu with rfl | h₁ | h₂
        · simp only [hnd, VNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact Or.inr (Or.inl (H.mem_reach_self (Nat.lt_trans hd₁ hr)))
          · exact Or.inr (Or.inr (H.mem_reach_self (Nat.lt_trans hd₂ hr)))
        · exact Or.inr (Or.inl (ih d₁ hd₁ h₁))
        · exact Or.inr (Or.inr (ih d₂ hd₂ h₂))
      | constr P d =>
        rw [hnd] at hu
        simp only [Finset.mem_insert] at hu ⊢
        have hd : d < r := H.acyclic r hr d (by simp [hnd, VNode.children])
        rcases hu with rfl | hu'
        · simp only [hnd, VNode.children, List.mem_singleton] at hc
          subst hc
          exact Or.inr (H.mem_reach_self (Nat.lt_trans hd hr))
        · exact Or.inr (ih d hd hu')
    · rw [H.reach_of_ge hr] at hu; simp at hu

/-- Reachability is preserved by heap extension. -/
theorem Heap.reach_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) {r : ℕ} (hr : r < H₁.len) :
    H₂.reach r = H₁.reach r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have hr₂ : r < H₂.len := Nat.lt_of_lt_of_le hr hp.len_le
    rw [H₂.reach_eq hr₂, H₁.reach_eq hr, hp.getElem_eq hr]
    cases hnd : H₁.nodes[r]'hr with
    | unit => rfl
    | inj b t₁ t₂ c =>
      dsimp only
      have hc : c < r := H₁.acyclic r hr c (by simp [hnd, VNode.children])
      rw [ih c hc (Nat.lt_trans hc hr)]
    | pair t₁ t₂ c₁ c₂ =>
      dsimp only
      have hc₁ : c₁ < r := H₁.acyclic r hr c₁ (by simp [hnd, VNode.children])
      have hc₂ : c₂ < r := H₁.acyclic r hr c₂ (by simp [hnd, VNode.children])
      rw [ih c₁ hc₁ (Nat.lt_trans hc₁ hr), ih c₂ hc₂ (Nat.lt_trans hc₂ hr)]
    | constr P c =>
      dsimp only
      have hc : c < r := H₁.acyclic r hr c (by simp [hnd, VNode.children])
      rw [ih c hc (Nat.lt_trans hc hr)]

/-- Unfolding is preserved by heap extension. -/
theorem Heap.unfold_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) {r : ℕ} (hr : r < H₁.len) :
    H₂.unfold r = H₁.unfold r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have hr₂ : r < H₂.len := Nat.lt_of_lt_of_le hr hp.len_le
    rw [H₂.unfold_eq hr₂, H₁.unfold_eq hr, hp.getElem_eq hr]
    cases hnd : H₁.nodes[r]'hr with
    | unit => rfl
    | inj b t₁ t₂ c =>
      dsimp only
      have hc : c < r := H₁.acyclic r hr c (by simp [hnd, VNode.children])
      rw [ih c hc (Nat.lt_trans hc hr)]
    | pair t₁ t₂ c₁ c₂ =>
      dsimp only
      have hc₁ : c₁ < r := H₁.acyclic r hr c₁ (by simp [hnd, VNode.children])
      have hc₂ : c₂ < r := H₁.acyclic r hr c₂ (by simp [hnd, VNode.children])
      rw [ih c₁ hc₁ (Nat.lt_trans hc₁ hr), ih c₂ hc₂ (Nat.lt_trans hc₂ hr)]
    | constr P c =>
      dsimp only
      have hc : c < r := H₁.acyclic r hr c (by simp [hnd, VNode.children])
      rw [ih c hc (Nat.lt_trans hc hr)]

/-- `cVerts` is preserved by heap extension. -/
theorem Heap.cVerts_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) {r : ℕ} (hr : r < H₁.len) :
    H₂.cVerts r = H₁.cVerts r := by
  unfold Heap.cVerts
  rw [H₁.reach_prefix_eq hp hr]
  apply Finset.filter_congr
  intro u hu
  have hult : u < H₁.len := H₁.reach_lt_len hr hu
  simp [Heap.isConstr, hp.getElem?_eq hult]

/-- `size` is preserved by heap extension. -/
theorem Heap.size_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) {r : ℕ} (hr : r < H₁.len) :
    H₂.size r = H₁.size r := by
  simp [Heap.size, H₁.cVerts_prefix_eq hp hr]

/-- Unfolding preserves typing. -/
theorem Heap.hasType_unfold {H : Heap} {r : ℕ} {τ : NormTy} (h : H.HasType r τ) :
    (H.unfold r).HasType τ := by
  induction r using Nat.strong_induction_on generalizing τ with
  | ind r ih =>
    have hr := h.lt_len
    rw [H.hasType_eq hr] at h
    rw [H.unfold_eq hr]
    cases hnd : H.nodes[r]'hr with
    | unit =>
      rw [hnd] at h; subst h; exact .unit
    | inj b t₁ t₂ c =>
      rw [hnd] at h
      have hc : c < r := H.acyclic r hr c (by simp [hnd, VNode.children])
      obtain ⟨rfl, hty⟩ := h
      cases b
      · exact .inj_right (ih c hc hty)
      · exact .inj_left (ih c hc hty)
    | pair t₁ t₂ c₁ c₂ =>
      rw [hnd] at h
      have hc₁ : c₁ < r := H.acyclic r hr c₁ (by simp [hnd, VNode.children])
      have hc₂ : c₂ < r := H.acyclic r hr c₂ (by simp [hnd, VNode.children])
      obtain ⟨rfl, h₁, h₂⟩ := h
      exact .pair (ih c₁ hc₁ h₁) (ih c₂ hc₂ h₂)
    | constr P c =>
      rw [hnd] at h
      have hc : c < r := H.acyclic r hr c (by simp [hnd, VNode.children])
      obtain ⟨rfl, hty⟩ := h
      exact .constr (ih c hc hty)

/-- Every vertex reachable from a type-`τ` root is well-typed at some subtype in `τ.subTypes`. -/
theorem Heap.reach_hasType_subTypes {H : Heap} {r : ℕ} {τ : NormTy} (h : H.HasType r τ) :
    ∀ u ∈ H.reach r, ∃ σ ∈ τ.subTypes, H.HasType u σ := by
  induction r using Nat.strong_induction_on generalizing τ with
  | ind r ih =>
    intro u hu
    have hr := h.lt_len
    rw [H.reach_eq hr] at hu
    have hcopy := h
    rw [H.hasType_eq hr] at h
    cases hnd : H.nodes[r]'hr with
    | unit =>
      rw [hnd] at hu
      simp only [Finset.mem_singleton] at hu
      subst hu
      exact ⟨τ, τ.mem_subTypes_self, hcopy⟩
    | inj b t₁ t₂ c =>
      rw [hnd] at hu h
      simp only [Finset.mem_insert] at hu
      obtain ⟨rfl, hc_ty⟩ := h
      rcases hu with rfl | hcu
      · exact ⟨.sum t₁ t₂, NormTy.mem_subTypes_self _, hcopy⟩
      · have hc : c < r := H.acyclic r hr c (by simp [hnd, VNode.children])
        obtain ⟨σ, hσ, hu_ty⟩ := ih c hc hc_ty u hcu
        cases b
        · exact ⟨σ, NormTy.subTypes_subset_of_mem
            (NormTy.mem_subTypes_sum_right (NormTy.mem_subTypes_self _)) hσ, hu_ty⟩
        · exact ⟨σ, NormTy.subTypes_subset_of_mem
            (NormTy.mem_subTypes_sum_left (NormTy.mem_subTypes_self _)) hσ, hu_ty⟩
    | pair t₁ t₂ c₁ c₂ =>
      rw [hnd] at hu h
      simp only [Finset.mem_insert, Finset.mem_union] at hu
      obtain ⟨rfl, h₁, h₂⟩ := h
      rcases hu with rfl | hu₁ | hu₂
      · exact ⟨.prod t₁ t₂, NormTy.mem_subTypes_self _, hcopy⟩
      · have hc₁ : c₁ < r := H.acyclic r hr c₁ (by simp [hnd, VNode.children])
        obtain ⟨σ, hσ, hu_ty⟩ := ih c₁ hc₁ h₁ u hu₁
        exact ⟨σ, NormTy.subTypes_subset_of_mem
          (NormTy.mem_subTypes_prod_left (NormTy.mem_subTypes_self _)) hσ, hu_ty⟩
      · have hc₂ : c₂ < r := H.acyclic r hr c₂ (by simp [hnd, VNode.children])
        obtain ⟨σ, hσ, hu_ty⟩ := ih c₂ hc₂ h₂ u hu₂
        exact ⟨σ, NormTy.subTypes_subset_of_mem
          (NormTy.mem_subTypes_prod_right (NormTy.mem_subTypes_self _)) hσ, hu_ty⟩
    | constr P c =>
      rw [hnd] at hu h
      simp only [Finset.mem_insert] at hu
      obtain ⟨rfl, hc_ty⟩ := h
      rcases hu with rfl | hcu
      · exact ⟨.mu P, NormTy.mem_subTypes_self _, hcopy⟩
      · have hc : c < r := H.acyclic r hr c (by simp [hnd, VNode.children])
        obtain ⟨σ, hσ, hu_ty⟩ := ih c hc hc_ty u hcu
        exact ⟨σ, NormTy.subTypes_subset_of_mem
          (NormTy.mem_subTypes_mu_unfold (NormTy.mem_subTypes_self _)) hσ, hu_ty⟩

/-- A typed value term graph (VTG): a rooted subgraph of an acyclic labeled vertex heap (§3.4). -/
@[ext]
structure Vtg : Type where
  /-- Underlying acyclic vertex heap. -/
  heap : Heap
  /-- Root vertex identifier. -/
  root : ℕ
  /-- Ground type of the value term graph. -/
  ty : NormTy
  /-- Well-typing proof for the root vertex. -/
  well_typed : heap.HasType root ty

/-- Size `size(v)` of a VTG: number of reachable `c_{μP}` constructor vertices
(Definition `d:size`, `ms.tex:1299-1305`). -/
@[expose] def Vtg.size (v : Vtg) : ℕ := v.heap.size v.root

/-- Total number of vertices reachable in a VTG. -/
@[expose] def Vtg.vertCount (v : Vtg) : ℕ := (v.heap.reach v.root).card

/-- Tree unfolding of a VTG. -/
@[expose] def Vtg.unfold (v : Vtg) : ValTree := v.heap.unfold v.root

/-- Bisimilarity `v ~ v̂` of two value term graphs (Definition `d:bisim`, `ms.tex:1272-1291`). -/
@[expose] def Vtg.Bisim (v₁ v₂ : Vtg) : Prop :=
  v₁.ty = v₂.ty ∧ v₁.unfold = v₂.unfold

theorem Vtg.Bisim.refl (v : Vtg) : v.Bisim v := ⟨rfl, rfl⟩

theorem Vtg.Bisim.symm {v₁ v₂ : Vtg} (h : v₁.Bisim v₂) : v₂.Bisim v₁ :=
  ⟨h.1.symm, h.2.symm⟩

theorem Vtg.Bisim.trans {v₁ v₂ v₃ : Vtg} (h₁ : v₁.Bisim v₂) (h₂ : v₂.Bisim v₃) : v₁.Bisim v₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- Extract the sub-VTG rooted at a well-typed vertex of a heap. -/
@[expose] def Vtg.ofHeap (H : Heap) (r : ℕ) (τ : NormTy) (h : H.HasType r τ) : Vtg :=
  ⟨H, r, τ, h⟩

/-- Recursive characterization of bisimilarity matching Definition `d:bisim`
(`ms.tex:1272-1291`). -/
theorem vtg_bisim_iff (v₁ v₂ : Vtg) :
    v₁.Bisim v₂ ↔
      v₁.ty = v₂.ty ∧
      (v₁.ty = .unit ∨
       (∃ (t₁ t₂ : NormTy) (a₁ a₂ b₁ b₂ : ℕ)
          (ha₁ : v₁.heap.HasType a₁ t₁) (ha₂ : v₁.heap.HasType a₂ t₂)
          (hb₁ : v₂.heap.HasType b₁ t₁) (hb₂ : v₂.heap.HasType b₂ t₂),
          v₁.ty = .prod t₁ t₂ ∧
          v₁.heap.nodes[v₁.root]'v₁.well_typed.lt_len = .pair t₁ t₂ a₁ a₂ ∧
          v₂.heap.nodes[v₂.root]'v₂.well_typed.lt_len = .pair t₁ t₂ b₁ b₂ ∧
          (Vtg.ofHeap v₁.heap a₁ t₁ ha₁).Bisim (Vtg.ofHeap v₂.heap b₁ t₁ hb₁) ∧
          (Vtg.ofHeap v₁.heap a₂ t₂ ha₂).Bisim (Vtg.ofHeap v₂.heap b₂ t₂ hb₂)) ∨
       (∃ (b : Bool) (t₁ t₂ : NormTy) (a c : ℕ)
          (ha : v₁.heap.HasType a (if b then t₁ else t₂))
          (hc : v₂.heap.HasType c (if b then t₁ else t₂)),
          v₁.ty = .sum t₁ t₂ ∧
          v₁.heap.nodes[v₁.root]'v₁.well_typed.lt_len = .inj b t₁ t₂ a ∧
          v₂.heap.nodes[v₂.root]'v₂.well_typed.lt_len = .inj b t₁ t₂ c ∧
          (Vtg.ofHeap v₁.heap a _ ha).Bisim (Vtg.ofHeap v₂.heap c _ hc)) ∨
       (∃ (P : PolyF) (a c : ℕ)
          (ha : v₁.heap.HasType a (P.applyNorm (.mu P)))
          (hc : v₂.heap.HasType c (P.applyNorm (.mu P))),
          v₁.ty = .mu P ∧
          v₁.heap.nodes[v₁.root]'v₁.well_typed.lt_len = .constr P a ∧
          v₂.heap.nodes[v₂.root]'v₂.well_typed.lt_len = .constr P c ∧
          (Vtg.ofHeap v₁.heap a _ ha).Bisim (Vtg.ofHeap v₂.heap c _ hc))) := by
  constructor
  · rintro ⟨hty, hunf⟩
    refine ⟨hty, ?_⟩
    have hr₁ := v₁.well_typed.lt_len
    have hr₂ := v₂.well_typed.lt_len
    have hwt₁ := v₁.well_typed
    have hwt₂ := v₂.well_typed
    rw [v₁.heap.hasType_eq hr₁] at hwt₁
    rw [v₂.heap.hasType_eq hr₂] at hwt₂
    unfold Vtg.unfold at hunf
    rw [v₁.heap.unfold_eq hr₁, v₂.heap.unfold_eq hr₂] at hunf
    cases hnd₁ : v₁.heap.nodes[v₁.root]'hr₁ <;> cases hnd₂ : v₂.heap.nodes[v₂.root]'hr₂
    all_goals rw [hnd₁] at hwt₁ hunf; rw [hnd₂] at hwt₂ hunf
    · exact Or.inl hwt₁
    · cases hunf
    · cases hunf
    · cases hunf
    · cases hunf
    · rename_i b₁ t₁ t₂ a b₂ s₁ s₂ c
      injection hunf with hb ht₁ ht₂ hcu
      subst hb; subst ht₁; subst ht₂
      exact Or.inr (Or.inr (Or.inl ⟨b₁, t₁, t₂, a, c, hwt₁.2, hwt₂.2, hwt₁.1, rfl, rfl,
        ⟨rfl, hcu⟩⟩))
    · cases hunf
    · cases hunf
    · cases hunf
    · cases hunf
    · rename_i t₁ t₂ a₁ a₂ s₁ s₂ b₁ b₂
      injection hunf with ht₁ ht₂ hf hs
      subst ht₁; subst ht₂
      exact Or.inr (Or.inl ⟨t₁, t₂, a₁, a₂, b₁, b₂, hwt₁.2.1, hwt₁.2.2, hwt₂.2.1, hwt₂.2.2,
        hwt₁.1, rfl, rfl, ⟨rfl, hf⟩, ⟨rfl, hs⟩⟩)
    · cases hunf
    · cases hunf
    · cases hunf
    · cases hunf
    · rename_i P₁ a P₂ c
      injection hunf with hP hcu
      subst hP
      exact Or.inr (Or.inr (Or.inr ⟨P₁, a, c, hwt₁.2, hwt₂.2, hwt₁.1, rfl, rfl, ⟨rfl, hcu⟩⟩))
  · rintro ⟨hty, hcases⟩
    refine ⟨hty, ?_⟩
    have hr₁ := v₁.well_typed.lt_len
    have hr₂ := v₂.well_typed.lt_len
    unfold Vtg.unfold
    rw [v₁.heap.unfold_eq hr₁, v₂.heap.unfold_eq hr₂]
    rcases hcases with hunit | hprod | hsum | hmu
    · have ht₁ : (v₁.heap.nodes[v₁.root]'hr₁).ty = .unit := v₁.well_typed.node_ty.trans hunit
      have ht₂ : (v₂.heap.nodes[v₂.root]'hr₂).ty = .unit :=
        v₂.well_typed.node_ty.trans (hty.symm.trans hunit)
      cases hnd₁ : v₁.heap.nodes[v₁.root]'hr₁ <;> simp [hnd₁, VNode.ty] at ht₁
      cases hnd₂ : v₂.heap.nodes[v₂.root]'hr₂ <;> simp [hnd₂, VNode.ty] at ht₂
      rfl
    · rcases hprod with ⟨t₁, t₂, a₁, a₂, b₁, b₂, _, _, _, _, _, hnd₁, hnd₂, hb₁, hb₂⟩
      rw [hnd₁, hnd₂]
      simp only [Vtg.Bisim, Vtg.ofHeap, Vtg.unfold] at hb₁ hb₂
      simp [hb₁.2, hb₂.2]
    · rcases hsum with ⟨b, t₁, t₂, a, c, _, _, _, hnd₁, hnd₂, hb⟩
      rw [hnd₁, hnd₂]
      simp only [Vtg.Bisim, Vtg.ofHeap, Vtg.unfold] at hb
      simp [hb.2]
    · rcases hmu with ⟨P, a, c, _, _, _, hnd₁, hnd₂, hb⟩
      rw [hnd₁, hnd₂]
      simp only [Vtg.Bisim, Vtg.ofHeap, Vtg.unfold] at hb
      simp [hb.2]

/-! ### Lemma `l:size:bnd`: Total Vertex Count Bound -/

/-- Non-constructor vertices reachable from `r` in `H` without crossing a `c_{μP}` node. -/
private def Heap.shallowVerts (H : Heap) (r : ℕ) : Finset ℕ :=
  if hr : r < H.nodes.length then
    match hnd : H.nodes[r] with
    | .unit => {r}
    | .inj _ _ _ c => insert r (H.shallowVerts c)
    | .pair _ _ c₁ c₂ => insert r (H.shallowVerts c₁ ∪ H.shallowVerts c₂)
    | .constr _ _ => {r}
  else ∅
termination_by r
decreasing_by
  all_goals
    exact H.acyclic r hr _ (by simp [hnd, VNode.children])

private theorem Heap.shallowVerts_eq {H : Heap} {r : ℕ} (hr : r < H.len) :
    H.shallowVerts r =
      match H.nodes[r]'hr with
      | .unit => {r}
      | .inj _ _ _ c => insert r (H.shallowVerts c)
      | .pair _ _ c₁ c₂ => insert r (H.shallowVerts c₁ ∪ H.shallowVerts c₂)
      | .constr _ _ => {r} := by
  conv_lhs => unfold Heap.shallowVerts
  rw [dite_eq_left hr]
  split <;> rename_i h <;> rw [h]

private theorem Heap.card_shallowVerts_le {H : Heap} {r : ℕ} {τ : NormTy} (h : H.HasType r τ) :
    (H.shallowVerts r).card ≤ τ.structSize := by
  induction r using Nat.strong_induction_on generalizing τ with
  | ind r ih =>
    have hr := h.lt_len
    rw [H.hasType_eq hr] at h
    rw [H.shallowVerts_eq hr]
    cases hnd : H.nodes[r]'hr with
    | unit =>
      rw [hnd] at h; subst h; simp
    | inj b t₁ t₂ c =>
      rw [hnd] at h
      obtain ⟨rfl, hc_ty⟩ := h
      have hc : c < r := H.acyclic r hr c (by simp [hnd, VNode.children])
      have hsub := ih c hc hc_ty
      have hcard : (insert r (H.shallowVerts c)).card ≤ 1 + (H.shallowVerts c).card := by
        have := Finset.card_insert_le r (H.shallowVerts c); omega
      cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte, NormTy.structSize_sum] at hsub ⊢ <;> omega
    | pair t₁ t₂ c₁ c₂ =>
      rw [hnd] at h
      obtain ⟨rfl, h₁, h₂⟩ := h
      have hc₁ : c₁ < r := H.acyclic r hr c₁ (by simp [hnd, VNode.children])
      have hc₂ : c₂ < r := H.acyclic r hr c₂ (by simp [hnd, VNode.children])
      have hs₁ := ih c₁ hc₁ h₁
      have hs₂ := ih c₂ hc₂ h₂
      have hcard1 := Finset.card_insert_le r (H.shallowVerts c₁ ∪ H.shallowVerts c₂)
      have hcard2 := Finset.card_union_le (H.shallowVerts c₁) (H.shallowVerts c₂)
      simp only [NormTy.structSize_prod]
      omega
    | constr P c =>
      rw [hnd] at h
      obtain ⟨rfl, _⟩ := h
      simp

private theorem Heap.reach_subset_shallow_biUnion (H : Heap) (r : ℕ) :
    H.reach r ⊆ H.shallowVerts r ∪
      (H.cVerts r).biUnion (fun w ↦
        match H.nodes[w]? with
        | some (.constr _ c) => H.shallowVerts c
        | _ => ∅) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro u hu
    by_cases hr : r < H.len
    · rw [H.reach_eq hr] at hu
      cases hnd : H.nodes[r]'hr with
      | unit =>
        rw [hnd] at hu
        simp only [Finset.mem_singleton] at hu
        subst hu
        apply Finset.mem_union_left
        rw [H.shallowVerts_eq hr, hnd]; simp
      | inj b t₁ t₂ c =>
        rw [hnd] at hu
        simp only [Finset.mem_insert] at hu
        have hc : c < r := H.acyclic r hr c (by simp [hnd, VNode.children])
        rcases hu with rfl | hcu
        · apply Finset.mem_union_left
          rw [H.shallowVerts_eq hr, hnd]; simp
        · have hsub := ih c hc hcu
          simp only [Finset.mem_union, Finset.mem_biUnion] at hsub ⊢
          rcases hsub with hsh | ⟨w, hw, hwu⟩
          · left; rw [H.shallowVerts_eq hr, hnd]; exact Finset.mem_insert_of_mem hsh
          · right
            refine ⟨w, ?_, hwu⟩
            simp only [Heap.cVerts, Finset.mem_filter] at hw ⊢
            refine ⟨?_, hw.2⟩
            rw [H.reach_eq hr, hnd]; exact Finset.mem_insert_of_mem hw.1
      | pair t₁ t₂ c₁ c₂ =>
        rw [hnd] at hu
        simp only [Finset.mem_insert, Finset.mem_union] at hu
        have hc₁ : c₁ < r := H.acyclic r hr c₁ (by simp [hnd, VNode.children])
        have hc₂ : c₂ < r := H.acyclic r hr c₂ (by simp [hnd, VNode.children])
        rcases hu with rfl | hu₁ | hu₂
        · apply Finset.mem_union_left
          rw [H.shallowVerts_eq hr, hnd]; simp
        · have hsub := ih c₁ hc₁ hu₁
          simp only [Finset.mem_union, Finset.mem_biUnion] at hsub ⊢
          rcases hsub with hsh | ⟨w, hw, hwu⟩
          · left; rw [H.shallowVerts_eq hr, hnd]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hsh)
          · right
            refine ⟨w, ?_, hwu⟩
            simp only [Heap.cVerts, Finset.mem_filter] at hw ⊢
            refine ⟨?_, hw.2⟩
            rw [H.reach_eq hr, hnd]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw.1)
        · have hsub := ih c₂ hc₂ hu₂
          simp only [Finset.mem_union, Finset.mem_biUnion] at hsub ⊢
          rcases hsub with hsh | ⟨w, hw, hwu⟩
          · left; rw [H.shallowVerts_eq hr, hnd]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hsh)
          · right
            refine ⟨w, ?_, hwu⟩
            simp only [Heap.cVerts, Finset.mem_filter] at hw ⊢
            refine ⟨?_, hw.2⟩
            rw [H.reach_eq hr, hnd]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw.1)
      | constr P c =>
        rw [hnd] at hu
        simp only [Finset.mem_insert] at hu
        have hc : c < r := H.acyclic r hr c (by simp [hnd, VNode.children])
        rcases hu with rfl | hcu
        · apply Finset.mem_union_left
          rw [H.shallowVerts_eq hr, hnd]; simp
        · have hsub := ih c hc hcu
          simp only [Finset.mem_union, Finset.mem_biUnion] at hsub ⊢
          rcases hsub with hsh | ⟨w, hw, hwu⟩
          · right
            refine ⟨r, ?_, ?_⟩
            · simp only [Heap.cVerts, Finset.mem_filter]
              refine ⟨H.mem_reach_self hr, ?_⟩
              simp [Heap.isConstr, List.getElem?_eq_getElem hr, hnd, VNode.isConstr]
            · simp [List.getElem?_eq_getElem hr, hnd, hsh]
          · right
            refine ⟨w, ?_, hwu⟩
            simp only [Heap.cVerts, Finset.mem_filter] at hw ⊢
            refine ⟨?_, hw.2⟩
            rw [H.reach_eq hr, hnd]; exact Finset.mem_insert_of_mem hw.1
    · rw [H.reach_of_ge hr] at hu; simp at hu

/-- **Lemma `l:size:bnd`** (`ms.tex:1310-1317`): For each ground type `γ`, there is a constant
`k_γ` such that every type-`γ` value term graph `v` has at most `k_γ * (1 + size(v))` vertices. -/
theorem vtg_vertex_count_bound (γ : NormTy) :
    ∃ k : ℕ, ∀ v : Vtg, v.ty = γ → v.vertCount ≤ k * (1 + v.size) := by
  let M : ℕ := γ.subTypes.sup NormTy.structSize
  refine ⟨M, fun v hv ↦ ?_⟩
  subst hv
  let g : ℕ → Finset ℕ := fun w ↦
    match v.heap.nodes[w]? with
    | some (.constr _ c) => v.heap.shallowVerts c
    | _ => ∅
  have hsub := v.heap.reach_subset_shallow_biUnion v.root
  have h1 : v.vertCount ≤ (v.heap.shallowVerts v.root).card +
      ((v.heap.cVerts v.root).biUnion g).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hroot_le : (v.heap.shallowVerts v.root).card ≤ M := by
    have hst := v.heap.card_shallowVerts_le v.well_typed
    have hsup : v.ty.structSize ≤ M := Finset.le_sup (f := NormTy.structSize) v.ty.mem_subTypes_self
    exact le_trans hst hsup
  have hbi_le : ((v.heap.cVerts v.root).biUnion g).card ≤ (v.heap.cVerts v.root).card * M := by
    refine le_trans Finset.card_biUnion_le ?_
    have hsum : ∀ w ∈ v.heap.cVerts v.root, (g w).card ≤ M := by
      intro w hw
      dsimp only [g]
      simp only [Heap.cVerts, Finset.mem_filter] at hw
      obtain ⟨σ, hσ, hw_ty⟩ := v.heap.reach_hasType_subTypes v.well_typed w hw.1
      have hwlt := hw_ty.lt_len
      rw [List.getElem?_eq_getElem hwlt]
      have hwt := hw_ty
      rw [v.heap.hasType_eq hwlt] at hwt
      cases hnd : v.heap.nodes[w]'hwlt with
      | constr P c =>
        rw [hnd] at hwt
        obtain ⟨rfl, hc_ty⟩ := hwt
        have hst := v.heap.card_shallowVerts_le hc_ty
        have hmem : P.applyNorm (.mu P) ∈ v.ty.subTypes := NormTy.mem_subTypes_mu_unfold hσ
        exact le_trans hst (Finset.le_sup (f := NormTy.structSize) hmem)
      | _ => simp
    calc ∑ w ∈ v.heap.cVerts v.root, (g w).card
        ≤ ∑ _w ∈ v.heap.cVerts v.root, M := Finset.sum_le_sum (f := fun w ↦ (g w).card) hsum
      _ = (v.heap.cVerts v.root).card * M := by simp
  have hvsize : v.size = (v.heap.cVerts v.root).card := rfl
  change v.vertCount ≤ M * (1 + v.size)
  rw [hvsize, Nat.mul_add, Nat.mul_one, Nat.mul_comm M]
  exact le_trans h1 (Nat.add_le_add hroot_le hbi_le)

/-! ### Tree Size (`ts`) and Compressed Size (`cs`) Bounds -/

/-- Tree size `ts(v)` of a VTG: number of constructor nodes in its tree unfolding
(Definition `d:sizes`, `ms.tex:1320-1331`). -/
@[expose] def Vtg.ts (v : Vtg) : ℕ := v.unfold.cSize

/-- Compressed size `cs(v)` of a VTG: number of distinct constructor subtrees of its unfolding
(Definition `d:sizes`, `ms.tex:1320-1331`). -/
@[expose] def Vtg.cs (v : Vtg) : ℕ := v.unfold.compressedSize

/-- A VTG is maximally shared (compressed) iff no two distinct reachable vertices have equal
tree unfoldings (`ms.tex:2474-2484`). -/
@[expose] def Vtg.IsCompressed (v : Vtg) : Prop :=
  ∀ u₁ ∈ v.heap.reach v.root, ∀ u₂ ∈ v.heap.reach v.root,
    v.heap.unfold u₁ = v.heap.unfold u₂ → u₁ = u₂

/-- Upper bound `size(H, r) ≤ (H.unfold r).cSize`. -/
theorem Heap.size_le_unfold_cSize (H : Heap) (r : ℕ) :
    H.size r ≤ (H.unfold r).cSize := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r < H.len
    · unfold Heap.size Heap.cVerts
      rw [H.reach_eq hr, H.unfold_eq hr]
      cases hnd : H.nodes[r]'hr with
      | unit =>
        dsimp only [ValTree.cSize]
        have hnot : H.isConstr r = false := by
          simp [Heap.isConstr, List.getElem?_eq_getElem hr, hnd, VNode.isConstr]
        simp [Finset.filter_singleton, hnot]
      | inj b t₁ t₂ c =>
        have hc : c < r := H.acyclic r hr c (by simp [hnd, VNode.children])
        have hnot : H.isConstr r = false := by
          simp [Heap.isConstr, List.getElem?_eq_getElem hr, hnd, VNode.isConstr]
        dsimp only [ValTree.cSize]
        rw [Finset.filter_insert]
        simp only [hnot, Bool.false_eq_true, ↓reduceIte]
        exact ih c hc
      | pair t₁ t₂ c₁ c₂ =>
        have hc₁ : c₁ < r := H.acyclic r hr c₁ (by simp [hnd, VNode.children])
        have hc₂ : c₂ < r := H.acyclic r hr c₂ (by simp [hnd, VNode.children])
        have hnot : H.isConstr r = false := by
          simp [Heap.isConstr, List.getElem?_eq_getElem hr, hnd, VNode.isConstr]
        dsimp only [ValTree.cSize]
        rw [Finset.filter_insert, Finset.filter_union]
        simp only [hnot, Bool.false_eq_true, ↓reduceIte]
        exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add (ih c₁ hc₁) (ih c₂ hc₂))
      | constr P c =>
        have hc : c < r := H.acyclic r hr c (by simp [hnd, VNode.children])
        have his : H.isConstr r = true := by
          simp [Heap.isConstr, List.getElem?_eq_getElem hr, hnd, VNode.isConstr]
        dsimp only [ValTree.cSize]
        rw [Finset.filter_insert]
        simp only [his, ↓reduceIte]
        have hle := Finset.card_insert_le r ((H.reach c).filter (fun u ↦ H.isConstr u))
        have ihc := ih c hc
        unfold Heap.size Heap.cVerts at ihc
        omega
    · simp [Heap.size, Heap.cVerts, H.reach_of_ge hr]

/-- Unfolding every reachable vertex yields a subtree of the root's unfolding. -/
theorem Heap.unfold_mem_subtrees_of_mem_reach {H : Heap} {r u : ℕ} (hu : u ∈ H.reach r) :
    H.unfold u ∈ (H.unfold r).subtrees := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r < H.len
    · rw [H.reach_eq hr] at hu
      rw [H.unfold_eq hr]
      cases hnd : H.nodes[r]'hr with
      | unit =>
        rw [hnd] at hu
        simp only [Finset.mem_singleton] at hu
        subst hu
        rw [H.unfold_eq hr, hnd]
        simp [ValTree.subtrees]
      | inj b t₁ t₂ c =>
        rw [hnd] at hu
        simp only [Finset.mem_insert] at hu
        rcases hu with rfl | hcu
        · rw [H.unfold_eq hr, hnd]; exact ValTree.mem_subtrees_self _
        · have hc : c < r := H.acyclic r hr c (by simp [hnd, VNode.children])
          exact Finset.mem_insert_of_mem (ih c hc hcu)
      | pair t₁ t₂ c₁ c₂ =>
        rw [hnd] at hu
        simp only [Finset.mem_insert, Finset.mem_union] at hu
        rcases hu with rfl | h₁ | h₂
        · rw [H.unfold_eq hr, hnd]; exact ValTree.mem_subtrees_self _
        · have hc₁ : c₁ < r := H.acyclic r hr c₁ (by simp [hnd, VNode.children])
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih c₁ hc₁ h₁))
        · have hc₂ : c₂ < r := H.acyclic r hr c₂ (by simp [hnd, VNode.children])
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih c₂ hc₂ h₂))
      | constr P c =>
        rw [hnd] at hu
        simp only [Finset.mem_insert] at hu
        rcases hu with rfl | hcu
        · rw [H.unfold_eq hr, hnd]; exact ValTree.mem_subtrees_self _
        · have hc : c < r := H.acyclic r hr c (by simp [hnd, VNode.children])
          exact Finset.mem_insert_of_mem (ih c hc hcu)
    · rw [H.reach_of_ge hr] at hu; simp at hu

/-- Every subtree of `H.unfold r` is the unfolding of some vertex in `H.reach r`. -/
theorem Heap.exists_reach_unfold_eq {H : Heap} {r : ℕ} (hr : r < H.len) {s : ValTree}
    (hs : s ∈ (H.unfold r).subtrees) : ∃ u ∈ H.reach r, H.unfold u = s := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have hunf := H.unfold_eq hr
    rw [hunf] at hs
    cases hnd : H.nodes[r]'hr with
    | unit =>
      rw [hnd] at hs
      simp only [ValTree.subtrees, Finset.mem_singleton] at hs
      exact ⟨r, H.mem_reach_self hr, by rw [hunf, hnd, hs]⟩
    | inj b t₁ t₂ c =>
      rw [hnd] at hs
      simp only [ValTree.subtrees, Finset.mem_insert] at hs
      rcases hs with rfl | hsc
      · exact ⟨r, H.mem_reach_self hr, by rw [hunf, hnd]⟩
      · have hc : c < r := H.acyclic r hr c (by simp [hnd, VNode.children])
        obtain ⟨u, hu, heq⟩ := ih c hc (Nat.lt_trans hc hr) hsc
        refine ⟨u, ?_, heq⟩
        rw [H.reach_eq hr, hnd]; exact Finset.mem_insert_of_mem hu
    | pair t₁ t₂ c₁ c₂ =>
      rw [hnd] at hs
      simp only [ValTree.subtrees, Finset.mem_insert, Finset.mem_union] at hs
      rcases hs with rfl | hs₁ | hs₂
      · exact ⟨r, H.mem_reach_self hr, by rw [hunf, hnd]⟩
      · have hc₁ : c₁ < r := H.acyclic r hr c₁ (by simp [hnd, VNode.children])
        obtain ⟨u, hu, heq⟩ := ih c₁ hc₁ (Nat.lt_trans hc₁ hr) hs₁
        refine ⟨u, ?_, heq⟩
        rw [H.reach_eq hr, hnd]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hu)
      · have hc₂ : c₂ < r := H.acyclic r hr c₂ (by simp [hnd, VNode.children])
        obtain ⟨u, hu, heq⟩ := ih c₂ hc₂ (Nat.lt_trans hc₂ hr) hs₂
        refine ⟨u, ?_, heq⟩
        rw [H.reach_eq hr, hnd]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)
    | constr P c =>
      rw [hnd] at hs
      simp only [ValTree.subtrees, Finset.mem_insert] at hs
      rcases hs with rfl | hsc
      · exact ⟨r, H.mem_reach_self hr, by rw [hunf, hnd]⟩
      · have hc : c < r := H.acyclic r hr c (by simp [hnd, VNode.children])
        obtain ⟨u, hu, heq⟩ := ih c hc (Nat.lt_trans hc hr) hsc
        refine ⟨u, ?_, heq⟩
        rw [H.reach_eq hr, hnd]; exact Finset.mem_insert_of_mem hu

/-- `H.isConstr u = (H.unfold u).isConstr` for every `u < H.len`. -/
theorem Heap.isConstr_eq_unfold_isConstr {H : Heap} {u : ℕ} (hu : u < H.len) :
    H.isConstr u = (H.unfold u).isConstr := by
  unfold Heap.isConstr
  rw [List.getElem?_eq_getElem hu, H.unfold_eq hu]
  cases H.nodes[u]'hu <;> rfl

/-- Lower bound `(H.unfold r).compressedSize ≤ H.size r`. -/
theorem Heap.unfold_compressedSize_le_size {H : Heap} {r : ℕ} (hr : r < H.len) :
    (H.unfold r).compressedSize ≤ H.size r := by
  unfold ValTree.compressedSize ValTree.constrSubtrees Heap.size
  have hsub : (H.unfold r).subtrees.filter (fun s ↦ s.isConstr) ⊆
      (H.cVerts r).image H.unfold := by
    intro s hs
    simp only [Finset.mem_filter] at hs
    obtain ⟨u, hu, rfl⟩ := H.exists_reach_unfold_eq hr hs.1
    refine Finset.mem_image.mpr ⟨u, ?_, rfl⟩
    simp only [Heap.cVerts, Finset.mem_filter]
    refine ⟨hu, ?_⟩
    rw [H.isConstr_eq_unfold_isConstr (H.reach_lt_len hr hu)]
    exact hs.2
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- For a compressed VTG, `size(v) = cs(v)`. -/
theorem Vtg.size_eq_cs_of_isCompressed {v : Vtg} (hc : v.IsCompressed) : v.size = v.cs := by
  apply le_antisymm _ (v.heap.unfold_compressedSize_le_size v.well_typed.lt_len)
  change (v.heap.cVerts v.root).card ≤
    ((v.heap.unfold v.root).subtrees.filter (fun s ↦ s.isConstr)).card
  have himg : (v.heap.cVerts v.root).image v.heap.unfold ⊆
      (v.heap.unfold v.root).subtrees.filter (fun s ↦ s.isConstr) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨u, hu, rfl⟩
    simp only [Heap.cVerts, Finset.mem_filter] at hu
    simp only [Finset.mem_filter]
    refine ⟨v.heap.unfold_mem_subtrees_of_mem_reach hu.1, ?_⟩
    rw [← v.heap.isConstr_eq_unfold_isConstr (v.heap.reach_lt_len v.well_typed.lt_len hu.1)]
    exact hu.2
  have hinj : Set.InjOn v.heap.unfold (v.heap.cVerts v.root : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_coe, Heap.cVerts, Finset.mem_filter] at hu₁ hu₂
    exact hc u₁ hu₁.1 u₂ hu₂.1 heq
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card himg

/-! ### Constructor Equations and Semantic API -/

/-- `VNode.children` on `.unit`. -/
@[simp] theorem VNode.children_unit : VNode.unit.children = [] := rfl
/-- `VNode.children` on `.inj`. -/
@[simp] theorem VNode.children_inj (b : Bool) (t₁ t₂ : NormTy) (c : ℕ) :
    (VNode.inj b t₁ t₂ c).children = [c] := rfl
/-- `VNode.children` on `.pair`. -/
@[simp] theorem VNode.children_pair (t₁ t₂ : NormTy) (l r : ℕ) :
    (VNode.pair t₁ t₂ l r).children = [l, r] := rfl
/-- `VNode.children` on `.constr`. -/
@[simp] theorem VNode.children_constr (P : PolyF) (c : ℕ) :
    (VNode.constr P c).children = [c] := rfl

/-- `VNode.isConstr` on `.unit`. -/
@[simp] theorem VNode.isConstr_unit : VNode.unit.isConstr = false := rfl
/-- `VNode.isConstr` on `.inj`. -/
@[simp] theorem VNode.isConstr_inj (b : Bool) (t₁ t₂ : NormTy) (c : ℕ) :
    (VNode.inj b t₁ t₂ c).isConstr = false := rfl
/-- `VNode.isConstr` on `.pair`. -/
@[simp] theorem VNode.isConstr_pair (t₁ t₂ : NormTy) (l r : ℕ) :
    (VNode.pair t₁ t₂ l r).isConstr = false := rfl
/-- `VNode.isConstr` on `.constr`. -/
@[simp] theorem VNode.isConstr_constr (P : PolyF) (c : ℕ) :
    (VNode.constr P c).isConstr = true := rfl

/-- `VNode.ty` on `.unit`. -/
@[simp] theorem VNode.ty_unit : VNode.unit.ty = .unit := rfl
/-- `VNode.ty` on `.inj`. -/
@[simp] theorem VNode.ty_inj (b : Bool) (t₁ t₂ : NormTy) (c : ℕ) :
    (VNode.inj b t₁ t₂ c).ty = .sum t₁ t₂ := rfl
/-- `VNode.ty` on `.pair`. -/
@[simp] theorem VNode.ty_pair (t₁ t₂ : NormTy) (l r : ℕ) :
    (VNode.pair t₁ t₂ l r).ty = .prod t₁ t₂ := rfl
/-- `VNode.ty` on `.constr`. -/
@[simp] theorem VNode.ty_constr (P : PolyF) (c : ℕ) :
    (VNode.constr P c).ty = .mu P := rfl

/-- `ValTree.cSize` on `.unit`. -/
@[simp] theorem ValTree.cSize_unit : ValTree.unit.cSize = 0 := rfl
/-- `ValTree.cSize` on `.inj`. -/
@[simp] theorem ValTree.cSize_inj (b : Bool) (t₁ t₂ : NormTy) (c : ValTree) :
    (ValTree.inj b t₁ t₂ c).cSize = c.cSize := rfl
/-- `ValTree.cSize` on `.pair`. -/
@[simp] theorem ValTree.cSize_pair (t₁ t₂ : NormTy) (l r : ValTree) :
    (ValTree.pair t₁ t₂ l r).cSize = l.cSize + r.cSize := rfl
/-- `ValTree.cSize` on `.constr`. -/
@[simp] theorem ValTree.cSize_constr (P : PolyF) (c : ValTree) :
    (ValTree.constr P c).cSize = 1 + c.cSize := rfl

/-- `ValTree.subtrees` on `.unit`. -/
@[simp] theorem ValTree.subtrees_unit : ValTree.unit.subtrees = {.unit} := rfl
/-- `ValTree.subtrees` on `.inj`. -/
@[simp] theorem ValTree.subtrees_inj (b : Bool) (t₁ t₂ : NormTy) (c : ValTree) :
    (ValTree.inj b t₁ t₂ c).subtrees = insert (.inj b t₁ t₂ c) c.subtrees := rfl
/-- `ValTree.subtrees` on `.pair`. -/
@[simp] theorem ValTree.subtrees_pair (t₁ t₂ : NormTy) (l r : ValTree) :
    (ValTree.pair t₁ t₂ l r).subtrees =
      insert (.pair t₁ t₂ l r) (l.subtrees ∪ r.subtrees) := rfl
/-- `ValTree.subtrees` on `.constr`. -/
@[simp] theorem ValTree.subtrees_constr (P : PolyF) (c : ValTree) :
    (ValTree.constr P c).subtrees = insert (.constr P c) c.subtrees := rfl

/-- Semantic equation for `ValTree.ofNat 0`. -/
theorem ValTree.ofNat_zero :
    ValTree.ofNat 0 = .constr polyNat (.inj true .unit tyNat .unit) := rfl
/-- Semantic equation for `ValTree.ofNat (n + 1)`. -/
theorem ValTree.ofNat_succ (n : ℕ) :
    ValTree.ofNat (n + 1) = .constr polyNat (.inj false .unit tyNat (ValTree.ofNat n)) := rfl
/-- Semantic equation for `ValTree.ofBool`. -/
theorem ValTree.ofBool_eq (b : Bool) : ValTree.ofBool b = .inj b .unit .unit .unit := rfl
/-- Semantic equation for `ValTree.ofList g []`. -/
theorem ValTree.ofList_nil (g : NormTy) :
    ValTree.ofList g [] = .constr (polyList g) (.inj true .unit (.prod g (tyList g)) .unit) := rfl
/-- Semantic equation for `ValTree.ofList g (v :: vs)`. -/
theorem ValTree.ofList_cons (g : NormTy) (v : ValTree) (vs : List ValTree) :
    ValTree.ofList g (v :: vs) =
      .constr (polyList g)
        (.inj false .unit (.prod g (tyList g)) (.pair g (tyList g) v (ValTree.ofList g vs))) := rfl
/-- Semantic equation for `ValTree.ofBits`. -/
theorem ValTree.ofBits_eq (bs : List Bool) :
    ValTree.ofBits bs = ValTree.ofList tyBool (bs.map ValTree.ofBool) := rfl
/-- Semantic equation for `ValTree.toNat` on `0`. -/
theorem ValTree.toNat_constr_inj_true :
    (ValTree.constr polyNat (.inj true .unit tyNat .unit)).toNat = some 0 := by
  simp [ValTree.toNat]
/-- Semantic equation for `ValTree.toNat` on a successor node. -/
theorem ValTree.toNat_constr_inj_false (t : ValTree) :
    (ValTree.constr polyNat (.inj false .unit tyNat t)).toNat = t.toNat.map (· + 1) := by
  simp [ValTree.toNat]
/-- Semantic equation for `ValTree.constrSubtrees`. -/
theorem ValTree.constrSubtrees_eq_filter (t : ValTree) :
    t.constrSubtrees = t.subtrees.filter (fun s ↦ s.isConstr) := rfl

/-- Semantic equation for `Heap.len`. -/
theorem Heap.len_eq_length (H : Heap) : H.len = H.nodes.length := rfl
/-- Semantic equation for `(H.push nd h).nodes`. -/
theorem Heap.nodes_push (H : Heap) (nd : VNode) (h : ∀ c ∈ nd.children, c < H.len) :
    (H.push nd h).nodes = H.nodes ++ [nd] := rfl
/-- Semantic equation for `Heap.cVerts`. -/
theorem Heap.cVerts_eq_filter (H : Heap) (r : ℕ) :
    H.cVerts r = (H.reach r).filter (fun u ↦ H.isConstr u) := rfl
/-- Membership characterization for `Heap.cVerts`. -/
theorem Heap.mem_cVerts_iff (H : Heap) (r u : ℕ) :
    u ∈ H.cVerts r ↔ u ∈ H.reach r ∧ H.isConstr u = true := by
  simp [Heap.cVerts]
/-- Characterization of `Heap.isConstr` via `H.nodes[u]?`. -/
theorem Heap.isConstr_eq_getElem? (H : Heap) (u : ℕ) :
    H.isConstr u = match H.nodes[u]? with | some nd => nd.isConstr | none => false := rfl
/-- `Heap.isConstr` at an in-bounds index. -/
theorem Heap.isConstr_eq_of_lt {H : Heap} {u : ℕ} (hu : u < H.len) :
    H.isConstr u = (H.nodes[u]'hu).isConstr := by
  simp [Heap.isConstr, List.getElem?_eq_getElem hu]
/-- `Heap.isConstr` at an out-of-bounds index. -/
theorem Heap.isConstr_of_ge {H : Heap} {u : ℕ} (hu : ¬ u < H.len) :
    H.isConstr u = false := by
  simp [Heap.isConstr, List.getElem?_eq_none (Nat.le_of_not_lt hu)]
/-- Semantic equation for `Heap.size`. -/
theorem Heap.size_eq_card_cVerts (H : Heap) (r : ℕ) : H.size r = (H.cVerts r).card := rfl
/-- Semantic equation for `Vtg.cs`. -/
theorem Vtg.cs_eq_compressedSize (v : Vtg) : v.cs = v.unfold.compressedSize := rfl
/-- Semantic equation for `Vtg.size`. -/
theorem Vtg.size_eq_heap_size (v : Vtg) : v.size = v.heap.size v.root := rfl
/-- Semantic equation for `Vtg.unfold`. -/
theorem Vtg.unfold_eq_heap_unfold (v : Vtg) : v.unfold = v.heap.unfold v.root := rfl

end Papers.arxiv_2205_10348
