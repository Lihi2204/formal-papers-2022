module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Angelo Monti, Fabrizio
   Petroni, "All Graphs with at most 8 nodes are 2-interval-PCGs", arXiv:2202.13844 (v4),
   https://arxiv.org/abs/2202.13844, DOI: https://doi.org/10.46298/fi.12237. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13844.Defs

/-!
# Universal and Almost-Universal Nodes in Multi-Interval PCGs

This module formalizes Section 2 of `arXiv:2202.13844v4` (*"$G_4$, $G_6$ and $G_7$ are
$2$-interval-PCGs"*, `13664-ARX.tex:130-208`), proving that if removing a universal or
almost-universal node `u` from a graph `G` yields a $k$-interval-PCG, then `G` is a
$(k+1)$-interval-PCG (`Theorem 1`, , `13664-ARX.tex:139-157`, and
`Theorem 2`, , `13664-ARX.tex:169-196`), together with their $k = 1 \to 2$
PCG corollaries and iterated vertex-removal consequence (`13664-ARX.tex:207`).

## Main declarations

- `Papers.arxiv_2202_13844.forkLeaf`, `Papers.arxiv_2202_13844.isTree_forkLeaf`,
  `Papers.arxiv_2202_13844.leafSet_forkLeaf`
- `Papers.arxiv_2202_13844.isMultiIntervalPCG_succ_of_isUniversal`
  (Theorem 1, , `13664-ARX.tex:139-157`)
- `Papers.arxiv_2202_13844.isMultiIntervalPCG_two_of_isUniversal_isPCG`
- `Papers.arxiv_2202_13844.isMultiIntervalPCG_succ_of_isAlmostUniversal`
  (Theorem 2, , `13664-ARX.tex:169-196`)
- `Papers.arxiv_2202_13844.isMultiIntervalPCG_two_of_isAlmostUniversal_isPCG`
- `Papers.arxiv_2202_13844.IsUniversalOrAlmostUniversalRemovalSeq`,
  `Papers.arxiv_2202_13844.isMultiIntervalPCG_of_removalSeq_isPCG` (`13664-ARX.tex:207`)
-/

public section

namespace Papers.arxiv_2202_13844

open SimpleGraph

/-! ### 1. Leaf-Forking Tree Surgery (`forkLeaf`) -/

section ForkLeaf

variable {W : Type*}

/-- The leaf-forking tree extension `forkLeaf T v₀` on `W ⊕ Bool`, obtained from `T` by attaching
two pendant leaves `Sum.inr false` (the replacement leaf for `v₀`) and `Sum.inr true` (the new leaf
for the added graph vertex `u`) to `Sum.inl v₀` (which becomes the subdividing internal vertex `y`
of `13664-ARX.tex:151, 183-189`). -/
def forkLeaf (T : SimpleGraph W) (v₀ : W) : SimpleGraph (W ⊕ Bool) where
  Adj x y := match x, y with
    | .inl a, .inl b => T.Adj a b
    | .inl a, .inr _ => a = v₀
    | .inr _, .inl b => b = v₀
    | .inr _, .inr _ => False
  symm.symm := by rintro (a | b₁) (b | b₂) h; exacts [h.symm, h, h, h]
  loopless.irrefl := by rintro (a | b) h; exacts [T.irrefl h, h]

@[simp] lemma forkLeaf_adj_inl_inl (T : SimpleGraph W) (v₀ a b : W) :
    (forkLeaf T v₀).Adj (.inl a) (.inl b) ↔ T.Adj a b := by rfl

@[simp] lemma forkLeaf_adj_inl_inr (T : SimpleGraph W) (v₀ a : W) (b : Bool) :
    (forkLeaf T v₀).Adj (.inl a) (.inr b) ↔ a = v₀ := by rfl

@[simp] lemma forkLeaf_adj_inr_inl (T : SimpleGraph W) (v₀ a : W) (b : Bool) :
    (forkLeaf T v₀).Adj (.inr b) (.inl a) ↔ a = v₀ := by rfl

@[simp] lemma forkLeaf_adj_inr_inr (T : SimpleGraph W) (v₀ : W) (b₁ b₂ : Bool) :
    (forkLeaf T v₀).Adj (.inr b₁) (.inr b₂) ↔ False := by rfl

/-- Canonical injective graph homomorphism `Sum.inl : T →g forkLeaf T v₀`. -/
@[expose]
def forkLeafInlHom (T : SimpleGraph W) (v₀ : W) : T →g forkLeaf T v₀ where
  toFun := Sum.inl
  map_rel' := (forkLeaf_adj_inl_inl T v₀ _ _).mpr

@[simp] lemma forkLeafInlHom_apply (T : SimpleGraph W) (v₀ a : W) :
    forkLeafInlHom T v₀ a = .inl a := rfl

/-- Both new vertices `Sum.inr b` (`b : Bool`) are leaves of `forkLeaf T v₀` with unique neighbor
`Sum.inl v₀`. -/
theorem isLeaf_forkLeaf_inr (T : SimpleGraph W) (v₀ : W) (b : Bool) :
    (forkLeaf T v₀).IsLeaf (.inr b) := by
  refine ⟨.inl v₀, by simp, ?_⟩
  rintro (a | b') h; exacts [congrArg Sum.inl (by simpa using h), by simp at h]

/-- In `forkLeaf T v₀`, `Sum.inl v₀` has two distinct pendant neighbors `Sum.inr false` and
`Sum.inr true`, so it is never a leaf. -/
theorem not_isLeaf_forkLeaf_inl_self (T : SimpleGraph W) (v₀ : W) :
    ¬ (forkLeaf T v₀).IsLeaf (.inl v₀) := fun h ↦
  Bool.false_ne_true <| Sum.inr.inj <|
    h.eq_of_adj (by simp : (forkLeaf T v₀).Adj (.inl v₀) (.inr false))
      (by simp : (forkLeaf T v₀).Adj (.inl v₀) (.inr true))

/-- For any vertex `a ≠ v₀`, `Sum.inl a` is a leaf of `forkLeaf T v₀` if and only if `a` is a leaf
of `T`. -/
theorem isLeaf_forkLeaf_inl_iff_of_ne {T : SimpleGraph W} {v₀ a : W} (ha : a ≠ v₀) :
    (forkLeaf T v₀).IsLeaf (.inl a) ↔ T.IsLeaf a := by
  constructor
  · rintro ⟨b | b, hy, huniq⟩
    · exact ⟨b, by simpa using hy, fun c hc ↦ Sum.inl.inj (huniq (.inl c) (by simpa using hc))⟩
    · exact False.elim (ha (by simpa using hy))
  · rintro ⟨b, hb, huniq⟩
    refine ⟨.inl b, by simpa using hb, ?_⟩
    rintro (c | c) hc
    · exact congrArg Sum.inl (huniq c (by simpa using hc))
    · exact False.elim (ha (by simpa using hc))

/-- If `Sum.inl a` is a leaf of `forkLeaf T v₀`, then `a ≠ v₀` and `a` is a leaf of `T`. -/
theorem isLeaf_of_isLeaf_forkLeaf_inl {T : SimpleGraph W} {v₀ a : W}
    (h : (forkLeaf T v₀).IsLeaf (.inl a)) : a ≠ v₀ ∧ T.IsLeaf a :=
  have ha : a ≠ v₀ := fun heq ↦ not_isLeaf_forkLeaf_inl_self T v₀ (heq ▸ h)
  ⟨ha, (isLeaf_forkLeaf_inl_iff_of_ne ha).mp h⟩

/-- Explicit characterization of the leaf set of `forkLeaf T v₀`. -/
theorem leafSet_forkLeaf (T : SimpleGraph W) (v₀ : W) :
    (forkLeaf T v₀).leafSet = Sum.inl '' (T.leafSet \ {v₀}) ∪ Set.range Sum.inr := by
  ext (a | b)
  · simp only [mem_leafSet_iff, Set.mem_union, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
      Sum.inl.injEq, exists_eq_right, Set.mem_range, reduceCtorEq, exists_false, or_false]
    exact ⟨fun h ↦ ⟨(isLeaf_of_isLeaf_forkLeaf_inl h).2, (isLeaf_of_isLeaf_forkLeaf_inl h).1⟩,
      fun ⟨hl, hne⟩ ↦ (isLeaf_forkLeaf_inl_iff_of_ne hne).mpr hl⟩
  · simp only [mem_leafSet_iff, Set.mem_union, Set.mem_range, exists_apply_eq_apply, or_true,
      iff_true]
    exact isLeaf_forkLeaf_inr T v₀ b

/-- If `T` is connected, then `forkLeaf T v₀` is connected. -/
theorem connected_forkLeaf {T : SimpleGraph W} (hT : T.Connected) (v₀ : W) :
    (forkLeaf T v₀).Connected := by
  have hreach_inl : ∀ a b : W, (forkLeaf T v₀).Reachable (.inl a) (.inl b) := fun a b ↦
    let ⟨p⟩ := hT.preconnected a b; ⟨p.map (forkLeafInlHom T v₀)⟩
  refine ⟨fun x y ↦ ?_⟩
  rcases x with a | b₁ <;> rcases y with b | b₂
  · exact hreach_inl a b
  · exact (hreach_inl a v₀).trans (Adj.reachable (by simp))
  · exact (Adj.reachable (by simp)).trans (hreach_inl v₀ b)
  · exact (Adj.reachable (by simp : (forkLeaf T v₀).Adj (.inr b₁) (.inl v₀))).trans
      (Adj.reachable (by simp))

private lemma isBridge_of_adj_isLeaf_local {V' : Type*} {G : SimpleGraph V'} {u v : V'}
    (huv : G.Adj u v) (hv : G.IsLeaf v) : G.IsBridge s(u, v) :=
  isBridge_iff.mpr <| not_reachable_of_neighborSet_right_eq_empty (G.ne_of_adj huv) <| by
    ext w
    simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and, not_not]
    exact fun hvw ↦ hv.eq_of_adj hvw huv.symm ▸ Sym2.eq_swap

/-- If `T` is acyclic, then `forkLeaf T v₀` is acyclic. -/
theorem isAcyclic_forkLeaf {T : SimpleGraph W} (hT : T.IsAcyclic) (v₀ : W) :
    (forkLeaf T v₀).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro (u | b₁) (v | b₂) hxy
  · have hbr : T.IsBridge s(u, v) :=
      isAcyclic_iff_forall_adj_isBridge.mp hT ((forkLeaf_adj_inl_inl T v₀ u v).mp hxy)
    refine isBridge_iff.mpr fun ⟨p⟩ ↦ (isBridge_iff.mp hbr) ?_
    let π : W ⊕ Bool → W := Sum.elim id (fun _ ↦ v₀)
    have hproj : ∀ {x y : W ⊕ Bool},
        ((forkLeaf T v₀).deleteEdges {s(Sum.inl u, Sum.inl v)}).Walk x y →
        (T.deleteEdges {s(u, v)}).Reachable (π x) (π y) := fun q ↦ by
      induction q with
      | nil => exact .refl _
      | @cons p₁ p₂ _ hstep _ ih =>
        obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hstep
        rcases p₁ with a₁ | c₁ <;> rcases p₂ with a₂ | c₂
        · have hadj' : T.Adj a₁ a₂ := (forkLeaf_adj_inl_inl T v₀ a₁ a₂).mp hadj
          have hne' : s(a₁, a₂) ∉ ({s(u, v)} : Set (Sym2 W)) := fun heq ↦ hne <| by
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          exact (Adj.reachable (deleteEdges_adj.mpr ⟨hadj', hne'⟩)).trans ih
        · obtain rfl : a₁ = v₀ := (forkLeaf_adj_inl_inr T v₀ a₁ c₂).mp hadj; exact ih
        · obtain rfl : a₂ = v₀ := (forkLeaf_adj_inr_inl T v₀ a₂ c₁).mp hadj; exact ih
        · exact False.elim ((forkLeaf_adj_inr_inr T v₀ c₁ c₂).mp hadj)
    exact hproj p
  · exact isBridge_of_adj_isLeaf_local hxy (isLeaf_forkLeaf_inr T v₀ b₂)
  · rw [Sym2.eq_swap]; exact isBridge_of_adj_isLeaf_local hxy.symm (isLeaf_forkLeaf_inr T v₀ b₁)
  · exact False.elim ((forkLeaf_adj_inr_inr T v₀ b₁ b₂).mp hxy)

/-- If `T` is a tree, then `forkLeaf T v₀` is a tree. -/
theorem isTree_forkLeaf {T : SimpleGraph W} (hT : T.IsTree) (v₀ : W) :
    (forkLeaf T v₀).IsTree :=
  ⟨connected_forkLeaf hT.connected v₀, isAcyclic_forkLeaf hT.isAcyclic v₀⟩

/-- Maps an old leaf `a : W` of `T` to its corresponding leaf in `forkLeaf T v₀`:
`v₀` is mapped to `Sum.inr false`, while every `a ≠ v₀` is mapped to `Sum.inl a`. -/
def forkLeafMap [DecidableEq W] (v₀ a : W) : W ⊕ Bool :=
  if a = v₀ then .inr false else .inl a

@[simp] lemma forkLeafMap_self [DecidableEq W] (v₀ : W) :
    forkLeafMap v₀ v₀ = .inr false := by simp [forkLeafMap]

@[simp] lemma forkLeafMap_of_ne [DecidableEq W] {v₀ a : W} (ha : a ≠ v₀) :
    forkLeafMap v₀ a = .inl a := by simp [forkLeafMap, ha]

/-- For every leaf `a` of `T`, `forkLeafMap v₀ a` is a leaf of `forkLeaf T v₀`. -/
theorem isLeaf_forkLeaf_forkLeafMap [DecidableEq W] {T : SimpleGraph W} {v₀ a : W}
    (ha : T.IsLeaf a) : (forkLeaf T v₀).IsLeaf (forkLeafMap v₀ a) := by
  by_cases h : a = v₀
  · subst h; rw [forkLeafMap_self]; exact isLeaf_forkLeaf_inr T a false
  · rw [forkLeafMap_of_ne h]; exact (isLeaf_forkLeaf_inl_iff_of_ne h).mpr ha

/-- When `v₀` is a leaf of `T`, the leaves of `forkLeaf T v₀` are in canonical bijection with
`Option T.leafSet`, where `none` corresponds to the new leaf `Sum.inr true` and `some l`
corresponds to `forkLeafMap v₀ l.1`. -/
def leafSetForkLeafEquiv [DecidableEq W] {T : SimpleGraph W} {v₀ : W} (hv₀ : T.IsLeaf v₀) :
    Option T.leafSet ≃ (forkLeaf T v₀).leafSet where
  toFun | none => ⟨.inr true, isLeaf_forkLeaf_inr T v₀ true⟩
        | some l => ⟨forkLeafMap v₀ l.1, isLeaf_forkLeaf_forkLeafMap l.2⟩
  invFun | ⟨.inr true, _⟩ => none
         | ⟨.inr false, _⟩ => some ⟨v₀, hv₀⟩
         | ⟨.inl a, ha⟩ => some ⟨a, (isLeaf_of_isLeaf_forkLeaf_inl ha).2⟩
  left_inv | none => rfl
           | some ⟨a, _⟩ => by by_cases h : a = v₀ <;> [subst h; skip] <;> simp [forkLeafMap, *]
  right_inv := by
    rintro ⟨a | b, hx⟩
    · ext; simp [forkLeafMap, (isLeaf_of_isLeaf_forkLeaf_inl hx).1]
    · cases b <;> [ (ext; simp [forkLeafMap]); rfl]

/-- Canonical equivalence `V ≃ Option {v : V | v ≠ u}` mapping `u` to `none` and `v ≠ u` to
`some ⟨v, h⟩`. -/
def vertexOptionEquiv {V : Type*} [DecidableEq V] (u : V) :
    V ≃ Option {v : V | v ≠ u} where
  toFun v := if h : v = u then none else some ⟨v, h⟩
  invFun | none => u | some v => v.1
  left_inv v := by by_cases h : v = u <;> simp [h]
  right_inv | none => by simp | some ⟨v, hv⟩ => by have hv' : v ≠ u := hv; simp [hv']

/-- Extended leaf bijection `V ≃ (forkLeaf T v₀).leafSet` mapping `u` to `Sum.inr true` and every
`v ≠ u` to `forkLeafMap v₀ (σ ⟨v, hv⟩).1`. -/
def forkLeafVertexEquiv {V : Type*} [DecidableEq V] [DecidableEq W]
    {T : SimpleGraph W} {v₀ : W} (hv₀ : T.IsLeaf v₀) (u : V)
    (σ : {v : V | v ≠ u} ≃ T.leafSet) : V ≃ (forkLeaf T v₀).leafSet :=
  (vertexOptionEquiv u).trans (σ.optionCongr.trans (leafSetForkLeafEquiv hv₀))

@[simp] lemma forkLeafVertexEquiv_apply_self {V : Type*} [DecidableEq V] [DecidableEq W]
    {T : SimpleGraph W} {v₀ : W} (hv₀ : T.IsLeaf v₀) (u : V)
    (σ : {v : V | v ≠ u} ≃ T.leafSet) :
    (forkLeafVertexEquiv hv₀ u σ u).1 = .inr true := by
  simp [forkLeafVertexEquiv, vertexOptionEquiv, leafSetForkLeafEquiv]

@[simp] lemma forkLeafVertexEquiv_apply_of_ne {V : Type*} [DecidableEq V] [DecidableEq W]
    {T : SimpleGraph W} {v₀ : W} (hv₀ : T.IsLeaf v₀) (u : V)
    (σ : {v : V | v ≠ u} ≃ T.leafSet) {v : V} (hv : v ≠ u) :
    (forkLeafVertexEquiv hv₀ u σ v).1 = forkLeafMap v₀ (σ ⟨v, hv⟩).1 := by
  simp [forkLeafVertexEquiv, vertexOptionEquiv, leafSetForkLeafEquiv, hv]

/-- Edge weight function on `forkLeaf T v₀` extending `w₁ : Sym2 W → ℝ` on `W` by assigning weight
`α` to `s(.inl v₀, .inr false)` and weight `γ` to `s(.inl v₀, .inr true)`. -/
def forkWeight [DecidableEq W] (v₀ : W) (w₁ : Sym2 W → ℝ) (α γ : ℝ) :
    Sym2 (W ⊕ Bool) → ℝ :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | .inl a, .inl b => w₁ s(a, b)
    | .inl a, .inr b | .inr b, .inl a => if a = v₀ then (if b then γ else α) else 0
    | .inr _, .inr _ => 0,
    by rintro (a | b₁) (b | b₂) <;> simp [Sym2.eq_swap]⟩

@[simp] lemma forkWeight_inl_inl [DecidableEq W] (v₀ : W) (w₁ : Sym2 W → ℝ) (α γ : ℝ) (a b : W) :
    forkWeight v₀ w₁ α γ s(.inl a, .inl b) = w₁ s(a, b) := by rfl

@[simp] lemma forkWeight_inl_inr [DecidableEq W] (v₀ : W) (w₁ : Sym2 W → ℝ) (α γ : ℝ) (b : Bool) :
    forkWeight v₀ w₁ α γ s(.inl v₀, .inr b) = if b then γ else α := by simp [forkWeight]

@[simp] lemma forkWeight_inr_inl [DecidableEq W] (v₀ : W) (w₁ : Sym2 W → ℝ) (α γ : ℝ) (b : Bool) :
    forkWeight v₀ w₁ α γ s(.inr b, .inl v₀) = if b then γ else α := by simp [forkWeight]

/-- Non-negativity of `forkWeight v₀ w₁ α γ` when `w₁`, `α`, and `γ` are non-negative. -/
lemma forkWeight_nonneg [DecidableEq W] {v₀ : W} {w₁ : Sym2 W → ℝ} {α γ : ℝ}
    (hw₁ : ∀ e, 0 ≤ w₁ e) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (e : Sym2 (W ⊕ Bool)) :
    0 ≤ forkWeight v₀ w₁ α γ e := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with a | b₁ <;> rcases y with b | b₂
    · exact hw₁ s(a, b)
    · dsimp [forkWeight]; split_ifs <;> linarith
    · dsimp [forkWeight]; split_ifs <;> linarith
    · exact le_rfl

private lemma walkWeight_map_forkLeafInlHom [DecidableEq W] {T : SimpleGraph W} (v₀ : W)
    (w₁ : Sym2 W → ℝ) (α γ : ℝ) {a b : W} (p : T.Walk a b) :
    walkWeight (forkWeight v₀ w₁ α γ) (p.map (forkLeafInlHom T v₀)) = walkWeight w₁ p := by
  induction p with
  | nil => simp
  | cons h p ih => rw [Walk.map_cons, walkWeight_cons, walkWeight_cons, ih]; rfl

/-- Pairwise distances in `forkLeaf T v₀` between any two vertices `Sum.inl a` and `Sum.inl b`
equal their tree distances in `T` under `w₁`. -/
theorem treeDist_forkLeaf_inl_inl [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {v₀ : W} (hT' : (forkLeaf T v₀).IsTree) (w₁ : Sym2 W → ℝ) (α γ : ℝ) (a b : W) :
    treeDist hT' (forkWeight v₀ w₁ α γ) (.inl a) (.inl b) = treeDist hT w₁ a b := by
  have hp : ((hT.uniquePath a b).map (forkLeafInlHom T v₀)).IsPath :=
    (hT.uniquePath_isPath a b).map Sum.inl_injective
  change treeDist hT' (forkWeight v₀ w₁ α γ) (forkLeafInlHom T v₀ a) (forkLeafInlHom T v₀ b) = _
  rw [treeDist_eq_walkWeight_of_isPath hT' _ hp, walkWeight_map_forkLeafInlHom, ← treeDist_def]

/-- Distance in `forkLeaf T v₀` from a new leaf `Sum.inr b` to any vertex `Sum.inl a`. -/
theorem treeDist_forkLeaf_inr_inl [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {v₀ : W} (hT' : (forkLeaf T v₀).IsTree) (w₁ : Sym2 W → ℝ) (α γ : ℝ) (b : Bool) (a : W) :
    treeDist hT' (forkWeight v₀ w₁ α γ) (.inr b) (.inl a) =
      (if b then γ else α) + treeDist hT w₁ v₀ a := by
  let p := (hT.uniquePath v₀ a).map (forkLeafInlHom T v₀)
  have hp : p.IsPath := (hT.uniquePath_isPath v₀ a).map Sum.inl_injective
  have hnotMem : (.inr b : W ⊕ Bool) ∉ p.support := by
    rw [Walk.support_map, List.mem_map]; rintro ⟨x, _, h⟩; exact Sum.inl_ne_inr h
  have hadj : (forkLeaf T v₀).Adj (.inr b) (forkLeafInlHom T v₀ v₀) := by simp
  have hq : (Walk.cons hadj p).IsPath := Walk.IsPath.cons hp hnotMem
  change treeDist hT' (forkWeight v₀ w₁ α γ) (.inr b) (forkLeafInlHom T v₀ a) = _
  rw [treeDist_eq_walkWeight_of_isPath hT' _ hq, walkWeight_cons,
    walkWeight_map_forkLeafInlHom, ← treeDist_def]
  exact congrArg (· + treeDist hT w₁ v₀ a) (forkWeight_inr_inl v₀ w₁ α γ b)

/-- Distance in `forkLeaf T v₀` between the two pendant leaves `Sum.inr true` and
`Sum.inr false`. -/
theorem treeDist_forkLeaf_inr_true_inr_false [DecidableEq W] {T : SimpleGraph W}
    {v₀ : W} (hT' : (forkLeaf T v₀).IsTree) (w₁ : Sym2 W → ℝ) (α γ : ℝ) :
    treeDist hT' (forkWeight v₀ w₁ α γ) (.inr true) (.inr false) = γ + α := by
  have h1 : (forkLeaf T v₀).Adj (.inr true) (.inl v₀) := by simp
  have h2 : (forkLeaf T v₀).Adj (.inl v₀) (.inr false) := by simp
  let q : (forkLeaf T v₀).Walk (.inr true) (.inr false) := .cons h1 (.cons h2 .nil)
  have hq : q.IsPath := Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp)) (by simp)
  rw [treeDist_eq_walkWeight_of_isPath hT' _ hq]; simp [q]

/-- Distance in `forkLeaf T v₀` between `forkLeafMap v₀ a` and `forkLeafMap v₀ b` for `a ≠ b`. -/
theorem treeDist_forkLeaf_forkLeafMap [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {v₀ : W} (hT' : (forkLeaf T v₀).IsTree) (w₁ : Sym2 W → ℝ) (α γ : ℝ) {a b : W} (hab : a ≠ b) :
    treeDist hT' (forkWeight v₀ w₁ α γ) (forkLeafMap v₀ a) (forkLeafMap v₀ b) =
      treeDist hT w₁ a b + (if a = v₀ then α else 0) + (if b = v₀ then α else 0) := by
  by_cases ha : a = v₀ <;> by_cases hb : b = v₀
  · exact False.elim (hab (ha.trans hb.symm))
  · subst ha; simp only [forkLeafMap_self, forkLeafMap_of_ne hb, ↓reduceIte, hb, add_zero]
    rw [treeDist_forkLeaf_inr_inl hT]; simp [add_comm]
  · subst hb; simp only [forkLeafMap_of_ne ha, forkLeafMap_self, ha, ↓reduceIte]
    rw [treeDist_comm hT', treeDist_forkLeaf_inr_inl hT, treeDist_comm hT]; simp [add_comm]
  · simp [ha, hb, treeDist_forkLeaf_inl_inl hT]

/-- Distance in `forkLeaf T v₀` between the new leaf `Sum.inr true` and `forkLeafMap v₀ a`. -/
theorem treeDist_forkLeaf_inr_true_forkLeafMap [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {v₀ : W} (hT' : (forkLeaf T v₀).IsTree) (w₁ : Sym2 W → ℝ) (α γ : ℝ) (a : W) :
    treeDist hT' (forkWeight v₀ w₁ α γ) (.inr true) (forkLeafMap v₀ a) =
      γ + (if a = v₀ then α else treeDist hT w₁ v₀ a) := by
  by_cases ha : a = v₀
  · subst ha; simp [treeDist_forkLeaf_inr_true_inr_false]
  · simp [ha, treeDist_forkLeaf_inr_inl hT]

private lemma exists_dist_and_interval_upper_bound [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {w : Sym2 W → ℝ} (hw : ∀ e, 0 ≤ w e) {k : ℕ} {a b : Fin k → ℝ}
    (hab : ∀ i : Fin k, 0 ≤ a i ∧ a i ≤ b i) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x y : W, treeDist hT w x y ≤ M) ∧ ∀ i : Fin k, b i ≤ M := by
  let _ : Fintype W := Fintype.ofFinite W
  let M_dist : ℝ := ∑ x : W, ∑ y : W, treeDist hT w x y
  let M_int : ℝ := ∑ i : Fin k, b i
  have hMd : 0 ≤ M_dist :=
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ treeDist_nonneg hT hw x y
  have hMi : 0 ≤ M_int := Finset.sum_nonneg fun i _ ↦ (hab i).1.trans (hab i).2
  refine ⟨M_dist + M_int, add_nonneg hMd hMi, fun x y ↦ ?_, fun i ↦ ?_⟩
  · have h1 := Finset.single_le_sum (fun z _ ↦ treeDist_nonneg hT hw x z) (Finset.mem_univ y)
    have h2 : ∑ z : W, treeDist hT w x z ≤ M_dist :=
      Finset.single_le_sum
        (fun x' _ ↦ Finset.sum_nonneg fun z _ ↦ treeDist_nonneg hT hw x' z) (Finset.mem_univ x)
    linarith
  · have h1 := Finset.single_le_sum (fun j _ ↦ (hab j).1.trans (hab j).2) (Finset.mem_univ i)
    linarith

private lemma snoc_intervals_valid_and_disjoint {k : ℕ} {a₀ b₀ : Fin k → ℝ}
    (hab₀ : ∀ i : Fin k, 0 ≤ a₀ i ∧ a₀ i ≤ b₀ i)
    (hdisj₀ : Pairwise (fun i j : Fin k ↦ Disjoint (Set.Icc (a₀ i) (b₀ i)) (Set.Icc (a₀ j) (b₀ j))))
    {a_last b_last : ℝ} (hab_last : 0 ≤ a_last ∧ a_last ≤ b_last)
    (hsep : ∀ i : Fin k, b₀ i < a_last) :
    let a' : Fin (k + 1) → ℝ := Fin.snoc a₀ a_last
    let b' : Fin (k + 1) → ℝ := Fin.snoc b₀ b_last
    (∀ i : Fin (k + 1), 0 ≤ a' i ∧ a' i ≤ b' i) ∧
    Pairwise (fun i j : Fin (k + 1) ↦ Disjoint (Set.Icc (a' i) (b' i)) (Set.Icc (a' j) (b' j))) ∧
    ∀ {d : ℝ}, d < a_last →
      ((∃ i : Fin (k + 1), d ∈ Set.Icc (a' i) (b' i)) ↔
        ∃ j : Fin k, d ∈ Set.Icc (a₀ j) (b₀ j)) := by
  intro a' b'
  refine ⟨fun i ↦ Fin.lastCases (by simpa [a', b'] using hab_last)
      (fun j ↦ by simpa [a', b'] using hab₀ j) i, fun i j ↦ ?_, fun {d} hd ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · refine Fin.lastCases (fun hij ↦ (hij rfl).elim) (fun j₀ _ ↦ ?_) j
      simp only [a', b', Fin.snoc_last, Fin.snoc_castSucc, Set.disjoint_iff]
      rintro x ⟨⟨hx1, _⟩, ⟨_, hx2⟩⟩; linarith [hsep j₀]
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j₀ hij ↦ ?_) j
      · simp only [a', b', Fin.snoc_last, Fin.snoc_castSucc, Set.disjoint_iff]
        rintro x ⟨⟨_, hx2⟩, ⟨hx1, _⟩⟩; linarith [hsep i₀]
      · simp only [a', b', Fin.snoc_castSucc]
        exact hdisj₀ (fun h ↦ hij (congrArg Fin.castSucc h))
  · refine ⟨?_, fun ⟨j, hj⟩ ↦ ⟨j.castSucc, by simpa [a', b', Fin.snoc_castSucc] using hj⟩⟩
    rintro ⟨i, hi⟩; revert hi
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [a', b', Fin.snoc_last, Set.mem_Icc]; intro h; linarith
    · intro hj; exact ⟨j, by simpa [a', b', Fin.snoc_castSucc] using hj⟩

end ForkLeaf

/-! ### 2. Theorem 1: Universal Nodes (, `13664-ARX.tex:139-157`) -/

section UniversalNode

/-- **Theorem 1** (, `13664-ARX.tex:139-157`): Let `G` be a graph with a
universal node `u`. If the induced subgraph `G'` obtained from `G` by removing `u` is a
$k$-interval-PCG, then `G` is a $(k+1)$-interval-PCG. -/
theorem isMultiIntervalPCG_succ_of_isUniversal {V : Type*} {G : SimpleGraph V} {u : V}
    (hu : G.IsUniversal u) {k : ℕ}
    (hG' : IsMultiIntervalPCG k (G.induce {v : V | v ≠ u})) :
    IsMultiIntervalPCG (k + 1) G := by
  classical
  rw [isMultiIntervalPCG_iff] at hG'
  rcases hG' with ⟨W, hFW, T, hT, w, a, b, σ, hG'⟩
  rw [isMultiIntervalPCGOf_iff] at hG'
  rcases hG' with ⟨hnt, hw, hab, hdisj, hadj⟩
  obtain ⟨v₀, hdeg₀⟩ := hT.exists_vert_degree_one_of_nontrivial
  have hv₀ : T.IsLeaf v₀ := isLeaf_iff_degree_eq_one.mpr hdeg₀
  obtain ⟨P, hP_nonneg, hdist_le, hb_le⟩ := exists_dist_and_interval_upper_bound hT hw hab
  let T' := forkLeaf T v₀
  have hT' : T'.IsTree := isTree_forkLeaf hT v₀
  let w' := forkWeight v₀ w 0 (P + 1)
  let a' : Fin (k + 1) → ℝ := Fin.snoc a (P + 1)
  let b' : Fin (k + 1) → ℝ := Fin.snoc b (2 * P + 1)
  let σ' : V ≃ T'.leafSet := forkLeafVertexEquiv hv₀ u σ
  have hnt' : Nontrivial (W ⊕ Bool) :=
    ⟨.inr false, .inr true, fun h ↦ Bool.false_ne_true (Sum.inr.inj h)⟩
  obtain ⟨hab', hdisj', hmem_lt⟩ := snoc_intervals_valid_and_disjoint hab hdisj
    (a_last := P + 1) (b_last := 2 * P + 1) ⟨by linarith, by linarith⟩
    (fun i ↦ by linarith [hb_le i])
  have hu_dist : ∀ {v : V} (hv : v ≠ u),
      treeDist hT' w' (σ' u).1 (σ' v).1 ∈ Set.Icc (P + 1) (2 * P + 1) := fun {v} hv ↦ by
    rw [forkLeafVertexEquiv_apply_self, forkLeafVertexEquiv_apply_of_ne hv₀ u σ hv,
      treeDist_forkLeaf_inr_true_forkLeafMap hT hT']
    have hd_nonneg : 0 ≤ treeDist hT w v₀ (σ ⟨v, hv⟩).1 := treeDist_nonneg hT hw _ _
    have hd_le : treeDist hT w v₀ (σ ⟨v, hv⟩).1 ≤ P := hdist_le _ _
    split_ifs <;> constructor <;> linarith
  rw [isMultiIntervalPCG_iff]
  refine ⟨W ⊕ Bool, inferInstance, T', hT', w', a', b', σ', ?_⟩
  rw [isMultiIntervalPCGOf_iff]
  refine ⟨hnt', forkWeight_nonneg hw le_rfl (by linarith), hab', hdisj', fun x y hxy ↦ ?_⟩
  by_cases hx : x = u
  · subst hx
    exact iff_of_true (hu hxy)
      ⟨Fin.last k, by simpa [a', b', Fin.snoc_last] using hu_dist hxy.symm⟩
  · by_cases hy : y = u
    · subst hy; rw [G.adj_comm, treeDist_comm hT']
      exact iff_of_true (hu (Ne.symm hx))
        ⟨Fin.last k, by simpa [a', b', Fin.snoc_last] using hu_dist hx⟩
    · have hxy' : (⟨x, hx⟩ : {v : V | v ≠ u}) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
      have hσ_ne : (σ ⟨x, hx⟩).1 ≠ (σ ⟨y, hy⟩).1 := fun h ↦ hxy' (σ.injective (Subtype.ext h))
      have hdist_eq : treeDist hT' w' (σ' x).1 (σ' y).1 =
          treeDist hT w (σ ⟨x, hx⟩).1 (σ ⟨y, hy⟩).1 := by
        rw [forkLeafVertexEquiv_apply_of_ne hv₀ u σ hx,
          forkLeafVertexEquiv_apply_of_ne hv₀ u σ hy,
          treeDist_forkLeaf_forkLeafMap hT hT' w 0 (P + 1) hσ_ne]; simp
      rw [hdist_eq]
      change (G.induce {v : V | v ≠ u}).Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔ _
      rw [hadj hxy', hmem_lt (by linarith [hdist_le (σ ⟨x, hx⟩).1 (σ ⟨y, hy⟩).1])]

/-- Specialization of Theorem 1 to $k = 1$: if `u` is a universal node of `G` and the induced
subgraph `G \ {u}` is a `PCG`, then `G` is a $2$-interval-PCG (`13664-ARX.tex:139-165`). -/
theorem isMultiIntervalPCG_two_of_isUniversal_isPCG {V : Type*} {G : SimpleGraph V} {u : V}
    (hu : G.IsUniversal u) (hG' : IsPCG (G.induce {v : V | v ≠ u})) :
    IsMultiIntervalPCG 2 G :=
  isMultiIntervalPCG_succ_of_isUniversal hu ((isMultiIntervalPCG_one_iff_isPCG _).mpr hG')

end UniversalNode

/-! ### 3. Theorem 2: Almost-Universal Nodes (, `13664-ARX.tex:169-196`) -/

section AlmostUniversalNode

variable {W : Type*}

/-- Vertex bonus added to incident edges in the almost-universal construction
(`13664-ARX.tex:176-184`): `1` at `v₀`, `2` at every other leaf `a ≠ v₀` of `T`, and `0` at
internal vertices. -/
def almostLeafBonus [DecidableEq W] (T : SimpleGraph W) [DecidablePred T.IsLeaf]
    (v₀ a : W) : ℝ :=
  if a = v₀ then 1 else if T.IsLeaf a then 2 else 0

private lemma almostLeafBonus_nonneg [DecidableEq W] (T : SimpleGraph W) [DecidablePred T.IsLeaf]
    (v₀ a : W) : 0 ≤ almostLeafBonus T v₀ a := by
  dsimp [almostLeafBonus]; split_ifs <;> linarith

@[simp] private lemma almostLeafBonus_self [DecidableEq W] (T : SimpleGraph W)
    [DecidablePred T.IsLeaf] (v₀ : W) : almostLeafBonus T v₀ v₀ = 1 := by simp [almostLeafBonus]

private lemma almostLeafBonus_of_isLeaf_of_ne [DecidableEq W] {T : SimpleGraph W}
    [DecidablePred T.IsLeaf] {v₀ a : W} (ha : T.IsLeaf a) (hne : a ≠ v₀) :
    almostLeafBonus T v₀ a = 2 := by
  dsimp [almostLeafBonus]; split_ifs with h1; exacts [False.elim (hne h1), rfl]

private lemma almostLeafBonus_add_ite_eq_two [DecidableEq W] {T : SimpleGraph W}
    [DecidablePred T.IsLeaf] {v₀ a : W} (ha : T.IsLeaf a) :
    almostLeafBonus T v₀ a + (if a = v₀ then (1 : ℝ) else 0) = 2 := by
  dsimp [almostLeafBonus]; split_ifs with h1 <;> norm_num

/-- Modified edge weight on `T` adding `almostLeafBonus T v₀` at both endpoints of every non-loop
edge (`13664-ARX.tex:176-184`). -/
def almostEdgeWeight [DecidableEq W] (T : SimpleGraph W) [DecidablePred T.IsLeaf]
    (v₀ : W) (w : Sym2 W → ℝ) : Sym2 W → ℝ :=
  Sym2.lift ⟨fun a b ↦
    w s(a, b) + if a = b then 0 else almostLeafBonus T v₀ a + almostLeafBonus T v₀ b,
    fun a b ↦ by
      simp only [Sym2.eq_swap]; split_ifs with h1 h2 h2
      exacts [rfl, False.elim (h2 h1.symm), False.elim (h1 h2.symm), by ring]⟩

private lemma almostEdgeWeight_of_ne [DecidableEq W] (T : SimpleGraph W) [DecidablePred T.IsLeaf]
    (v₀ : W) (w : Sym2 W → ℝ) {a b : W} (hab : a ≠ b) :
    almostEdgeWeight T v₀ w s(a, b) =
      w s(a, b) + almostLeafBonus T v₀ a + almostLeafBonus T v₀ b := by
  dsimp [almostEdgeWeight]; split_ifs with h; exacts [False.elim (hab h), by ring]

private lemma almostEdgeWeight_nonneg [DecidableEq W] (T : SimpleGraph W) [DecidablePred T.IsLeaf]
    (v₀ : W) {w : Sym2 W → ℝ} (hw : ∀ e, 0 ≤ w e) (e : Sym2 W) :
    0 ≤ almostEdgeWeight T v₀ w e := by
  induction e using Sym2.ind with
  | _ a b =>
    dsimp [almostEdgeWeight]
    have h1 := hw s(a, b)
    have h2 := almostLeafBonus_nonneg T v₀ a
    have h3 := almostLeafBonus_nonneg T v₀ b
    split_ifs <;> linarith

private lemma walkWeight_almostEdgeWeight_of_isPath [DecidableEq W] {T : SimpleGraph W}
    [DecidablePred T.IsLeaf] {v₀ : W} (hv₀ : T.IsLeaf v₀) (w : Sym2 W → ℝ)
    {a b : W} {p : T.Walk a b} (hp : p.IsPath) (hab : a ≠ b) :
    walkWeight (almostEdgeWeight T v₀ w) p =
      walkWeight w p + almostLeafBonus T v₀ a + almostLeafBonus T v₀ b := by
  induction p with
  | nil => exact False.elim (hab rfl)
  | @cons a c b hac q ih =>
    cases q with
    | nil =>
      rw [walkWeight_cons, walkWeight_nil, add_zero, walkWeight_cons, walkWeight_nil, add_zero,
        almostEdgeWeight_of_ne T v₀ w (T.ne_of_adj hac)]
    | @cons c d b hcd r =>
      have hnot_leaf_c : ¬ T.IsLeaf c := fun hlc ↦ by
        have had : a = d := hlc.eq_of_adj hac.symm hcd
        have hmem : a ∈ (Walk.cons hcd r).support := by
          rw [had]; exact List.mem_cons_of_mem c r.start_mem_support
        exact ((Walk.cons_isPath_iff hac (Walk.cons hcd r)).mp hp).2 hmem
      have hbonus_c : almostLeafBonus T v₀ c = 0 := by
        have hcv₀ : c ≠ v₀ := fun h ↦ hnot_leaf_c (h ▸ hv₀)
        dsimp [almostLeafBonus]; split_ifs with h1; exacts [False.elim (hcv₀ h1), rfl]
      have hcb : c ≠ b := fun hcb' ↦
        ((Walk.cons_isPath_iff hcd r).mp ((Walk.cons_isPath_iff hac _).mp hp).1).2
          (hcb' ▸ r.end_mem_support)
      have hih := ih ((Walk.cons_isPath_iff hac _).mp hp).1 hcb
      rw [walkWeight_cons (almostEdgeWeight T v₀ w) hac, walkWeight_cons w hac, hih,
        almostEdgeWeight_of_ne T v₀ w (T.ne_of_adj hac), hbonus_c]
      ring

/-- In a tree `T` with leaf `v₀`, `almostEdgeWeight T v₀ w` augments the tree distance between any
two distinct vertices `a ≠ b` by `almostLeafBonus T v₀ a + almostLeafBonus T v₀ b`. -/
theorem treeDist_almostEdgeWeight [DecidableEq W] {T : SimpleGraph W}
    (hT : T.IsTree) [DecidablePred T.IsLeaf] {v₀ : W} (hv₀ : T.IsLeaf v₀)
    (w : Sym2 W → ℝ) {a b : W} (hab : a ≠ b) :
    treeDist hT (almostEdgeWeight T v₀ w) a b =
      treeDist hT w a b + almostLeafBonus T v₀ a + almostLeafBonus T v₀ b := by
  rw [treeDist_def, treeDist_def]
  exact walkWeight_almostEdgeWeight_of_isPath hv₀ w (hT.uniquePath_isPath a b) hab

/-- **Theorem 2** (, `13664-ARX.tex:169-196`): Let `G` be a graph with an
almost-universal node `u`. If the induced subgraph `G'` obtained from `G` by removing `u` is a
$k$-interval-PCG, then `G` is a $(k+1)$-interval-PCG. -/
theorem isMultiIntervalPCG_succ_of_isAlmostUniversal {V : Type*} {G : SimpleGraph V} {u : V}
    (hu : IsAlmostUniversal G u) {k : ℕ}
    (hG' : IsMultiIntervalPCG k (G.induce {v : V | v ≠ u})) :
    IsMultiIntervalPCG (k + 1) G := by
  classical
  obtain ⟨v, hvu, hnad, hall⟩ := isAlmostUniversal_iff_exists.mp hu
  rw [isMultiIntervalPCG_iff] at hG'
  rcases hG' with ⟨W, hFW, T, hT, w, a, b, σ, hG'⟩
  rw [isMultiIntervalPCGOf_iff] at hG'
  rcases hG' with ⟨hnt, hw, hab, hdisj, hadj⟩
  let v₀ : W := (σ ⟨v, hvu⟩).1
  have hv₀ : T.IsLeaf v₀ := (σ ⟨v, hvu⟩).2
  obtain ⟨M, hM_nonneg, hdist_le, hb_le⟩ := exists_dist_and_interval_upper_bound hT hw hab
  let P : ℝ := M + 4
  have hdist_add_four_le : ∀ x y : W, treeDist hT w x y + 4 ≤ P :=
    fun x y ↦ by linarith [hdist_le x y]
  have hb_add_four_le : ∀ i : Fin k, b i + 4 ≤ P := fun i ↦ by linarith [hb_le i]
  let T' := forkLeaf T v₀
  have hT' : T'.IsTree := isTree_forkLeaf hT v₀
  let w₁ := almostEdgeWeight T v₀ w
  let w' := forkWeight v₀ w₁ 1 P
  let a₀ : Fin k → ℝ := fun i ↦ a i + 4
  let b₀ : Fin k → ℝ := fun i ↦ b i + 4
  let a' : Fin (k + 1) → ℝ := Fin.snoc a₀ (P + 2)
  let b' : Fin (k + 1) → ℝ := Fin.snoc b₀ (2 * P)
  let σ' : V ≃ T'.leafSet := forkLeafVertexEquiv hv₀ u σ
  have hnt' : Nontrivial (W ⊕ Bool) :=
    ⟨.inr false, .inr true, fun h ↦ Bool.false_ne_true (Sum.inr.inj h)⟩
  have hab₀ : ∀ i : Fin k, 0 ≤ a₀ i ∧ a₀ i ≤ b₀ i := fun i ↦
    ⟨by linarith [(hab i).1], by linarith [(hab i).2]⟩
  have hdisj₀ : Pairwise (fun i j : Fin k ↦
      Disjoint (Set.Icc (a₀ i) (b₀ i)) (Set.Icc (a₀ j) (b₀ j))) := fun i j hij ↦ by
    have hd : Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j)) := hdisj hij
    change Disjoint (Set.Icc (a₀ i) (b₀ i)) (Set.Icc (a₀ j) (b₀ j))
    rw [Set.disjoint_iff] at hd ⊢
    rintro x ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
    exact @hd (x - 4) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨hab', hdisj', hmem_lt⟩ := snoc_intervals_valid_and_disjoint hab₀ hdisj₀
    (a_last := P + 2) (b_last := 2 * P) ⟨by linarith, by linarith⟩
    (fun i ↦ by linarith [hb_add_four_le i])
  have hu_case : ∀ {y : V} (hy : y ≠ u),
      G.Adj u y ↔
        ∃ i : Fin (k + 1), treeDist hT' w' (σ' u).1 (σ' y).1 ∈ Set.Icc (a' i) (b' i) := by
    intro y hy
    by_cases hyv : y = v
    · subst hyv
      have hdist_uv : treeDist hT' w' (σ' u).1 (σ' y).1 = P + 1 := by
        rw [forkLeafVertexEquiv_apply_self, forkLeafVertexEquiv_apply_of_ne hv₀ u σ hy,
          treeDist_forkLeaf_inr_true_forkLeafMap hT hT']; simp [v₀]
      rw [hdist_uv]
      refine iff_of_false hnad ?_
      rw [hmem_lt (by linarith)]; rintro ⟨j, _, hjb⟩; linarith [hb_add_four_le j]
    · have hadj_uy : G.Adj u y := hall y hy hyv
      have hne_sub : (⟨y, hy⟩ : {z : V | z ≠ u}) ≠ ⟨v, hvu⟩ :=
        fun h ↦ hyv (congrArg Subtype.val h)
      have hleaf_ne : (σ ⟨y, hy⟩).1 ≠ v₀ := fun h ↦ hne_sub (σ.injective (Subtype.ext h))
      have hdist_uy : treeDist hT' w' (σ' u).1 (σ' y).1 =
          P + treeDist hT w v₀ (σ ⟨y, hy⟩).1 + 3 := by
        rw [forkLeafVertexEquiv_apply_self, forkLeafVertexEquiv_apply_of_ne hv₀ u σ hy,
          treeDist_forkLeaf_inr_true_forkLeafMap hT hT']
        split_ifs with h_eq
        · exact False.elim (hleaf_ne h_eq)
        · rw [treeDist_almostEdgeWeight hT hv₀ w hleaf_ne.symm,
            almostLeafBonus_self, almostLeafBonus_of_isLeaf_of_ne (σ ⟨y, hy⟩).2 hleaf_ne]; ring
      refine iff_of_true hadj_uy ⟨Fin.last k, ?_⟩
      simp only [a', b', Fin.snoc_last, hdist_uy, Set.mem_Icc]
      have hd0 : 0 ≤ treeDist hT w v₀ (σ ⟨y, hy⟩).1 := treeDist_nonneg hT hw _ _
      have hdP : treeDist hT w v₀ (σ ⟨y, hy⟩).1 + 4 ≤ P := hdist_add_four_le _ _
      constructor <;> linarith
  rw [isMultiIntervalPCG_iff]
  refine ⟨W ⊕ Bool, inferInstance, T', hT', w', a', b', σ', ?_⟩
  rw [isMultiIntervalPCGOf_iff]
  refine ⟨hnt',
    forkWeight_nonneg (almostEdgeWeight_nonneg T v₀ hw) zero_le_one (by linarith),
    hab', hdisj', fun x y hxy ↦ ?_⟩
  by_cases hx : x = u
  · subst hx; exact hu_case hxy.symm
  · by_cases hy : y = u
    · subst hy; rw [G.adj_comm, treeDist_comm hT']; exact hu_case hx
    · have hxy' : (⟨x, hx⟩ : {z : V | z ≠ u}) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
      have hσ_ne : (σ ⟨x, hx⟩).1 ≠ (σ ⟨y, hy⟩).1 := fun h ↦ hxy' (σ.injective (Subtype.ext h))
      have hdist_eq : treeDist hT' w' (σ' x).1 (σ' y).1 =
          treeDist hT w (σ ⟨x, hx⟩).1 (σ ⟨y, hy⟩).1 + 4 := by
        rw [forkLeafVertexEquiv_apply_of_ne hv₀ u σ hx,
          forkLeafVertexEquiv_apply_of_ne hv₀ u σ hy,
          treeDist_forkLeaf_forkLeafMap hT hT' w₁ 1 P hσ_ne,
          treeDist_almostEdgeWeight hT hv₀ w hσ_ne]
        have h1 := almostLeafBonus_add_ite_eq_two (v₀ := v₀) (σ ⟨x, hx⟩).2
        have h2 := almostLeafBonus_add_ite_eq_two (v₀ := v₀) (σ ⟨y, hy⟩).2
        linarith
      rw [hdist_eq]
      change (G.induce {z : V | z ≠ u}).Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔ _
      rw [hadj hxy', hmem_lt (by linarith [hdist_add_four_le (σ ⟨x, hx⟩).1 (σ ⟨y, hy⟩).1])]
      exact ⟨fun ⟨j, hj1, hj2⟩ ↦ ⟨j, by linarith, by linarith⟩,
        fun ⟨j, hj1, hj2⟩ ↦ ⟨j, by linarith, by linarith⟩⟩

/-- Specialization of Theorem 2 to $k = 1$: if `u` is an almost-universal node of `G` and the
induced subgraph `G \ {u}` is a `PCG`, then `G` is a $2$-interval-PCG
(`13664-ARX.tex:169-205`). -/
theorem isMultiIntervalPCG_two_of_isAlmostUniversal_isPCG {V : Type*} {G : SimpleGraph V} {u : V}
    (hu : IsAlmostUniversal G u) (hG' : IsPCG (G.induce {v : V | v ≠ u})) :
    IsMultiIntervalPCG 2 G :=
  isMultiIntervalPCG_succ_of_isAlmostUniversal hu ((isMultiIntervalPCG_one_iff_isPCG _).mpr hG')

/-- Unified single-step extension combining Theorem 1 and Theorem 2: removing a universal or
almost-universal node `u` increases the
multi-interval PCG number by at most `1`. -/
theorem isMultiIntervalPCG_succ_of_isUniversal_or_isAlmostUniversal {V : Type*}
    {G : SimpleGraph V} {u : V} (hu : G.IsUniversal u ∨ IsAlmostUniversal G u) {k : ℕ}
    (hG' : IsMultiIntervalPCG k (G.induce {v : V | v ≠ u})) :
    IsMultiIntervalPCG (k + 1) G :=
  hu.elim (fun h ↦ isMultiIntervalPCG_succ_of_isUniversal h hG')
    (fun h ↦ isMultiIntervalPCG_succ_of_isAlmostUniversal h hG')

/-! ### 4. Iterated Universal / Almost-Universal Node Removal (`13664-ARX.tex:207`) -/

/-- `IsUniversalOrAlmostUniversalRemovalSeq G S L` states that `L : List V` is a sequence of
vertices in `S : Set V` such that each vertex `u` in `L` is either universal or almost-universal in
the current induced subgraph `G.induce S`, before being removed (`S ↦ S \ {u}`)
(`13664-ARX.tex:207`). -/
inductive IsUniversalOrAlmostUniversalRemovalSeq {V : Type*} (G : SimpleGraph V) :
    Set V → List V → Prop
  | nil (S : Set V) : IsUniversalOrAlmostUniversalRemovalSeq G S []
  | cons {S : Set V} {u : V} (hu : u ∈ S) {L : List V} :
      ((G.induce S).IsUniversal ⟨u, hu⟩ ∨ IsAlmostUniversal (G.induce S) ⟨u, hu⟩) →
      IsUniversalOrAlmostUniversalRemovalSeq G (S \ {u}) L →
      IsUniversalOrAlmostUniversalRemovalSeq G S (u :: L)

private def induceInduceComplSingletonIso {V : Type*} (G : SimpleGraph V) {S : Set V}
    {u : V} (hu : u ∈ S) :
    (G.induce S).induce {v : S | v ≠ ⟨u, hu⟩} ≃g G.induce (S \ {u}) where
  toFun v := ⟨v.1.1, ⟨v.1.2, fun h ↦ v.2 (Subtype.ext h)⟩⟩
  invFun v := ⟨⟨v.1, v.2.1⟩, fun h ↦ v.2.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Removing a sequence `L` of universal or almost-universal vertices from `G.induce S` to obtain
an $m$-interval-PCG `G.induce (S \ {v | v ∈ L})` implies that `G.induce S` is an
$(m + L.length)$-interval-PCG (`13664-ARX.tex:207`). -/
theorem isMultiIntervalPCG_induce_of_removalSeq {V : Type*} {G : SimpleGraph V}
    {S : Set V} {L : List V} (hseq : IsUniversalOrAlmostUniversalRemovalSeq G S L) {m : ℕ}
    (hbase : IsMultiIntervalPCG m (G.induce (S \ {v : V | v ∈ L}))) :
    IsMultiIntervalPCG (m + L.length) (G.induce S) := by
  induction hseq with
  | nil S =>
    have hset : S \ {v : V | v ∈ ([] : List V)} = S := by simp
    rw [hset] at hbase; exact hbase
  | @cons S u hu L hstep _ ih =>
    have hset : (S \ {u}) \ {v : V | v ∈ L} = S \ {v : V | v ∈ u :: L} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons, not_or]
      tauto
    have hrec : IsMultiIntervalPCG (m + L.length) (G.induce (S \ {u})) := ih (hset.symm ▸ hbase)
    have hrec' : IsMultiIntervalPCG (m + L.length)
        ((G.induce S).induce {v : S | v ≠ ⟨u, hu⟩}) :=
      (isMultiIntervalPCG_iff_of_iso (induceInduceComplSingletonIso G hu)).mpr hrec
    simpa [List.length_cons, Nat.add_assoc] using
      isMultiIntervalPCG_succ_of_isUniversal_or_isAlmostUniversal hstep hrec'

private def induceUnivIso {V : Type*} (G : SimpleGraph V) :
    G.induce (Set.univ : Set V) ≃g G where
  toFun v := v.1
  invFun v := ⟨v, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Concluding remark of Section 2 (`13664-ARX.tex:207`): if a graph `G` admits a sequence `L` of
$k = |L|$ universal or almost-universal nodes whose successive removal yields a `PCG`
(`G.induce {v : V | v ∉ L}`), then `G` is a $(|L| + 1)$-interval-PCG. -/
theorem isMultiIntervalPCG_of_removalSeq_isPCG {V : Type*} {G : SimpleGraph V} {L : List V}
    (hseq : IsUniversalOrAlmostUniversalRemovalSeq G Set.univ L)
    (hPCG : IsPCG (G.induce {v : V | v ∉ L})) :
    IsMultiIntervalPCG (L.length + 1) G := by
  have h1 : IsMultiIntervalPCG 1 (G.induce (Set.univ \ {v : V | v ∈ L})) := by
    have hset : (Set.univ \ {v : V | v ∈ L} : Set V) = {v : V | v ∉ L} := by ext x; simp
    rw [hset, isMultiIntervalPCG_one_iff_isPCG]; exact hPCG
  have hind := isMultiIntervalPCG_induce_of_removalSeq hseq h1
  rw [Nat.add_comm 1 L.length] at hind
  exact (isMultiIntervalPCG_iff_of_iso (induceUnivIso G)).mp hind

end AlmostUniversalNode

end Papers.arxiv_2202_13844
