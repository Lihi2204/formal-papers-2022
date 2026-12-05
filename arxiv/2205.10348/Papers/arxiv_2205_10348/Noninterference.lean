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

public import Papers.arxiv_2205_10348.EvalCosts

/-!
# Normal-Safe Noninterference Infrastructure (Appendix A.4)

This module defines the Appendix A.4 noninterference notions (Definition `d:norm:inv`,
`ms.tex:3713-3778`) and builds the simultaneous multi-span DAG isomorphism algebra
`MultiSpanIso` used to prove Lemma `l:patch` and Theorem `t:norminvar` in `NormalInvariance.lean`.

## Main definitions

- `ctxTupleTy`, `ctxTupleExpr`, `assemblyTy`, `assemblyExpr`: right-nested context tuples and
  assemblies (`ms.tex:3713-3738`).
- `EnvNormIso`: environment normal-span isomorphism `θ ≅♯ θ'` (Definition `d:norm:inv`(a)).
- `IsNormalInvariant`: normal invariance of an `RS₁⁻` judgment (Definition `d:norm:inv`(b)).
- `MultiSpanIso`: simultaneous partial DAG bijection preserving normal spans and cross-sharing.

## Main results

- `MultiSpanIso.push_unit`, `MultiSpanIso.push_pair`, `MultiSpanIso.push_inj`,
  `MultiSpanIso.push_constr`: heap-extension constructors for `MultiSpanIso`.
- `MultiSpanIso.toSpanIso`, `SpanIso.toMultiSpanIso`: conversion between single-item and
  simultaneous span isomorphisms.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Right-Nested Context Tuples and Assemblies (`ms.tex:3713-3738`) -/

/-- Right-nested product type `γ₁ × (γ₂ × ... × γₙ)` for a context `Γ`. -/
@[expose] def ctxTupleTy : Ctx RTy → RTy
  | [] => .normUnit
  | [(_, γ)] => γ
  | (_, γ) :: rest => .prod γ (ctxTupleTy rest)

/-- Right-nested variable tuple expression `(x₁, (x₂, ..., xₙ))` for a context `Γ`. -/
@[expose] def ctxTupleExpr : Ctx RTy → Expr
  | [] => .unit
  | [(x, _)] => .var x
  | (x, _) :: rest => .pair (.var x) (ctxTupleExpr rest)

/-- Right-nested assembly type `γ₁ × (γ₂ × ... × (γₙ × γ))` (`ms.tex:3728-3731`). -/
@[expose] def assemblyTy : Ctx RTy → RTy → RTy
  | [], γ => γ
  | (_, γ₁) :: rest, γ => .prod γ₁ (assemblyTy rest γ)

/-- Right-nested assembly expression `(x₁, (x₂, ..., (xₙ, e)))` (`ms.tex:3728-3731`). -/
@[expose] def assemblyExpr : Ctx RTy → Expr → Expr
  | [], e => e
  | (x, _) :: rest, e => .pair (.var x) (assemblyExpr rest e)

/-- Environment normal-span isomorphism `θ ≅♯ θ'` (Definition `d:norm:inv`(a),
`ms.tex:3754-3764`). -/
@[expose] def EnvNormIso (Γ : Ctx RTy) (H₁ H₂ : Heap) (θ₁ θ₂ : Env) : Prop :=
  ∀ r₁ H₁' c₁ r₂ H₂' c₂,
    EvalDP (ctxTupleExpr Γ) θ₁ H₁ r₁ H₁' c₁ →
    EvalDP (ctxTupleExpr Γ) θ₂ H₂ r₂ H₂' c₂ →
    (H₁'.normSpanGraph (ctxTupleTy Γ) r₁).Isomorphic (H₂'.normSpanGraph (ctxTupleTy Γ) r₂)

/-- Normal invariance of a ground-type `RS₁⁻` judgment `Γ ⊢ e : γ`
(Definition `d:norm:inv`(b), `ms.tex:3765-3776`). -/
@[expose] def IsNormalInvariant (Γ : Ctx RTy) (e : Expr) (γ : RTy) : Prop :=
  ∀ (H₁ H₂ : Heap) (θ₁ θ₂ : Env),
    Env.WellTypedR H₁ Γ θ₁ →
    Env.WellTypedR H₂ Γ θ₂ →
    EnvNormIso Γ H₁ H₂ θ₁ θ₂ →
    ∀ a₁ H₁' c₁ a₂ H₂' c₂,
      EvalDP (assemblyExpr Γ e) θ₁ H₁ a₁ H₁' c₁ →
      EvalDP (assemblyExpr Γ e) θ₂ H₂ a₂ H₂' c₂ →
      (H₁'.normSpanGraph (assemblyTy Γ γ) a₁).Isomorphic
        (H₂'.normSpanGraph (assemblyTy Γ γ) a₂)

/-! ### Simultaneous Multi-Span Isomorphism `MultiSpanIso` -/

/-- Union of vertices across a list of `(γ, r)` normal spans in heap `H`. -/
@[expose] def multiSpanVerts (H : Heap) (items : List (RTy × ℕ)) : Finset ℕ :=
  (items.map fun p ↦ (H.normSpanGraph p.1 p.2).verts).foldr (· ∪ ·) ∅

theorem mem_multiSpanVerts_iff {H : Heap} {items : List (RTy × ℕ)} {u : ℕ} :
    u ∈ multiSpanVerts H items ↔ ∃ p ∈ items, u ∈ (H.normSpanGraph p.1 p.2).verts := by
  induction items with
  | nil => simp [multiSpanVerts]
  | cons p rest ih =>
    simp only [multiSpanVerts, List.map_cons, List.foldr_cons, Finset.mem_union, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact ⟨p, Or.inl rfl, h⟩
      · obtain ⟨q, hq, hqu⟩ := ih.mp h; exact ⟨q, Or.inr hq, hqu⟩
    · rintro ⟨q, rfl | hq, hqu⟩
      · exact Or.inl hqu
      · exact Or.inr (ih.mpr ⟨q, hq, hqu⟩)

/-- A single partial bijection `(toFun, invFun)` between `H₁` and `H₂` that simultaneously
induces a `SpanIso` on `H₁.normSpanGraph γ r₁ ≅ H₂.normSpanGraph γ r₂` for every
`(γ, r₁, r₂) ∈ items`, faithfully preserving all inter-value DAG sharing. -/
structure MultiSpanIso (H₁ H₂ : Heap) (items : List (RTy × ℕ × ℕ)) : Type where
  /-- Forward vertex bijection. -/
  toFun : ℕ → ℕ
  /-- Inverse vertex bijection. -/
  invFun : ℕ → ℕ
  /-- Left inverse on all vertices in the union of normal spans in `H₁`. -/
  left_inv : ∀ u ∈ multiSpanVerts H₁ (items.map fun p ↦ (p.1, p.2.1)), invFun (toFun u) = u
  /-- Right inverse on all vertices in the union of normal spans in `H₂`. -/
  right_inv : ∀ v ∈ multiSpanVerts H₂ (items.map fun p ↦ (p.1, p.2.2)), toFun (invFun v) = v
  /-- Componentwise `SpanIso` preservation on every item `(γ, r₁, r₂) ∈ items`. -/
  item_iso : ∀ p ∈ items,
    let G₁ := H₁.normSpanGraph p.1 p.2.1
    let G₂ := H₂.normSpanGraph p.1 p.2.2
    (∀ u ∈ G₁.verts, toFun u ∈ G₂.verts) ∧
    (∀ v ∈ G₂.verts, invFun v ∈ G₁.verts) ∧
    G₁.root.map toFun = G₂.root ∧
    (∀ u ∈ G₁.verts, (G₁.label u).map toFun = G₂.label (toFun u))

/-- Convenience predicate: there exists a `MultiSpanIso` on `items`. -/
@[expose] def MultiSpanIsoExists (H₁ H₂ : Heap) (items : List (RTy × ℕ × ℕ)) : Prop :=
  Nonempty (MultiSpanIso H₁ H₂ items)

/-- Restrict a `MultiSpanIso` to any subset of items. -/
def MultiSpanIso.sublist {H₁ H₂ : Heap} {items₁ items₂ : List (RTy × ℕ × ℕ)}
    (hsub : ∀ p ∈ items₁, p ∈ items₂) (φ : MultiSpanIso H₁ H₂ items₂) :
    MultiSpanIso H₁ H₂ items₁ where
  toFun := φ.toFun
  invFun := φ.invFun
  left_inv := fun u hu ↦ φ.left_inv u (by
    rw [mem_multiSpanVerts_iff] at hu ⊢
    obtain ⟨q, hq, hqu⟩ := hu
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨(p.1, p.2.1), List.mem_map.mpr ⟨p, hsub p hp, rfl⟩, hqu⟩)
  right_inv := fun v hv ↦ φ.right_inv v (by
    rw [mem_multiSpanVerts_iff] at hv ⊢
    obtain ⟨q, hq, hqv⟩ := hv
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨(p.1, p.2.2), List.mem_map.mpr ⟨p, hsub p hp, rfl⟩, hqv⟩)
  item_iso := fun p hp ↦ φ.item_iso p (hsub p hp)

/-- Transport a `MultiSpanIso` forward along heap prefixes. -/
def MultiSpanIso.mono {H₁ H₁' H₂ H₂' : Heap} {items : List (RTy × ℕ × ℕ)}
    (hp₁ : H₁.Prefix H₁') (hp₂ : H₂.Prefix H₂')
    (hlt : ∀ p ∈ items, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (φ : MultiSpanIso H₁ H₂ items) : MultiSpanIso H₁' H₂' items where
  toFun := φ.toFun
  invFun := φ.invFun
  left_inv := fun u hu ↦ φ.left_inv u (by
    rw [mem_multiSpanVerts_iff] at hu ⊢
    obtain ⟨q, hq, hqu⟩ := hu
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [(H₁.normSpanGraph_prefix_eq hp₁ p.1 (hlt p hp).1).1] at hqu
    exact ⟨(p.1, p.2.1), List.mem_map.mpr ⟨p, hp, rfl⟩, hqu⟩)
  right_inv := fun v hv ↦ φ.right_inv v (by
    rw [mem_multiSpanVerts_iff] at hv ⊢
    obtain ⟨q, hq, hqv⟩ := hv
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [(H₂.normSpanGraph_prefix_eq hp₂ p.1 (hlt p hp).2).1] at hqv
    exact ⟨(p.1, p.2.2), List.mem_map.mpr ⟨p, hp, rfl⟩, hqv⟩)
  item_iso := fun p hp ↦ by
    obtain ⟨hm1, hm2, hrt, hlb⟩ := φ.item_iso p hp
    obtain ⟨hv1, hrt1, hlb1⟩ := H₁.normSpanGraph_prefix_eq hp₁ p.1 (hlt p hp).1
    obtain ⟨hv2, hrt2, hlb2⟩ := H₂.normSpanGraph_prefix_eq hp₂ p.1 (hlt p hp).2
    refine ⟨by simpa [hv1, hv2] using hm1, by simpa [hv1, hv2] using hm2,
      by rw [hrt1, hrt2]; exact hrt, fun u hu ↦ ?_⟩
    rw [hv1] at hu
    rw [hlb1 u hu, hlb2 (φ.toFun u) (hm1 u hu)]
    exact hlb u hu

/-- Restrict a `MultiSpanIso` backward along heap prefixes when all roots lie in the prefixes. -/
def MultiSpanIso.restrict {H₁ H₁' H₂ H₂' : Heap} {items : List (RTy × ℕ × ℕ)}
    (hp₁ : H₁.Prefix H₁') (hp₂ : H₂.Prefix H₂')
    (hlt : ∀ p ∈ items, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (φ : MultiSpanIso H₁' H₂' items) : MultiSpanIso H₁ H₂ items where
  toFun := φ.toFun
  invFun := φ.invFun
  left_inv := fun u hu ↦ φ.left_inv u (by
    rw [mem_multiSpanVerts_iff] at hu ⊢
    obtain ⟨q, hq, hqu⟩ := hu
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    refine ⟨(p.1, p.2.1), List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
    rw [(H₁.normSpanGraph_prefix_eq hp₁ p.1 (hlt p hp).1).1]; exact hqu)
  right_inv := fun v hv ↦ φ.right_inv v (by
    rw [mem_multiSpanVerts_iff] at hv ⊢
    obtain ⟨q, hq, hqv⟩ := hv
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    refine ⟨(p.1, p.2.2), List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
    rw [(H₂.normSpanGraph_prefix_eq hp₂ p.1 (hlt p hp).2).1]; exact hqv)
  item_iso := fun p hp ↦ by
    obtain ⟨hm1, hm2, hrt, hlb⟩ := φ.item_iso p hp
    obtain ⟨hv1, hrt1, hlb1⟩ := H₁.normSpanGraph_prefix_eq hp₁ p.1 (hlt p hp).1
    obtain ⟨hv2, hrt2, hlb2⟩ := H₂.normSpanGraph_prefix_eq hp₂ p.1 (hlt p hp).2
    refine ⟨fun u hu ↦ by rw [← hv2]; exact hm1 u (by rw [hv1]; exact hu),
      fun v hv ↦ by rw [← hv1]; exact hm2 v (by rw [hv2]; exact hv),
      by rw [← hrt1, ← hrt2]; exact hrt, fun u hu ↦ ?_⟩
    have hu' : u ∈ (H₁'.normSpanGraph p.1 p.2.1).verts := by rw [hv1]; exact hu
    rw [← hlb1 u hu, ← hlb2 (φ.toFun u) (by rw [← hv2]; exact hm1 u hu')]
    exact hlb u hu'

/-- Adjoin any safe-type item `(γ, r₁, r₂)` to a `MultiSpanIso`. -/
def MultiSpanIso.cons_safe {H₁ H₂ : Heap} {items : List (RTy × ℕ × ℕ)}
    {γ : RTy} (hs : γ.isSafe = true) (r₁ r₂ : ℕ) (φ : MultiSpanIso H₁ H₂ items) :
    MultiSpanIso H₁ H₂ ((γ, r₁, r₂) :: items) := by
  have hG₁ : H₁.normSpanGraph γ r₁ = SpanGraph.empty := H₁.normSpanGraph_of_isSafe hs r₁
  have hG₂ : H₂.normSpanGraph γ r₂ = SpanGraph.empty := H₂.normSpanGraph_of_isSafe hs r₂
  refine ⟨φ.toFun, φ.invFun, ?_, ?_, ?_⟩
  · intro u hu
    rw [mem_multiSpanVerts_iff] at hu
    obtain ⟨q, hq, hqu⟩ := hu
    simp only [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rw [hG₁] at hqu; simp at hqu
    · exact φ.left_inv u (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqu⟩)
  · intro v hv
    rw [mem_multiSpanVerts_iff] at hv
    obtain ⟨q, hq, hqv⟩ := hv
    simp only [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rw [hG₂] at hqv; simp at hqv
    · exact φ.right_inv v (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqv⟩)
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp [hG₁, hG₂]
    · exact φ.item_iso p hp

/-- Replace `(toFun, invFun)` by functions agreeing on the union of span vertices. -/
def MultiSpanIso.congr_outside {H₁ H₂ : Heap} {items : List (RTy × ℕ × ℕ)}
    (φ : MultiSpanIso H₁ H₂ items) (f g : ℕ → ℕ)
    (hf : ∀ u ∈ multiSpanVerts H₁ (items.map fun p ↦ (p.1, p.2.1)), f u = φ.toFun u)
    (hg : ∀ v ∈ multiSpanVerts H₂ (items.map fun p ↦ (p.1, p.2.2)), g v = φ.invFun v) :
    MultiSpanIso H₁ H₂ items where
  toFun := f
  invFun := g
  left_inv := fun u hu ↦ by
    rw [hf u hu]
    obtain ⟨q, hq, hqu⟩ := mem_multiSpanVerts_iff.mp hu
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hmem2 : φ.toFun u ∈ multiSpanVerts H₂ (items.map fun p ↦ (p.1, p.2.2)) :=
      mem_multiSpanVerts_iff.mpr ⟨(p.1, p.2.2), List.mem_map.mpr ⟨p, hp, rfl⟩,
        (φ.item_iso p hp).1 u hqu⟩
    rw [hg _ hmem2]
    exact φ.left_inv u hu
  right_inv := fun v hv ↦ by
    rw [hg v hv]
    obtain ⟨q, hq, hqv⟩ := mem_multiSpanVerts_iff.mp hv
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hmem1 : φ.invFun v ∈ multiSpanVerts H₁ (items.map fun p ↦ (p.1, p.2.1)) :=
      mem_multiSpanVerts_iff.mpr ⟨(p.1, p.2.1), List.mem_map.mpr ⟨p, hp, rfl⟩,
        (φ.item_iso p hp).2.1 v hqv⟩
    rw [hf _ hmem1]
    exact φ.right_inv v hv
  item_iso := fun p hp ↦ by
    obtain ⟨hm1, hm2, hrt, hlb⟩ := φ.item_iso p hp
    have hmem1 : ∀ u ∈ (H₁.normSpanGraph p.1 p.2.1).verts,
        u ∈ multiSpanVerts H₁ (items.map fun q ↦ (q.1, q.2.1)) := fun u hu ↦
      mem_multiSpanVerts_iff.mpr ⟨(p.1, p.2.1), List.mem_map.mpr ⟨p, hp, rfl⟩, hu⟩
    have hmem2 : ∀ v ∈ (H₂.normSpanGraph p.1 p.2.2).verts,
        v ∈ multiSpanVerts H₂ (items.map fun q ↦ (q.1, q.2.2)) := fun v hv ↦
      mem_multiSpanVerts_iff.mpr ⟨(p.1, p.2.2), List.mem_map.mpr ⟨p, hp, rfl⟩, hv⟩
    refine ⟨fun u hu ↦ by rw [hf u (hmem1 u hu)]; exact hm1 u hu,
      fun v hv ↦ by rw [hg v (hmem2 v hv)]; exact hm2 v hv, ?_, ?_⟩
    · cases hrt1 : (H₁.normSpanGraph p.1 p.2.1).root with
      | none => rw [hrt1] at hrt; simpa using hrt
      | some r1 =>
        rw [Option.map_some, hf r1 (hmem1 r1 ((H₁.normSpanGraph p.1 p.2.1).root_mem r1 hrt1))]
        rw [hrt1, Option.map_some] at hrt; exact hrt
    · intro u hu
      rw [hf u (hmem1 u hu), ← hlb u hu]
      have hcl := (H₁.normSpanGraph p.1 p.2.1).closed u hu
      cases hnd : (H₁.normSpanGraph p.1 p.2.1).label u with
      | unit => rfl
      | inj b t₁ t₂ c =>
        cases c with
        | none => rfl
        | some c =>
          simp [hf c (hmem1 c (hcl c (by simp [hnd])))]
      | pair t₁ t₂ c₁ c₂ =>
        cases c₁ <;> cases c₂
        · rfl
        · rename_i c₂
          simp [hf c₂ (hmem1 c₂ (hcl c₂ (by simp [hnd])))]
        · rename_i c₁
          simp [hf c₁ (hmem1 c₁ (hcl c₁ (by simp [hnd])))]
        · rename_i c₁ c₂
          simp [hf c₁ (hmem1 c₁ (hcl c₁ (by simp [hnd]))),
            hf c₂ (hmem1 c₂ (hcl c₂ (by simp [hnd])))]
      | constr P c =>
        simp [hf c (hmem1 c (hcl c (by simp [hnd])))]

/-! ### Pushing Matching Nodes onto `MultiSpanIso` -/

/-- Pushing a fresh `unit` node onto `H₁` and `H₂` extends `MultiSpanIso`. -/
def MultiSpanIso.push_unit {H₁ H₂ : Heap} {items : List (RTy × ℕ × ℕ)}
    (hlt : ∀ p ∈ items, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (φ : MultiSpanIso H₁ H₂ items) :
    MultiSpanIso (H₁.push .unit (children_unit_lt' H₁)) (H₂.push .unit (children_unit_lt' H₂))
      ((.normUnit, H₁.len, H₂.len) :: items) := by
  set H₁' := H₁.push .unit (children_unit_lt' H₁)
  set H₂' := H₂.push .unit (children_unit_lt' H₂)
  set f := Function.update φ.toFun H₁.len H₂.len
  set g := Function.update φ.invFun H₂.len H₁.len
  have hlt1 : H₁.len < H₁'.len := H₁.lt_len_push .unit (children_unit_lt' H₁)
  have hlt2 : H₂.len < H₂'.len := H₂.lt_len_push .unit (children_unit_lt' H₂)
  have hp1 : H₁.Prefix H₁' := H₁.prefix_push .unit (children_unit_lt' H₁)
  have hp2 : H₂.Prefix H₂' := H₂.prefix_push .unit (children_unit_lt' H₂)
  have hG1 : (H₁'.normSpanGraph .normUnit H₁.len).verts = {H₁.len} ∧
      (H₁'.normSpanGraph .normUnit H₁.len).root = some H₁.len ∧
      (H₁'.normSpanGraph .normUnit H₁.len).label H₁.len = .unit := by
    rw [H₁'.normSpanGraph_of_isNormal rfl]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Heap.fullSpanGraph_verts]; rw [H₁'.reach_eq hlt1, Heap.getElem_push_self]
    · simp [hlt1]
    · simp [H₁', Heap.getElem_push_self]
  have hG2 : (H₂'.normSpanGraph .normUnit H₂.len).verts = {H₂.len} ∧
      (H₂'.normSpanGraph .normUnit H₂.len).root = some H₂.len ∧
      (H₂'.normSpanGraph .normUnit H₂.len).label H₂.len = .unit := by
    rw [H₂'.normSpanGraph_of_isNormal rfl]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Heap.fullSpanGraph_verts]; rw [H₂'.reach_eq hlt2, Heap.getElem_push_self]
    · simp [hlt2]
    · simp [H₂', Heap.getElem_push_self]
  let hφ' : MultiSpanIso H₁' H₂' items := (φ.mono hp1 hp2 hlt).congr_outside f g
    (fun u hu ↦ by
      obtain ⟨q, hq, hqu⟩ := mem_multiSpanVerts_iff.mp hu
      simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
      rw [(H₁.normSpanGraph_prefix_eq hp1 p.1 (hlt p hp).1).1] at hqu
      exact Function.update_of_ne
        (Nat.ne_of_lt (H₁.normSpanGraph_verts_lt_len p.1 (hlt p hp).1 u hqu)) _ _)
    (fun v hv ↦ by
      obtain ⟨q, hq, hqv⟩ := mem_multiSpanVerts_iff.mp hv
      simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
      rw [(H₂.normSpanGraph_prefix_eq hp2 p.1 (hlt p hp).2).1] at hqv
      exact Function.update_of_ne
        (Nat.ne_of_lt (H₂.normSpanGraph_verts_lt_len p.1 (hlt p hp).2 v hqv)) _ _)
  refine ⟨f, g, ?_, ?_, ?_⟩
  · intro u hu
    rw [mem_multiSpanVerts_iff] at hu
    obtain ⟨q, hq, hqu⟩ := hu
    simp only [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rw [hG1.1, Finset.mem_singleton] at hqu; subst hqu; simp [f, g]
    · exact hφ'.left_inv u (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqu⟩)
  · intro v hv
    rw [mem_multiSpanVerts_iff] at hv
    obtain ⟨q, hq, hqv⟩ := hv
    simp only [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rw [hG2.1, Finset.mem_singleton] at hqv; subst hqv; simp [f, g]
    · exact hφ'.right_inv v (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqv⟩)
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨fun u hu ↦ by rw [hG1.1, Finset.mem_singleton] at hu; subst hu; simp [hG2.1, f],
        fun v hv ↦ by rw [hG2.1, Finset.mem_singleton] at hv; subst hv; simp [hG1.1, g],
        by simp [hG1.2.1, hG2.2.1, f], fun u hu ↦ by
          rw [hG1.1, Finset.mem_singleton] at hu; subst hu
          simp [f, hG1.2.2, hG2.2.2]⟩
    · exact hφ'.item_iso p hp

/-- Pushing a fresh `pair` node of type `γ₁ × γ₂` onto `H₁` and `H₂` extends `MultiSpanIso`. -/
def MultiSpanIso.push_pair {H₁ H₂ : Heap} {items : List (RTy × ℕ × ℕ)}
    {γ₁ γ₂ : RTy} {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : H₁.HasType a₁ γ₁.toNorm) (hb₁ : H₁.HasType b₁ γ₂.toNorm)
    (ha₂ : H₂.HasType a₂ γ₁.toNorm) (hb₂ : H₂.HasType b₂ γ₂.toNorm)
    (hlt : ∀ p ∈ items, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (h1_in : (γ₁, a₁, a₂) ∈ items) (h2_in : (γ₂, b₁, b₂) ∈ items)
    (φ : MultiSpanIso H₁ H₂ items) :
    MultiSpanIso
      (H₁.push (.pair γ₁.toNorm γ₂.toNorm a₁ b₁) (children_pair_lt ha₁.lt_len hb₁.lt_len))
      (H₂.push (.pair γ₁.toNorm γ₂.toNorm a₂ b₂) (children_pair_lt ha₂.lt_len hb₂.lt_len))
      ((.prod γ₁ γ₂, H₁.len, H₂.len) :: items) := by
  by_cases hs : (RTy.prod γ₁ γ₂).isSafe = true
  · exact (φ.mono (H₁.prefix_push _ _) (H₂.prefix_push _ _) hlt).cons_safe hs H₁.len H₂.len
  · set nd₁ := VNode.pair γ₁.toNorm γ₂.toNorm a₁ b₁
    set nd₂ := VNode.pair γ₁.toNorm γ₂.toNorm a₂ b₂
    set H₁' := H₁.push nd₁ (children_pair_lt ha₁.lt_len hb₁.lt_len)
    set H₂' := H₂.push nd₂ (children_pair_lt ha₂.lt_len hb₂.lt_len)
    have hp1 : H₁.Prefix H₁' := H₁.prefix_push nd₁ (children_pair_lt ha₁.lt_len hb₁.lt_len)
    have hp2 : H₂.Prefix H₂' := H₂.prefix_push nd₂ (children_pair_lt ha₂.lt_len hb₂.lt_len)
    set f := Function.update φ.toFun H₁.len H₂.len
    set g := Function.update φ.invFun H₂.len H₁.len
    let hφ' : MultiSpanIso H₁' H₂' items := (φ.mono hp1 hp2 hlt).congr_outside f g
      (fun u hu ↦ by
        obtain ⟨q, hq, hqu⟩ := mem_multiSpanVerts_iff.mp hu
        simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
        rw [(H₁.normSpanGraph_prefix_eq hp1 p.1 (hlt p hp).1).1] at hqu
        exact Function.update_of_ne
          (Nat.ne_of_lt (H₁.normSpanGraph_verts_lt_len p.1 (hlt p hp).1 u hqu)) _ _)
      (fun v hv ↦ by
        obtain ⟨q, hq, hqv⟩ := mem_multiSpanVerts_iff.mp hv
        simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
        rw [(H₂.normSpanGraph_prefix_eq hp2 p.1 (hlt p hp).2).1] at hqv
        exact Function.update_of_ne
          (Nat.ne_of_lt (H₂.normSpanGraph_verts_lt_len p.1 (hlt p hp).2 v hqv)) _ _)
    have hpair_desc : ∀ (H : Heap) (a b : ℕ) (ha : H.HasType a γ₁.toNorm)
        (hb : H.HasType b γ₂.toNorm),
        let Hp := H.push (.pair γ₁.toNorm γ₂.toNorm a b) (children_pair_lt ha.lt_len hb.lt_len)
        let G := Hp.normSpanGraph (.prod γ₁ γ₂) H.len
        let G₁ := Hp.normSpanGraph γ₁ a
        let G₂ := Hp.normSpanGraph γ₂ b
        G.verts = insert H.len (G₁.verts ∪ G₂.verts) ∧
        G.root = some H.len ∧
        G.label H.len = .pair γ₁.toNorm γ₂.toNorm G₁.root G₂.root ∧
        (∀ u ∈ G₁.verts, u ∈ G₂.verts → G.label u = (G₁.label u).union (G₂.label u)) ∧
        (∀ u ∈ G₁.verts, u ∉ G₂.verts → G.label u = G₁.label u) ∧
        (∀ u ∈ G₂.verts, u ∉ G₁.verts → G.label u = G₂.label u) := by
      intro H a b ha hb
      set Hp := H.push (.pair γ₁.toNorm γ₂.toNorm a b) (children_pair_lt ha.lt_len hb.lt_len)
      have hlp : H.len < Hp.len :=
        H.lt_len_push (.pair γ₁.toNorm γ₂.toNorm a b) (children_pair_lt ha.lt_len hb.lt_len)
      have hpp : H.Prefix Hp :=
        H.prefix_push (.pair γ₁.toNorm γ₂.toNorm a b) (children_pair_lt ha.lt_len hb.lt_len)
      by_cases hn : (RTy.prod γ₁ γ₂).isNormal = true
      · simp only [RTy.isNormal_prod, Bool.and_eq_true] at hn
        have hG1 : Hp.normSpanGraph γ₁ a = Hp.fullSpanGraph a := Hp.normSpanGraph_of_isNormal hn.1 a
        have hG2 : Hp.normSpanGraph γ₂ b = Hp.fullSpanGraph b := Hp.normSpanGraph_of_isNormal hn.2 b
        have hG : Hp.normSpanGraph (.prod γ₁ γ₂) H.len = Hp.fullSpanGraph H.len :=
          Hp.normSpanGraph_of_isNormal (by simp [hn]) H.len
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hG, hG1, hG2]; simp only [Heap.fullSpanGraph_verts]
          rw [Hp.reach_eq hlp, Heap.getElem_push_self]
        · rw [hG]; simp [hlp]
        · rw [hG, hG1, hG2]
          simp [Hp, Heap.getElem_push_self, Nat.lt_succ_of_lt ha.lt_len,
            Nat.lt_succ_of_lt hb.lt_len]
        · intro u _ _; rw [hG, hG1, hG2]; exact (SpanNode.union_self _).symm
        · intro u _ _; rw [hG, hG1]; rfl
        · intro u _ _; rw [hG, hG2]; rfl
      · have hn' : (RTy.prod γ₁ γ₂).isNormal = false := Bool.eq_false_iff.mpr hn
        have hs' : (RTy.prod γ₁ γ₂).isSafe = false := Bool.eq_false_iff.mpr hs
        obtain ⟨hv, hrt, hlb⟩ :=
          Hp.normSpanGraph_prod_pair hn' hs' hlp (Heap.getElem_push_self _ _ _)
        refine ⟨hv, hrt, by simp [hlb H.len], fun u hu₁ hu₂ ↦ ?_, fun u hu₁ hu₂ ↦ ?_,
          fun u hu₂ hu₁ ↦ ?_⟩
        · have hlt_u : u < H.len := by
            rw [(H.normSpanGraph_prefix_eq hpp γ₁ ha.lt_len).1] at hu₁
            exact H.normSpanGraph_verts_lt_len γ₁ ha.lt_len u hu₁
          simp [hlb u, Nat.ne_of_lt hlt_u, hu₁, hu₂]
        · have hlt_u : u < H.len := by
            rw [(H.normSpanGraph_prefix_eq hpp γ₁ ha.lt_len).1] at hu₁
            exact H.normSpanGraph_verts_lt_len γ₁ ha.lt_len u hu₁
          simp [hlb u, Nat.ne_of_lt hlt_u, hu₁, hu₂]
        · have hlt_u : u < H.len := by
            rw [(H.normSpanGraph_prefix_eq hpp γ₂ hb.lt_len).1] at hu₂
            exact H.normSpanGraph_verts_lt_len γ₂ hb.lt_len u hu₂
          simp [hlb u, Nat.ne_of_lt hlt_u, hu₁]
    obtain ⟨hv1, hrt1, hlb1_r, hlb1_12, hlb1_1, hlb1_2⟩ := hpair_desc H₁ a₁ b₁ ha₁ hb₁
    obtain ⟨hv2, hrt2, hlb2_r, hlb2_12, hlb2_1, hlb2_2⟩ := hpair_desc H₂ a₂ b₂ ha₂ hb₂
    obtain ⟨hm1_1, hm2_1, hrt_1, hlb_1⟩ := hφ'.item_iso _ h1_in
    obtain ⟨hm1_2, hm2_2, hrt_2, hlb_2⟩ := hφ'.item_iso _ h2_in
    dsimp only [hφ', MultiSpanIso.congr_outside] at hm1_1 hm2_1 hrt_1 hlb_1 hm1_2 hm2_2 hrt_2 hlb_2
    change (H₁'.normSpanGraph (.prod γ₁ γ₂) H₁.len).verts = _ at hv1
    change (H₁'.normSpanGraph (.prod γ₁ γ₂) H₁.len).root = _ at hrt1
    change (H₁'.normSpanGraph (.prod γ₁ γ₂) H₁.len).label H₁.len = _ at hlb1_r
    change ∀ u ∈ (H₁'.normSpanGraph γ₁ a₁).verts, u ∈ (H₁'.normSpanGraph γ₂ b₁).verts →
      (H₁'.normSpanGraph (.prod γ₁ γ₂) H₁.len).label u = _ at hlb1_12
    change ∀ u ∈ (H₁'.normSpanGraph γ₁ a₁).verts, u ∉ (H₁'.normSpanGraph γ₂ b₁).verts →
      (H₁'.normSpanGraph (.prod γ₁ γ₂) H₁.len).label u = _ at hlb1_1
    change ∀ u ∈ (H₁'.normSpanGraph γ₂ b₁).verts, u ∉ (H₁'.normSpanGraph γ₁ a₁).verts →
      (H₁'.normSpanGraph (.prod γ₁ γ₂) H₁.len).label u = _ at hlb1_2
    change (H₂'.normSpanGraph (.prod γ₁ γ₂) H₂.len).verts = _ at hv2
    change (H₂'.normSpanGraph (.prod γ₁ γ₂) H₂.len).root = _ at hrt2
    change (H₂'.normSpanGraph (.prod γ₁ γ₂) H₂.len).label H₂.len = _ at hlb2_r
    change ∀ u ∈ (H₂'.normSpanGraph γ₁ a₂).verts, u ∈ (H₂'.normSpanGraph γ₂ b₂).verts →
      (H₂'.normSpanGraph (.prod γ₁ γ₂) H₂.len).label u = _ at hlb2_12
    change ∀ u ∈ (H₂'.normSpanGraph γ₁ a₂).verts, u ∉ (H₂'.normSpanGraph γ₂ b₂).verts →
      (H₂'.normSpanGraph (.prod γ₁ γ₂) H₂.len).label u = _ at hlb2_1
    change ∀ u ∈ (H₂'.normSpanGraph γ₂ b₂).verts, u ∉ (H₂'.normSpanGraph γ₁ a₂).verts →
      (H₂'.normSpanGraph (.prod γ₁ γ₂) H₂.len).label u = _ at hlb2_2
    refine ⟨f, g, ?_, ?_, ?_⟩
    · intro u hu
      rw [mem_multiSpanVerts_iff] at hu
      obtain ⟨q, hq, hqu⟩ := hu
      simp only [List.map_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · rw [hv1, Finset.mem_insert, Finset.mem_union] at hqu
        rcases hqu with rfl | h1 | h2
        · simp [f, g]
        · exact hφ'.left_inv u (mem_multiSpanVerts_iff.mpr
            ⟨(γ₁, a₁), List.mem_map.mpr ⟨_, h1_in, rfl⟩, h1⟩)
        · exact hφ'.left_inv u (mem_multiSpanVerts_iff.mpr
            ⟨(γ₂, b₁), List.mem_map.mpr ⟨_, h2_in, rfl⟩, h2⟩)
      · exact hφ'.left_inv u (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqu⟩)
    · intro v hv
      rw [mem_multiSpanVerts_iff] at hv
      obtain ⟨q, hq, hqv⟩ := hv
      simp only [List.map_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · rw [hv2, Finset.mem_insert, Finset.mem_union] at hqv
        rcases hqv with rfl | h1 | h2
        · simp [f, g]
        · exact hφ'.right_inv v (mem_multiSpanVerts_iff.mpr
            ⟨(γ₁, a₂), List.mem_map.mpr ⟨_, h1_in, rfl⟩, h1⟩)
        · exact hφ'.right_inv v (mem_multiSpanVerts_iff.mpr
            ⟨(γ₂, b₂), List.mem_map.mpr ⟨_, h2_in, rfl⟩, h2⟩)
      · exact hφ'.right_inv v (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqv⟩)
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · refine ⟨?_, ?_, by rw [hrt1, hrt2]; simp [f], ?_⟩
        · intro u hu
          rw [hv1, Finset.mem_insert, Finset.mem_union] at hu
          rw [hv2, Finset.mem_insert, Finset.mem_union]
          rcases hu with rfl | h1 | h2
          · exact Or.inl (by simp [f])
          · exact Or.inr (Or.inl (hm1_1 u h1))
          · exact Or.inr (Or.inr (hm1_2 u h2))
        · intro v hv
          rw [hv2, Finset.mem_insert, Finset.mem_union] at hv
          rw [hv1, Finset.mem_insert, Finset.mem_union]
          rcases hv with rfl | h1 | h2
          · exact Or.inl (by simp [g])
          · exact Or.inr (Or.inl (hm2_1 v h1))
          · exact Or.inr (Or.inr (hm2_2 v h2))
        · intro u hu
          rw [hv1, Finset.mem_insert, Finset.mem_union] at hu
          rcases hu with rfl | h1 | h2
          · simp only [f, Function.update_self, hlb1_r, hlb2_r,
              SpanNode.map_pair]
            exact congrArg₂ (SpanNode.pair _ _) hrt_1 hrt_2
          · by_cases h2 : u ∈ (H₁'.normSpanGraph γ₂ b₁).verts
            · rw [hlb1_12 u h1 h2, hlb2_12 (f u) (hm1_1 u h1) (hm1_2 u h2)]
              obtain ⟨_, hs₁⟩ := H₁'.normSpanGraph_label_subOf γ₁
                (Nat.lt_of_lt_of_le ha₁.lt_len hp1.len_le) u h1
              obtain ⟨_, hs₂⟩ := H₁'.normSpanGraph_label_subOf γ₂
                (Nat.lt_of_lt_of_le hb₁.lt_len hp1.len_le) u h2
              rw [SpanNode.map_union_of_subOf hs₁ hs₂, hlb_1 u h1, hlb_2 u h2]
            · have hnot2 : f u ∉ (H₂'.normSpanGraph γ₂ b₂).verts := by
                intro hm
                have hback := hm2_2 (f u) hm
                have hinv := hφ'.left_inv u (mem_multiSpanVerts_iff.mpr
                  ⟨(γ₁, a₁), List.mem_map.mpr ⟨_, h1_in, rfl⟩, h1⟩)
                exact h2 (hinv ▸ hback)
              rw [hlb1_1 u h1 h2, hlb2_1 (f u) (hm1_1 u h1) hnot2]
              exact hlb_1 u h1
          · by_cases h1 : u ∈ (H₁'.normSpanGraph γ₁ a₁).verts
            · rw [hlb1_12 u h1 h2, hlb2_12 (f u) (hm1_1 u h1) (hm1_2 u h2)]
              obtain ⟨_, hs₁⟩ := H₁'.normSpanGraph_label_subOf γ₁
                (Nat.lt_of_lt_of_le ha₁.lt_len hp1.len_le) u h1
              obtain ⟨_, hs₂⟩ := H₁'.normSpanGraph_label_subOf γ₂
                (Nat.lt_of_lt_of_le hb₁.lt_len hp1.len_le) u h2
              rw [SpanNode.map_union_of_subOf hs₁ hs₂, hlb_1 u h1, hlb_2 u h2]
            · have hnot1 : f u ∉ (H₂'.normSpanGraph γ₁ a₂).verts := by
                intro hm
                have hback := hm2_1 (f u) hm
                have hinv := hφ'.left_inv u (mem_multiSpanVerts_iff.mpr
                  ⟨(γ₂, b₁), List.mem_map.mpr ⟨_, h2_in, rfl⟩, h2⟩)
                exact h1 (hinv ▸ hback)
              rw [hlb1_2 u h2 h1, hlb2_2 (f u) (hm1_2 u h2) hnot1]
              exact hlb_2 u h2
      · exact hφ'.item_iso p hp

/-- Pushing a fresh `inj` node onto `H₁` and `H₂` extends `MultiSpanIso`. -/
def MultiSpanIso.push_inj {H₁ H₂ : Heap} {items : List (RTy × ℕ × ℕ)}
    {b : Bool} {γ₁ γ₂ : RTy} {a₁ a₂ : ℕ}
    (ha₁ : H₁.HasType a₁ (if b then γ₁ else γ₂).toNorm)
    (ha₂ : H₂.HasType a₂ (if b then γ₁ else γ₂).toNorm)
    (hlt : ∀ p ∈ items, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (ha_in : ((if b then γ₁ else γ₂), a₁, a₂) ∈ items)
    (φ : MultiSpanIso H₁ H₂ items) :
    MultiSpanIso
      (H₁.push (.inj b γ₁.toNorm γ₂.toNorm a₁) (children_inj_lt ha₁.lt_len))
      (H₂.push (.inj b γ₁.toNorm γ₂.toNorm a₂) (children_inj_lt ha₂.lt_len))
      ((.sum γ₁ γ₂, H₁.len, H₂.len) :: items) := by
  by_cases hs : (RTy.sum γ₁ γ₂).isSafe = true
  · exact (φ.mono (H₁.prefix_push _ _) (H₂.prefix_push _ _) hlt).cons_safe hs H₁.len H₂.len
  · set nd₁ := VNode.inj b γ₁.toNorm γ₂.toNorm a₁
    set nd₂ := VNode.inj b γ₁.toNorm γ₂.toNorm a₂
    set H₁' := H₁.push nd₁ (children_inj_lt ha₁.lt_len)
    set H₂' := H₂.push nd₂ (children_inj_lt ha₂.lt_len)
    have hp1 : H₁.Prefix H₁' := H₁.prefix_push nd₁ (children_inj_lt ha₁.lt_len)
    have hp2 : H₂.Prefix H₂' := H₂.prefix_push nd₂ (children_inj_lt ha₂.lt_len)
    set f := Function.update φ.toFun H₁.len H₂.len
    set g := Function.update φ.invFun H₂.len H₁.len
    let hφ' : MultiSpanIso H₁' H₂' items := (φ.mono hp1 hp2 hlt).congr_outside f g
      (fun u hu ↦ by
        obtain ⟨q, hq, hqu⟩ := mem_multiSpanVerts_iff.mp hu
        simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
        rw [(H₁.normSpanGraph_prefix_eq hp1 p.1 (hlt p hp).1).1] at hqu
        exact Function.update_of_ne
          (Nat.ne_of_lt (H₁.normSpanGraph_verts_lt_len p.1 (hlt p hp).1 u hqu)) _ _)
      (fun v hv ↦ by
        obtain ⟨q, hq, hqv⟩ := mem_multiSpanVerts_iff.mp hv
        simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
        rw [(H₂.normSpanGraph_prefix_eq hp2 p.1 (hlt p hp).2).1] at hqv
        exact Function.update_of_ne
          (Nat.ne_of_lt (H₂.normSpanGraph_verts_lt_len p.1 (hlt p hp).2 v hqv)) _ _)
    have hinj_desc : ∀ (H : Heap) (a : ℕ) (ha : H.HasType a (if b then γ₁ else γ₂).toNorm),
        let Hp := H.push (.inj b γ₁.toNorm γ₂.toNorm a) (children_inj_lt ha.lt_len)
        let G := Hp.normSpanGraph (.sum γ₁ γ₂) H.len
        let Gc := Hp.normSpanGraph (if b then γ₁ else γ₂) a
        G.verts = insert H.len Gc.verts ∧
        G.root = some H.len ∧
        G.label H.len = .inj b γ₁.toNorm γ₂.toNorm Gc.root ∧
        (∀ u ∈ Gc.verts, G.label u = Gc.label u) := by
      intro H a ha
      set Hp := H.push (.inj b γ₁.toNorm γ₂.toNorm a) (children_inj_lt ha.lt_len)
      have hlp : H.len < Hp.len :=
        H.lt_len_push (.inj b γ₁.toNorm γ₂.toNorm a) (children_inj_lt ha.lt_len)
      have hpp : H.Prefix Hp :=
        H.prefix_push (.inj b γ₁.toNorm γ₂.toNorm a) (children_inj_lt ha.lt_len)
      by_cases hn : (RTy.sum γ₁ γ₂).isNormal = true
      · simp only [RTy.isNormal_sum, Bool.and_eq_true] at hn
        have hnb : (if b then γ₁ else γ₂).isNormal = true := by cases b <;> simp [hn]
        have hGc : Hp.normSpanGraph (if b then γ₁ else γ₂) a = Hp.fullSpanGraph a :=
          Hp.normSpanGraph_of_isNormal hnb a
        have hG : Hp.normSpanGraph (.sum γ₁ γ₂) H.len = Hp.fullSpanGraph H.len :=
          Hp.normSpanGraph_of_isNormal (by simp [hn]) H.len
        refine ⟨?_, ?_, ?_, fun _ _ ↦ by rw [hG, hGc]; rfl⟩
        · rw [hG, hGc]; simp only [Heap.fullSpanGraph_verts]
          rw [Hp.reach_eq hlp, Heap.getElem_push_self]
        · rw [hG]; simp [hlp]
        · rw [hG, hGc]
          simp [Hp, Heap.getElem_push_self, Nat.lt_succ_of_lt ha.lt_len]
      · have hn' : (RTy.sum γ₁ γ₂).isNormal = false := Bool.eq_false_iff.mpr hn
        have hs' : (RTy.sum γ₁ γ₂).isSafe = false := Bool.eq_false_iff.mpr hs
        obtain ⟨hv, hrt, hlb⟩ :=
          Hp.normSpanGraph_sum_inj hn' hs' hlp (Heap.getElem_push_self _ _ _)
        refine ⟨hv, hrt, by simp [hlb H.len], fun u hu ↦ ?_⟩
        have hlt_u : u < H.len := by
          rw [(H.normSpanGraph_prefix_eq hpp (if b then γ₁ else γ₂) ha.lt_len).1] at hu
          exact H.normSpanGraph_verts_lt_len (if b then γ₁ else γ₂) ha.lt_len u hu
        simp [hlb u, Nat.ne_of_lt hlt_u]
    obtain ⟨hv1, hrt1, hlb1_r, hlb1_c⟩ := hinj_desc H₁ a₁ ha₁
    obtain ⟨hv2, hrt2, hlb2_r, hlb2_c⟩ := hinj_desc H₂ a₂ ha₂
    obtain ⟨hm1, hm2, hrt_c, hlb_c⟩ := hφ'.item_iso _ ha_in
    dsimp only [hφ', MultiSpanIso.congr_outside] at hm1 hm2 hrt_c hlb_c
    change (H₁'.normSpanGraph (.sum γ₁ γ₂) H₁.len).verts = _ at hv1
    change (H₁'.normSpanGraph (.sum γ₁ γ₂) H₁.len).root = _ at hrt1
    change (H₁'.normSpanGraph (.sum γ₁ γ₂) H₁.len).label H₁.len = _ at hlb1_r
    change ∀ u ∈ (H₁'.normSpanGraph (if b then γ₁ else γ₂) a₁).verts,
      (H₁'.normSpanGraph (.sum γ₁ γ₂) H₁.len).label u = _ at hlb1_c
    change (H₂'.normSpanGraph (.sum γ₁ γ₂) H₂.len).verts = _ at hv2
    change (H₂'.normSpanGraph (.sum γ₁ γ₂) H₂.len).root = _ at hrt2
    change (H₂'.normSpanGraph (.sum γ₁ γ₂) H₂.len).label H₂.len = _ at hlb2_r
    change ∀ u ∈ (H₂'.normSpanGraph (if b then γ₁ else γ₂) a₂).verts,
      (H₂'.normSpanGraph (.sum γ₁ γ₂) H₂.len).label u = _ at hlb2_c
    refine ⟨f, g, ?_, ?_, ?_⟩
    · intro u hu
      rw [mem_multiSpanVerts_iff] at hu; obtain ⟨q, hq, hqu⟩ := hu
      simp only [List.map_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · rw [hv1, Finset.mem_insert] at hqu
        rcases hqu with rfl | hc
        · simp [f, g]
        · exact hφ'.left_inv u (mem_multiSpanVerts_iff.mpr
            ⟨(_, a₁), List.mem_map.mpr ⟨_, ha_in, rfl⟩, hc⟩)
      · exact hφ'.left_inv u (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqu⟩)
    · intro v hv
      rw [mem_multiSpanVerts_iff] at hv; obtain ⟨q, hq, hqv⟩ := hv
      simp only [List.map_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · rw [hv2, Finset.mem_insert] at hqv
        rcases hqv with rfl | hc
        · simp [f, g]
        · exact hφ'.right_inv v (mem_multiSpanVerts_iff.mpr
            ⟨(_, a₂), List.mem_map.mpr ⟨_, ha_in, rfl⟩, hc⟩)
      · exact hφ'.right_inv v (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqv⟩)
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · refine ⟨?_, ?_, by rw [hrt1, hrt2]; simp [f], ?_⟩
        · intro u hu; rw [hv1, Finset.mem_insert] at hu; rw [hv2, Finset.mem_insert]
          rcases hu with rfl | hc
          · exact Or.inl (by simp [f])
          · exact Or.inr (hm1 u hc)
        · intro v hv; rw [hv2, Finset.mem_insert] at hv; rw [hv1, Finset.mem_insert]
          rcases hv with rfl | hc
          · exact Or.inl (by simp [g])
          · exact Or.inr (hm2 v hc)
        · intro u hu; rw [hv1, Finset.mem_insert] at hu
          rcases hu with rfl | hc
          · simp only [f, Function.update_self, hlb1_r, hlb2_r, SpanNode.map_inj]
            exact congrArg (SpanNode.inj b _ _) hrt_c
          · rw [hlb1_c u hc, hlb2_c (f u) (hm1 u hc)]
            exact hlb_c u hc
      · exact hφ'.item_iso p hp

/-- Pushing a fresh normal `constr P` node onto `H₁` and `H₂` extends `MultiSpanIso`. -/
def MultiSpanIso.push_constr {H₁ H₂ : Heap} {items : List (RTy × ℕ × ℕ)}
    {P : PolyF} {a₁ a₂ : ℕ}
    (ha₁ : H₁.HasType a₁ (P.applyNorm (.mu P)))
    (ha₂ : H₂.HasType a₂ (P.applyNorm (.mu P)))
    (hlt : ∀ p ∈ items, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (ha_in : (RTy.ofNorm (P.applyNorm (.mu P)), a₁, a₂) ∈ items)
    (φ : MultiSpanIso H₁ H₂ items) :
    MultiSpanIso
      (H₁.push (.constr P a₁) (children_constr_lt ha₁.lt_len))
      (H₂.push (.constr P a₂) (children_constr_lt ha₂.lt_len))
      ((.normMu P, H₁.len, H₂.len) :: items) := by
  set H₁' := H₁.push (.constr P a₁) (children_constr_lt ha₁.lt_len)
  set H₂' := H₂.push (.constr P a₂) (children_constr_lt ha₂.lt_len)
  set f := Function.update φ.toFun H₁.len H₂.len
  set g := Function.update φ.invFun H₂.len H₁.len
  have hp1 : H₁.Prefix H₁' := H₁.prefix_push (.constr P a₁) (children_constr_lt ha₁.lt_len)
  have hp2 : H₂.Prefix H₂' := H₂.prefix_push (.constr P a₂) (children_constr_lt ha₂.lt_len)
  let hφ' : MultiSpanIso H₁' H₂' items := (φ.mono hp1 hp2 hlt).congr_outside f g
    (fun u hu ↦ by
      obtain ⟨q, hq, hqu⟩ := mem_multiSpanVerts_iff.mp hu
      simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
      rw [(H₁.normSpanGraph_prefix_eq hp1 p.1 (hlt p hp).1).1] at hqu
      exact Function.update_of_ne
        (Nat.ne_of_lt (H₁.normSpanGraph_verts_lt_len p.1 (hlt p hp).1 u hqu)) _ _)
    (fun v hv ↦ by
      obtain ⟨q, hq, hqv⟩ := mem_multiSpanVerts_iff.mp hv
      simp only [List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
      rw [(H₂.normSpanGraph_prefix_eq hp2 p.1 (hlt p hp).2).1] at hqv
      exact Function.update_of_ne
        (Nat.ne_of_lt (H₂.normSpanGraph_verts_lt_len p.1 (hlt p hp).2 v hqv)) _ _)
  obtain ⟨hm1, hm2, hrt_a, hlb_a⟩ := hφ'.item_iso _ ha_in
  dsimp only [hφ', MultiSpanIso.congr_outside] at hm1 hm2 hrt_a hlb_a
  have hfa : f a₁ = a₂ := by
    have hr1 : (H₁'.normSpanGraph (RTy.ofNorm (P.applyNorm (.mu P))) a₁).root = some a₁ := by
      rw [H₁'.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]
      simp [Nat.lt_of_lt_of_le ha₁.lt_len hp1.len_le]
    have hr2 : (H₂'.normSpanGraph (RTy.ofNorm (P.applyNorm (.mu P))) a₂).root = some a₂ := by
      rw [H₂'.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]
      simp [Nat.lt_of_lt_of_le ha₂.lt_len hp2.len_le]
    rw [hr1, hr2, Option.map_some] at hrt_a
    exact Option.some.inj hrt_a
  have hdesc : ∀ (H : Heap) (a : ℕ) (ha : H.HasType a (P.applyNorm (.mu P))),
      let Hp := H.push (.constr P a) (children_constr_lt ha.lt_len)
      let G := Hp.normSpanGraph (.normMu P) H.len
      let Ga := Hp.normSpanGraph (RTy.ofNorm (P.applyNorm (.mu P))) a
      G.verts = insert H.len Ga.verts ∧ G.root = some H.len ∧
      G.label H.len = .constr P a ∧ ∀ u ∈ Ga.verts, G.label u = Ga.label u := by
    intro H a ha
    set Hp := H.push (.constr P a) (children_constr_lt ha.lt_len)
    have hlp : H.len < Hp.len := H.lt_len_push (.constr P a) (children_constr_lt ha.lt_len)
    have hG : Hp.normSpanGraph (.normMu P) H.len = Hp.fullSpanGraph H.len :=
      Hp.normSpanGraph_of_isNormal rfl H.len
    have hGa : Hp.normSpanGraph (RTy.ofNorm (P.applyNorm (.mu P))) a = Hp.fullSpanGraph a :=
      Hp.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _) a
    refine ⟨?_, ?_, ?_, fun _ _ ↦ by rw [hG, hGa]; rfl⟩
    · rw [hG, hGa]; simp only [Heap.fullSpanGraph_verts]
      rw [Hp.reach_eq hlp, Heap.getElem_push_self]
    · rw [hG]; simp [hlp]
    · rw [hG]; simp [Hp, Heap.getElem_push_self]
  obtain ⟨hv1, hrt1, hlb1_r, hlb1_a⟩ := hdesc H₁ a₁ ha₁
  obtain ⟨hv2, hrt2, hlb2_r, hlb2_a⟩ := hdesc H₂ a₂ ha₂
  change (H₁'.normSpanGraph (.normMu P) H₁.len).verts = _ at hv1
  change (H₁'.normSpanGraph (.normMu P) H₁.len).root = _ at hrt1
  change (H₁'.normSpanGraph (.normMu P) H₁.len).label H₁.len = _ at hlb1_r
  change ∀ u ∈ (H₁'.normSpanGraph (RTy.ofNorm (P.applyNorm (.mu P))) a₁).verts,
    (H₁'.normSpanGraph (.normMu P) H₁.len).label u = _ at hlb1_a
  change (H₂'.normSpanGraph (.normMu P) H₂.len).verts = _ at hv2
  change (H₂'.normSpanGraph (.normMu P) H₂.len).root = _ at hrt2
  change (H₂'.normSpanGraph (.normMu P) H₂.len).label H₂.len = _ at hlb2_r
  change ∀ u ∈ (H₂'.normSpanGraph (RTy.ofNorm (P.applyNorm (.mu P))) a₂).verts,
    (H₂'.normSpanGraph (.normMu P) H₂.len).label u = _ at hlb2_a
  refine ⟨f, g, ?_, ?_, ?_⟩
  · intro u hu
    rw [mem_multiSpanVerts_iff] at hu; obtain ⟨q, hq, hqu⟩ := hu
    simp only [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rw [hv1, Finset.mem_insert] at hqu
      rcases hqu with rfl | hc
      · simp [f, g]
      · exact hφ'.left_inv u (mem_multiSpanVerts_iff.mpr
          ⟨(_, a₁), List.mem_map.mpr ⟨_, ha_in, rfl⟩, hc⟩)
    · exact hφ'.left_inv u (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqu⟩)
  · intro v hv
    rw [mem_multiSpanVerts_iff] at hv; obtain ⟨q, hq, hqv⟩ := hv
    simp only [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rw [hv2, Finset.mem_insert] at hqv
      rcases hqv with rfl | hc
      · simp [f, g]
      · exact hφ'.right_inv v (mem_multiSpanVerts_iff.mpr
          ⟨(_, a₂), List.mem_map.mpr ⟨_, ha_in, rfl⟩, hc⟩)
    · exact hφ'.right_inv v (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqv⟩)
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨?_, ?_, by rw [hrt1, hrt2]; simp [f], ?_⟩
      · intro u hu; rw [hv1, Finset.mem_insert] at hu; rw [hv2, Finset.mem_insert]
        rcases hu with rfl | hc
        · exact Or.inl (by simp [f])
        · exact Or.inr (hm1 u hc)
      · intro v hv; rw [hv2, Finset.mem_insert] at hv; rw [hv1, Finset.mem_insert]
        rcases hv with rfl | hc
        · exact Or.inl (by simp [g])
        · exact Or.inr (hm2 v hc)
      · intro u hu; rw [hv1, Finset.mem_insert] at hu
        rcases hu with rfl | hc
        · rw [hlb1_r]; simp only [f, Function.update_self, hlb2_r,
                         SpanNode.map_constr, hfa]
        · rw [hlb1_a u hc, hlb2_a (f u) (hm1 u hc)]
          exact hlb_a u hc
    · exact hφ'.item_iso p hp

/-- Extract a single-item `SpanIso` from a `MultiSpanIso`. -/
def MultiSpanIso.toSpanIso {H₁ H₂ : Heap} {items : List (RTy × ℕ × ℕ)}
    (φ : MultiSpanIso H₁ H₂ items) {γ : RTy} {r₁ r₂ : ℕ} (hmem : (γ, r₁, r₂) ∈ items) :
    SpanIso (H₁.normSpanGraph γ r₁) (H₂.normSpanGraph γ r₂) where
  toFun := φ.toFun
  invFun := φ.invFun
  maps_to := (φ.item_iso _ hmem).1
  maps_inv := (φ.item_iso _ hmem).2.1
  left_inv := fun u hu ↦ φ.left_inv u (mem_multiSpanVerts_iff.mpr
    ⟨(γ, r₁), List.mem_map.mpr ⟨(γ, r₁, r₂), hmem, rfl⟩, hu⟩)
  right_inv := fun v hv ↦ φ.right_inv v (mem_multiSpanVerts_iff.mpr
    ⟨(γ, r₂), List.mem_map.mpr ⟨(γ, r₁, r₂), hmem, rfl⟩, hv⟩)
  map_root := (φ.item_iso _ hmem).2.2.1
  map_label := (φ.item_iso _ hmem).2.2.2

/-- Construct a single-item `MultiSpanIso` from a `SpanIso`. -/
def SpanIso.toMultiSpanIso {H₁ H₂ : Heap} {γ : RTy} {r₁ r₂ : ℕ}
    (φ : SpanIso (H₁.normSpanGraph γ r₁) (H₂.normSpanGraph γ r₂)) :
    MultiSpanIso H₁ H₂ [(γ, r₁, r₂)] where
  toFun := φ.toFun
  invFun := φ.invFun
  left_inv := fun u hu ↦ φ.left_inv u (by simpa [multiSpanVerts] using hu)
  right_inv := fun v hv ↦ φ.right_inv v (by simpa [multiSpanVerts] using hv)
  item_iso := fun p hp ↦ by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨φ.maps_to, φ.maps_inv, φ.map_root, φ.map_label⟩

@[simp] theorem MultiSpanIso.sublist_toFun {H₁ H₂ : Heap} {i₁ i₂ : List (RTy × ℕ × ℕ)}
    (h : ∀ p ∈ i₁, p ∈ i₂) (φ : MultiSpanIso H₁ H₂ i₂) : (φ.sublist h).toFun = φ.toFun := by
  simp only [MultiSpanIso.sublist]

@[simp] theorem MultiSpanIso.sublist_invFun {H₁ H₂ : Heap} {i₁ i₂ : List (RTy × ℕ × ℕ)}
    (h : ∀ p ∈ i₁, p ∈ i₂) (φ : MultiSpanIso H₁ H₂ i₂) : (φ.sublist h).invFun = φ.invFun := by
  simp only [MultiSpanIso.sublist]

@[simp] theorem MultiSpanIso.mono_toFun {H₁ H₁' H₂ H₂' : Heap} {i : List (RTy × ℕ × ℕ)}
    (p₁ : H₁.Prefix H₁') (p₂ : H₂.Prefix H₂') (hlt : ∀ p ∈ i, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (φ : MultiSpanIso H₁ H₂ i) : (φ.mono p₁ p₂ hlt).toFun = φ.toFun := by
  simp only [MultiSpanIso.mono]

@[simp] theorem MultiSpanIso.mono_invFun {H₁ H₁' H₂ H₂' : Heap} {i : List (RTy × ℕ × ℕ)}
    (p₁ : H₁.Prefix H₁') (p₂ : H₂.Prefix H₂') (hlt : ∀ p ∈ i, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (φ : MultiSpanIso H₁ H₂ i) : (φ.mono p₁ p₂ hlt).invFun = φ.invFun := by
  simp only [MultiSpanIso.mono]

@[simp] theorem MultiSpanIso.restrict_toFun {H₁ H₁' H₂ H₂' : Heap} {i : List (RTy × ℕ × ℕ)}
    (p₁ : H₁.Prefix H₁') (p₂ : H₂.Prefix H₂') (hlt : ∀ p ∈ i, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (φ : MultiSpanIso H₁' H₂' i) : (φ.restrict p₁ p₂ hlt).toFun = φ.toFun := by
  simp only [MultiSpanIso.restrict]

@[simp] theorem MultiSpanIso.restrict_invFun {H₁ H₁' H₂ H₂' : Heap} {i : List (RTy × ℕ × ℕ)}
    (p₁ : H₁.Prefix H₁') (p₂ : H₂.Prefix H₂') (hlt : ∀ p ∈ i, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (φ : MultiSpanIso H₁' H₂' i) : (φ.restrict p₁ p₂ hlt).invFun = φ.invFun := by
  simp only [MultiSpanIso.restrict]

@[simp] theorem MultiSpanIso.cons_safe_toFun {H₁ H₂ : Heap} {i : List (RTy × ℕ × ℕ)}
    {γ : RTy} (hs : γ.isSafe = true) (r₁ r₂ : ℕ) (φ : MultiSpanIso H₁ H₂ i) :
    (φ.cons_safe hs r₁ r₂).toFun = φ.toFun := by
  simp only [MultiSpanIso.cons_safe]

@[simp] theorem MultiSpanIso.cons_safe_invFun {H₁ H₂ : Heap} {i : List (RTy × ℕ × ℕ)}
    {γ : RTy} (hs : γ.isSafe = true) (r₁ r₂ : ℕ) (φ : MultiSpanIso H₁ H₂ i) :
    (φ.cons_safe hs r₁ r₂).invFun = φ.invFun := by
  simp only [MultiSpanIso.cons_safe]

@[simp] theorem MultiSpanIso.congr_outside_toFun {H₁ H₂ : Heap} {i : List (RTy × ℕ × ℕ)}
    (φ : MultiSpanIso H₁ H₂ i) (f g : ℕ → ℕ) (hf) (hg) :
    (φ.congr_outside f g hf hg).toFun = f := by
  simp only [MultiSpanIso.congr_outside]

@[simp] theorem MultiSpanIso.congr_outside_invFun {H₁ H₂ : Heap} {i : List (RTy × ℕ × ℕ)}
    (φ : MultiSpanIso H₁ H₂ i) (f g : ℕ → ℕ) (hf) (hg) :
    (φ.congr_outside f g hf hg).invFun = g := by
  simp only [MultiSpanIso.congr_outside]

@[simp] theorem MultiSpanIso.toSpanIso_toFun {H₁ H₂ : Heap} {i : List (RTy × ℕ × ℕ)}
    (φ : MultiSpanIso H₁ H₂ i) {γ : RTy} {r₁ r₂ : ℕ} (h : (γ, r₁, r₂) ∈ i) :
    (φ.toSpanIso h).toFun = φ.toFun := by
  simp only [MultiSpanIso.toSpanIso]

@[simp] theorem MultiSpanIso.toSpanIso_invFun {H₁ H₂ : Heap} {i : List (RTy × ℕ × ℕ)}
    (φ : MultiSpanIso H₁ H₂ i) {γ : RTy} {r₁ r₂ : ℕ} (h : (γ, r₁, r₂) ∈ i) :
    (φ.toSpanIso h).invFun = φ.invFun := by
  simp only [MultiSpanIso.toSpanIso]

theorem MultiSpanIso.push_unit_toFun_of_lt {H₁ H₂ : Heap} {i : List (RTy × ℕ × ℕ)}
    (hlt : ∀ p ∈ i, p.2.1 < H₁.len ∧ p.2.2 < H₂.len) (φ : MultiSpanIso H₁ H₂ i)
    {u : ℕ} (hu : u < H₁.len) : (φ.push_unit hlt).toFun u = φ.toFun u :=
  Function.update_of_ne (Nat.ne_of_lt hu) _ _

theorem MultiSpanIso.push_unit_invFun_of_lt {H₁ H₂ : Heap} {i : List (RTy × ℕ × ℕ)}
    (hlt : ∀ p ∈ i, p.2.1 < H₁.len ∧ p.2.2 < H₂.len) (φ : MultiSpanIso H₁ H₂ i)
    {v : ℕ} (hv : v < H₂.len) : (φ.push_unit hlt).invFun v = φ.invFun v :=
  Function.update_of_ne (Nat.ne_of_lt hv) _ _

theorem MultiSpanIso.push_pair_toFun_of_lt {H₁ H₂ : Heap} {i : List (RTy × ℕ × ℕ)}
    {γ₁ γ₂ : RTy} {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : H₁.HasType a₁ γ₁.toNorm) (hb₁ : H₁.HasType b₁ γ₂.toNorm)
    (ha₂ : H₂.HasType a₂ γ₁.toNorm) (hb₂ : H₂.HasType b₂ γ₂.toNorm)
    (hlt : ∀ p ∈ i, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (h1 : (γ₁, a₁, a₂) ∈ i) (h2 : (γ₂, b₁, b₂) ∈ i) (φ : MultiSpanIso H₁ H₂ i)
    {u : ℕ} (hu : u < H₁.len) :
    (φ.push_pair ha₁ hb₁ ha₂ hb₂ hlt h1 h2).toFun u = φ.toFun u := by
  unfold MultiSpanIso.push_pair
  by_cases hs : (RTy.prod γ₁ γ₂).isSafe = true
  · rw [dite_eq_left hs]; rfl
  · rw [dite_eq_right hs]; exact Function.update_of_ne (Nat.ne_of_lt hu) _ _

theorem MultiSpanIso.push_pair_invFun_of_lt {H₁ H₂ : Heap} {i : List (RTy × ℕ × ℕ)}
    {γ₁ γ₂ : RTy} {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : H₁.HasType a₁ γ₁.toNorm) (hb₁ : H₁.HasType b₁ γ₂.toNorm)
    (ha₂ : H₂.HasType a₂ γ₁.toNorm) (hb₂ : H₂.HasType b₂ γ₂.toNorm)
    (hlt : ∀ p ∈ i, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (h1 : (γ₁, a₁, a₂) ∈ i) (h2 : (γ₂, b₁, b₂) ∈ i) (φ : MultiSpanIso H₁ H₂ i)
    {v : ℕ} (hv : v < H₂.len) :
    (φ.push_pair ha₁ hb₁ ha₂ hb₂ hlt h1 h2).invFun v = φ.invFun v := by
  unfold MultiSpanIso.push_pair
  by_cases hs : (RTy.prod γ₁ γ₂).isSafe = true
  · rw [dite_eq_left hs]; rfl
  · rw [dite_eq_right hs]; exact Function.update_of_ne (Nat.ne_of_lt hv) _ _

theorem MultiSpanIso.push_inj_toFun_of_lt {H₁ H₂ : Heap} {i : List (RTy × ℕ × ℕ)}
    {b : Bool} {γ₁ γ₂ : RTy} {a₁ a₂ : ℕ}
    (ha₁ : H₁.HasType a₁ (if b then γ₁ else γ₂).toNorm)
    (ha₂ : H₂.HasType a₂ (if b then γ₁ else γ₂).toNorm)
    (hlt : ∀ p ∈ i, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (ha : ((if b then γ₁ else γ₂), a₁, a₂) ∈ i) (φ : MultiSpanIso H₁ H₂ i)
    {u : ℕ} (hu : u < H₁.len) :
    (φ.push_inj ha₁ ha₂ hlt ha).toFun u = φ.toFun u := by
  unfold MultiSpanIso.push_inj
  by_cases hs : (RTy.sum γ₁ γ₂).isSafe = true
  · rw [dite_eq_left hs]; rfl
  · rw [dite_eq_right hs]; exact Function.update_of_ne (Nat.ne_of_lt hu) _ _

theorem MultiSpanIso.push_inj_invFun_of_lt {H₁ H₂ : Heap} {i : List (RTy × ℕ × ℕ)}
    {b : Bool} {γ₁ γ₂ : RTy} {a₁ a₂ : ℕ}
    (ha₁ : H₁.HasType a₁ (if b then γ₁ else γ₂).toNorm)
    (ha₂ : H₂.HasType a₂ (if b then γ₁ else γ₂).toNorm)
    (hlt : ∀ p ∈ i, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (ha : ((if b then γ₁ else γ₂), a₁, a₂) ∈ i) (φ : MultiSpanIso H₁ H₂ i)
    {v : ℕ} (hv : v < H₂.len) :
    (φ.push_inj ha₁ ha₂ hlt ha).invFun v = φ.invFun v := by
  unfold MultiSpanIso.push_inj
  by_cases hs : (RTy.sum γ₁ γ₂).isSafe = true
  · rw [dite_eq_left hs]; rfl
  · rw [dite_eq_right hs]; exact Function.update_of_ne (Nat.ne_of_lt hv) _ _

theorem MultiSpanIso.push_constr_toFun_of_lt {H₁ H₂ : Heap} {i : List (RTy × ℕ × ℕ)}
    {P : PolyF} {a₁ a₂ : ℕ}
    (ha₁ : H₁.HasType a₁ (P.applyNorm (.mu P)))
    (ha₂ : H₂.HasType a₂ (P.applyNorm (.mu P)))
    (hlt : ∀ p ∈ i, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (ha : (RTy.ofNorm (P.applyNorm (.mu P)), a₁, a₂) ∈ i) (φ : MultiSpanIso H₁ H₂ i)
    {u : ℕ} (hu : u < H₁.len) :
    (φ.push_constr ha₁ ha₂ hlt ha).toFun u = φ.toFun u :=
  Function.update_of_ne (Nat.ne_of_lt hu) _ _

theorem MultiSpanIso.push_constr_invFun_of_lt {H₁ H₂ : Heap} {i : List (RTy × ℕ × ℕ)}
    {P : PolyF} {a₁ a₂ : ℕ}
    (ha₁ : H₁.HasType a₁ (P.applyNorm (.mu P)))
    (ha₂ : H₂.HasType a₂ (P.applyNorm (.mu P)))
    (hlt : ∀ p ∈ i, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (ha : (RTy.ofNorm (P.applyNorm (.mu P)), a₁, a₂) ∈ i) (φ : MultiSpanIso H₁ H₂ i)
    {v : ℕ} (hv : v < H₂.len) :
    (φ.push_constr ha₁ ha₂ hlt ha).invFun v = φ.invFun v :=
  Function.update_of_ne (Nat.ne_of_lt hv) _ _

/-- `ctxTupleTy` on empty context. -/
@[simp] theorem ctxTupleTy_nil : ctxTupleTy [] = .normUnit := rfl
/-- `ctxTupleTy` on a singleton context. -/
@[simp] theorem ctxTupleTy_singleton (x : ℕ) (γ : RTy) : ctxTupleTy [(x, γ)] = γ := rfl
/-- `ctxTupleTy` on a context of length ≥ 2. -/
@[simp] theorem ctxTupleTy_cons_cons (x₁ : ℕ) (γ₁ : RTy) (p : ℕ × RTy) (rest : Ctx RTy) :
    ctxTupleTy ((x₁, γ₁) :: p :: rest) = .prod γ₁ (ctxTupleTy (p :: rest)) := rfl
/-- `assemblyTy` on empty context. -/
@[simp] theorem assemblyTy_nil (γ : RTy) : assemblyTy [] γ = γ := rfl
/-- `assemblyTy` on cons context. -/
@[simp] theorem assemblyTy_cons (x : ℕ) (γ₁ : RTy) (rest : Ctx RTy) (γ : RTy) :
    assemblyTy ((x, γ₁) :: rest) γ = .prod γ₁ (assemblyTy rest γ) := rfl

end Papers.arxiv_2205_10348
