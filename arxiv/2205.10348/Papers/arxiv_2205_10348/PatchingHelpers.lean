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

public import Papers.arxiv_2205_10348.NormalInvariance

/-!
# Patching Helpers for Appendix A.4

This module provides the structural lemmas supporting **Lemma `l:patch`** and
**Theorem `t:norminvar`** (Appendix A.4 of Danner and Royer, `arXiv:2205.10348`):

## Main definitions

- `MultiSpanIso.retype`: transport a `MultiSpanIso` along heap/item equalities while keeping
  `toFun` and `invFun` definitionally unchanged.
- `PatchWitness`: packaged 5-invariant `MultiSpanIso` extension preserving existing vertex maps and
  preventing leakage from pre-existing safe spans.

## Main results

- `SpanIso.unfold_eq`: full-span isomorphic VTG roots unfold to identical `ValTree`s.
- `MultiSpanIso.allocTree_same`: allocating identical `ValTree`s extends `MultiSpanIso`.
- `MultiSpanIso.applyPHeap_pair`: applying a polynomial functor to isomorphic inputs and memo
  tables extends `MultiSpanIso`.
- `SpanIso.polyIdChildren_map`, `SpanIso.recNodes_map`: full-span isomorphisms preserve
  `polyIdChildren` and `recNodes` bijectively.
- `EvalDPFold.split_append`, `EvalDPFold.step_at_mem`, `EvalDPFold.steps_disjoint`,
  `EvalDPFold.memo_hasType`: structural decomposition of `EvalDPFold` derivations.
- `MultiSpanIso.glue_disjoint`: gluing a fresh-interval `MultiSpanIso` into an ambient one.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Retyping & Basic Helpers -/

/-- Transport a `MultiSpanIso` along heap and item-list equalities without altering `toFun` or
`invFun`. -/
def MultiSpanIso.retype {H₁ H₂ H₁' H₂' : Heap} {i₁ i₂ : List (RTy × ℕ × ℕ)}
    (hH₁ : H₁ = H₁') (hH₂ : H₂ = H₂') (hi : i₁ = i₂) (φ : MultiSpanIso H₁ H₂ i₁) :
    MultiSpanIso H₁' H₂' i₂ :=
  ⟨φ.toFun, φ.invFun,
   by subst hH₁; subst hH₂; subst hi; exact φ.left_inv,
   by subst hH₁; subst hH₂; subst hi; exact φ.right_inv,
   by subst hH₁; subst hH₂; subst hi; exact φ.item_iso⟩

/-- Forward map of `MultiSpanIso.retype`. -/
@[simp] theorem MultiSpanIso.retype_toFun {H₁ H₂ H₁' H₂' : Heap} {i₁ i₂ : List (RTy × ℕ × ℕ)}
    (hH₁ : H₁ = H₁') (hH₂ : H₂ = H₂') (hi : i₁ = i₂) (φ : MultiSpanIso H₁ H₂ i₁) :
    (φ.retype hH₁ hH₂ hi).toFun = φ.toFun := by
  simp only [MultiSpanIso.retype]

/-- Inverse map of `MultiSpanIso.retype`. -/
@[simp] theorem MultiSpanIso.retype_invFun {H₁ H₂ H₁' H₂' : Heap} {i₁ i₂ : List (RTy × ℕ × ℕ)}
    (hH₁ : H₁ = H₁') (hH₂ : H₂ = H₂') (hi : i₁ = i₂) (φ : MultiSpanIso H₁ H₂ i₁) :
    (φ.retype hH₁ hH₂ hi).invFun = φ.invFun := by
  simp only [MultiSpanIso.retype]

/-- Every primitive operator produces a `ValTree` of its codomain type. -/
theorem primOp_evalTree_hasType (op : PrimOp) (t : ValTree) :
    (op.evalTree t).HasType op.codTy := by
  cases op <;> exact ValTree.hasType_ofNat _

/-- Any `EvalDP` evaluation of a well-typed `RS₁⁻ + I` expression yields a well-typed root. -/
theorem evalDP_hasType_RS {I : PrimOp → Prop} {Γ : Ctx RTy} {e : Expr} {γ : RTy}
    {H H' : Heap} {θ : Env} {r c : ℕ}
    (ht : HasTypeRSExt I Γ e (.ground γ)) (hwt : Env.WellTypedR H Γ θ)
    (he : EvalDP e θ H r H' c) : H'.HasType r γ.toNorm := by
  obtain ⟨r', H'', c', he', hty⟩ := EvalDP.totality_and_hasType_RS ht hwt
  obtain ⟨rfl, rfl, rfl⟩ := EvalDP.det he he'
  exact hty

/-- Restriction of `Heap.HasType` backward along a heap prefix for vertices already in bounds. -/
theorem Heap.HasType.of_prefix {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) {r : ℕ} {τ : NormTy}
    (ht : H₂.HasType r τ) (hr : r < H₁.len) : H₁.HasType r τ := by
  induction r using Nat.strong_induction_on generalizing τ with
  | ind r ih =>
    have h2 : r < H₂.len := Nat.lt_of_lt_of_le hr hp.len_le
    rw [H₁.hasType_eq hr]
    rw [H₂.hasType_eq h2] at ht
    rw [hp.getElem_eq hr] at ht
    cases hnd : H₁.nodes[r]'hr with
    | unit => rw [hnd] at ht; exact ht
    | inj b t₁ t₂ c =>
      rw [hnd] at ht; rcases ht with ⟨hτ, hc⟩
      have hcr : c < r := H₁.acyclic r hr c (by simp [hnd])
      exact ⟨hτ, ih c hcr hc (Nat.lt_trans hcr hr)⟩
    | pair t₁ t₂ c₁ c₂ =>
      rw [hnd] at ht; rcases ht with ⟨hτ, h1, h2'⟩
      have hc1 : c₁ < r := H₁.acyclic r hr c₁ (by simp [hnd])
      have hc2 : c₂ < r := H₁.acyclic r hr c₂ (by simp [hnd])
      exact ⟨hτ, ih c₁ hc1 h1 (Nat.lt_trans hc1 hr), ih c₂ hc2 h2' (Nat.lt_trans hc2 hr)⟩
    | constr P c =>
      rw [hnd] at ht; rcases ht with ⟨hτ, hc⟩
      have hcr : c < r := H₁.acyclic r hr c (by simp [hnd])
      exact ⟨hτ, ih c hcr hc (Nat.lt_trans hcr hr)⟩

/-! ### `SpanIso.unfold_eq` and `MultiSpanIso.allocTree_same` -/

/-- Full-span isomorphic VTG vertices unfold to identical `ValTree`s. -/
theorem SpanIso.unfold_eq {H₁ H₂ : Heap} {S₁ S₂ : SpanGraph} (φ : SpanIso S₁ S₂)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < H₁.len) (hr₂ : r₂ < H₂.len)
    (hsub₁ : (H₁.fullSpanGraph r₁).SubgraphOf S₁)
    (hsub₂ : (H₂.fullSpanGraph r₂).SubgraphOf S₂)
    (hmap : φ.toFun r₁ = r₂) : H₁.unfold r₁ = H₂.unfold r₂ := by
  induction r₁ using Nat.strong_induction_on generalizing r₂ with
  | ind r₁ ih =>
    have hr₁_m : r₁ ∈ (H₁.fullSpanGraph r₁).verts := H₁.mem_reach_self hr₁
    have hr₂_m : r₂ ∈ (H₂.fullSpanGraph r₂).verts := H₂.mem_reach_self hr₂
    have hlb₁ : S₁.label r₁ = (H₁.nodes[r₁]'hr₁).toSpanNode := by
      have hle := hsub₁.2 r₁ hr₁_m
      simp only [Heap.fullSpanGraph_label, List.getElem?_eq_getElem hr₁] at hle
      exact SpanNode.eq_toSpanNode_of_le hle
    have hlb₂ : S₂.label r₂ = (H₂.nodes[r₂]'hr₂).toSpanNode := by
      have hle := hsub₂.2 r₂ hr₂_m
      simp only [Heap.fullSpanGraph_label, List.getElem?_eq_getElem hr₂] at hle
      exact SpanNode.eq_toSpanNode_of_le hle
    have hnd_eq : (H₁.nodes[r₁]'hr₁).toSpanNode.map φ.toFun = (H₂.nodes[r₂]'hr₂).toSpanNode := by
      have h := φ.map_label r₁ (hsub₁.1 hr₁_m)
      rw [hlb₁, hmap, hlb₂] at h; exact h
    rw [H₁.unfold_eq hr₁, H₂.unfold_eq hr₂]
    cases hnd₁ : H₁.nodes[r₁]'hr₁ with
    | unit =>
      cases hnd₂ : H₂.nodes[r₂]'hr₂ with
      | unit => rfl
      | _ =>
        rw [hnd₁, hnd₂] at hnd_eq
        simp at hnd_eq
    | inj b₁ t₁ t₂ c₁ =>
      cases hnd₂ : H₂.nodes[r₂]'hr₂ with
      | inj b₂ t₁' t₂' c₂ =>
        rw [hnd₁, hnd₂] at hnd_eq
        simp only [VNode.toSpanNode_inj, SpanNode.map_inj, Option.map_some] at hnd_eq
        injection hnd_eq with hb ht1 ht2 hc; injection hc with hfc
        subst hb; subst ht1; subst ht2
        have hc₁ : c₁ < r₁ := H₁.acyclic r₁ hr₁ c₁ (by simp [hnd₁])
        have hc₂ : c₂ < r₂ := H₂.acyclic r₂ hr₂ c₂ (by simp [hnd₂])
        dsimp only; congr 1
        exact ih c₁ hc₁ (Nat.lt_trans hc₁ hr₁) (Nat.lt_trans hc₂ hr₂)
          ((H₁.fullSpanGraph_subgraph_child hr₁ (by simp [hnd₁])).trans hsub₁)
          ((H₂.fullSpanGraph_subgraph_child hr₂ (by simp [hnd₂])).trans hsub₂) hfc
      | _ =>
        rw [hnd₁, hnd₂] at hnd_eq
        simp at hnd_eq
    | pair t₁ t₂ a₁ b₁ =>
      cases hnd₂ : H₂.nodes[r₂]'hr₂ with
      | pair t₁' t₂' a₂ b₂ =>
        rw [hnd₁, hnd₂] at hnd_eq
        simp only [VNode.toSpanNode_pair, SpanNode.map_pair, Option.map_some] at hnd_eq
        injection hnd_eq with ht1 ht2 ha hb; injection ha with hfa; injection hb with hfb
        subst ht1; subst ht2
        have ha₁ : a₁ < r₁ := H₁.acyclic r₁ hr₁ a₁ (by simp [hnd₁])
        have hb₁ : b₁ < r₁ := H₁.acyclic r₁ hr₁ b₁ (by simp [hnd₁])
        have ha₂ : a₂ < r₂ := H₂.acyclic r₂ hr₂ a₂ (by simp [hnd₂])
        have hb₂ : b₂ < r₂ := H₂.acyclic r₂ hr₂ b₂ (by simp [hnd₂])
        dsimp only; congr 1
        · exact ih a₁ ha₁ (Nat.lt_trans ha₁ hr₁) (Nat.lt_trans ha₂ hr₂)
            ((H₁.fullSpanGraph_subgraph_child hr₁ (by simp [hnd₁])).trans hsub₁)
            ((H₂.fullSpanGraph_subgraph_child hr₂ (by simp [hnd₂])).trans hsub₂) hfa
        · exact ih b₁ hb₁ (Nat.lt_trans hb₁ hr₁) (Nat.lt_trans hb₂ hr₂)
            ((H₁.fullSpanGraph_subgraph_child hr₁ (by simp [hnd₁])).trans hsub₁)
            ((H₂.fullSpanGraph_subgraph_child hr₂ (by simp [hnd₂])).trans hsub₂) hfb
      | _ =>
        rw [hnd₁, hnd₂] at hnd_eq
        simp at hnd_eq
    | constr P₁ c₁ =>
      cases hnd₂ : H₂.nodes[r₂]'hr₂ with
      | constr P₂ c₂ =>
        rw [hnd₁, hnd₂] at hnd_eq
        simp only [VNode.toSpanNode_constr, SpanNode.map_constr] at hnd_eq
        injection hnd_eq with hP hfc; subst hP
        have hc₁ : c₁ < r₁ := H₁.acyclic r₁ hr₁ c₁ (by simp [hnd₁])
        have hc₂ : c₂ < r₂ := H₂.acyclic r₂ hr₂ c₂ (by simp [hnd₂])
        dsimp only; congr 1
        exact ih c₁ hc₁ (Nat.lt_trans hc₁ hr₁) (Nat.lt_trans hc₂ hr₂)
          ((H₁.fullSpanGraph_subgraph_child hr₁ (by simp [hnd₁])).trans hsub₁)
          ((H₂.fullSpanGraph_subgraph_child hr₂ (by simp [hnd₂])).trans hsub₂) hfc
      | _ =>
        rw [hnd₁, hnd₂] at hnd_eq
        simp at hnd_eq

/-- Allocating the same `ValTree` via `Heap.allocTree` onto `H₁` and `H₂` extends `MultiSpanIso`
without changing existing vertex maps. -/
theorem MultiSpanIso.allocTree_same {H₁ H₂ : Heap} {items : List (RTy × ℕ × ℕ)}
    (t : ValTree) {τ : NormTy} (ht : t.HasType τ)
    (hlt : ∀ p ∈ items, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (φ : MultiSpanIso H₁ H₂ items) :
    let res₁ := H₁.allocTree t
    let res₂ := H₂.allocTree t
    ∃ ψ : MultiSpanIso res₁.heap res₂.heap ((RTy.ofNorm τ, res₁.root, res₂.root) :: items),
      (∀ u < H₁.len, ψ.toFun u = φ.toFun u) ∧ (∀ v < H₂.len, ψ.invFun v = φ.invFun v) := by
  induction t generalizing H₁ H₂ items τ with
  | unit =>
    cases ht
    obtain ⟨hH₁, hr₁⟩ := H₁.allocTree_unit
    obtain ⟨hH₂, hr₂⟩ := H₂.allocTree_unit
    let ψ : MultiSpanIso (H₁.allocTree .unit).heap (H₂.allocTree .unit).heap
        ((RTy.ofNorm .unit, (H₁.allocTree .unit).root, (H₂.allocTree .unit).root) :: items) :=
      (φ.push_unit hlt).retype hH₁.symm hH₂.symm (by rw [hr₁, hr₂]; rfl)
    refine ⟨ψ, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · dsimp only [ψ]; rw [MultiSpanIso.retype_toFun]; exact φ.push_unit_toFun_of_lt hlt hu
    · dsimp only [ψ]; rw [MultiSpanIso.retype_invFun]; exact φ.push_unit_invFun_of_lt hlt hv
  | inj b t₁ t₂ c ih =>
    have hτ : τ = .sum t₁ t₂ := by cases ht <;> rfl
    have hc : c.HasType (if b then t₁ else t₂) := by
      cases ht with | inj_left h => exact h | inj_right h => exact h
    subst hτ
    have hcty : c.HasType (if b then RTy.ofNorm t₁ else RTy.ofNorm t₂).toNorm := by
      cases b <;> simpa [RTy.toNorm_ofNorm] using hc
    let r₁ := H₁.allocTree c; let r₂ := H₂.allocTree c
    obtain ⟨ψ₁, h1, h2⟩ := ih hc hlt φ
    have hty₁ : r₁.heap.HasType r₁.root (if b then RTy.ofNorm t₁ else RTy.ofNorm t₂).toNorm :=
      (H₁.allocTree_spec c).2.2.2 _ hcty
    have hty₂ : r₂.heap.HasType r₂.root (if b then RTy.ofNorm t₁ else RTy.ofNorm t₂).toNorm :=
      (H₂.allocTree_spec c).2.2.2 _ hcty
    have hlt₁ : ∀ p ∈ ((if b then RTy.ofNorm t₁ else RTy.ofNorm t₂), r₁.root, r₂.root) :: items,
        p.2.1 < r₁.heap.len ∧ p.2.2 < r₂.heap.len := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨r₁.root_lt, r₂.root_lt⟩
      · exact ⟨Nat.lt_of_lt_of_le (hlt p hp).1 r₁.prefix_le.len_le,
          Nat.lt_of_lt_of_le (hlt p hp).2 r₂.prefix_le.len_le⟩
    have hite : RTy.ofNorm (if b then t₁ else t₂) =
        if b then RTy.ofNorm t₁ else RTy.ofNorm t₂ := by cases b <;> rfl
    let ψ₁' := ψ₁.retype rfl rfl (by rw [hite])
    let ψ₂ := ψ₁'.push_inj hty₁ hty₂ hlt₁ List.mem_cons_self
    obtain ⟨hH₁, hr₁⟩ := H₁.allocTree_inj b t₁ t₂ c
    obtain ⟨hH₂, hr₂⟩ := H₂.allocTree_inj b t₁ t₂ c
    let ψ₃ : MultiSpanIso (H₁.allocTree (.inj b t₁ t₂ c)).heap (H₂.allocTree (.inj b t₁ t₂ c)).heap
        ((RTy.ofNorm (.sum t₁ t₂), (H₁.allocTree (.inj b t₁ t₂ c)).root,
          (H₂.allocTree (.inj b t₁ t₂ c)).root) :: items) :=
      (ψ₂.sublist (items₁ := (.sum (RTy.ofNorm t₁) (RTy.ofNorm t₂),
          r₁.heap.len, r₂.heap.len) :: items) (fun p hp ↦ by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))).retype
        (by simpa [RTy.toNorm_ofNorm] using hH₁.symm)
        (by simpa [RTy.toNorm_ofNorm] using hH₂.symm)
        (by rw [hr₁, hr₂]; rfl)
    refine ⟨ψ₃, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · have hu1 : u < r₁.heap.len := Nat.lt_of_lt_of_le hu r₁.prefix_le.len_le
      have hstep := ψ₁'.push_inj_toFun_of_lt hty₁ hty₂ hlt₁ List.mem_cons_self hu1
      dsimp only [ψ₃, ψ₂]
      rw [MultiSpanIso.retype_toFun, MultiSpanIso.sublist_toFun, hstep, MultiSpanIso.retype_toFun]
      exact h1 u hu
    · have hv1 : v < r₂.heap.len := Nat.lt_of_lt_of_le hv r₂.prefix_le.len_le
      have hstep := ψ₁'.push_inj_invFun_of_lt hty₁ hty₂ hlt₁ List.mem_cons_self hv1
      dsimp only [ψ₃, ψ₂]
      rw [MultiSpanIso.retype_invFun, MultiSpanIso.sublist_invFun, hstep,
        MultiSpanIso.retype_invFun]
      exact h2 v hv
  | pair t₁ t₂ l r ihl ihr =>
    cases ht with
    | pair hl hr =>
      let res₁a := H₁.allocTree l; let res₂a := H₂.allocTree l
      obtain ⟨ψ₁, h1a, h2a⟩ := ihl hl hlt φ
      have hlt₁ : ∀ p ∈ (RTy.ofNorm t₁, res₁a.root, res₂a.root) :: items,
          p.2.1 < res₁a.heap.len ∧ p.2.2 < res₂a.heap.len := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨res₁a.root_lt, res₂a.root_lt⟩
        · exact ⟨Nat.lt_of_lt_of_le (hlt p hp).1 res₁a.prefix_le.len_le,
            Nat.lt_of_lt_of_le (hlt p hp).2 res₂a.prefix_le.len_le⟩
      let res₁b := res₁a.heap.allocTree r; let res₂b := res₂a.heap.allocTree r
      obtain ⟨ψ₂, h1b, h2b⟩ := ihr hr hlt₁ ψ₁
      have hty₁a : res₁b.heap.HasType res₁a.root (RTy.ofNorm t₁).toNorm := by
        rw [RTy.toNorm_ofNorm]; exact ((H₁.allocTree_spec l).2.2.2 _ hl).mono res₁b.prefix_le
      have hty₂a : res₂b.heap.HasType res₂a.root (RTy.ofNorm t₁).toNorm := by
        rw [RTy.toNorm_ofNorm]; exact ((H₂.allocTree_spec l).2.2.2 _ hl).mono res₂b.prefix_le
      have hty₁b : res₁b.heap.HasType res₁b.root (RTy.ofNorm t₂).toNorm := by
        rw [RTy.toNorm_ofNorm]; exact (res₁a.heap.allocTree_spec r).2.2.2 _ hr
      have hty₂b : res₂b.heap.HasType res₂b.root (RTy.ofNorm t₂).toNorm := by
        rw [RTy.toNorm_ofNorm]; exact (res₂a.heap.allocTree_spec r).2.2.2 _ hr
      have hlt₂ : ∀ p ∈ (RTy.ofNorm t₂, res₁b.root, res₂b.root) ::
          (RTy.ofNorm t₁, res₁a.root, res₂a.root) :: items,
          p.2.1 < res₁b.heap.len ∧ p.2.2 < res₂b.heap.len := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨res₁b.root_lt, res₂b.root_lt⟩
        · exact ⟨Nat.lt_of_lt_of_le (hlt₁ p hp).1 res₁b.prefix_le.len_le,
            Nat.lt_of_lt_of_le (hlt₁ p hp).2 res₂b.prefix_le.len_le⟩
      let ψ₃ := ψ₂.push_pair hty₁a hty₁b hty₂a hty₂b hlt₂
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      obtain ⟨hH₁, hr₁⟩ := H₁.allocTree_pair t₁ t₂ l r
      obtain ⟨hH₂, hr₂⟩ := H₂.allocTree_pair t₁ t₂ l r
      let ψ₄ : MultiSpanIso (H₁.allocTree (.pair t₁ t₂ l r)).heap
          (H₂.allocTree (.pair t₁ t₂ l r)).heap
          ((RTy.ofNorm (.prod t₁ t₂), (H₁.allocTree (.pair t₁ t₂ l r)).root,
            (H₂.allocTree (.pair t₁ t₂ l r)).root) :: items) :=
        (ψ₃.sublist (items₁ := (.prod (RTy.ofNorm t₁) (RTy.ofNorm t₂),
            res₁b.heap.len, res₂b.heap.len) :: items) (fun p hp ↦ by
          rcases List.mem_cons.mp hp with rfl | hp
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ hp)))).retype
          (by simpa [RTy.toNorm_ofNorm] using hH₁.symm)
          (by simpa [RTy.toNorm_ofNorm] using hH₂.symm)
          (by rw [hr₁, hr₂]; rfl)
      refine ⟨ψ₄, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
      · have hua : u < res₁a.heap.len := Nat.lt_of_lt_of_le hu res₁a.prefix_le.len_le
        have hub : u < res₁b.heap.len := Nat.lt_of_lt_of_le hua res₁b.prefix_le.len_le
        have hstep := ψ₂.push_pair_toFun_of_lt hty₁a hty₁b hty₂a hty₂b hlt₂
          (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hub
        dsimp only [ψ₄, ψ₃]
        rw [MultiSpanIso.retype_toFun, MultiSpanIso.sublist_toFun, hstep, h1b u hua]; exact h1a u hu
      · have hva : v < res₂a.heap.len := Nat.lt_of_lt_of_le hv res₂a.prefix_le.len_le
        have hvb : v < res₂b.heap.len := Nat.lt_of_lt_of_le hva res₂b.prefix_le.len_le
        have hstep := ψ₂.push_pair_invFun_of_lt hty₁a hty₁b hty₂a hty₂b hlt₂
          (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hvb
        dsimp only [ψ₄, ψ₃]
        rw [MultiSpanIso.retype_invFun, MultiSpanIso.sublist_invFun, hstep, h2b v hva]
        exact h2a v hv
  | constr P c ih =>
    cases ht with
    | constr hc =>
      let r₁ := H₁.allocTree c; let r₂ := H₂.allocTree c
      obtain ⟨ψ₁, h1, h2⟩ := ih hc hlt φ
      have hty₁ : r₁.heap.HasType r₁.root (P.applyNorm (.mu P)) :=
        (H₁.allocTree_spec c).2.2.2 _ hc
      have hty₂ : r₂.heap.HasType r₂.root (P.applyNorm (.mu P)) :=
        (H₂.allocTree_spec c).2.2.2 _ hc
      have hlt₁ : ∀ p ∈ (RTy.ofNorm (P.applyNorm (.mu P)), r₁.root, r₂.root) :: items,
          p.2.1 < r₁.heap.len ∧ p.2.2 < r₂.heap.len := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨r₁.root_lt, r₂.root_lt⟩
        · exact ⟨Nat.lt_of_lt_of_le (hlt p hp).1 r₁.prefix_le.len_le,
            Nat.lt_of_lt_of_le (hlt p hp).2 r₂.prefix_le.len_le⟩
      let ψ₂ := ψ₁.push_constr hty₁ hty₂ hlt₁ List.mem_cons_self
      obtain ⟨hH₁, hr₁⟩ := H₁.allocTree_constr P c
      obtain ⟨hH₂, hr₂⟩ := H₂.allocTree_constr P c
      let ψ₃ : MultiSpanIso (H₁.allocTree (.constr P c)).heap (H₂.allocTree (.constr P c)).heap
          ((RTy.ofNorm (.mu P), (H₁.allocTree (.constr P c)).root,
            (H₂.allocTree (.constr P c)).root) :: items) :=
        (ψ₂.sublist (items₁ := (.normMu P, r₁.heap.len, r₂.heap.len) :: items)
          (fun p hp ↦ by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))).retype
          hH₁.symm hH₂.symm (by rw [hr₁, hr₂]; rfl)
      refine ⟨ψ₃, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
      · have hu1 : u < r₁.heap.len := Nat.lt_of_lt_of_le hu r₁.prefix_le.len_le
        have hstep := ψ₁.push_constr_toFun_of_lt hty₁ hty₂ hlt₁ List.mem_cons_self hu1
        dsimp only [ψ₃, ψ₂]
        rw [MultiSpanIso.retype_toFun, MultiSpanIso.sublist_toFun, hstep]; exact h1 u hu
      · have hv1 : v < r₂.heap.len := Nat.lt_of_lt_of_le hv r₂.prefix_le.len_le
        have hstep := ψ₁.push_constr_invFun_of_lt hty₁ hty₂ hlt₁ List.mem_cons_self hv1
        dsimp only [ψ₃, ψ₂]
        rw [MultiSpanIso.retype_invFun, MultiSpanIso.sublist_invFun, hstep]; exact h2 v hv

/-! ### Patching Witness Structure -/

/-- Packaged 5-invariant `MultiSpanIso` extension for a single evaluation step
`(H₁, H₂) ↦ (H₁', H₂')` adding item `(γ, r₁, r₂)`. -/
structure PatchWitness (H₁ H₁' H₂ H₂' : Heap) (items : List (RTy × ℕ × ℕ))
    (γ : RTy) (r₁ r₂ : ℕ) (φ : MultiSpanIso H₁ H₂ items) : Prop where
  /-- Existence of an extended simultaneous multi-span isomorphism. -/
  iso_exists : ∃ ψ : MultiSpanIso H₁' H₂' ((γ, r₁, r₂) :: items),
    (∀ u < H₁.len, ψ.toFun u = φ.toFun u) ∧
    (∀ v < H₂.len, ψ.invFun v = φ.invFun v)
  /-- Every pre-existing vertex in `♯_γ(r₁)` already belongs to `items`' normal spans in `H₁`. -/
  fresh₁ : ∀ u ∈ (H₁'.normSpanGraph γ r₁).verts, u < H₁.len →
    u ∈ multiSpanVerts H₁ (items.map fun p ↦ (p.1, p.2.1))
  /-- Every pre-existing vertex in `♯_γ(r₂)` already belongs to `items`' normal spans in `H₂`. -/
  fresh₂ : ∀ v ∈ (H₂'.normSpanGraph γ r₂).verts, v < H₂.len →
    v ∈ multiSpanVerts H₂ (items.map fun p ↦ (p.1, p.2.2))

/-- A safe result type always admits a trivial `PatchWitness` across any prefix extension. -/
theorem patchWitness_of_isSafe {H₁ H₁' H₂ H₂' : Heap} {items : List (RTy × ℕ × ℕ)}
    {γ : RTy} {r₁ r₂ : ℕ} (hs : γ.isSafe = true)
    (hp₁ : H₁.Prefix H₁') (hp₂ : H₂.Prefix H₂')
    (hlt : ∀ p ∈ items, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (φ : MultiSpanIso H₁ H₂ items) :
    PatchWitness H₁ H₁' H₂ H₂' items γ r₁ r₂ φ where
  iso_exists := ⟨(φ.mono hp₁ hp₂ hlt).cons_safe hs r₁ r₂,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  fresh₁ := fun u hu _ ↦ by
    rw [H₁'.normSpanGraph_of_isSafe hs r₁] at hu; simp at hu
  fresh₂ := fun v hv _ ↦ by
    rw [H₂'.normSpanGraph_of_isSafe hs r₂] at hv; simp at hv

/-! ### `applyPHeap` Patching -/

/-- `Heap.applyPHeap` depends on `memo` only on `polyIdChildren F u`. -/
theorem applyPHeap_memo_congr {H_src H : Heap} {F : PolyF} {γ : NormTy}
    {memo₁ memo₂ : ℕ → ℕ} {u : ℕ} (hu : u < H_src.len)
    (hagree : ∀ w ∈ H_src.polyIdChildren F u, memo₁ w = memo₂ w) :
    H_src.applyPHeap F γ memo₁ u H = H_src.applyPHeap F γ memo₂ u H := by
  induction F using PolyF.recOn' generalizing u H with
  | id =>
    have hw := hagree u (by simp)
    simp [Heap.applyPHeap_id, hw]
  | const _ => rfl
  | prod F₁ F₂ ih₁ ih₂ =>
    simp only [Heap.applyPHeap_prod, List.getElem?_eq_getElem hu]
    cases hnd : H_src.nodes[u]'hu with
    | pair _ _ c₁ c₂ =>
      dsimp only
      have hc₁ : c₁ < H_src.len :=
        Nat.lt_trans (H_src.acyclic u hu c₁ (by simp [hnd])) hu
      have hc₂ : c₂ < H_src.len :=
        Nat.lt_trans (H_src.acyclic u hu c₂ (by simp [hnd])) hu
      have h1 : ∀ w ∈ H_src.polyIdChildren F₁ c₁, memo₁ w = memo₂ w := fun w hw ↦
        hagree w (by rw [Heap.polyIdChildren_prod, List.getElem?_eq_getElem hu, hnd]
                     exact Finset.mem_union_left _ hw)
      have h2 : ∀ w ∈ H_src.polyIdChildren F₂ c₂, memo₁ w = memo₂ w := fun w hw ↦
        hagree w (by rw [Heap.polyIdChildren_prod, List.getElem?_eq_getElem hu, hnd]
                     exact Finset.mem_union_right _ hw)
      rw [ih₁ hc₁ h1]
      cases H_src.applyPHeap F₁ γ memo₂ c₁ H with
      | none => rfl
      | some p => dsimp only; rw [ih₂ hc₂ h2]
    | _ => rfl
  | sum F₁ F₂ ih₁ ih₂ =>
    simp only [Heap.applyPHeap_sum, List.getElem?_eq_getElem hu]
    cases hnd : H_src.nodes[u]'hu with
    | inj b _ _ c =>
      have hc : c < H_src.len :=
        Nat.lt_trans (H_src.acyclic u hu c (by simp [hnd])) hu
      cases b
      · have h2 : ∀ w ∈ H_src.polyIdChildren F₂ c, memo₁ w = memo₂ w := fun w hw ↦
          hagree w (by rw [Heap.polyIdChildren_sum, List.getElem?_eq_getElem hu, hnd]; exact hw)
        dsimp only; rw [ih₂ hc h2]
      · have h1 : ∀ w ∈ H_src.polyIdChildren F₁ c, memo₁ w = memo₂ w := fun w hw ↦
          hagree w (by rw [Heap.polyIdChildren_sum, List.getElem?_eq_getElem hu, hnd]; exact hw)
        dsimp only; rw [ih₁ hc h1]
    | _ => rfl

/-- Applying polynomial functor `F` in `H_src₁`/`H_src₂` on full-span isomorphic source vertices
and memo results extends `MultiSpanIso` with a `PatchWitness`. -/
theorem MultiSpanIso.applyPHeap_pair {H_src₁ H_src₂ H₁ H₂ H₁' H₂' : Heap}
    {P F : PolyF} {γ : NormTy} {memo₁ memo₂ : ℕ → ℕ} {u₁ u₂ r₁ r₂ : ℕ}
    {items : List (RTy × ℕ × ℕ)} (φ : MultiSpanIso H₁ H₂ items)
    (hsrc₁ : H_src₁.Prefix H₁) (hsrc₂ : H_src₂.Prefix H₂)
    (hu₁ : H_src₁.HasType u₁ (F.applyNorm (.mu P)))
    (hu₂ : H_src₂.HasType u₂ (F.applyNorm (.mu P)))
    (hmem_u : (RTy.ofNorm (F.applyNorm (.mu P)), u₁, u₂) ∈ items)
    (hmem_m : ∀ w ∈ H_src₁.polyIdChildren F u₁,
      (RTy.ofNorm γ, memo₁ w, memo₂ (φ.toFun w)) ∈ items)
    (hlt : ∀ p ∈ items, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (hmemo₁ : ∀ w ∈ H_src₁.polyIdChildren F u₁, H₁.HasType (memo₁ w) γ)
    (hmemo₂ : ∀ w ∈ H_src₂.polyIdChildren F u₂, H₂.HasType (memo₂ w) γ)
    (happ₁ : H_src₁.applyPHeap F γ memo₁ u₁ H₁ = some (H₁', r₁))
    (happ₂ : H_src₂.applyPHeap F γ memo₂ u₂ H₂ = some (H₂', r₂)) :
    PatchWitness H₁ H₁' H₂ H₂' items (RTy.ofNorm (F.applyNorm γ)) r₁ r₂ φ := by
  induction F using PolyF.recOn' generalizing H₁ H₂ H₁' H₂' u₁ u₂ r₁ r₂ items with
  | id =>
    have hfu : φ.toFun u₁ = u₂ := by
      have hrt := (φ.item_iso _ hmem_u).2.2.1
      dsimp only at hrt
      rw [H₁.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _),
        H₂.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)] at hrt
      simp only [Heap.fullSpanGraph_root, Nat.lt_of_lt_of_le hu₁.lt_len hsrc₁.len_le,
        Nat.lt_of_lt_of_le hu₂.lt_len hsrc₂.len_le, ↓reduceIte, Option.map_some,
        Option.some.injEq] at hrt
      exact hrt
    have hmu : (RTy.ofNorm γ, memo₁ u₁, memo₂ u₂) ∈ items := by
      rw [← hfu]; exact hmem_m u₁ (by simp)
    rw [Heap.applyPHeap_id] at happ₁ happ₂
    split_ifs at happ₁ with h1
    split_ifs at happ₂ with h2
    injection happ₁ with e1; injection e1 with hH1 hr1; subst hH1; subst hr1
    injection happ₂ with e2; injection e2 with hH2 hr2; subst hH2; subst hr2
    refine ⟨⟨φ.sublist (fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hmu) id),
      fun u _ ↦ congrFun (MultiSpanIso.sublist_toFun _ φ) u,
      fun v _ ↦ congrFun (MultiSpanIso.sublist_invFun _ φ) v⟩,
      fun u hu _ ↦ mem_multiSpanVerts_iff.mpr ⟨_, List.mem_map.mpr ⟨_, hmu, rfl⟩, hu⟩,
      fun v hv _ ↦ mem_multiSpanVerts_iff.mpr ⟨_, List.mem_map.mpr ⟨_, hmu, rfl⟩, hv⟩⟩
  | const A =>
    rw [Heap.applyPHeap_const] at happ₁ happ₂
    split_ifs at happ₁ with h1
    split_ifs at happ₂ with h2
    injection happ₁ with e1; injection e1 with hH1 hr1; subst hH1; subst hr1
    injection happ₂ with e2; injection e2 with hH2 hr2; subst hH2; subst hr2
    refine ⟨⟨φ.sublist (fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hmem_u) id),
      fun u _ ↦ congrFun (MultiSpanIso.sublist_toFun _ φ) u,
      fun v _ ↦ congrFun (MultiSpanIso.sublist_invFun _ φ) v⟩,
      fun u hu _ ↦ mem_multiSpanVerts_iff.mpr ⟨_, List.mem_map.mpr ⟨_, hmem_u, rfl⟩, hu⟩,
      fun v hv _ ↦ mem_multiSpanVerts_iff.mpr ⟨_, List.mem_map.mpr ⟨_, hmem_u, rfl⟩, hv⟩⟩
  | prod F₁ F₂ ih₁ ih₂ =>
    have hl1 := hu₁.lt_len; have hl2 := hu₂.lt_len
    have hw1 := hu₁; rw [H_src₁.hasType_eq hl1] at hw1
    have hw2 := hu₂; rw [H_src₂.hasType_eq hl2] at hw2
    rw [Heap.applyPHeap_prod] at happ₁ happ₂
    rw [List.getElem?_eq_getElem hl1] at happ₁
    rw [List.getElem?_eq_getElem hl2] at happ₂
    cases hnd₁ : H_src₁.nodes[u₁]'hl1 with
    | pair t₁ t₂ c₁a c₁b =>
      cases hnd₂ : H_src₂.nodes[u₂]'hl2 with
      | pair t₁' t₂' c₂a c₂b =>
        rw [hnd₁] at hw1 happ₁; rw [hnd₂] at hw2 happ₂
        dsimp only at happ₁ happ₂
        simp only [PolyF.applyNorm_prod, NormTy.prod.injEq] at hw1 hw2
        obtain ⟨⟨rfl, rfl⟩, hc₁a, hc₁b⟩ := hw1
        obtain ⟨⟨rfl, rfl⟩, hc₂a, hc₂b⟩ := hw2
        cases ha₁ : H_src₁.applyPHeap F₁ γ memo₁ c₁a H₁ with
        | none => simp [ha₁] at happ₁
        | some p₁a =>
          rcases p₁a with ⟨H₁a, r₁a⟩
          rw [ha₁] at happ₁; dsimp only at happ₁
          cases hb₁ : H_src₁.applyPHeap F₂ γ memo₁ c₁b H₁a with
          | none => simp [hb₁] at happ₁
          | some p₁b =>
            rcases p₁b with ⟨H₁b, r₁b⟩
            rw [hb₁] at happ₁; dsimp only at happ₁
            split_ifs at happ₁ with h1a h1b
            injection happ₁ with e1; injection e1 with hH1 hr1; subst hH1; subst hr1
            cases ha₂ : H_src₂.applyPHeap F₁ γ memo₂ c₂a H₂ with
            | none => simp [ha₂] at happ₂
            | some p₂a =>
              rcases p₂a with ⟨H₂a, r₂a⟩
              rw [ha₂] at happ₂; dsimp only at happ₂
              cases hb₂ : H_src₂.applyPHeap F₂ γ memo₂ c₂b H₂a with
              | none => simp [hb₂] at happ₂
              | some p₂b =>
                rcases p₂b with ⟨H₂b, r₂b⟩
                rw [hb₂] at happ₂; dsimp only at happ₂
                split_ifs at happ₂ with h2a h2b
                injection happ₂ with e2; injection e2 with hH2 hr2; subst hH2; subst hr2
                have hnd₁' : H₁.nodes[u₁]? =
                    some (.pair (F₁.applyNorm (.mu P)) (F₂.applyNorm (.mu P)) c₁a c₁b) := by
                  rw [hsrc₁.getElem?_eq hl1, List.getElem?_eq_getElem hl1, hnd₁]
                have hnd₂' : H₂.nodes[u₂]? =
                    some (.pair (F₁.applyNorm (.mu P)) (F₂.applyNorm (.mu P)) c₂a c₂b) := by
                  rw [hsrc₂.getElem?_eq hl2, List.getElem?_eq_getElem hl2, hnd₂]
                have hu₁' : H₁.HasType u₁
                    (RTy.prod (RTy.ofNorm (F₁.applyNorm (.mu P)))
                      (RTy.ofNorm (F₂.applyNorm (.mu P)))).toNorm := by
                  simpa [RTy.toNorm_ofNorm] using hu₁.mono hsrc₁
                have hu₂' : H₂.HasType u₂
                    (RTy.prod (RTy.ofNorm (F₁.applyNorm (.mu P)))
                      (RTy.ofNorm (F₂.applyNorm (.mu P)))).toNorm := by
                  simpa [RTy.toNorm_ofNorm] using hu₂.mono hsrc₂
                have hmem_p : (.prod (RTy.ofNorm (F₁.applyNorm (.mu P)))
                    (RTy.ofNorm (F₂.applyNorm (.mu P))), u₁, u₂) ∈ items := by
                  simpa using hmem_u
                let φ₁ := φ.proj true hu₁' hu₂' hnd₁' hnd₂' hmem_p
                let φ₂ := φ₁.proj false hu₁' hu₂' hnd₁' hnd₂' (List.mem_cons_of_mem _ hmem_p)
                have hφ2_to : φ₂.toFun = φ.toFun :=
                  (MultiSpanIso.proj_toFun false _ _ _ _ _ φ₁).trans
                    (MultiSpanIso.proj_toFun true _ _ _ _ _ φ)
                have hφ2_inv : φ₂.invFun = φ.invFun :=
                  (MultiSpanIso.proj_invFun false _ _ _ _ _ φ₁).trans
                    (MultiSpanIso.proj_invFun true _ _ _ _ _ φ)
                set items₂ := (RTy.ofNorm (F₂.applyNorm (.mu P)), c₁b, c₂b) ::
                  (RTy.ofNorm (F₁.applyNorm (.mu P)), c₁a, c₂a) :: items
                have hlt₂ : ∀ p ∈ items₂, p.2.1 < H₁.len ∧ p.2.2 < H₂.len := by
                  intro p hp
                  rcases List.mem_cons.mp hp with rfl | hp
                  · exact ⟨Nat.lt_of_lt_of_le hc₁b.lt_len hsrc₁.len_le,
                      Nat.lt_of_lt_of_le hc₂b.lt_len hsrc₂.len_le⟩
                  · rcases List.mem_cons.mp hp with rfl | hp
                    · exact ⟨Nat.lt_of_lt_of_le hc₁a.lt_len hsrc₁.len_le,
                        Nat.lt_of_lt_of_le hc₂a.lt_len hsrc₂.len_le⟩
                    · exact hlt p hp
                have hch₁a : ∀ w ∈ H_src₁.polyIdChildren F₁ c₁a,
                    w ∈ H_src₁.polyIdChildren (.prod F₁ F₂) u₁ := fun w hw ↦ by
                  simp only [Heap.polyIdChildren_prod]; rw [List.getElem?_eq_getElem hl1, hnd₁]
                  exact Finset.mem_union_left _ hw
                have hch₁b : ∀ w ∈ H_src₁.polyIdChildren F₂ c₁b,
                    w ∈ H_src₁.polyIdChildren (.prod F₁ F₂) u₁ := fun w hw ↦ by
                  simp only [Heap.polyIdChildren_prod]; rw [List.getElem?_eq_getElem hl1, hnd₁]
                  exact Finset.mem_union_right _ hw
                have hch₂a : ∀ w ∈ H_src₂.polyIdChildren F₁ c₂a,
                    w ∈ H_src₂.polyIdChildren (.prod F₁ F₂) u₂ := fun w hw ↦ by
                  simp only [Heap.polyIdChildren_prod]; rw [List.getElem?_eq_getElem hl2, hnd₂]
                  exact Finset.mem_union_left _ hw
                have hch₂b : ∀ w ∈ H_src₂.polyIdChildren F₂ c₂b,
                    w ∈ H_src₂.polyIdChildren (.prod F₁ F₂) u₂ := fun w hw ↦ by
                  simp only [Heap.polyIdChildren_prod]; rw [List.getElem?_eq_getElem hl2, hnd₂]
                  exact Finset.mem_union_right _ hw
                have hwa := ih₁ φ₂ hsrc₁ hsrc₂ hc₁a hc₂a
                  (List.mem_cons_of_mem _ List.mem_cons_self)
                  (fun w hw ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (by rw [hφ2_to]; exact hmem_m w (hch₁a w hw))))
                  hlt₂ (fun w hw ↦ hmemo₁ w (hch₁a w hw)) (fun w hw ↦ hmemo₂ w (hch₂a w hw))
                  ha₁ ha₂
                obtain ⟨ψa, ha_to, ha_inv⟩ := hwa.iso_exists
                obtain ⟨hpa₁, hr₁a_lt⟩ := Heap.applyPHeap_prefix_only ha₁
                obtain ⟨hpa₂, hr₂a_lt⟩ := Heap.applyPHeap_prefix_only ha₂
                have hsrc₁a : H_src₁.Prefix H₁a := Heap.prefix_trans hsrc₁ hpa₁
                have hsrc₂a : H_src₂.Prefix H₂a := Heap.prefix_trans hsrc₂ hpa₂
                have hr₁a_ty : H₁a.HasType r₁a (F₁.applyNorm γ) := by
                  obtain ⟨H', r', ha', _, hty', _, _⟩ :=
                    Heap.applyPHeap_spec hsrc₁ hc₁a (fun w hw ↦ hmemo₁ w (hch₁a w hw))
                  rw [ha₁, Option.some.injEq] at ha'
                  injection ha' with h1' h2'; subst h1'; subst h2'; exact hty'
                have hr₂a_ty : H₂a.HasType r₂a (F₁.applyNorm γ) := by
                  obtain ⟨H', r', ha', _, hty', _, _⟩ :=
                    Heap.applyPHeap_spec hsrc₂ hc₂a (fun w hw ↦ hmemo₂ w (hch₂a w hw))
                  rw [ha₂, Option.some.injEq] at ha'
                  injection ha' with h1' h2'; subst h1'; subst h2'; exact hty'
                set items_a := (RTy.ofNorm (F₁.applyNorm γ), r₁a, r₂a) :: items₂
                have hlta : ∀ p ∈ items_a, p.2.1 < H₁a.len ∧ p.2.2 < H₂a.len := by
                  intro p hp
                  rcases List.mem_cons.mp hp with rfl | hp
                  · exact ⟨hr₁a_lt, hr₂a_lt⟩
                  · exact ⟨Nat.lt_of_lt_of_le (hlt₂ p hp).1 hpa₁.len_le,
                      Nat.lt_of_lt_of_le (hlt₂ p hp).2 hpa₂.len_le⟩
                have hwb := ih₂ ψa hsrc₁a hsrc₂a hc₁b hc₂b
                  (List.mem_cons_of_mem _ List.mem_cons_self)
                  (fun w hw ↦ by
                    have hw_lt : w < H₁.len := Nat.lt_of_lt_of_le
                      (H_src₁.reach_lt_len hc₁b.lt_len
                        (H_src₁.polyIdChildren_subset_reach F₂ hc₁b.lt_len hw)) hsrc₁.len_le
                    rw [ha_to w hw_lt, hφ2_to]
                    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (hmem_m w (hch₁b w hw)))))
                  hlta (fun w hw ↦ (hmemo₁ w (hch₁b w hw)).mono hpa₁)
                  (fun w hw ↦ (hmemo₂ w (hch₂b w hw)).mono hpa₂) hb₁ hb₂
                obtain ⟨ψb, hb_to, hb_inv⟩ := hwb.iso_exists
                obtain ⟨hpb₁, hr₁b_lt⟩ := Heap.applyPHeap_prefix_only hb₁
                obtain ⟨hpb₂, hr₂b_lt⟩ := Heap.applyPHeap_prefix_only hb₂
                have hr₁b_ty : H₁b.HasType r₁b (F₂.applyNorm γ) := by
                  obtain ⟨H', r', hb', _, hty', _, _⟩ := Heap.applyPHeap_spec hsrc₁a hc₁b
                    (fun w hw ↦ (hmemo₁ w (hch₁b w hw)).mono hpa₁)
                  rw [hb₁, Option.some.injEq] at hb'
                  injection hb' with h1' h2'; subst h1'; subst h2'; exact hty'
                have hr₂b_ty : H₂b.HasType r₂b (F₂.applyNorm γ) := by
                  obtain ⟨H', r', hb', _, hty', _, _⟩ := Heap.applyPHeap_spec hsrc₂a hc₂b
                    (fun w hw ↦ (hmemo₂ w (hch₂b w hw)).mono hpa₂)
                  rw [hb₂, Option.some.injEq] at hb'
                  injection hb' with h1' h2'; subst h1'; subst h2'; exact hty'
                have hr₁a_ty' : H₁b.HasType r₁a (RTy.ofNorm (F₁.applyNorm γ)).toNorm := by
                  rw [RTy.toNorm_ofNorm]; exact hr₁a_ty.mono hpb₁
                have hr₂a_ty' : H₂b.HasType r₂a (RTy.ofNorm (F₁.applyNorm γ)).toNorm := by
                  rw [RTy.toNorm_ofNorm]; exact hr₂a_ty.mono hpb₂
                have hr₁b_ty' : H₁b.HasType r₁b (RTy.ofNorm (F₂.applyNorm γ)).toNorm := by
                  rw [RTy.toNorm_ofNorm]; exact hr₁b_ty
                have hr₂b_ty' : H₂b.HasType r₂b (RTy.ofNorm (F₂.applyNorm γ)).toNorm := by
                  rw [RTy.toNorm_ofNorm]; exact hr₂b_ty
                set items_b := (RTy.ofNorm (F₂.applyNorm γ), r₁b, r₂b) :: items_a
                have hltb : ∀ p ∈ items_b, p.2.1 < H₁b.len ∧ p.2.2 < H₂b.len := by
                  intro p hp
                  rcases List.mem_cons.mp hp with rfl | hp
                  · exact ⟨hr₁b_lt, hr₂b_lt⟩
                  · exact ⟨Nat.lt_of_lt_of_le (hlta p hp).1 hpb₁.len_le,
                      Nat.lt_of_lt_of_le (hlta p hp).2 hpb₂.len_le⟩
                let ψc := ψb.push_pair hr₁a_ty' hr₁b_ty' hr₂a_ty' hr₂b_ty' hltb
                  (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                let ψc_sub : MultiSpanIso
                    (H₁b.push (.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁a r₁b)
                      (children_pair_lt h1a h1b))
                    (H₂b.push (.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₂a r₂b)
                      (children_pair_lt h2a h2b))
                    ((RTy.ofNorm ((PolyF.prod F₁ F₂).applyNorm γ), H₁b.len, H₂b.len) :: items) :=
                  (ψc.sublist (items₁ := (.prod (RTy.ofNorm (F₁.applyNorm γ))
                      (RTy.ofNorm (F₂.applyNorm γ)), H₁b.len, H₂b.len) :: items) (fun p hp ↦ by
                    rcases List.mem_cons.mp hp with rfl | hp
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ hp)))))).retype
                    (by simp [RTy.toNorm_ofNorm])
                    (by simp [RTy.toNorm_ofNorm])
                    (by simp)
                have hitems2_s1 : ∀ u ∈ multiSpanVerts H₁ (items₂.map fun p ↦ (p.1, p.2.1)),
                    u ∈ multiSpanVerts H₁ (items.map fun p ↦ (p.1, p.2.1)) := by
                  intro u hu
                  rw [mem_multiSpanVerts_iff] at hu ⊢
                  obtain ⟨q, hq, hqu⟩ := hu
                  simp only [items₂, List.map_cons, List.mem_cons] at hq
                  rcases hq with rfl | rfl | hq
                  · have hsub := H₁.normSpanGraph_prod_subgraph_right
                      (γ₁ := RTy.ofNorm (F₁.applyNorm (.mu P)))
                      (γ₂ := RTy.ofNorm (F₂.applyNorm (.mu P)))
                      (Nat.lt_of_lt_of_le hl1 hsrc₁.len_le)
                      (by rw [hsrc₁.getElem_eq hl1, hnd₁])
                    exact ⟨_, List.mem_map.mpr ⟨_, hmem_p, rfl⟩, hsub.1 hqu⟩
                  · have hsub := H₁.normSpanGraph_prod_subgraph_left
                      (γ₁ := RTy.ofNorm (F₁.applyNorm (.mu P)))
                      (γ₂ := RTy.ofNorm (F₂.applyNorm (.mu P)))
                      (Nat.lt_of_lt_of_le hl1 hsrc₁.len_le)
                      (by rw [hsrc₁.getElem_eq hl1, hnd₁])
                    exact ⟨_, List.mem_map.mpr ⟨_, hmem_p, rfl⟩, hsub.1 hqu⟩
                  · exact ⟨q, hq, hqu⟩
                have hitems2_s2 : ∀ v ∈ multiSpanVerts H₂ (items₂.map fun p ↦ (p.1, p.2.2)),
                    v ∈ multiSpanVerts H₂ (items.map fun p ↦ (p.1, p.2.2)) := by
                  intro v hv
                  rw [mem_multiSpanVerts_iff] at hv ⊢
                  obtain ⟨q, hq, hqv⟩ := hv
                  simp only [items₂, List.map_cons, List.mem_cons] at hq
                  rcases hq with rfl | rfl | hq
                  · have hsub := H₂.normSpanGraph_prod_subgraph_right
                      (γ₁ := RTy.ofNorm (F₁.applyNorm (.mu P)))
                      (γ₂ := RTy.ofNorm (F₂.applyNorm (.mu P)))
                      (Nat.lt_of_lt_of_le hl2 hsrc₂.len_le)
                      (by rw [hsrc₂.getElem_eq hl2, hnd₂])
                    exact ⟨_, List.mem_map.mpr ⟨_, hmem_p, rfl⟩, hsub.1 hqv⟩
                  · have hsub := H₂.normSpanGraph_prod_subgraph_left
                      (γ₁ := RTy.ofNorm (F₁.applyNorm (.mu P)))
                      (γ₂ := RTy.ofNorm (F₂.applyNorm (.mu P)))
                      (Nat.lt_of_lt_of_le hl2 hsrc₂.len_le)
                      (by rw [hsrc₂.getElem_eq hl2, hnd₂])
                    exact ⟨_, List.mem_map.mpr ⟨_, hmem_p, rfl⟩, hsub.1 hqv⟩
                  · exact ⟨q, hq, hqv⟩
                refine ⟨⟨ψc_sub, ?_, ?_⟩, ?_, ?_⟩
                · intro u hu
                  have hua : u < H₁a.len := Nat.lt_of_lt_of_le hu hpa₁.len_le
                  have hub : u < H₁b.len := Nat.lt_of_lt_of_le hua hpb₁.len_le
                  have hstep := ψb.push_pair_toFun_of_lt hr₁a_ty' hr₁b_ty' hr₂a_ty' hr₂b_ty' hltb
                    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hub
                  dsimp only [ψc_sub, ψc]
                  rw [MultiSpanIso.retype_toFun, MultiSpanIso.sublist_toFun, hstep,
                    hb_to u hua, ha_to u hu, hφ2_to]
                · intro v hv
                  have hva : v < H₂a.len := Nat.lt_of_lt_of_le hv hpa₂.len_le
                  have hvb : v < H₂b.len := Nat.lt_of_lt_of_le hva hpb₂.len_le
                  have hstep := ψb.push_pair_invFun_of_lt hr₁a_ty' hr₁b_ty' hr₂a_ty' hr₂b_ty' hltb
                    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hvb
                  dsimp only [ψc_sub, ψc]
                  rw [MultiSpanIso.retype_invFun, MultiSpanIso.sublist_invFun, hstep,
                    hb_inv v hva, ha_inv v hv, hφ2_inv]
                · intro u hu hu1
                  rw [Heap.normSpanGraph_of_isNormal _ (RTy.isNormal_ofNorm _)] at hu
                  simp only [Heap.fullSpanGraph_verts] at hu
                  rw [Heap.reach_eq (Heap.lt_len_push _ _ _), Heap.getElem_push_self] at hu
                  simp only [Finset.mem_insert, Finset.mem_union] at hu
                  have hne : u ≠ H₁b.len := by
                    have := hpa₁.len_le; have := hpb₁.len_le; omega
                  rcases hu with rfl | h1 | h2
                  · exact absurd rfl hne
                  · rw [H₁b.reach_prefix_eq (H₁b.prefix_push _ _) h1a,
                      H₁a.reach_prefix_eq hpb₁ hr₁a_lt] at h1
                    have h1' : u ∈ (H₁a.normSpanGraph (RTy.ofNorm (F₁.applyNorm γ)) r₁a).verts := by
                      rw [H₁a.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h1
                    exact hitems2_s1 u (hwa.fresh₁ u h1' hu1)
                  · rw [H₁b.reach_prefix_eq (H₁b.prefix_push _ _) h1b] at h2
                    have h2' : u ∈ (H₁b.normSpanGraph (RTy.ofNorm (F₂.applyNorm γ)) r₁b).verts := by
                      rw [H₁b.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h2
                    have hm := hwb.fresh₁ u h2' (Nat.lt_of_lt_of_le hu1 hpa₁.len_le)
                    rw [mem_multiSpanVerts_iff] at hm; obtain ⟨q, hq, hqu⟩ := hm
                    rw [List.map_cons, List.mem_cons] at hq
                    rcases hq with rfl | hq
                    · exact hitems2_s1 u (hwa.fresh₁ u hqu hu1)
                    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
                      rw [(H₁.normSpanGraph_prefix_eq hpa₁ p.1 (hlt₂ p hp).1).1] at hqu
                      exact hitems2_s1 u (mem_multiSpanVerts_iff.mpr
                        ⟨(p.1, p.2.1), List.mem_map.mpr ⟨p, hp, rfl⟩, hqu⟩)
                · intro v hv hv2
                  rw [Heap.normSpanGraph_of_isNormal _ (RTy.isNormal_ofNorm _)] at hv
                  simp only [Heap.fullSpanGraph_verts] at hv
                  rw [Heap.reach_eq (Heap.lt_len_push _ _ _), Heap.getElem_push_self] at hv
                  simp only [Finset.mem_insert, Finset.mem_union] at hv
                  have hne : v ≠ H₂b.len := by
                    have := hpa₂.len_le; have := hpb₂.len_le; omega
                  rcases hv with rfl | h1 | h2
                  · exact absurd rfl hne
                  · rw [H₂b.reach_prefix_eq (H₂b.prefix_push _ _) h2a,
                      H₂a.reach_prefix_eq hpb₂ hr₂a_lt] at h1
                    have h1' : v ∈ (H₂a.normSpanGraph (RTy.ofNorm (F₁.applyNorm γ)) r₂a).verts := by
                      rw [H₂a.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h1
                    exact hitems2_s2 v (hwa.fresh₂ v h1' hv2)
                  · rw [H₂b.reach_prefix_eq (H₂b.prefix_push _ _) h2b] at h2
                    have h2' : v ∈ (H₂b.normSpanGraph (RTy.ofNorm (F₂.applyNorm γ)) r₂b).verts := by
                      rw [H₂b.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h2
                    have hm := hwb.fresh₂ v h2' (Nat.lt_of_lt_of_le hv2 hpa₂.len_le)
                    rw [mem_multiSpanVerts_iff] at hm; obtain ⟨q, hq, hqv⟩ := hm
                    rw [List.map_cons, List.mem_cons] at hq
                    rcases hq with rfl | hq
                    · exact hitems2_s2 v (hwa.fresh₂ v hqv hv2)
                    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
                      rw [(H₂.normSpanGraph_prefix_eq hpa₂ p.1 (hlt₂ p hp).2).1] at hqv
                      exact hitems2_s2 v (mem_multiSpanVerts_iff.mpr
                        ⟨(p.1, p.2.2), List.mem_map.mpr ⟨p, hp, rfl⟩, hqv⟩)
      | unit | inj _ _ _ _ | constr _ _ => rw [hnd₂] at hw2; simp at hw2
    | unit | inj _ _ _ _ | constr _ _ => rw [hnd₁] at hw1; simp at hw1
  | sum F₁ F₂ ih₁ ih₂ =>
    have hl1 := hu₁.lt_len; have hl2 := hu₂.lt_len
    have hw1 := hu₁; rw [H_src₁.hasType_eq hl1] at hw1
    have hw2 := hu₂; rw [H_src₂.hasType_eq hl2] at hw2
    rw [Heap.applyPHeap_sum] at happ₁ happ₂
    rw [List.getElem?_eq_getElem hl1] at happ₁
    rw [List.getElem?_eq_getElem hl2] at happ₂
    cases hnd₁ : H_src₁.nodes[u₁]'hl1 with
    | inj b₁ t₁ t₂ c₁ =>
      cases hnd₂ : H_src₂.nodes[u₂]'hl2 with
      | inj b₂ t₁' t₂' c₂ =>
        rw [hnd₁] at hw1 happ₁; rw [hnd₂] at hw2 happ₂
        simp only [PolyF.applyNorm_sum, NormTy.sum.injEq] at hw1 hw2
        obtain ⟨⟨rfl, rfl⟩, hc₁⟩ := hw1
        obtain ⟨⟨rfl, rfl⟩, hc₂⟩ := hw2
        have hnd₁' : H₁.nodes[u₁]? =
            some (.inj b₁ (F₁.applyNorm (.mu P)) (F₂.applyNorm (.mu P)) c₁) := by
          rw [hsrc₁.getElem?_eq hl1, List.getElem?_eq_getElem hl1, hnd₁]
        have hnd₂' : H₂.nodes[u₂]? =
            some (.inj b₂ (F₁.applyNorm (.mu P)) (F₂.applyNorm (.mu P)) c₂) := by
          rw [hsrc₂.getElem?_eq hl2, List.getElem?_eq_getElem hl2, hnd₂]
        have hu₁' : H₁.HasType u₁
            (RTy.sum (RTy.ofNorm (F₁.applyNorm (.mu P)))
              (RTy.ofNorm (F₂.applyNorm (.mu P)))).toNorm := by
          simpa [RTy.toNorm_ofNorm] using hu₁.mono hsrc₁
        have hu₂' : H₂.HasType u₂
            (RTy.sum (RTy.ofNorm (F₁.applyNorm (.mu P)))
              (RTy.ofNorm (F₂.applyNorm (.mu P)))).toNorm := by
          simpa [RTy.toNorm_ofNorm] using hu₂.mono hsrc₂
        have hmem_s : (.sum (RTy.ofNorm (F₁.applyNorm (.mu P)))
            (RTy.ofNorm (F₂.applyNorm (.mu P))), u₁, u₂) ∈ items := by
          simpa using hmem_u
        have hns : (RTy.sum (RTy.ofNorm (F₁.applyNorm (.mu P)))
            (RTy.ofNorm (F₂.applyNorm (.mu P)))).isNormal = true := by
          simp only [RTy.isNormal_sum, RTy.isNormal_ofNorm, Bool.and_self]
        obtain ⟨hb_eq, φ₁, hφ1_to, hφ1_inv⟩ :=
          φ.case_branch hns hu₁' hu₂' hnd₁' hnd₂' hmem_s
        subst hb_eq
        have hitems1_s1 : ∀ u ∈ multiSpanVerts H₁
            ((((if b₁ then RTy.ofNorm (F₁.applyNorm (.mu P))
                else RTy.ofNorm (F₂.applyNorm (.mu P))), c₁, c₂) :: items).map
              fun p ↦ (p.1, p.2.1)),
            u ∈ multiSpanVerts H₁ (items.map fun p ↦ (p.1, p.2.1)) := by
          intro u hu; rw [mem_multiSpanVerts_iff] at hu ⊢; obtain ⟨q, hq, hqu⟩ := hu
          simp only [List.map_cons, List.mem_cons] at hq
          rcases hq with rfl | hq
          · have hsub := H₁.normSpanGraph_sum_subgraph
              (γ₁ := RTy.ofNorm (F₁.applyNorm (.mu P)))
              (γ₂ := RTy.ofNorm (F₂.applyNorm (.mu P)))
              (Nat.lt_of_lt_of_le hl1 hsrc₁.len_le) (by rw [hsrc₁.getElem_eq hl1, hnd₁])
            exact ⟨_, List.mem_map.mpr ⟨_, hmem_s, rfl⟩, hsub.1 hqu⟩
          · exact ⟨q, hq, hqu⟩
        have hitems1_s2 : ∀ v ∈ multiSpanVerts H₂
            ((((if b₁ then RTy.ofNorm (F₁.applyNorm (.mu P))
                else RTy.ofNorm (F₂.applyNorm (.mu P))), c₁, c₂) :: items).map
              fun p ↦ (p.1, p.2.2)),
            v ∈ multiSpanVerts H₂ (items.map fun p ↦ (p.1, p.2.2)) := by
          intro v hv; rw [mem_multiSpanVerts_iff] at hv ⊢; obtain ⟨q, hq, hqv⟩ := hv
          simp only [List.map_cons, List.mem_cons] at hq
          rcases hq with rfl | hq
          · have hsub := H₂.normSpanGraph_sum_subgraph
              (γ₁ := RTy.ofNorm (F₁.applyNorm (.mu P)))
              (γ₂ := RTy.ofNorm (F₂.applyNorm (.mu P)))
              (Nat.lt_of_lt_of_le hl2 hsrc₂.len_le) (by rw [hsrc₂.getElem_eq hl2, hnd₂])
            exact ⟨_, List.mem_map.mpr ⟨_, hmem_s, rfl⟩, hsub.1 hqv⟩
          · exact ⟨q, hq, hqv⟩
        cases b₁ with
        | true =>
          dsimp only at happ₁ happ₂ hc₁ hc₂ φ₁ hφ1_to hφ1_inv hitems1_s1 hitems1_s2
          cases ha₁ : H_src₁.applyPHeap F₁ γ memo₁ c₁ H₁ with
          | none => simp [ha₁] at happ₁
          | some p₁ =>
            rcases p₁ with ⟨H₁a, r₁a⟩
            rw [ha₁] at happ₁; dsimp only at happ₁
            split_ifs at happ₁ with h1a
            injection happ₁ with e1; injection e1 with hH1 hr1; subst hH1; subst hr1
            cases ha₂ : H_src₂.applyPHeap F₁ γ memo₂ c₂ H₂ with
            | none => simp [ha₂] at happ₂
            | some p₂ =>
              rcases p₂ with ⟨H₂a, r₂a⟩
              rw [ha₂] at happ₂; dsimp only at happ₂
              split_ifs at happ₂ with h2a
              injection happ₂ with e2; injection e2 with hH2 hr2; subst hH2; subst hr2
              have hch₁ : ∀ w ∈ H_src₁.polyIdChildren F₁ c₁,
                  w ∈ H_src₁.polyIdChildren (.sum F₁ F₂) u₁ := fun w hw ↦ by
                simp only [
                  Heap.polyIdChildren_sum]; rw [List.getElem?_eq_getElem hl1, hnd₁]; exact hw
              have hch₂ : ∀ w ∈ H_src₂.polyIdChildren F₁ c₂,
                  w ∈ H_src₂.polyIdChildren (.sum F₁ F₂) u₂ := fun w hw ↦ by
                simp only [
                  Heap.polyIdChildren_sum]; rw [List.getElem?_eq_getElem hl2, hnd₂]; exact hw
              have hlt₁ : ∀ p ∈ (RTy.ofNorm (F₁.applyNorm (.mu P)), c₁, c₂) :: items,
                  p.2.1 < H₁.len ∧ p.2.2 < H₂.len := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp
                · exact ⟨Nat.lt_of_lt_of_le hc₁.lt_len hsrc₁.len_le,
                    Nat.lt_of_lt_of_le hc₂.lt_len hsrc₂.len_le⟩
                · exact hlt p hp
              have hwa := ih₁ φ₁ hsrc₁ hsrc₂ hc₁ hc₂ List.mem_cons_self
                (fun w hw ↦ List.mem_cons_of_mem _ (by rw [hφ1_to]; exact hmem_m w (hch₁ w hw)))
                hlt₁ (fun w hw ↦ hmemo₁ w (hch₁ w hw)) (fun w hw ↦ hmemo₂ w (hch₂ w hw))
                ha₁ ha₂
              obtain ⟨ψa, ha_to, ha_inv⟩ := hwa.iso_exists
              obtain ⟨hpa₁, hr₁a_lt⟩ := Heap.applyPHeap_prefix_only ha₁
              obtain ⟨hpa₂, hr₂a_lt⟩ := Heap.applyPHeap_prefix_only ha₂
              have hr₁a_ty : H₁a.HasType r₁a (F₁.applyNorm γ) := by
                obtain ⟨H', r', ha', _, hty', _, _⟩ :=
                  Heap.applyPHeap_spec hsrc₁ hc₁ (fun w hw ↦ hmemo₁ w (hch₁ w hw))
                rw [ha₁, Option.some.injEq] at ha'
                injection ha' with h1' h2'; subst h1'; subst h2'; exact hty'
              have hr₂a_ty : H₂a.HasType r₂a (F₁.applyNorm γ) := by
                obtain ⟨H', r', ha', _, hty', _, _⟩ :=
                  Heap.applyPHeap_spec hsrc₂ hc₂ (fun w hw ↦ hmemo₂ w (hch₂ w hw))
                rw [ha₂, Option.some.injEq] at ha'
                injection ha' with h1' h2'; subst h1'; subst h2'; exact hty'
              have hr₁a_ty' : H₁a.HasType r₁a
                  (if true then RTy.ofNorm (F₁.applyNorm γ)
                    else RTy.ofNorm (F₂.applyNorm γ)).toNorm := by
                simpa [RTy.toNorm_ofNorm] using hr₁a_ty
              have hr₂a_ty' : H₂a.HasType r₂a
                  (if true then RTy.ofNorm (F₁.applyNorm γ)
                    else RTy.ofNorm (F₂.applyNorm γ)).toNorm := by
                simpa [RTy.toNorm_ofNorm] using hr₂a_ty
              have hlta : ∀ p ∈ (RTy.ofNorm (F₁.applyNorm γ), r₁a, r₂a) ::
                  (RTy.ofNorm (F₁.applyNorm (.mu P)), c₁, c₂) :: items,
                  p.2.1 < H₁a.len ∧ p.2.2 < H₂a.len := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp
                · exact ⟨hr₁a_lt, hr₂a_lt⟩
                · exact ⟨Nat.lt_of_lt_of_le (hlt₁ p hp).1 hpa₁.len_le,
                    Nat.lt_of_lt_of_le (hlt₁ p hp).2 hpa₂.len_le⟩
              let ψb := ψa.push_inj (b := true) (γ₁ := RTy.ofNorm (F₁.applyNorm γ))
                (γ₂ := RTy.ofNorm (F₂.applyNorm γ)) hr₁a_ty' hr₂a_ty' hlta List.mem_cons_self
              let ψb_sub : MultiSpanIso
                  (H₁a.push (.inj true (F₁.applyNorm γ) (F₂.applyNorm γ) r₁a)
                    (children_inj_lt h1a))
                  (H₂a.push (.inj true (F₁.applyNorm γ) (F₂.applyNorm γ) r₂a)
                    (children_inj_lt h2a))
                  ((RTy.ofNorm ((PolyF.sum F₁ F₂).applyNorm γ), H₁a.len, H₂a.len) :: items) :=
                (ψb.sublist (items₁ := (.sum (RTy.ofNorm (F₁.applyNorm γ))
                    (RTy.ofNorm (F₂.applyNorm γ)), H₁a.len, H₂a.len) :: items) (fun p hp ↦ by
                  rcases List.mem_cons.mp hp with rfl | hp
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ hp)))).retype
                  (by simp [RTy.toNorm_ofNorm])
                  (by simp [RTy.toNorm_ofNorm])
                  (by simp)
              refine ⟨⟨ψb_sub, ?_, ?_⟩, ?_, ?_⟩
              · intro u hu
                have hua : u < H₁a.len := Nat.lt_of_lt_of_le hu hpa₁.len_le
                have hstep := ψa.push_inj_toFun_of_lt (b := true)
                  (γ₁ := RTy.ofNorm (F₁.applyNorm γ)) (γ₂ := RTy.ofNorm (F₂.applyNorm γ))
                  hr₁a_ty' hr₂a_ty' hlta List.mem_cons_self hua
                dsimp only [ψb_sub, ψb]
                rw [MultiSpanIso.retype_toFun, MultiSpanIso.sublist_toFun, hstep,
                  ha_to u hu, hφ1_to]
              · intro v hv
                have hva : v < H₂a.len := Nat.lt_of_lt_of_le hv hpa₂.len_le
                have hstep := ψa.push_inj_invFun_of_lt (b := true)
                  (γ₁ := RTy.ofNorm (F₁.applyNorm γ)) (γ₂ := RTy.ofNorm (F₂.applyNorm γ))
                  hr₁a_ty' hr₂a_ty' hlta List.mem_cons_self hva
                dsimp only [ψb_sub, ψb]
                rw [MultiSpanIso.retype_invFun, MultiSpanIso.sublist_invFun, hstep,
                  ha_inv v hv, hφ1_inv]
              · intro u hu hu1
                rw [Heap.normSpanGraph_of_isNormal _ (RTy.isNormal_ofNorm _)] at hu
                simp only [Heap.fullSpanGraph_verts] at hu
                rw [Heap.reach_eq (Heap.lt_len_push _ _ _), Heap.getElem_push_self] at hu
                simp only [Finset.mem_insert] at hu
                have hne : u ≠ H₁a.len := by have := hpa₁.len_le; omega
                rcases hu with rfl | h1
                · exact absurd rfl hne
                · rw [H₁a.reach_prefix_eq (H₁a.prefix_push _ _) h1a] at h1
                  have h1' : u ∈ (H₁a.normSpanGraph (RTy.ofNorm (F₁.applyNorm γ)) r₁a).verts := by
                    rw [H₁a.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h1
                  exact hitems1_s1 u (hwa.fresh₁ u h1' hu1)
              · intro v hv hv2
                rw [Heap.normSpanGraph_of_isNormal _ (RTy.isNormal_ofNorm _)] at hv
                simp only [Heap.fullSpanGraph_verts] at hv
                rw [Heap.reach_eq (Heap.lt_len_push _ _ _), Heap.getElem_push_self] at hv
                simp only [Finset.mem_insert] at hv
                have hne : v ≠ H₂a.len := by have := hpa₂.len_le; omega
                rcases hv with rfl | h1
                · exact absurd rfl hne
                · rw [H₂a.reach_prefix_eq (H₂a.prefix_push _ _) h2a] at h1
                  have h1' : v ∈ (H₂a.normSpanGraph (RTy.ofNorm (F₁.applyNorm γ)) r₂a).verts := by
                    rw [H₂a.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h1
                  exact hitems1_s2 v (hwa.fresh₂ v h1' hv2)
        | false =>
          dsimp only at happ₁ happ₂ hc₁ hc₂ φ₁ hφ1_to hφ1_inv hitems1_s1 hitems1_s2
          cases ha₁ : H_src₁.applyPHeap F₂ γ memo₁ c₁ H₁ with
          | none => simp [ha₁] at happ₁
          | some p₁ =>
            rcases p₁ with ⟨H₁a, r₁a⟩
            rw [ha₁] at happ₁; dsimp only at happ₁
            split_ifs at happ₁ with h1a
            injection happ₁ with e1; injection e1 with hH1 hr1; subst hH1; subst hr1
            cases ha₂ : H_src₂.applyPHeap F₂ γ memo₂ c₂ H₂ with
            | none => simp [ha₂] at happ₂
            | some p₂ =>
              rcases p₂ with ⟨H₂a, r₂a⟩
              rw [ha₂] at happ₂; dsimp only at happ₂
              split_ifs at happ₂ with h2a
              injection happ₂ with e2; injection e2 with hH2 hr2; subst hH2; subst hr2
              have hch₁ : ∀ w ∈ H_src₁.polyIdChildren F₂ c₁,
                  w ∈ H_src₁.polyIdChildren (.sum F₁ F₂) u₁ := fun w hw ↦ by
                simp only [
                  Heap.polyIdChildren_sum]; rw [List.getElem?_eq_getElem hl1, hnd₁]; exact hw
              have hch₂ : ∀ w ∈ H_src₂.polyIdChildren F₂ c₂,
                  w ∈ H_src₂.polyIdChildren (.sum F₁ F₂) u₂ := fun w hw ↦ by
                simp only [
                  Heap.polyIdChildren_sum]; rw [List.getElem?_eq_getElem hl2, hnd₂]; exact hw
              have hlt₁ : ∀ p ∈ (RTy.ofNorm (F₂.applyNorm (.mu P)), c₁, c₂) :: items,
                  p.2.1 < H₁.len ∧ p.2.2 < H₂.len := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp
                · exact ⟨Nat.lt_of_lt_of_le hc₁.lt_len hsrc₁.len_le,
                    Nat.lt_of_lt_of_le hc₂.lt_len hsrc₂.len_le⟩
                · exact hlt p hp
              have hwa := ih₂ φ₁ hsrc₁ hsrc₂ hc₁ hc₂ List.mem_cons_self
                (fun w hw ↦ List.mem_cons_of_mem _ (by rw [hφ1_to]; exact hmem_m w (hch₁ w hw)))
                hlt₁ (fun w hw ↦ hmemo₁ w (hch₁ w hw)) (fun w hw ↦ hmemo₂ w (hch₂ w hw))
                ha₁ ha₂
              obtain ⟨ψa, ha_to, ha_inv⟩ := hwa.iso_exists
              obtain ⟨hpa₁, hr₁a_lt⟩ := Heap.applyPHeap_prefix_only ha₁
              obtain ⟨hpa₂, hr₂a_lt⟩ := Heap.applyPHeap_prefix_only ha₂
              have hr₁a_ty : H₁a.HasType r₁a (F₂.applyNorm γ) := by
                obtain ⟨H', r', ha', _, hty', _, _⟩ :=
                  Heap.applyPHeap_spec hsrc₁ hc₁ (fun w hw ↦ hmemo₁ w (hch₁ w hw))
                rw [ha₁, Option.some.injEq] at ha'
                injection ha' with h1' h2'; subst h1'; subst h2'; exact hty'
              have hr₂a_ty : H₂a.HasType r₂a (F₂.applyNorm γ) := by
                obtain ⟨H', r', ha', _, hty', _, _⟩ :=
                  Heap.applyPHeap_spec hsrc₂ hc₂ (fun w hw ↦ hmemo₂ w (hch₂ w hw))
                rw [ha₂, Option.some.injEq] at ha'
                injection ha' with h1' h2'; subst h1'; subst h2'; exact hty'
              have hr₁a_ty' : H₁a.HasType r₁a
                  (if false then RTy.ofNorm (F₁.applyNorm γ)
                    else RTy.ofNorm (F₂.applyNorm γ)).toNorm := by
                simpa [RTy.toNorm_ofNorm] using hr₁a_ty
              have hr₂a_ty' : H₂a.HasType r₂a
                  (if false then RTy.ofNorm (F₁.applyNorm γ)
                    else RTy.ofNorm (F₂.applyNorm γ)).toNorm := by
                simpa [RTy.toNorm_ofNorm] using hr₂a_ty
              have hlta : ∀ p ∈ (RTy.ofNorm (F₂.applyNorm γ), r₁a, r₂a) ::
                  (RTy.ofNorm (F₂.applyNorm (.mu P)), c₁, c₂) :: items,
                  p.2.1 < H₁a.len ∧ p.2.2 < H₂a.len := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp
                · exact ⟨hr₁a_lt, hr₂a_lt⟩
                · exact ⟨Nat.lt_of_lt_of_le (hlt₁ p hp).1 hpa₁.len_le,
                    Nat.lt_of_lt_of_le (hlt₁ p hp).2 hpa₂.len_le⟩
              let ψb := ψa.push_inj (b := false) (γ₁ := RTy.ofNorm (F₁.applyNorm γ))
                (γ₂ := RTy.ofNorm (F₂.applyNorm γ)) hr₁a_ty' hr₂a_ty' hlta List.mem_cons_self
              let ψb_sub : MultiSpanIso
                  (H₁a.push (.inj false (F₁.applyNorm γ) (F₂.applyNorm γ) r₁a)
                    (children_inj_lt h1a))
                  (H₂a.push (.inj false (F₁.applyNorm γ) (F₂.applyNorm γ) r₂a)
                    (children_inj_lt h2a))
                  ((RTy.ofNorm ((PolyF.sum F₁ F₂).applyNorm γ), H₁a.len, H₂a.len) :: items) :=
                (ψb.sublist (items₁ := (.sum (RTy.ofNorm (F₁.applyNorm γ))
                    (RTy.ofNorm (F₂.applyNorm γ)), H₁a.len, H₂a.len) :: items) (fun p hp ↦ by
                  rcases List.mem_cons.mp hp with rfl | hp
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ hp)))).retype
                  (by simp [RTy.toNorm_ofNorm])
                  (by simp [RTy.toNorm_ofNorm])
                  (by simp)
              refine ⟨⟨ψb_sub, ?_, ?_⟩, ?_, ?_⟩
              · intro u hu
                have hua : u < H₁a.len := Nat.lt_of_lt_of_le hu hpa₁.len_le
                have hstep := ψa.push_inj_toFun_of_lt (b := false)
                  (γ₁ := RTy.ofNorm (F₁.applyNorm γ)) (γ₂ := RTy.ofNorm (F₂.applyNorm γ))
                  hr₁a_ty' hr₂a_ty' hlta List.mem_cons_self hua
                dsimp only [ψb_sub, ψb]
                rw [MultiSpanIso.retype_toFun, MultiSpanIso.sublist_toFun, hstep,
                  ha_to u hu, hφ1_to]
              · intro v hv
                have hva : v < H₂a.len := Nat.lt_of_lt_of_le hv hpa₂.len_le
                have hstep := ψa.push_inj_invFun_of_lt (b := false)
                  (γ₁ := RTy.ofNorm (F₁.applyNorm γ)) (γ₂ := RTy.ofNorm (F₂.applyNorm γ))
                  hr₁a_ty' hr₂a_ty' hlta List.mem_cons_self hva
                dsimp only [ψb_sub, ψb]
                rw [MultiSpanIso.retype_invFun, MultiSpanIso.sublist_invFun, hstep,
                  ha_inv v hv, hφ1_inv]
              · intro u hu hu1
                rw [Heap.normSpanGraph_of_isNormal _ (RTy.isNormal_ofNorm _)] at hu
                simp only [Heap.fullSpanGraph_verts] at hu
                rw [Heap.reach_eq (Heap.lt_len_push _ _ _), Heap.getElem_push_self] at hu
                simp only [Finset.mem_insert] at hu
                have hne : u ≠ H₁a.len := by have := hpa₁.len_le; omega
                rcases hu with rfl | h1
                · exact absurd rfl hne
                · rw [H₁a.reach_prefix_eq (H₁a.prefix_push _ _) h1a] at h1
                  have h1' : u ∈ (H₁a.normSpanGraph (RTy.ofNorm (F₂.applyNorm γ)) r₁a).verts := by
                    rw [H₁a.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h1
                  exact hitems1_s1 u (hwa.fresh₁ u h1' hu1)
              · intro v hv hv2
                rw [Heap.normSpanGraph_of_isNormal _ (RTy.isNormal_ofNorm _)] at hv
                simp only [Heap.fullSpanGraph_verts] at hv
                rw [Heap.reach_eq (Heap.lt_len_push _ _ _), Heap.getElem_push_self] at hv
                simp only [Finset.mem_insert] at hv
                have hne : v ≠ H₂a.len := by have := hpa₂.len_le; omega
                rcases hv with rfl | h1
                · exact absurd rfl hne
                · rw [H₂a.reach_prefix_eq (H₂a.prefix_push _ _) h2a] at h1
                  have h1' : v ∈ (H₂a.normSpanGraph (RTy.ofNorm (F₂.applyNorm γ)) r₂a).verts := by
                    rw [H₂a.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _)]; exact h1
                  exact hitems1_s2 v (hwa.fresh₂ v h1' hv2)
      | unit | pair _ _ _ _ | constr _ _ => rw [hnd₂] at hw2; simp at hw2
    | unit | pair _ _ _ _ | constr _ _ => rw [hnd₁] at hw1; simp at hw1

/-! ### `SpanIso` on `polyIdChildren`/`recNodes` & `EvalDPFold` Structural Lemmas -/

/-- A full-span `SpanIso` maps `polyIdChildren` bijectively. -/
theorem SpanIso.polyIdChildren_map {H₁ H₂ : Heap} {S₁ S₂ : SpanGraph} (φ : SpanIso S₁ S₂)
    (F : PolyF) {u₁ u₂ : ℕ} (hu₁ : u₁ < H₁.len) (hu₂ : u₂ < H₂.len)
    (hsub₁ : (H₁.fullSpanGraph u₁).SubgraphOf S₁)
    (hsub₂ : (H₂.fullSpanGraph u₂).SubgraphOf S₂)
    (hmap : φ.toFun u₁ = u₂) :
    (∀ w ∈ H₁.polyIdChildren F u₁, φ.toFun w ∈ H₂.polyIdChildren F u₂) ∧
    (∀ w ∈ H₂.polyIdChildren F u₂, φ.invFun w ∈ H₁.polyIdChildren F u₁) := by
  induction F using PolyF.recOn' generalizing u₁ u₂ with
  | id =>
    have hinv : φ.invFun u₂ = u₁ := by
      rw [← hmap, φ.left_inv u₁ (hsub₁.1 (H₁.mem_reach_self hu₁))]
    simp [hmap, hinv]
  | const _ => simp
  | prod F₁ F₂ ih₁ ih₂ =>
    have hlb₁ : S₁.label u₁ = (H₁.nodes[u₁]'hu₁).toSpanNode := by
      have hle := hsub₁.2 u₁ (H₁.mem_reach_self hu₁)
      simp only [Heap.fullSpanGraph_label, List.getElem?_eq_getElem hu₁] at hle
      exact SpanNode.eq_toSpanNode_of_le hle
    have hlb₂ : S₂.label u₂ = (H₂.nodes[u₂]'hu₂).toSpanNode := by
      have hle := hsub₂.2 u₂ (H₂.mem_reach_self hu₂)
      simp only [Heap.fullSpanGraph_label, List.getElem?_eq_getElem hu₂] at hle
      exact SpanNode.eq_toSpanNode_of_le hle
    have hnd_eq : (H₁.nodes[u₁]'hu₁).toSpanNode.map φ.toFun = (H₂.nodes[u₂]'hu₂).toSpanNode := by
      have h := φ.map_label u₁ (hsub₁.1 (H₁.mem_reach_self hu₁))
      rw [hlb₁, hmap, hlb₂] at h; exact h
    simp only [Heap.polyIdChildren_prod]
    rw [List.getElem?_eq_getElem hu₁, List.getElem?_eq_getElem hu₂]
    cases hnd₁ : H₁.nodes[u₁]'hu₁ with
    | pair t₁ t₂ a₁ b₁ =>
      cases hnd₂ : H₂.nodes[u₂]'hu₂ with
      | pair t₁' t₂' a₂ b₂ =>
        rw [hnd₁, hnd₂] at hnd_eq
        simp only [VNode.toSpanNode_pair, SpanNode.map_pair, Option.map_some] at hnd_eq
        injection hnd_eq with _ _ ha hb; injection ha with hfa; injection hb with hfb
        have ha₁ : a₁ < H₁.len :=
          Nat.lt_trans (H₁.acyclic u₁ hu₁ a₁ (by simp [hnd₁])) hu₁
        have hb₁ : b₁ < H₁.len :=
          Nat.lt_trans (H₁.acyclic u₁ hu₁ b₁ (by simp [hnd₁])) hu₁
        have ha₂ : a₂ < H₂.len :=
          Nat.lt_trans (H₂.acyclic u₂ hu₂ a₂ (by simp [hnd₂])) hu₂
        have hb₂ : b₂ < H₂.len :=
          Nat.lt_trans (H₂.acyclic u₂ hu₂ b₂ (by simp [hnd₂])) hu₂
        obtain ⟨ha_to, ha_inv⟩ := ih₁ ha₁ ha₂
          ((H₁.fullSpanGraph_subgraph_child hu₁ (by simp [hnd₁])).trans hsub₁)
          ((H₂.fullSpanGraph_subgraph_child hu₂ (by simp [hnd₂])).trans hsub₂) hfa
        obtain ⟨hb_to, hb_inv⟩ := ih₂ hb₁ hb₂
          ((H₁.fullSpanGraph_subgraph_child hu₁ (by simp [hnd₁])).trans hsub₁)
          ((H₂.fullSpanGraph_subgraph_child hu₂ (by simp [hnd₂])).trans hsub₂) hfb
        dsimp only
        constructor
        · intro w hw; simp only [Finset.mem_union] at hw ⊢
          exact hw.elim (fun h ↦ Or.inl (ha_to w h)) (fun h ↦ Or.inr (hb_to w h))
        · intro w hw; simp only [Finset.mem_union] at hw ⊢
          exact hw.elim (fun h ↦ Or.inl (ha_inv w h)) (fun h ↦ Or.inr (hb_inv w h))
      | _ =>
        rw [hnd₁, hnd₂] at hnd_eq
        simp at hnd_eq
    | _ =>
      cases hnd₂ : H₂.nodes[u₂]'hu₂ with
      | pair _ _ _ _ =>
        rw [hnd₁, hnd₂] at hnd_eq
        simp at hnd_eq
      | _ => simp
  | sum F₁ F₂ ih₁ ih₂ =>
    have hlb₁ : S₁.label u₁ = (H₁.nodes[u₁]'hu₁).toSpanNode := by
      have hle := hsub₁.2 u₁ (H₁.mem_reach_self hu₁)
      simp only [Heap.fullSpanGraph_label, List.getElem?_eq_getElem hu₁] at hle
      exact SpanNode.eq_toSpanNode_of_le hle
    have hlb₂ : S₂.label u₂ = (H₂.nodes[u₂]'hu₂).toSpanNode := by
      have hle := hsub₂.2 u₂ (H₂.mem_reach_self hu₂)
      simp only [Heap.fullSpanGraph_label, List.getElem?_eq_getElem hu₂] at hle
      exact SpanNode.eq_toSpanNode_of_le hle
    have hnd_eq : (H₁.nodes[u₁]'hu₁).toSpanNode.map φ.toFun = (H₂.nodes[u₂]'hu₂).toSpanNode := by
      have h := φ.map_label u₁ (hsub₁.1 (H₁.mem_reach_self hu₁))
      rw [hlb₁, hmap, hlb₂] at h; exact h
    simp only [Heap.polyIdChildren_sum]
    rw [List.getElem?_eq_getElem hu₁, List.getElem?_eq_getElem hu₂]
    cases hnd₁ : H₁.nodes[u₁]'hu₁ with
    | inj b₁ t₁ t₂ c₁ =>
      cases hnd₂ : H₂.nodes[u₂]'hu₂ with
      | inj b₂ t₁' t₂' c₂ =>
        rw [hnd₁, hnd₂] at hnd_eq
        simp only [VNode.toSpanNode_inj, SpanNode.map_inj, Option.map_some] at hnd_eq
        injection hnd_eq with hb _ _ hc; injection hc with hfc; subst hb
        have hc₁ : c₁ < H₁.len :=
          Nat.lt_trans (H₁.acyclic u₁ hu₁ c₁ (by simp [hnd₁])) hu₁
        have hc₂ : c₂ < H₂.len :=
          Nat.lt_trans (H₂.acyclic u₂ hu₂ c₂ (by simp [hnd₂])) hu₂
        cases b₁
        · exact ih₂ hc₁ hc₂
            ((H₁.fullSpanGraph_subgraph_child hu₁ (by simp [hnd₁])).trans hsub₁)
            ((H₂.fullSpanGraph_subgraph_child hu₂ (by simp [hnd₂])).trans hsub₂) hfc
        · exact ih₁ hc₁ hc₂
            ((H₁.fullSpanGraph_subgraph_child hu₁ (by simp [hnd₁])).trans hsub₁)
            ((H₂.fullSpanGraph_subgraph_child hu₂ (by simp [hnd₂])).trans hsub₂) hfc
      | _ =>
        rw [hnd₁, hnd₂] at hnd_eq
        simp at hnd_eq
    | _ =>
      cases hnd₂ : H₂.nodes[u₂]'hu₂ with
      | inj _ _ _ _ =>
        rw [hnd₁, hnd₂] at hnd_eq
        simp at hnd_eq
      | _ => simp

/-- A full-span `SpanIso` maps `recNodes P` bijectively. -/
theorem SpanIso.recNodes_map {H₁ H₂ : Heap} {S₁ S₂ : SpanGraph} (φ : SpanIso S₁ S₂)
    (P : PolyF) {r₁ r₂ : ℕ} (hr₁ : r₁ < H₁.len) (hr₂ : r₂ < H₂.len)
    (hsub₁ : (H₁.fullSpanGraph r₁).SubgraphOf S₁)
    (hsub₂ : (H₂.fullSpanGraph r₂).SubgraphOf S₂)
    (hmap : φ.toFun r₁ = r₂) :
    (∀ w ∈ H₁.recNodes P r₁, φ.toFun w ∈ H₂.recNodes P r₂) ∧
    (∀ w ∈ H₂.recNodes P r₂, φ.invFun w ∈ H₁.recNodes P r₁) := by
  induction r₁ using Nat.strong_induction_on generalizing r₂ with
  | ind r₁ ih =>
    have hlb₁ : S₁.label r₁ = (H₁.nodes[r₁]'hr₁).toSpanNode := by
      have hle := hsub₁.2 r₁ (H₁.mem_reach_self hr₁)
      simp only [Heap.fullSpanGraph_label, List.getElem?_eq_getElem hr₁] at hle
      exact SpanNode.eq_toSpanNode_of_le hle
    have hlb₂ : S₂.label r₂ = (H₂.nodes[r₂]'hr₂).toSpanNode := by
      have hle := hsub₂.2 r₂ (H₂.mem_reach_self hr₂)
      simp only [Heap.fullSpanGraph_label, List.getElem?_eq_getElem hr₂] at hle
      exact SpanNode.eq_toSpanNode_of_le hle
    have hnd_eq : (H₁.nodes[r₁]'hr₁).toSpanNode.map φ.toFun = (H₂.nodes[r₂]'hr₂).toSpanNode := by
      have h := φ.map_label r₁ (hsub₁.1 (H₁.mem_reach_self hr₁))
      rw [hlb₁, hmap, hlb₂] at h; exact h
    have hinv_r : φ.invFun r₂ = r₁ := by
      rw [← hmap, φ.left_inv r₁ (hsub₁.1 (H₁.mem_reach_self hr₁))]
    rw [H₁.recNodes_eq hr₁, H₂.recNodes_eq hr₂]
    cases hnd₁ : H₁.nodes[r₁]'hr₁ with
    | constr P₁ c₁ =>
      cases hnd₂ : H₂.nodes[r₂]'hr₂ with
      | constr P₂ c₂ =>
        rw [hnd₁, hnd₂] at hnd_eq
        simp only [VNode.toSpanNode_constr, SpanNode.map_constr] at hnd_eq
        injection hnd_eq with hP hfc; subst hP
        dsimp only
        split_ifs with hP'
        · subst hP'
          have hc₁_lt : c₁ < r₁ := H₁.acyclic r₁ hr₁ c₁ (by simp [hnd₁])
          have hc₂_lt : c₂ < r₂ := H₂.acyclic r₂ hr₂ c₂ (by simp [hnd₂])
          have hc₁_len : c₁ < H₁.len := Nat.lt_trans hc₁_lt hr₁
          have hc₂_len : c₂ < H₂.len := Nat.lt_trans hc₂_lt hr₂
          have hsub_c1 : (H₁.fullSpanGraph c₁).SubgraphOf S₁ :=
            (H₁.fullSpanGraph_subgraph_child hr₁ (by simp [hnd₁])).trans hsub₁
          have hsub_c2 : (H₂.fullSpanGraph c₂).SubgraphOf S₂ :=
            (H₂.fullSpanGraph_subgraph_child hr₂ (by simp [hnd₂])).trans hsub₂
          obtain ⟨hch_to, hch_inv⟩ := φ.polyIdChildren_map P₁ hc₁_len hc₂_len hsub_c1 hsub_c2 hfc
          constructor
          · intro w hw
            simp only [Finset.mem_insert, Finset.mem_biUnion] at hw ⊢
            rcases hw with rfl | ⟨q, hq, hqw⟩
            · exact Or.inl hmap
            · have hqc1 : q ≤ c₁ := H₁.reach_le (H₁.polyIdChildren_subset_reach P₁ hc₁_len hq)
              have hqr1 : q < r₁ := Nat.lt_of_le_of_lt hqc1 hc₁_lt
              simp only [hqr1, ↓reduceIte] at hqw
              have hq' := hch_to q hq
              have hq'c2 : φ.toFun q ≤ c₂ :=
                H₂.reach_le (H₂.polyIdChildren_subset_reach P₁ hc₂_len hq')
              have hq'r2 : φ.toFun q < r₂ := Nat.lt_of_le_of_lt hq'c2 hc₂_lt
              have hsub_q1 : (H₁.fullSpanGraph q).SubgraphOf S₁ :=
                ⟨fun u hu ↦ hsub_c1.1 (H₁.reach_trans
                  (H₁.polyIdChildren_subset_reach P₁ hc₁_len hq) hu),
                 fun u hu ↦ hsub_c1.2 u (H₁.reach_trans
                  (H₁.polyIdChildren_subset_reach P₁ hc₁_len hq) hu)⟩
              have hsub_q2 : (H₂.fullSpanGraph (φ.toFun q)).SubgraphOf S₂ :=
                ⟨fun v hv ↦ hsub_c2.1 (H₂.reach_trans
                  (H₂.polyIdChildren_subset_reach P₁ hc₂_len hq') hv),
                 fun v hv ↦ hsub_c2.2 v (H₂.reach_trans
                  (H₂.polyIdChildren_subset_reach P₁ hc₂_len hq') hv)⟩
              have hih := (ih q hqr1 (Nat.lt_trans hqr1 hr₁) (Nat.lt_trans hq'r2 hr₂)
                hsub_q1 hsub_q2 rfl).1 w hqw
              exact Or.inr ⟨φ.toFun q, hq', by simp only [hq'r2, ↓reduceIte]; exact hih⟩
          · intro w hw
            simp only [Finset.mem_insert, Finset.mem_biUnion] at hw ⊢
            rcases hw with rfl | ⟨q', hq', hq'w⟩
            · exact Or.inl hinv_r
            · have hq'c2 : q' ≤ c₂ := H₂.reach_le (H₂.polyIdChildren_subset_reach P₁ hc₂_len hq')
              have hq'r2 : q' < r₂ := Nat.lt_of_le_of_lt hq'c2 hc₂_lt
              simp only [hq'r2, ↓reduceIte] at hq'w
              have hq := hch_inv q' hq'
              have hqc1 : φ.invFun q' ≤ c₁ :=
                H₁.reach_le (H₁.polyIdChildren_subset_reach P₁ hc₁_len hq)
              have hqr1 : φ.invFun q' < r₁ := Nat.lt_of_le_of_lt hqc1 hc₁_lt
              have hfq : φ.toFun (φ.invFun q') = q' :=
                φ.right_inv q' (hsub_c2.1 (H₂.polyIdChildren_subset_reach P₁ hc₂_len hq'))
              have hsub_q1 : (H₁.fullSpanGraph (φ.invFun q')).SubgraphOf S₁ :=
                ⟨fun u hu ↦ hsub_c1.1 (H₁.reach_trans
                  (H₁.polyIdChildren_subset_reach P₁ hc₁_len hq) hu),
                 fun u hu ↦ hsub_c1.2 u (H₁.reach_trans
                  (H₁.polyIdChildren_subset_reach P₁ hc₁_len hq) hu)⟩
              have hsub_q2 : (H₂.fullSpanGraph q').SubgraphOf S₂ :=
                ⟨fun v hv ↦ hsub_c2.1 (H₂.reach_trans
                  (H₂.polyIdChildren_subset_reach P₁ hc₂_len hq') hv),
                 fun v hv ↦ hsub_c2.2 v (H₂.reach_trans
                  (H₂.polyIdChildren_subset_reach P₁ hc₂_len hq') hv)⟩
              have hih := (ih (φ.invFun q') hqr1 (Nat.lt_trans hqr1 hr₁) (Nat.lt_trans hq'r2 hr₂)
                hsub_q1 hsub_q2 hfq).2 w hq'w
              exact Or.inr ⟨φ.invFun q', hq, by simp only [hqr1, ↓reduceIte]; exact hih⟩
        · simp
      | _ =>
        rw [hnd₁, hnd₂] at hnd_eq
        simp at hnd_eq
    | _ =>
      cases hnd₂ : H₂.nodes[r₂]'hr₂ with
      | constr _ _ =>
        rw [hnd₁, hnd₂] at hnd_eq
        simp at hnd_eq
      | _ => simp

/-- Splitting an `EvalDPFold` derivation across a list concatenation `ws₁ ++ ws₂`. -/
theorem EvalDPFold.split_append {H_src : Heap} {P : PolyF} {γ : NormTy} {z : ℕ}
    {e₀ : Expr} {θ : Env} {ws₁ ws₂ : List ℕ} {H₀ H₂ : Heap} {memo₀ memo₂ : ℕ → ℕ} {c : ℕ}
    (h : EvalDPFold H_src P γ z e₀ θ (ws₁ ++ ws₂) H₀ memo₀ memo₂ H₂ c) :
    ∃ memo₁ H₁ c₁ c₂,
      EvalDPFold H_src P γ z e₀ θ ws₁ H₀ memo₀ memo₁ H₁ c₁ ∧
      EvalDPFold H_src P γ z e₀ θ ws₂ H₁ memo₁ memo₂ H₂ c₂ ∧
      c = c₁ + c₂ := by
  induction ws₁ generalizing H₀ memo₀ c with
  | nil => exact ⟨memo₀, H₀, 0, c, .nil, h, by omega⟩
  | cons w rest ih =>
    cases h with
    | cons hnd happ hstep hrest =>
      obtain ⟨memo₁, H₁, c₁, c₂, h1, h2, hc⟩ := ih hrest
      exact ⟨memo₁, H₁, 1 + _ + c₁, c₂, .cons hnd happ hstep h1, h2, by omega⟩

/-- Every element `w ∈ ws` of a `Nodup`, sorted `EvalDPFold` derivation has a concrete step
`(H_bef, H_arg, r_arg, H_next, r_w)` with monotone prefixes and exact memo table agreement. -/
theorem EvalDPFold.step_at_mem {H_src : Heap} {P : PolyF} {γ : NormTy} {z : ℕ}
    {e₀ : Expr} {θ : Env} {ws : List ℕ} {H₀ H_fin : Heap} {memo₀ memo_fin : ℕ → ℕ} {c : ℕ}
    (hf : EvalDPFold H_src P γ z e₀ θ ws H₀ memo₀ memo_fin H_fin c)
    (hnodup : ws.Nodup) (hsorted : ws.Pairwise (· ≤ ·)) {w : ℕ} (hw : w ∈ ws) :
    ∃ (c_w : ℕ) (H_bef H_arg H_next : Heap) (r_arg r_w c_step : ℕ) (memo_bef : ℕ → ℕ),
      H₀.Prefix H_bef ∧ H_bef.Prefix H_arg ∧ H_arg.Prefix H_next ∧ H_next.Prefix H_fin ∧
      H_src.nodes[w]? = some (.constr P c_w) ∧
      H_src.applyPHeap P γ memo_bef c_w H_bef = some (H_arg, r_arg) ∧
      EvalDP e₀ (θ.extend z r_arg) H_arg r_w H_next c_step ∧
      memo_fin w = r_w ∧
      (∀ q ∈ ws, q < w → memo_bef q = memo_fin q ∧ memo_fin q < H_bef.len) ∧
      (∀ (ws_pre ws_suf : List ℕ), ws = ws_pre ++ w :: ws_suf →
        ∃ c_pre c_suf,
          EvalDPFold H_src P γ z e₀ θ ws_pre H₀ memo₀ memo_bef H_bef c_pre ∧
          EvalDPFold H_src P γ z e₀ θ ws_suf H_next
            (Function.update memo_bef w r_w) memo_fin H_fin c_suf) := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hw
  obtain ⟨memo_bef, H_bef, c_pre, c_rest, hpre, htail, _⟩ := EvalDPFold.split_append hf
  cases htail with
  | @cons _ _ _ _ _ _ _ _ _ _ H_arg r_arg H_next r_w c_step _ _ c_suf c_w hnd happ hstep hsuf =>
    obtain ⟨hp_pre, hmem_pre, _⟩ := EvalDP.prefix_and_root_mutual.2 hpre
    obtain ⟨hp_arg, _⟩ := Heap.applyPHeap_prefix_only happ
    obtain ⟨hp_suf, _, hout_suf⟩ := EvalDP.prefix_and_root_mutual.2 hsuf
    have hnd_split := List.nodup_append.mp hnodup
    have hw_not_suf : w ∉ suf := (List.nodup_cons.mp hnd_split.2.1).1
    have hmw : memo_fin w = r_w := by
      rw [hout_suf w hw_not_suf]; exact Function.update_self w r_w memo_bef
    refine ⟨c_w, H_bef, H_arg, H_next, r_arg, r_w, c_step, memo_bef,
      hp_pre, hp_arg, hstep.prefix_le, hp_suf, hnd, happ, hstep, hmw, ?_, ?_⟩
    · intro q hq hqw
      have hq_not_suf : q ∉ suf := by
        intro hqs
        have hpw := (List.pairwise_append.mp hsorted).2.1
        have hle := (List.pairwise_cons.mp hpw).1 q hqs
        omega
      have hq_pre : q ∈ pre := by
        rw [List.mem_append, List.mem_cons] at hq
        rcases hq with h | rfl | h
        · exact h
        · omega
        · exact absurd h hq_not_suf
      have hne : q ≠ w := Nat.ne_of_lt hqw
      have hmq : memo_fin q = memo_bef q := by
        rw [hout_suf q hq_not_suf, Function.update_of_ne hne]
      exact ⟨hmq.symm, hmq.symm ▸ hmem_pre q hq_pre⟩
    · intro pre' suf' heq
      have hpre_eq : pre' = pre ∧ suf' = suf := by
        have h1 : w ∉ pre := fun h ↦ hnd_split.2.2 w h w List.mem_cons_self rfl
        have h2 : w ∉ pre' := by
          have hn' := heq ▸ hnodup
          exact fun h ↦ (List.nodup_append.mp hn').2.2 w h w List.mem_cons_self rfl
        have haux : ∀ (l₁ l₂ : List ℕ), w ∉ l₁ → w ∉ l₂ →
            l₁ ++ w :: suf = l₂ ++ w :: suf' → l₂ = l₁ := by
          intro l₁ l₂
          induction l₂ generalizing l₁ with
          | nil =>
            intro hl1 _ heq'
            cases l₁ with
            | nil => rfl
            | cons a as =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq'
              exact absurd (heq'.1 ▸ List.mem_cons_self) hl1
          | cons a as ih =>
            intro hl1 hl2 heq'
            cases l₁ with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq'
              exact absurd (heq'.1.symm ▸ List.mem_cons_self) hl2
            | cons b bs =>
              simp only [List.cons_append, List.cons.injEq] at heq'
              have hab : b = a := heq'.1
              subst hab
              congr 1
              exact ih bs (fun h ↦ hl1 (List.mem_cons_of_mem _ h))
                (fun h ↦ hl2 (List.mem_cons_of_mem _ h)) heq'.2
        have : pre' = pre := haux pre pre' h1 h2 heq
        subst this
        have hsuf_eq : suf' = suf := by
          have h' := List.append_cancel_left heq
          exact ((List.cons.injEq w suf w suf').mp h').2.symm
        exact ⟨rfl, hsuf_eq⟩
      rcases hpre_eq with ⟨rfl, rfl⟩
      exact ⟨c_pre, c_suf, hpre, hsuf⟩

/-- Glue a fresh-interval `MultiSpanIso` on `[H₁_bef.len, H₁_next.len) ↔ [H₂_bef.len, H₂_next.len)`
into an ambient `MultiSpanIso H₁_fin H₂_fin items_k` whose vertices avoid those intervals. -/
theorem MultiSpanIso.glue_disjoint {H₁_bef H₁_next H₁_fin H₂_bef H₂_next H₂_fin : Heap}
    {items_k kids : List (RTy × ℕ × ℕ)} {γ_w : RTy} {r₁_w r₂_w : ℕ}
    (hp₁_nf : H₁_next.Prefix H₁_fin) (hp₂_nf : H₂_next.Prefix H₂_fin)
    (hr₁_lt : r₁_w < H₁_next.len) (hr₂_lt : r₂_w < H₂_next.len)
    (ψ_k : MultiSpanIso H₁_fin H₂_fin items_k)
    (hdisj₁ : ∀ u ∈ multiSpanVerts H₁_fin (items_k.map fun p ↦ (p.1, p.2.1)),
      ¬ (H₁_bef.len ≤ u ∧ u < H₁_next.len))
    (hdisj₂ : ∀ v ∈ multiSpanVerts H₂_fin (items_k.map fun p ↦ (p.1, p.2.2)),
      ¬ (H₂_bef.len ≤ v ∧ v < H₂_next.len))
    (ψ_step : MultiSpanIso H₁_next H₂_next ((γ_w, r₁_w, r₂_w) :: kids))
    (hagree₁ : ∀ u < H₁_bef.len, ψ_step.toFun u = ψ_k.toFun u)
    (hagree₂ : ∀ v < H₂_bef.len, ψ_step.invFun v = ψ_k.invFun v) :
    ∃ ψ : MultiSpanIso H₁_fin H₂_fin ((γ_w, r₁_w, r₂_w) :: items_k),
      (∀ u < H₁_bef.len, ψ.toFun u = ψ_k.toFun u) ∧
      (∀ v < H₂_bef.len, ψ.invFun v = ψ_k.invFun v) ∧
      (∀ u, ¬ (H₁_bef.len ≤ u ∧ u < H₁_next.len) → ψ.toFun u = ψ_k.toFun u) ∧
      (∀ v, ¬ (H₂_bef.len ≤ v ∧ v < H₂_next.len) → ψ.invFun v = ψ_k.invFun v) := by
  let f : ℕ → ℕ := fun u ↦
    if H₁_bef.len ≤ u ∧ u < H₁_next.len then ψ_step.toFun u else ψ_k.toFun u
  let g : ℕ → ℕ := fun v ↦
    if H₂_bef.len ≤ v ∧ v < H₂_next.len then ψ_step.invFun v else ψ_k.invFun v
  have hf_step : ∀ u < H₁_next.len, f u = ψ_step.toFun u := by
    intro u hu; dsimp only [f]
    by_cases hge : H₁_bef.len ≤ u
    · simp only [hge, hu, and_self, ↓reduceIte]
    · have hlt : u < H₁_bef.len := Nat.lt_of_not_le hge
      have hnot : ¬ (H₁_bef.len ≤ u ∧ u < H₁_next.len) := by omega
      simp only [hnot, ↓reduceIte]; exact (hagree₁ u hlt).symm
  have hg_step : ∀ v < H₂_next.len, g v = ψ_step.invFun v := by
    intro v hv; dsimp only [g]
    by_cases hge : H₂_bef.len ≤ v
    · simp only [hge, hv, and_self, ↓reduceIte]
    · have hlt : v < H₂_bef.len := Nat.lt_of_not_le hge
      have hnot : ¬ (H₂_bef.len ≤ v ∧ v < H₂_next.len) := by omega
      simp only [hnot, ↓reduceIte]; exact (hagree₂ v hlt).symm
  let ψk' : MultiSpanIso H₁_fin H₂_fin items_k := ψ_k.congr_outside f g
    (fun u hu ↦ by dsimp only [f]; simp only [hdisj₁ u hu, ↓reduceIte])
    (fun v hv ↦ by dsimp only [g]; simp only [hdisj₂ v hv, ↓reduceIte])
  let step_single : MultiSpanIso H₁_next H₂_next [(γ_w, r₁_w, r₂_w)] :=
    (ψ_step.sublist (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp; exact List.mem_cons_self)).congr_outside f g
      (fun u hu ↦ by
        rw [mem_multiSpanVerts_iff] at hu; obtain ⟨q, hq, hqu⟩ := hu
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; subst hq
        simpa using hf_step u (H₁_next.normSpanGraph_verts_lt_len γ_w hr₁_lt u hqu))
      (fun v hv ↦ by
        rw [mem_multiSpanVerts_iff] at hv; obtain ⟨q, hq, hqv⟩ := hv
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; subst hq
        simpa using hg_step v (H₂_next.normSpanGraph_verts_lt_len γ_w hr₂_lt v hqv))
  let step_fin : MultiSpanIso H₁_fin H₂_fin [(γ_w, r₁_w, r₂_w)] :=
    step_single.mono hp₁_nf hp₂_nf (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp; exact ⟨hr₁_lt, hr₂_lt⟩)
  refine ⟨⟨f, g, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [mem_multiSpanVerts_iff] at hu; obtain ⟨q, hq, hqu⟩ := hu
    simp only [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · have hli := step_fin.left_inv u (mem_multiSpanVerts_iff.mpr ⟨_, List.mem_cons_self, hqu⟩)
      simpa [step_fin, step_single] using hli
    · have hli := ψk'.left_inv u (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqu⟩)
      simpa [ψk'] using hli
  · intro v hv
    rw [mem_multiSpanVerts_iff] at hv; obtain ⟨q, hq, hqv⟩ := hv
    simp only [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · have hri := step_fin.right_inv v (mem_multiSpanVerts_iff.mpr ⟨_, List.mem_cons_self, hqv⟩)
      simpa [step_fin, step_single] using hri
    · have hri := ψk'.right_inv v (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqv⟩)
      simpa [ψk'] using hri
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · have hii := step_fin.item_iso _ List.mem_cons_self
      simpa [step_fin, step_single] using hii
    · have hii := ψk'.item_iso p hp
      simpa [ψk'] using hii
  · intro u hu; dsimp only [f]
    have hnot : ¬ (H₁_bef.len ≤ u ∧ u < H₁_next.len) := by omega
    simp only [hnot, ↓reduceIte]
  · intro v hv; dsimp only [g]
    have hnot : ¬ (H₂_bef.len ≤ v ∧ v < H₂_next.len) := by omega
    simp only [hnot, ↓reduceIte]
  · intro u hu; dsimp only [f]; simp only [hu, ↓reduceIte]
  · intro v hv; dsimp only [g]; simp only [hv, ↓reduceIte]

end Papers.arxiv_2205_10348
