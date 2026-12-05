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

public import Papers.arxiv_2205_10348.Syntax
public import Papers.arxiv_2205_10348.VtgCompress
public import Papers.arxiv_2205_10348.Spans

/-!
# Runtime Environments and Polynomial Functor Traversal on VTG Heaps

This module provides runtime environments `Env` and the polynomial-functor heap traversal
operations (`polyIdChildren`, `recNodes`, `applyPHeap`) supporting dynamic-programming `fold_{μP}`
evaluation for Danner and Royer (`arXiv:2205.10348`, Section 3.5 and Appendix A).

## Main definitions

- `Env`: stack-ordered runtime environments `List (ℕ × ℕ)`.
- `Heap.polyIdChildren`, `Heap.recNodes`: `Id`-children and recursion vertex sets of a `μP`-VTG.
- `Heap.applyPHeap`: functorial action `P(memo)` allocating only `pair`/`inj` vertices.

## Main results

- `Heap.recNodes_spec`, `Heap.card_recNodes_le_size`, `Heap.card_polyIdChildren_le_degree`.
- `Heap.applyPHeap_prefix_only`, `Heap.applyPHeap_prefix_and_cVerts`, `Heap.applyPHeap_spec`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Heap Child-Bound Helpers and Node Type Accessor -/

/-- The `unit` node has no children, so child bounds hold vacuously. -/
theorem children_unit_lt' (H : Heap) : ∀ c ∈ VNode.unit.children, c < H.len := by
  intro c hc; simp at hc

/-- Child-bound helper for pushing an injection node. -/
theorem children_inj_lt {H : Heap} {b : Bool} {t₁ t₂ : NormTy} {c : ℕ} (hc : c < H.len) :
    ∀ x ∈ (VNode.inj b t₁ t₂ c).children, x < H.len := by
  intro x hx
  simp only [VNode.children_inj,
    List.mem_singleton] at hx
  subst hx; exact hc

/-- Child-bound helper for pushing a pair node. -/
theorem children_pair_lt {H : Heap} {t₁ t₂ : NormTy} {c₁ c₂ : ℕ}
    (h₁ : c₁ < H.len) (h₂ : c₂ < H.len) :
    ∀ x ∈ (VNode.pair t₁ t₂ c₁ c₂).children, x < H.len := by
  intro x hx
  simp only [VNode.children_pair,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact h₁
  · exact h₂

/-- Child-bound helper for pushing a constructor node. -/
theorem children_constr_lt {H : Heap} {P : PolyF} {c : ℕ} (hc : c < H.len) :
    ∀ x ∈ (VNode.constr P c).children, x < H.len := by
  intro x hx
  simp only [VNode.children_constr,
    List.mem_singleton] at hx
  subst hx; exact hc

/-- Ground type recorded at vertex `r` in heap `H` (defaults to `.unit` out of bounds). -/
@[expose] def Heap.nodeTy (H : Heap) (r : ℕ) : NormTy :=
  match H.nodes[r]? with
  | some nd => nd.ty
  | none => .unit

/-- For any well-typed vertex, `Heap.nodeTy` equals its type. -/
theorem Heap.nodeTy_eq_of_hasType {H : Heap} {r : ℕ} {τ : NormTy} (h : H.HasType r τ) :
    H.nodeTy r = τ := by
  unfold Heap.nodeTy
  rw [List.getElem?_eq_getElem h.lt_len]
  exact h.node_ty

/-- `Heap.nodeTy` is invariant under heap extension for allocated vertices. -/
theorem Heap.nodeTy_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) {r : ℕ} (hr : r < H₁.len) :
    H₂.nodeTy r = H₁.nodeTy r := by
  simp [Heap.nodeTy, hp.getElem?_eq hr]

/-! ### Runtime Environments -/

/-- Runtime environment mapping variable identifiers to heap vertex addresses. -/
abbrev Env := List (ℕ × ℕ)

/-- Look up the most recent vertex binding of variable `x` in environment `θ`. -/
@[expose] def Env.lookup : Env → ℕ → Option ℕ
  | [], _ => none
  | (y, r) :: rest, x => if x = y then some r else Env.lookup rest x

/-- Extend environment `θ` with binding `x ↦ r`. -/
@[expose] def Env.extend (θ : Env) (x r : ℕ) : Env := (x, r) :: θ

@[simp] theorem Env.lookup_extend_self (θ : Env) (x r : ℕ) :
    (θ.extend x r).lookup x = some r := by
  simp [Env.extend, Env.lookup]

@[simp] theorem Env.lookup_extend_ne (θ : Env) {x y : ℕ} (h : y ≠ x) (r : ℕ) :
    (θ.extend x r).lookup y = θ.lookup y := by
  simp [Env.extend, Env.lookup, h]

/-- Environment `θ` is well-typed for normal context `Γ` in heap `H` (`ms.tex:1075-1078`). -/
@[expose] def Env.WellTyped (H : Heap) (Γ : Ctx NormTy) (θ : Env) : Prop :=
  ∀ x τ, Γ.lookup x = some τ → ∃ r, θ.lookup x = some r ∧ H.HasType r τ

/-- Environment `θ` is well-typed for ramified context `Γ` in heap `H`. -/
@[expose] def Env.WellTypedR (H : Heap) (Γ : Ctx RTy) (θ : Env) : Prop :=
  Env.WellTyped H Γ.toNorm θ

theorem Env.WellTyped.mono {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) {Γ : Ctx NormTy} {θ : Env}
    (h : Env.WellTyped H₁ Γ θ) : Env.WellTyped H₂ Γ θ := by
  intro x τ hlu
  obtain ⟨r, hr, hty⟩ := h x τ hlu
  exact ⟨r, hr, hty.mono hp⟩

theorem Env.WellTyped.extend {H : Heap} {Γ : Ctx NormTy} {θ : Env}
    (h : Env.WellTyped H Γ θ) (x : ℕ) {r : ℕ} {τ : NormTy} (hr : H.HasType r τ) :
    Env.WellTyped H (Γ.extend x τ) (θ.extend x r) := by
  intro y σ hlu
  by_cases hyx : y = x
  · subst hyx
    simp only [Ctx.lookup_extend_self, Option.some.injEq] at hlu
    subst hlu
    exact ⟨r, by simp, hr⟩
  · simp only [Ctx.lookup_extend_ne _ hyx] at hlu
    obtain ⟨u, hu, hty⟩ := h y σ hlu
    exact ⟨u, by simp [hyx, hu], hty⟩

theorem Env.WellTypedR.mono {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) {Γ : Ctx RTy} {θ : Env}
    (h : Env.WellTypedR H₁ Γ θ) : Env.WellTypedR H₂ Γ θ :=
  Env.WellTyped.mono hp h

theorem Env.WellTypedR.extend {H : Heap} {Γ : Ctx RTy} {θ : Env}
    (h : Env.WellTypedR H Γ θ) (x : ℕ) {r : ℕ} {γ : RTy} (hr : H.HasType r γ.toNorm) :
    Env.WellTypedR H (Γ.extend x γ) (θ.extend x r) := by
  intro y σ hlu
  rw [Ctx.lookup_toNorm] at hlu
  by_cases hyx : y = x
  · subst hyx
    simp only [Ctx.lookup_extend_self, Option.map_some, Option.some.injEq] at hlu
    subst hlu
    exact ⟨r, by simp, hr⟩
  · simp only [Ctx.lookup_extend_ne _ hyx] at hlu
    rw [← Ctx.lookup_toNorm] at hlu
    obtain ⟨u, hu, hty⟩ := h y σ hlu
    exact ⟨u, by simp [hyx, hu], hty⟩

/-- Union of reachable constructor vertices of all variables in `X` under `θ` in `H`. -/
@[expose] def Env.cVertsOf (H : Heap) (θ : Env) (X : Finset ℕ) : Finset ℕ :=
  X.biUnion fun x ↦
    match θ.lookup x with
    | some r => H.cVerts r
    | none => ∅

theorem Env.cVertsOf_mono {H : Heap} {θ : Env} {X Y : Finset ℕ} (h : X ⊆ Y) :
    Env.cVertsOf H θ X ⊆ Env.cVertsOf H θ Y :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem Env.cVertsOf_union (H : Heap) (θ : Env) (X Y : Finset ℕ) :
    Env.cVertsOf H θ (X ∪ Y) = Env.cVertsOf H θ X ∪ Env.cVertsOf H θ Y := by
  ext u
  simp only [Env.cVertsOf, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨x, hxX | hxY, hxu⟩
    · exact Or.inl ⟨x, hxX, hxu⟩
    · exact Or.inr ⟨x, hxY, hxu⟩
  · rintro (⟨x, hxX, hxu⟩ | ⟨x, hxY, hxu⟩)
    · exact ⟨x, Or.inl hxX, hxu⟩
    · exact ⟨x, Or.inr hxY, hxu⟩

theorem Env.cVertsOf_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) {θ : Env} {X : Finset ℕ}
    (hlt : ∀ x ∈ X, ∀ r, θ.lookup x = some r → r < H₁.len) :
    Env.cVertsOf H₂ θ X = Env.cVertsOf H₁ θ X := by
  unfold Env.cVertsOf
  apply Finset.biUnion_congr rfl
  intro x hx
  cases hlu : θ.lookup x with
  | none => rfl
  | some r => exact H₁.cVerts_prefix_eq hp (hlt x hx r hlu)

theorem Env.cVertsOf_extend_subset (H : Heap) (θ : Env) (x r : ℕ) (X : Finset ℕ) :
    Env.cVertsOf H (θ.extend x r) X ⊆ Env.cVertsOf H θ (X.erase x) ∪ H.cVerts r := by
  intro u hu
  simp only [Env.cVertsOf, Finset.mem_biUnion, Finset.mem_union] at hu ⊢
  obtain ⟨y, hyX, hyu⟩ := hu
  by_cases hyx : y = x
  · subst hyx
    simp only [Env.lookup_extend_self] at hyu
    exact Or.inr hyu
  · simp only [Env.lookup_extend_ne _ hyx] at hyu
    exact Or.inl ⟨y, Finset.mem_erase.mpr ⟨hyx, hyX⟩, hyu⟩

/-! ### Polynomial Functor Traversal: `polyIdChildren`, `recNodes`, and `applyPHeap` -/

/-- Immediate `Id`-position vertices of a `F(μQ)`-typed vertex `u` in heap `H`. -/
@[expose] def Heap.polyIdChildren (H : Heap) : PolyF → ℕ → Finset ℕ
  | .id, u => {u}
  | .const _, _ => ∅
  | .prod F₁ F₂, u =>
    match H.nodes[u]? with
    | some (.pair _ _ c₁ c₂) => H.polyIdChildren F₁ c₁ ∪ H.polyIdChildren F₂ c₂
    | _ => ∅
  | .sum F₁ F₂, u =>
    match H.nodes[u]? with
    | some (.inj true _ _ c) => H.polyIdChildren F₁ c
    | some (.inj false _ _ c) => H.polyIdChildren F₂ c
    | _ => ∅

/-- Structural induction principle for polynomial functors `PolyF`. -/
theorem PolyF.recOn' {motive : PolyF → Prop} (F : PolyF)
    (id : motive .id)
    (const : ∀ t, motive (.const t))
    (sum : ∀ F₁ F₂, motive F₁ → motive F₂ → motive (.sum F₁ F₂))
    (prod : ∀ F₁ F₂, motive F₁ → motive F₂ → motive (.prod F₁ F₂)) :
    motive F :=
  match F with
  | .id => id
  | .const t => const t
  | .sum F₁ F₂ =>
    sum F₁ F₂ (PolyF.recOn' F₁ id const sum prod) (PolyF.recOn' F₂ id const sum prod)
  | .prod F₁ F₂ =>
    prod F₁ F₂ (PolyF.recOn' F₁ id const sum prod) (PolyF.recOn' F₂ id const sum prod)

/-- Every `Id`-child of `u` is reachable from `u`. -/
theorem Heap.polyIdChildren_subset_reach (H : Heap) (F : PolyF) {u : ℕ} (hu : u < H.len) :
    H.polyIdChildren F u ⊆ H.reach u := by
  induction F using PolyF.recOn' generalizing u with
  | id =>
    intro w hw
    simp only [polyIdChildren, Finset.mem_singleton] at hw
    subst hw
    exact H.mem_reach_self hu
  | const _ => exact Finset.empty_subset _
  | prod F₁ F₂ ih₁ ih₂ =>
    unfold polyIdChildren
    rw [List.getElem?_eq_getElem hu]
    cases hnd : H.nodes[u]'hu with
    | pair t₁ t₂ c₁ c₂ =>
      have hc₁ : c₁ < H.len := Nat.lt_trans (H.acyclic u hu c₁ (by simp [hnd])) hu
      have hc₂ : c₂ < H.len := Nat.lt_trans (H.acyclic u hu c₂ (by simp [hnd])) hu
      rw [H.reach_eq hu, hnd]
      exact Finset.Subset.trans (Finset.union_subset_union (ih₁ hc₁) (ih₂ hc₂))
        (Finset.subset_insert _ _)
    | _ => exact Finset.empty_subset _
  | sum F₁ F₂ ih₁ ih₂ =>
    unfold polyIdChildren
    rw [List.getElem?_eq_getElem hu]
    cases hnd : H.nodes[u]'hu with
    | inj b t₁ t₂ c =>
      have hc : c < H.len := Nat.lt_trans (H.acyclic u hu c (by simp [hnd])) hu
      rw [H.reach_eq hu, hnd]
      cases b
      · exact Finset.Subset.trans (ih₂ hc) (Finset.subset_insert _ _)
      · exact Finset.Subset.trans (ih₁ hc) (Finset.subset_insert _ _)
    | _ => exact Finset.empty_subset _

/-- Every `Id`-child of a `F(τ)`-typed vertex has type `τ`. -/
theorem Heap.polyIdChildren_hasType {H : Heap} {F : PolyF} {u : ℕ} {τ : NormTy}
    (hu : H.HasType u (F.applyNorm τ)) :
    ∀ w ∈ H.polyIdChildren F u, H.HasType w τ := by
  induction F using PolyF.recOn' generalizing u with
  | id =>
    intro w hw
    simp only [polyIdChildren, Finset.mem_singleton] at hw
    subst hw
    exact hu
  | const _ => intro w hw; simp [polyIdChildren] at hw
  | prod F₁ F₂ ih₁ ih₂ =>
    have hlt := hu.lt_len
    have hwt := hu
    rw [H.hasType_eq hlt] at hwt
    unfold polyIdChildren
    rw [List.getElem?_eq_getElem hlt]
    cases hnd : H.nodes[u]'hlt with
    | pair t₁ t₂ c₁ c₂ =>
      rw [hnd] at hwt
      simp only [PolyF.applyNorm_prod,
        NormTy.prod.injEq] at hwt
      obtain ⟨⟨rfl, rfl⟩, h₁, h₂⟩ := hwt
      intro w hw
      simp only [Finset.mem_union] at hw
      rcases hw with hw₁ | hw₂
      · exact ih₁ h₁ w hw₁
      · exact ih₂ h₂ w hw₂
    | _ => rw [hnd] at hwt; simp at hwt
  | sum F₁ F₂ ih₁ ih₂ =>
    have hlt := hu.lt_len
    have hwt := hu
    rw [H.hasType_eq hlt] at hwt
    unfold polyIdChildren
    rw [List.getElem?_eq_getElem hlt]
    cases hnd : H.nodes[u]'hlt with
    | inj b t₁ t₂ c =>
      rw [hnd] at hwt
      simp only [PolyF.applyNorm_sum,
        NormTy.sum.injEq] at hwt
      obtain ⟨⟨rfl, rfl⟩, hc⟩ := hwt
      cases b
      · exact ih₂ hc
      · exact ih₁ hc
    | _ => rw [hnd] at hwt; simp at hwt

/-- Reachability in a heap is transitive. -/
theorem Heap.reach_trans {H : Heap} {r w u : ℕ} (hw : w ∈ H.reach r) (hu : u ∈ H.reach w) :
    u ∈ H.reach r := by
  induction w using Nat.strong_induction_on generalizing u with
  | ind w ih =>
    by_cases hwlt : w < H.len
    · rw [H.reach_eq hwlt] at hu
      cases hnd : H.nodes[w]'hwlt with
      | unit =>
        rw [hnd] at hu
        simp only [Finset.mem_singleton] at hu
        subst hu; exact hw
      | inj _ _ _ c =>
        rw [hnd] at hu
        simp only [Finset.mem_insert] at hu
        rcases hu with rfl | hcu
        · exact hw
        · have hcw : c < w := H.acyclic w hwlt c (by simp [hnd])
          exact ih c hcw (H.child_mem_reach hw hwlt (by simp [hnd])) hcu
      | pair _ _ c₁ c₂ =>
        rw [hnd] at hu
        simp only [Finset.mem_insert, Finset.mem_union] at hu
        rcases hu with rfl | h₁ | h₂
        · exact hw
        · have hc₁ : c₁ < w := H.acyclic w hwlt c₁ (by simp [hnd])
          exact ih c₁ hc₁ (H.child_mem_reach hw hwlt (by simp [hnd])) h₁
        · have hc₂ : c₂ < w := H.acyclic w hwlt c₂ (by simp [hnd])
          exact ih c₂ hc₂ (H.child_mem_reach hw hwlt (by simp [hnd])) h₂
      | constr _ c =>
        rw [hnd] at hu
        simp only [Finset.mem_insert] at hu
        rcases hu with rfl | hcu
        · exact hw
        · have hcw : c < w := H.acyclic w hwlt c (by simp [hnd])
          exact ih c hcw (H.child_mem_reach hw hwlt (by simp [hnd])) hcu
    · rw [H.reach_of_ge hwlt] at hu; simp at hu

/-- `polyIdChildren` is invariant under heap extension. -/
theorem Heap.polyIdChildren_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) (F : PolyF)
    {u : ℕ} (hu : u < H₁.len) : H₂.polyIdChildren F u = H₁.polyIdChildren F u := by
  induction F using PolyF.recOn' generalizing u with
  | id | const _ => rfl
  | prod F₁ F₂ ih₁ ih₂ =>
    unfold polyIdChildren
    rw [hp.getElem?_eq hu, List.getElem?_eq_getElem hu]
    cases hnd : H₁.nodes[u]'hu with
    | pair t₁ t₂ c₁ c₂ =>
      dsimp only
      have hc₁ : c₁ < H₁.len := Nat.lt_trans (H₁.acyclic u hu c₁ (by simp [hnd])) hu
      have hc₂ : c₂ < H₁.len := Nat.lt_trans (H₁.acyclic u hu c₂ (by simp [hnd])) hu
      rw [ih₁ hc₁, ih₂ hc₂]
    | _ => rfl
  | sum F₁ F₂ ih₁ ih₂ =>
    unfold polyIdChildren
    rw [hp.getElem?_eq hu, List.getElem?_eq_getElem hu]
    cases hnd : H₁.nodes[u]'hu with
    | inj b t₁ t₂ c =>
      have hc : c < H₁.len := Nat.lt_trans (H₁.acyclic u hu c (by simp [hnd])) hu
      cases b
      · exact ih₂ hc
      · exact ih₁ hc
    | _ => rfl

/-- The number of immediate `Id`-children is bounded by `F.degree`. -/
theorem Heap.card_polyIdChildren_le_degree (H : Heap) (F : PolyF) (u : ℕ) :
    (H.polyIdChildren F u).card ≤ F.degree := by
  induction F using PolyF.recOn' generalizing u with
  | id => simp [polyIdChildren]
  | const _ => simp [polyIdChildren]
  | prod F₁ F₂ ih₁ ih₂ =>
    unfold polyIdChildren; rw [PolyF.degree_prod]
    cases H.nodes[u]? with
    | some nd =>
      cases nd with
      | pair _ _ c₁ c₂ =>
        exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add (ih₁ c₁) (ih₂ c₂))
      | _ => simp
    | none => simp
  | sum F₁ F₂ ih₁ ih₂ =>
    unfold polyIdChildren; rw [PolyF.degree_sum]
    cases H.nodes[u]? with
    | some nd =>
      cases nd with
      | inj b _ _ c =>
        cases b
        · exact le_trans (ih₂ c) (le_max_right _ _)
        · exact le_trans (ih₁ c) (le_max_left _ _)
      | _ => simp
    | none => simp

/-- Recursive `c_{μP}` vertices of a `μP`-VTG rooted at `r`, visited during `fold_{μP}`. -/
def Heap.recNodes (H : Heap) (P : PolyF) (r : ℕ) : Finset ℕ :=
  if hr : r < H.nodes.length then
    match H.nodes[r] with
    | .constr P' c =>
      if P' = P then
        insert r ((H.polyIdChildren P c).biUnion fun w ↦
          if hw : w < r then H.recNodes P w else ∅)
      else ∅
    | _ => ∅
  else ∅
termination_by r

/-- Non-dependent unfolding equation for `Heap.recNodes`. -/
theorem Heap.recNodes_eq {H : Heap} {P : PolyF} {r : ℕ} (hr : r < H.len) :
    H.recNodes P r =
      match H.nodes[r]'hr with
      | .constr P' c =>
        if P' = P then
          insert r ((H.polyIdChildren P c).biUnion fun w ↦
            if w < r then H.recNodes P w else ∅)
        else ∅
      | _ => ∅ := by
  conv_lhs => unfold Heap.recNodes
  rw [dite_eq_left hr]
  rfl

/-- Every vertex in `recNodes P r` is a reachable `c_{μP}` constructor vertex. -/
theorem Heap.recNodes_subset_cVerts (H : Heap) (P : PolyF) (r : ℕ) :
    H.recNodes P r ⊆ H.cVerts r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r < H.len
    · rw [H.recNodes_eq hr]
      cases hnd : H.nodes[r]'hr with
      | constr P' c =>
        dsimp only
        split_ifs with hP
        · subst P'
          have hc_lt : c < r := H.acyclic r hr c (by simp [hnd])
          have hc_len : c < H.len := Nat.lt_trans hc_lt hr
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_biUnion] at hu
          rcases hu with rfl | ⟨w, hw, hwu⟩
          · simp only [Heap.cVerts_eq_filter, Finset.mem_filter]
            exact ⟨H.mem_reach_self hr, by
              simp [Heap.isConstr_eq_getElem?, List.getElem?_eq_getElem hr, hnd]⟩
          · split_ifs at hwu with hwr
            · have huc := ih w hwr hwu
              simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at huc ⊢
              refine ⟨?_, huc.2⟩
              have hwr' : w ∈ H.reach c := H.polyIdChildren_subset_reach P hc_len hw
              have hwr'' : w ∈ H.reach r := by
                rw [H.reach_eq hr, hnd]
                exact Finset.mem_insert_of_mem hwr'
              exact H.reach_trans hwr'' huc.1
            · simp at hwu
        · exact Finset.empty_subset _
      | _ => exact Finset.empty_subset _
    · unfold Heap.recNodes
      rw [dite_eq_right hr]
      exact Finset.empty_subset _

/-- The number of recursion vertices is bounded by `H.size r`. -/
theorem Heap.card_recNodes_le_size (H : Heap) (P : PolyF) (r : ℕ) :
    (H.recNodes P r).card ≤ H.size r :=
  Finset.card_le_card (H.recNodes_subset_cVerts P r)

/-- For a well-typed `μP`-vertex `r`, `r ∈ H.recNodes P r`. -/
theorem Heap.mem_recNodes_self {H : Heap} {P : PolyF} {r : ℕ} (h : H.HasType r (.mu P)) :
    r ∈ H.recNodes P r := by
  have hr := h.lt_len
  have hwt := h
  rw [H.hasType_eq hr] at hwt
  rw [H.recNodes_eq hr]
  cases hnd : H.nodes[r]'hr with
  | constr P' c =>
    rw [hnd] at hwt
    obtain ⟨hP, _⟩ := hwt
    injection hP with hP'
    subst hP'
    simp
  | _ => rw [hnd] at hwt; simp at hwt

/-- Every vertex in `H.recNodes P r` has type `μP`, is a `.constr P` node, and all its
`Id`-children also lie in `H.recNodes P r` and are strictly smaller. -/
theorem Heap.recNodes_spec {H : Heap} {P : PolyF} {r : ℕ} (h : H.HasType r (.mu P)) :
    ∀ w ∈ H.recNodes P r,
      H.HasType w (.mu P) ∧
      ∃ c, H.nodes[w]? = some (.constr P c) ∧
        ∀ u ∈ H.polyIdChildren P c, u < w ∧ u ∈ H.recNodes P r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have hr := h.lt_len
    have hwt := h
    rw [H.hasType_eq hr] at hwt
    cases hnd : H.nodes[r]'hr with
    | constr P' c =>
      rw [hnd] at hwt
      obtain ⟨hP, hc_ty⟩ := hwt
      injection hP with hP'
      subst hP'
      have hc_lt : c < r := H.acyclic r hr c (by simp [hnd])
      have hc_len : c < H.len := Nat.lt_trans hc_lt hr
      intro w hw
      rw [H.recNodes_eq hr, hnd] at hw
      simp only [↓reduceIte, Finset.mem_insert, Finset.mem_biUnion] at hw
      rcases hw with hw_eq | ⟨v, hv, hvw⟩
      · subst w
        refine ⟨h, c, ?_, ?_⟩
        · rw [List.getElem?_eq_getElem hr, hnd]
        · intro u hu
          have huc : u ≤ c := H.reach_le (H.polyIdChildren_subset_reach P hc_len hu)
          have hur : u < r := Nat.lt_of_le_of_lt huc hc_lt
          have hu_ty : H.HasType u (.mu P) := H.polyIdChildren_hasType hc_ty u hu
          refine ⟨hur, ?_⟩
          rw [H.recNodes_eq hr, hnd]
          simp only [↓reduceIte, Finset.mem_insert, Finset.mem_biUnion]
          exact Or.inr ⟨u, hu, by simp only [hur, ↓reduceIte]; exact H.mem_recNodes_self hu_ty⟩
      · split_ifs at hvw with hvr
        · have hv_ty : H.HasType v (.mu P) := H.polyIdChildren_hasType hc_ty v hv
          obtain ⟨hw_ty, cw, hcw, hch⟩ := ih v hvr hv_ty w hvw
          refine ⟨hw_ty, cw, hcw, fun u hu ↦ ?_⟩
          obtain ⟨huw, huv⟩ := hch u hu
          refine ⟨huw, ?_⟩
          rw [H.recNodes_eq hr, hnd]
          simp only [↓reduceIte, Finset.mem_insert, Finset.mem_biUnion]
          exact Or.inr ⟨v, hv, by simp only [hvr, ↓reduceIte]; exact huv⟩
        · simp at hvw
    | _ => rw [hnd] at hwt; simp at hwt

/-- `Heap.recNodes` is invariant under heap extension. -/
theorem Heap.recNodes_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) (P : PolyF)
    {r : ℕ} (hr : r < H₁.len) : H₂.recNodes P r = H₁.recNodes P r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have hr₂ : r < H₂.len := Nat.lt_of_lt_of_le hr hp.len_le
    rw [H₂.recNodes_eq hr₂, H₁.recNodes_eq hr, hp.getElem_eq hr]
    cases hnd : H₁.nodes[r]'hr with
    | constr P' c =>
      dsimp only
      split_ifs with hP
      · subst P'
        have hc_lt : c < r := H₁.acyclic r hr c (by simp [hnd])
        have hc_len : c < H₁.len := Nat.lt_trans hc_lt hr
        rw [H₁.polyIdChildren_prefix_eq hp P hc_len]
        congr 1
        apply Finset.biUnion_congr rfl
        intro w hw
        split_ifs with hwr
        · exact ih w hwr (Nat.lt_trans hwr hr)
        · rfl
      · rfl
    | _ => rfl

/-- Apply polynomial functor `F` to a vertex `u` in source heap `H_src`, replacing `Id`-positions
via `memo : ℕ → ℕ` and allocating only `pair`/`inj` nodes on top of heap `H` (zero constructors). -/
@[expose] def Heap.applyPHeap (H_src : Heap) :
    (F : PolyF) → (γ : NormTy) → (memo : ℕ → ℕ) → (u : ℕ) → (H : Heap) → Option (Heap × ℕ)
  | .id, _, memo, u, H =>
    if memo u < H.len then some (H, memo u) else none
  | .const _, _, _, u, H =>
    if u < H.len then some (H, u) else none
  | .prod F₁ F₂, γ, memo, u, H =>
    match H_src.nodes[u]? with
    | some (.pair _ _ c₁ c₂) =>
      match H_src.applyPHeap F₁ γ memo c₁ H with
      | some (H₁, r₁) =>
        match H_src.applyPHeap F₂ γ memo c₂ H₁ with
        | some (H₂, r₂) =>
          if h1 : r₁ < H₂.len then
            if h2 : r₂ < H₂.len then
              some (H₂.push (.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁ r₂)
                (children_pair_lt h1 h2), H₂.len)
            else none
          else none
        | none => none
      | none => none
    | _ => none
  | .sum F₁ F₂, γ, memo, u, H =>
    match H_src.nodes[u]? with
    | some (.inj true _ _ c) =>
      match H_src.applyPHeap F₁ γ memo c H with
      | some (H₁, r₁) =>
        if h1 : r₁ < H₁.len then
          some (H₁.push (.inj true (F₁.applyNorm γ) (F₂.applyNorm γ) r₁)
            (children_inj_lt h1), H₁.len)
        else none
      | none => none
    | some (.inj false _ _ c) =>
      match H_src.applyPHeap F₂ γ memo c H with
      | some (H₁, r₁) =>
        if h1 : r₁ < H₁.len then
          some (H₁.push (.inj false (F₁.applyNorm γ) (F₂.applyNorm γ) r₁)
            (children_inj_lt h1), H₁.len)
        else none
      | none => none
    | _ => none

/-- `applyPHeap` extends the heap monotonically, allocates zero constructors, and gives
`r < H'.len`. -/
theorem Heap.applyPHeap_prefix_and_cVerts {H_src H H' : Heap} {F : PolyF} {γ : NormTy}
    {memo : ℕ → ℕ} {u r : ℕ}
    (hsrc : H_src.Prefix H) (hu : u < H_src.len)
    (hmemo : ∀ w ∈ H_src.polyIdChildren F u, memo w < H.len)
    (happ : H_src.applyPHeap F γ memo u H = some (H', r)) :
    H.Prefix H' ∧ r < H'.len ∧
    (∀ i, H.len ≤ i → i < H'.len → H'.isConstr i = false) ∧
    H'.cVerts r ⊆ H_src.cVerts u ∪
      (H_src.polyIdChildren F u).biUnion (fun w ↦ H.cVerts (memo w)) := by
  induction F using PolyF.recOn' generalizing u H H' r with
  | id =>
    unfold Heap.applyPHeap at happ
    split_ifs at happ with hlt
    injection happ with heq
    injection heq with hH hr
    subst hH; subst hr
    refine ⟨Heap.prefix_refl H, hlt, fun i h1 h2 ↦ by omega, ?_⟩
    simp [Heap.polyIdChildren]
  | const A =>
    unfold Heap.applyPHeap at happ
    split_ifs at happ with hlt
    injection happ with heq
    injection heq with hH hr
    subst hH; subst hr
    refine ⟨Heap.prefix_refl H, hlt, fun i h1 h2 ↦ by omega, ?_⟩
    rw [H_src.cVerts_prefix_eq hsrc hu]
    exact Finset.subset_union_left
  | prod F₁ F₂ ih₁ ih₂ =>
    unfold Heap.applyPHeap at happ
    rw [List.getElem?_eq_getElem hu] at happ
    cases hnd : H_src.nodes[u]'hu with
    | pair t₁ t₂ c₁ c₂ =>
      rw [hnd] at happ
      have hc₁ : c₁ < H_src.len :=
        Nat.lt_trans (H_src.acyclic u hu c₁ (by simp [hnd])) hu
      have hc₂ : c₂ < H_src.len :=
        Nat.lt_trans (H_src.acyclic u hu c₂ (by simp [hnd])) hu
      have hm₁ : ∀ w ∈ H_src.polyIdChildren F₁ c₁, memo w < H.len := by
        intro w hw
        exact hmemo w (by
          unfold Heap.polyIdChildren; rw [List.getElem?_eq_getElem hu, hnd]
          exact Finset.mem_union_left _ hw)
      have hm₂0 : ∀ w ∈ H_src.polyIdChildren F₂ c₂, memo w < H.len := by
        intro w hw
        exact hmemo w (by
          unfold Heap.polyIdChildren; rw [List.getElem?_eq_getElem hu, hnd]
          exact Finset.mem_union_right _ hw)
      cases ha₁ : H_src.applyPHeap F₁ γ memo c₁ H with
      | none => simp [ha₁] at happ
      | some p₁ =>
        rcases p₁ with ⟨H₁, r₁⟩
        dsimp only at happ
        rw [ha₁] at happ
        dsimp only at happ
        cases ha₂ : H_src.applyPHeap F₂ γ memo c₂ H₁ with
        | none => simp [ha₂] at happ
        | some p₂ =>
          rcases p₂ with ⟨H₂, r₂⟩
          rw [ha₂] at happ
          dsimp only at happ
          split_ifs at happ with h1 h2
          injection happ with heq
          injection heq with hH hr
          subst hH; subst hr
          obtain ⟨hp₁, hr₁, hnc₁, hcv₁⟩ := ih₁ hsrc hc₁ hm₁ ha₁
          have hsrc₁ : H_src.Prefix H₁ := Heap.prefix_trans hsrc hp₁
          have hm₂ : ∀ w ∈ H_src.polyIdChildren F₂ c₂, memo w < H₁.len :=
            fun w hw ↦ Nat.lt_of_lt_of_le (hm₂0 w hw) hp₁.len_le
          obtain ⟨hp₂, hr₂, hnc₂, hcv₂⟩ := ih₂ hsrc₁ hc₂ hm₂ ha₂
          have hp_push := H₂.prefix_push (.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁ r₂)
            (children_pair_lt h1 h2)
          have hp₁₂ : H₁.Prefix (H₂.push _ (children_pair_lt h1 h2)) :=
            Heap.prefix_trans hp₂ hp_push
          have hp_all : H.Prefix (H₂.push _ (children_pair_lt h1 h2)) :=
            Heap.prefix_trans hp₁ hp₁₂
          have hlt_push := H₂.lt_len_push (.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁ r₂)
            (children_pair_lt h1 h2)
          refine ⟨hp_all, hlt_push, ?_, ?_⟩
          · intro i hi1 hi2
            rw [Heap.len_push] at hi2
            by_cases hiH₁ : i < H₁.len
            · rw [show (H₂.push _ (children_pair_lt h1 h2)).isConstr i = H₁.isConstr i by
                simp [Heap.isConstr_eq_getElem?, hp₁₂.getElem?_eq hiH₁]]
              exact hnc₁ i hi1 hiH₁
            · by_cases hiH₂ : i < H₂.len
              · rw [show (H₂.push _ (children_pair_lt h1 h2)).isConstr i = H₂.isConstr i by
                  simp [Heap.isConstr_eq_getElem?, hp_push.getElem?_eq hiH₂]]
                exact hnc₂ i (Nat.le_of_not_lt hiH₁) hiH₂
              · have hieq : i = H₂.len := by omega
                subst hieq
                simp [Heap.isConstr_eq_getElem?, Heap.getElem_push_self]
          · set Hp := H₂.push (.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁ r₂)
              (children_pair_lt h1 h2)
            have hnot : Hp.isConstr H₂.len = false := by
              simp [Hp, Heap.isConstr_eq_getElem?, Heap.getElem_push_self]
            have hcv_push : Hp.cVerts H₂.len = H₁.cVerts r₁ ∪ H₂.cVerts r₂ := by
              rw [Heap.cVerts_eq_filter]
              rw [Hp.reach_eq hlt_push, Heap.getElem_push_self]
              dsimp only
              rw [H₁.reach_prefix_eq hp₁₂ hr₁, H₂.reach_prefix_eq hp_push hr₂]
              simp only [Finset.filter_insert, Finset.filter_union, hnot, Bool.false_eq_true,
                ↓reduceIte]
              congr 1
              · apply Finset.filter_congr
                intro v hv
                simp [Heap.isConstr_eq_getElem?, hp₁₂.getElem?_eq (H₁.reach_lt_len hr₁ hv)]
              · apply Finset.filter_congr
                intro v hv
                simp [Heap.isConstr_eq_getElem?, hp_push.getElem?_eq (H₂.reach_lt_len hr₂ hv)]
            rw [hcv_push]
            have hcv_u : H_src.cVerts c₁ ∪ H_src.cVerts c₂ ⊆ H_src.cVerts u := by
              intro v hv
              simp only [Heap.cVerts_eq_filter, Finset.mem_union, Finset.mem_filter] at hv ⊢
              rw [H_src.reach_eq hu, hnd]
              rcases hv with ⟨hvr, hvc⟩ | ⟨hvr, hvc⟩
              · exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hvr), hvc⟩
              · exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hvr), hvc⟩
            intro v hv
            simp only [Finset.mem_union] at hv
            rcases hv with hv₁ | hv₂
            · have := hcv₁ hv₁
              simp only [Finset.mem_union, Finset.mem_biUnion] at this ⊢
              rcases this with h1' | ⟨w, hw, hvw⟩
              · exact Or.inl (hcv_u (Finset.mem_union_left _ h1'))
              · exact Or.inr ⟨w, by
                  unfold Heap.polyIdChildren; rw [List.getElem?_eq_getElem hu, hnd]
                  exact Finset.mem_union_left _ hw, hvw⟩
            · have := hcv₂ hv₂
              simp only [Finset.mem_union, Finset.mem_biUnion] at this ⊢
              rcases this with h2' | ⟨w, hw, hvw⟩
              · exact Or.inl (hcv_u (Finset.mem_union_right _ h2'))
              · rw [H.cVerts_prefix_eq hp₁ (hm₂0 w hw)] at hvw
                exact Or.inr ⟨w, by
                  unfold Heap.polyIdChildren; rw [List.getElem?_eq_getElem hu, hnd]
                  exact Finset.mem_union_right _ hw, hvw⟩
    | _ => rw [hnd] at happ; simp at happ
  | sum F₁ F₂ ih₁ ih₂ =>
    unfold Heap.applyPHeap at happ
    rw [List.getElem?_eq_getElem hu] at happ
    cases hnd : H_src.nodes[u]'hu with
    | inj b t₁ t₂ c =>
      rw [hnd] at happ
      have hc : c < H_src.len :=
        Nat.lt_trans (H_src.acyclic u hu c (by simp [hnd])) hu
      cases b with
      | true =>
        dsimp only at happ
        have hm₁ : ∀ w ∈ H_src.polyIdChildren F₁ c, memo w < H.len := by
          intro w hw
          exact hmemo w (by
            unfold Heap.polyIdChildren
            rw [List.getElem?_eq_getElem hu, hnd]
            exact hw)
        cases ha : H_src.applyPHeap F₁ γ memo c H with
        | none => simp [ha] at happ
        | some p =>
          rcases p with ⟨H₁, r₁⟩
          rw [ha] at happ
          dsimp only at happ
          split_ifs at happ with h1
          injection happ with heq
          injection heq with hH hr
          subst hH; subst hr
          obtain ⟨hp₁, hr₁, hnc₁, hcv₁⟩ := ih₁ hsrc hc hm₁ ha
          have hp_push := H₁.prefix_push (.inj true (F₁.applyNorm γ) (F₂.applyNorm γ) r₁)
            (children_inj_lt h1)
          have hp_all := Heap.prefix_trans hp₁ hp_push
          have hlt_push := H₁.lt_len_push (.inj true (F₁.applyNorm γ) (F₂.applyNorm γ) r₁)
            (children_inj_lt h1)
          refine ⟨hp_all, hlt_push, ?_, ?_⟩
          · intro i hi1 hi2
            rw [Heap.len_push] at hi2
            by_cases hiH₁ : i < H₁.len
            · rw [show (H₁.push _ (children_inj_lt h1)).isConstr i = H₁.isConstr i by
                simp [Heap.isConstr_eq_getElem?, hp_push.getElem?_eq hiH₁]]
              exact hnc₁ i hi1 hiH₁
            · have hieq : i = H₁.len := by omega
              subst hieq
              simp [Heap.isConstr_eq_getElem?, Heap.getElem_push_self]
          · set Hp := H₁.push (.inj true (F₁.applyNorm γ) (F₂.applyNorm γ) r₁)
              (children_inj_lt h1)
            have hnot : Hp.isConstr H₁.len = false := by
              simp [Hp, Heap.isConstr_eq_getElem?, Heap.getElem_push_self]
            have hcv_push : Hp.cVerts H₁.len = H₁.cVerts r₁ := by
              rw [Heap.cVerts_eq_filter]
              rw [Hp.reach_eq hlt_push, Heap.getElem_push_self]
              dsimp only
              rw [H₁.reach_prefix_eq hp_push hr₁]
              simp only [Finset.filter_insert, hnot, Bool.false_eq_true, ↓reduceIte]
              apply Finset.filter_congr
              intro v hv
              simp [Heap.isConstr_eq_getElem?, hp_push.getElem?_eq (H₁.reach_lt_len hr₁ hv)]
            rw [hcv_push]
            intro v hv
            have := hcv₁ hv
            simp only [Finset.mem_union, Finset.mem_biUnion] at this ⊢
            rcases this with hc' | ⟨w, hw, hvw⟩
            · refine Or.inl ?_
              simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hc' ⊢
              rw [H_src.reach_eq hu, hnd]
              exact ⟨Finset.mem_insert_of_mem hc'.1, hc'.2⟩
            · exact Or.inr ⟨w, by
                unfold Heap.polyIdChildren; rw [List.getElem?_eq_getElem hu, hnd]; exact hw, hvw⟩
      | false =>
        dsimp only at happ
        have hm₂ : ∀ w ∈ H_src.polyIdChildren F₂ c, memo w < H.len := by
          intro w hw
          exact hmemo w (by
            unfold Heap.polyIdChildren
            rw [List.getElem?_eq_getElem hu, hnd]
            exact hw)
        cases ha : H_src.applyPHeap F₂ γ memo c H with
        | none => simp [ha] at happ
        | some p =>
          rcases p with ⟨H₁, r₁⟩
          rw [ha] at happ
          dsimp only at happ
          split_ifs at happ with h1
          injection happ with heq
          injection heq with hH hr
          subst hH; subst hr
          obtain ⟨hp₁, hr₁, hnc₁, hcv₁⟩ := ih₂ hsrc hc hm₂ ha
          have hp_push := H₁.prefix_push (.inj false (F₁.applyNorm γ) (F₂.applyNorm γ) r₁)
            (children_inj_lt h1)
          have hp_all := Heap.prefix_trans hp₁ hp_push
          have hlt_push := H₁.lt_len_push (.inj false (F₁.applyNorm γ) (F₂.applyNorm γ) r₁)
            (children_inj_lt h1)
          refine ⟨hp_all, hlt_push, ?_, ?_⟩
          · intro i hi1 hi2
            rw [Heap.len_push] at hi2
            by_cases hiH₁ : i < H₁.len
            · rw [show (H₁.push _ (children_inj_lt h1)).isConstr i = H₁.isConstr i by
                simp [Heap.isConstr_eq_getElem?, hp_push.getElem?_eq hiH₁]]
              exact hnc₁ i hi1 hiH₁
            · have hieq : i = H₁.len := by omega
              subst hieq
              simp [Heap.isConstr_eq_getElem?, Heap.getElem_push_self]
          · set Hp := H₁.push (.inj false (F₁.applyNorm γ) (F₂.applyNorm γ) r₁)
              (children_inj_lt h1)
            have hnot : Hp.isConstr H₁.len = false := by
              simp [Hp, Heap.isConstr_eq_getElem?, Heap.getElem_push_self]
            have hcv_push : Hp.cVerts H₁.len = H₁.cVerts r₁ := by
              rw [Heap.cVerts_eq_filter]
              rw [Hp.reach_eq hlt_push, Heap.getElem_push_self]
              dsimp only
              rw [H₁.reach_prefix_eq hp_push hr₁]
              simp only [Finset.filter_insert, hnot, Bool.false_eq_true, ↓reduceIte]
              apply Finset.filter_congr
              intro v hv
              simp [Heap.isConstr_eq_getElem?, hp_push.getElem?_eq (H₁.reach_lt_len hr₁ hv)]
            rw [hcv_push]
            intro v hv
            have := hcv₁ hv
            simp only [Finset.mem_union, Finset.mem_biUnion] at this ⊢
            rcases this with hc' | ⟨w, hw, hvw⟩
            · refine Or.inl ?_
              simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hc' ⊢
              rw [H_src.reach_eq hu, hnd]
              exact ⟨Finset.mem_insert_of_mem hc'.1, hc'.2⟩
            · exact Or.inr ⟨w, by
                unfold Heap.polyIdChildren; rw [List.getElem?_eq_getElem hu, hnd]; exact hw, hvw⟩
    | _ => rw [hnd] at happ; simp at happ

/-- Existence, typing, and normal/safe span bounds for `Heap.applyPHeap`. -/
theorem Heap.applyPHeap_spec {H_src H : Heap} {F : PolyF} {τ γ : NormTy}
    {memo : ℕ → ℕ} {u : ℕ}
    (hsrc : H_src.Prefix H) (hu : H_src.HasType u (F.applyNorm τ))
    (hmemo : ∀ w ∈ H_src.polyIdChildren F u, H.HasType (memo w) γ) :
    ∃ H' r, H_src.applyPHeap F γ memo u H = some (H', r) ∧
      H.Prefix H' ∧ H'.HasType r (F.applyNorm γ) ∧
      H'.cNormSpan (F.applyRTy (RTy.ofNorm γ).toSafe) r ⊆ H_src.cVerts u ∧
      H'.cSafeSpan (F.applyRTy (RTy.ofNorm γ).toSafe) r ⊆
        (H_src.polyIdChildren F u).biUnion (fun w ↦ H.cVerts (memo w)) := by
  induction F using PolyF.recOn' generalizing u H with
  | id =>
    have hmw : H.HasType (memo u) γ := hmemo u (by simp [Heap.polyIdChildren])
    refine ⟨H, memo u, by simp [Heap.applyPHeap, hmw.lt_len], Heap.prefix_refl H, hmw, ?_, ?_⟩
    · rw [H.cNormSpan_of_isSafe (by simp)]
      exact Finset.empty_subset _
    · rw [H.cSafeSpan_of_isSafe (by simp)]
      simp [Heap.polyIdChildren]
  | const A =>
    have hult : u < H.len := Nat.lt_of_lt_of_le hu.lt_len hsrc.len_le
    refine ⟨H, u, by simp [Heap.applyPHeap, hult], Heap.prefix_refl H, hu.mono hsrc, ?_, ?_⟩
    · rw [H.cNormSpan_of_isNormal (by simp), H_src.cVerts_prefix_eq hsrc hu.lt_len]
    · rw [H.cSafeSpan_of_isNormal (by simp)]
      exact Finset.empty_subset _
  | prod F₁ F₂ ih₁ ih₂ =>
    have hult := hu.lt_len
    have hwt := hu
    rw [H_src.hasType_eq hult] at hwt
    cases hnd : H_src.nodes[u]'hult with
    | pair t₁ t₂ c₁ c₂ =>
      rw [hnd] at hwt
      simp only [PolyF.applyNorm_prod,
        NormTy.prod.injEq] at hwt
      obtain ⟨⟨rfl, rfl⟩, hc₁, hc₂⟩ := hwt
      have hm₁ : ∀ w ∈ H_src.polyIdChildren F₁ c₁, H.HasType (memo w) γ := fun w hw ↦
        hmemo w (by
          unfold Heap.polyIdChildren; rw [List.getElem?_eq_getElem hult, hnd]
          exact Finset.mem_union_left _ hw)
      obtain ⟨H₁, r₁, ha₁, hp₁, ht₁, hns₁, hss₁⟩ := ih₁ hsrc hc₁ hm₁
      have hsrc₁ := Heap.prefix_trans hsrc hp₁
      have hm₂0 : ∀ w ∈ H_src.polyIdChildren F₂ c₂, H.HasType (memo w) γ := fun w hw ↦
        hmemo w (by
          unfold Heap.polyIdChildren; rw [List.getElem?_eq_getElem hult, hnd]
          exact Finset.mem_union_right _ hw)
      have hm₂ : ∀ w ∈ H_src.polyIdChildren F₂ c₂, H₁.HasType (memo w) γ :=
        fun w hw ↦ (hm₂0 w hw).mono hp₁
      obtain ⟨H₂, r₂, ha₂, hp₂, ht₂, hns₂, hss₂⟩ := ih₂ hsrc₁ hc₂ hm₂
      have hr₁ : r₁ < H₂.len := Nat.lt_of_lt_of_le ht₁.lt_len hp₂.len_le
      have hr₂ : r₂ < H₂.len := ht₂.lt_len
      let nd := VNode.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁ r₂
      let H' := H₂.push nd (children_pair_lt hr₁ hr₂)
      have hp_push : H₂.Prefix H' := H₂.prefix_push nd (children_pair_lt hr₁ hr₂)
      have hp₁' : H₁.Prefix H' := Heap.prefix_trans hp₂ hp_push
      have hp_all : H.Prefix H' := Heap.prefix_trans hp₁ hp₁'
      have hlt_push : H₂.len < H'.len := H₂.lt_len_push nd (children_pair_lt hr₁ hr₂)
      have hnd' : H'.nodes[H₂.len]'hlt_push = nd := Heap.getElem_push_self _ _ _
      refine ⟨H', H₂.len, ?_, hp_all, ?_, ?_, ?_⟩
      · unfold Heap.applyPHeap
        rw [List.getElem?_eq_getElem hult, hnd]
        dsimp only
        rw [ha₁]
        dsimp only
        rw [ha₂]
        simp [hr₁, hr₂, H', nd]
      · rw [H'.hasType_eq hlt_push, hnd']
        exact ⟨rfl, ht₁.mono hp₁', ht₂.mono hp_push⟩
      · dsimp only [PolyF.applyRTy_id, PolyF.applyRTy_const, PolyF.applyRTy_sum,
        PolyF.applyRTy_prod]
        rw [H'.cNormSpan_pair hlt_push hnd',
          H₁.cNormSpan_prefix_eq hp₁' _ ht₁.lt_len,
          H₂.cNormSpan_prefix_eq hp_push _ ht₂.lt_len]
        have hcv_u : H_src.cVerts c₁ ∪ H_src.cVerts c₂ ⊆ H_src.cVerts u := by
          intro v hv
          simp only [Heap.cVerts_eq_filter, Finset.mem_union, Finset.mem_filter] at hv ⊢
          rw [H_src.reach_eq hult, hnd]
          rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ h1), h2⟩
          · exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ h1), h2⟩
        exact Finset.Subset.trans (Finset.union_subset_union hns₁ hns₂) hcv_u
      · dsimp only [PolyF.applyRTy_id, PolyF.applyRTy_const, PolyF.applyRTy_sum,
        PolyF.applyRTy_prod]
        rw [H'.cSafeSpan_pair hlt_push hnd',
          H₁.cSafeSpan_prefix_eq hp₁' _ ht₁.lt_len,
          H₂.cSafeSpan_prefix_eq hp_push _ ht₂.lt_len]
        intro v hv
        simp only [Finset.mem_union] at hv
        rcases hv with hv₁ | hv₂
        · have := hss₁ hv₁
          simp only [Finset.mem_biUnion] at this ⊢
          obtain ⟨w, hw, hvw⟩ := this
          exact ⟨w, by
            unfold Heap.polyIdChildren; rw [List.getElem?_eq_getElem hult, hnd]
            exact Finset.mem_union_left _ hw, hvw⟩
        · have := hss₂ hv₂
          simp only [Finset.mem_biUnion] at this ⊢
          obtain ⟨w, hw, hvw⟩ := this
          rw [H.cVerts_prefix_eq hp₁ (hm₂0 w hw).lt_len] at hvw
          exact ⟨w, by
            unfold Heap.polyIdChildren; rw [List.getElem?_eq_getElem hult, hnd]
            exact Finset.mem_union_right _ hw, hvw⟩
    | _ => rw [hnd] at hwt; simp at hwt
  | sum F₁ F₂ ih₁ ih₂ =>
    have hult := hu.lt_len
    have hwt := hu
    rw [H_src.hasType_eq hult] at hwt
    cases hnd : H_src.nodes[u]'hult with
    | inj b t₁ t₂ c =>
      rw [hnd] at hwt
      simp only [PolyF.applyNorm_sum,
        NormTy.sum.injEq] at hwt
      obtain ⟨⟨rfl, rfl⟩, hc⟩ := hwt
      cases b with
      | true =>
        have hm₁ : ∀ w ∈ H_src.polyIdChildren F₁ c, H.HasType (memo w) γ := fun w hw ↦
          hmemo w (by unfold Heap.polyIdChildren; rw [List.getElem?_eq_getElem hult, hnd]; exact hw)
        obtain ⟨H₁, r₁, ha₁, hp₁, ht₁, hns₁, hss₁⟩ := ih₁ hsrc hc hm₁
        have hr₁ : r₁ < H₁.len := ht₁.lt_len
        let nd := VNode.inj true (F₁.applyNorm γ) (F₂.applyNorm γ) r₁
        let H' := H₁.push nd (children_inj_lt hr₁)
        have hp_push : H₁.Prefix H' := H₁.prefix_push nd (children_inj_lt hr₁)
        have hp_all : H.Prefix H' := Heap.prefix_trans hp₁ hp_push
        have hlt_push : H₁.len < H'.len := H₁.lt_len_push nd (children_inj_lt hr₁)
        have hnd' : H'.nodes[H₁.len]'hlt_push = nd := Heap.getElem_push_self _ _ _
        refine ⟨H', H₁.len, ?_, hp_all, ?_, ?_, ?_⟩
        · unfold Heap.applyPHeap
          rw [List.getElem?_eq_getElem hult, hnd]
          dsimp only
          rw [ha₁]
          simp [hr₁, H', nd]
        · rw [H'.hasType_eq hlt_push, hnd']
          exact ⟨rfl, ht₁.mono hp_push⟩
        · dsimp only [PolyF.applyRTy_id, PolyF.applyRTy_const, PolyF.applyRTy_sum,
          PolyF.applyRTy_prod]
          rw [H'.cNormSpan_inj hlt_push hnd']
          rw [H₁.cNormSpan_prefix_eq hp_push _ hr₁]
          intro v hv
          have := hns₁ hv
          simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at this ⊢
          rw [H_src.reach_eq hult, hnd]
          exact ⟨Finset.mem_insert_of_mem this.1, this.2⟩
        · dsimp only [PolyF.applyRTy_id, PolyF.applyRTy_const, PolyF.applyRTy_sum,
          PolyF.applyRTy_prod]
          rw [H'.cSafeSpan_inj hlt_push hnd']
          rw [H₁.cSafeSpan_prefix_eq hp_push _ hr₁]
          intro v hv
          have := hss₁ hv
          simp only [Finset.mem_biUnion] at this ⊢
          obtain ⟨w, hw, hvw⟩ := this
          exact ⟨w, by
            unfold Heap.polyIdChildren
            rw [List.getElem?_eq_getElem hult, hnd]
            exact hw, hvw⟩
      | false =>
        have hm₂ : ∀ w ∈ H_src.polyIdChildren F₂ c, H.HasType (memo w) γ := fun w hw ↦
          hmemo w (by unfold Heap.polyIdChildren; rw [List.getElem?_eq_getElem hult, hnd]; exact hw)
        obtain ⟨H₁, r₁, ha₁, hp₁, ht₁, hns₁, hss₁⟩ := ih₂ hsrc hc hm₂
        have hr₁ : r₁ < H₁.len := ht₁.lt_len
        let nd := VNode.inj false (F₁.applyNorm γ) (F₂.applyNorm γ) r₁
        let H' := H₁.push nd (children_inj_lt hr₁)
        have hp_push : H₁.Prefix H' := H₁.prefix_push nd (children_inj_lt hr₁)
        have hp_all : H.Prefix H' := Heap.prefix_trans hp₁ hp_push
        have hlt_push : H₁.len < H'.len := H₁.lt_len_push nd (children_inj_lt hr₁)
        have hnd' : H'.nodes[H₁.len]'hlt_push = nd := Heap.getElem_push_self _ _ _
        refine ⟨H', H₁.len, ?_, hp_all, ?_, ?_, ?_⟩
        · unfold Heap.applyPHeap
          rw [List.getElem?_eq_getElem hult, hnd]
          dsimp only
          rw [ha₁]
          simp [hr₁, H', nd]
        · rw [H'.hasType_eq hlt_push, hnd']
          exact ⟨rfl, ht₁.mono hp_push⟩
        · dsimp only [PolyF.applyRTy_id, PolyF.applyRTy_const, PolyF.applyRTy_sum,
          PolyF.applyRTy_prod]
          rw [H'.cNormSpan_inj hlt_push hnd']
          rw [H₁.cNormSpan_prefix_eq hp_push _ hr₁]
          intro v hv
          have := hns₁ hv
          simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at this ⊢
          rw [H_src.reach_eq hult, hnd]
          exact ⟨Finset.mem_insert_of_mem this.1, this.2⟩
        · dsimp only [PolyF.applyRTy_id, PolyF.applyRTy_const, PolyF.applyRTy_sum,
          PolyF.applyRTy_prod]
          rw [H'.cSafeSpan_inj hlt_push hnd']
          rw [H₁.cSafeSpan_prefix_eq hp_push _ hr₁]
          intro v hv
          have := hss₁ hv
          simp only [Finset.mem_biUnion] at this ⊢
          obtain ⟨w, hw, hvw⟩ := this
          exact ⟨w, by
            unfold Heap.polyIdChildren
            rw [List.getElem?_eq_getElem hult, hnd]
            exact hw, hvw⟩
    | _ => rw [hnd] at hwt; simp at hwt

/-- `applyPHeap` always extends the heap monotonically (without requiring `hmemo`). -/
theorem Heap.applyPHeap_prefix_only {H_src H H' : Heap} {F : PolyF} {γ : NormTy}
    {memo : ℕ → ℕ} {u r : ℕ}
    (happ : H_src.applyPHeap F γ memo u H = some (H', r)) :
    H.Prefix H' ∧ r < H'.len := by
  induction F using PolyF.recOn' generalizing u H H' r with
  | id | const _ =>
    unfold Heap.applyPHeap at happ
    split_ifs at happ with hlt
    injection happ with heq; injection heq with hH hr; subst hH; subst hr
    exact ⟨Heap.prefix_refl _, hlt⟩
  | prod F₁ F₂ ih₁ ih₂ =>
    unfold Heap.applyPHeap at happ
    cases hnd : H_src.nodes[u]? with
    | none => rw [hnd] at happ; simp at happ
    | some nd =>
      rw [hnd] at happ
      cases nd with
      | pair t₁ t₂ c₁ c₂ =>
        dsimp only at happ
        cases ha₁ : H_src.applyPHeap F₁ γ memo c₁ H with
        | none => rw [ha₁] at happ; simp at happ
        | some p₁ =>
          rcases p₁ with ⟨H₁, r₁⟩; rw [ha₁] at happ; dsimp only at happ
          cases ha₂ : H_src.applyPHeap F₂ γ memo c₂ H₁ with
          | none => rw [ha₂] at happ; simp at happ
          | some p₂ =>
            rcases p₂ with ⟨H₂, r₂⟩; rw [ha₂] at happ; dsimp only at happ
            split_ifs at happ with h1 h2
            injection happ with heq; injection heq with hH hr; subst hH; subst hr
            obtain ⟨hp₁, _⟩ := ih₁ ha₁
            obtain ⟨hp₂, _⟩ := ih₂ ha₂
            exact ⟨Heap.prefix_trans (Heap.prefix_trans hp₁ hp₂) (H₂.prefix_push _ _),
              H₂.lt_len_push _ _⟩
      | _ => simp at happ
  | sum F₁ F₂ ih₁ ih₂ =>
    unfold Heap.applyPHeap at happ
    cases hnd : H_src.nodes[u]? with
    | none => rw [hnd] at happ; simp at happ
    | some nd =>
      rw [hnd] at happ
      cases nd with
      | inj b t₁ t₂ c =>
        cases b with
        | true =>
          dsimp only at happ
          cases ha : H_src.applyPHeap F₁ γ memo c H with
          | none => rw [ha] at happ; simp at happ
          | some p =>
            rcases p with ⟨H₁, r₁⟩; rw [ha] at happ; dsimp only at happ
            split_ifs at happ with h1
            injection happ with heq; injection heq with hH hr; subst hH; subst hr
            obtain ⟨hp₁, _⟩ := ih₁ ha
            exact ⟨Heap.prefix_trans hp₁ (H₁.prefix_push _ _), H₁.lt_len_push _ _⟩
        | false =>
          dsimp only at happ
          cases ha : H_src.applyPHeap F₂ γ memo c H with
          | none => rw [ha] at happ; simp at happ
          | some p =>
            rcases p with ⟨H₁, r₁⟩; rw [ha] at happ; dsimp only at happ
            split_ifs at happ with h1
            injection happ with heq; injection heq with hH hr; subst hH; subst hr
            obtain ⟨hp₁, _⟩ := ih₂ ha
            exact ⟨Heap.prefix_trans hp₁ (H₁.prefix_push _ _), H₁.lt_len_push _ _⟩
      | _ => simp at happ

/-! ### Constructor Equations and Semantic API -/

/-- `Env.lookup` on empty environment. -/
@[simp] theorem Env.lookup_nil (x : ℕ) : Env.lookup [] x = none := rfl
/-- `Env.lookup` on cons environment. -/
@[simp] theorem Env.lookup_cons (y r : ℕ) (rest : Env) (x : ℕ) :
    Env.lookup ((y, r) :: rest) x = if x = y then some r else Env.lookup rest x := rfl
/-- `Env.lookup` after `Env.extend`. -/
theorem Env.lookup_extend (θ : Env) (x y r : ℕ) :
    (θ.extend x r).lookup y = if y = x then some r else θ.lookup y := rfl
/-- Semantic equation for `Env.extend`. -/
theorem Env.extend_eq_cons (θ : Env) (x r : ℕ) : θ.extend x r = (x, r) :: θ := rfl
/-- `Heap.nodeTy` via `H.nodes[r]?`. -/
theorem Heap.nodeTy_eq_getElem? (H : Heap) (r : ℕ) :
    H.nodeTy r = match H.nodes[r]? with | some nd => nd.ty | none => .unit := rfl
/-- Semantic equation for `Env.cVertsOf`. -/
theorem Env.cVertsOf_eq_biUnion (H : Heap) (θ : Env) (X : Finset ℕ) :
    Env.cVertsOf H θ X = X.biUnion fun x ↦
      match θ.lookup x with | some r => H.cVerts r | none => ∅ := rfl

/-- `Heap.polyIdChildren` on `.id`. -/
@[simp] theorem Heap.polyIdChildren_id (H : Heap) (u : ℕ) :
    H.polyIdChildren .id u = {u} := rfl
/-- `Heap.polyIdChildren` on `.const A`. -/
@[simp] theorem Heap.polyIdChildren_const (H : Heap) (A : NormTy) (u : ℕ) :
    H.polyIdChildren (.const A) u = ∅ := rfl
/-- `Heap.polyIdChildren` on `.prod F₁ F₂`. -/
theorem Heap.polyIdChildren_prod (H : Heap) (F₁ F₂ : PolyF) (u : ℕ) :
    H.polyIdChildren (.prod F₁ F₂) u =
      match H.nodes[u]? with
      | some (.pair _ _ c₁ c₂) => H.polyIdChildren F₁ c₁ ∪ H.polyIdChildren F₂ c₂
      | _ => ∅ := rfl
/-- `Heap.polyIdChildren` on `.sum F₁ F₂`. -/
theorem Heap.polyIdChildren_sum (H : Heap) (F₁ F₂ : PolyF) (u : ℕ) :
    H.polyIdChildren (.sum F₁ F₂) u =
      match H.nodes[u]? with
      | some (.inj true _ _ c) => H.polyIdChildren F₁ c
      | some (.inj false _ _ c) => H.polyIdChildren F₂ c
      | _ => ∅ := rfl

/-- `Heap.applyPHeap` on `.id`. -/
theorem Heap.applyPHeap_id (H_src : Heap) (γ : NormTy) (memo : ℕ → ℕ) (u : ℕ) (H : Heap) :
    H_src.applyPHeap .id γ memo u H = if memo u < H.len then some (H, memo u) else none := rfl
/-- `Heap.applyPHeap` on `.const A`. -/
theorem Heap.applyPHeap_const (H_src : Heap) (A γ : NormTy) (memo : ℕ → ℕ) (u : ℕ) (H : Heap) :
    H_src.applyPHeap (.const A) γ memo u H = if u < H.len then some (H, u) else none := rfl
/-- `Heap.applyPHeap` on `.prod F₁ F₂`. -/
theorem Heap.applyPHeap_prod (H_src : Heap) (F₁ F₂ : PolyF) (γ : NormTy) (memo : ℕ → ℕ)
    (u : ℕ) (H : Heap) :
    H_src.applyPHeap (.prod F₁ F₂) γ memo u H =
      match H_src.nodes[u]? with
      | some (.pair _ _ c₁ c₂) =>
        match H_src.applyPHeap F₁ γ memo c₁ H with
        | some (H₁, r₁) =>
          match H_src.applyPHeap F₂ γ memo c₂ H₁ with
          | some (H₂, r₂) =>
            if h1 : r₁ < H₂.len then
              if h2 : r₂ < H₂.len then
                some (H₂.push (.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁ r₂)
                  (children_pair_lt h1 h2), H₂.len)
              else none
            else none
          | none => none
        | none => none
      | _ => none := rfl
/-- `Heap.applyPHeap` on `.sum F₁ F₂`. -/
theorem Heap.applyPHeap_sum (H_src : Heap) (F₁ F₂ : PolyF) (γ : NormTy) (memo : ℕ → ℕ)
    (u : ℕ) (H : Heap) :
    H_src.applyPHeap (.sum F₁ F₂) γ memo u H =
      match H_src.nodes[u]? with
      | some (.inj true _ _ c) =>
        match H_src.applyPHeap F₁ γ memo c H with
        | some (H₁, r₁) =>
          if h1 : r₁ < H₁.len then
            some (H₁.push (.inj true (F₁.applyNorm γ) (F₂.applyNorm γ) r₁)
              (children_inj_lt h1), H₁.len)
          else none
        | none => none
      | some (.inj false _ _ c) =>
        match H_src.applyPHeap F₂ γ memo c H with
        | some (H₁, r₁) =>
          if h1 : r₁ < H₁.len then
            some (H₁.push (.inj false (F₁.applyNorm γ) (F₂.applyNorm γ) r₁)
              (children_inj_lt h1), H₁.len)
          else none
        | none => none
      | _ => none := rfl

end Papers.arxiv_2205_10348
