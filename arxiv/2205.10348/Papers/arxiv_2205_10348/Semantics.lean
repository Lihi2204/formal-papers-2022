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

public import Papers.arxiv_2205_10348.PolyHeap
public import Mathlib.Data.Finset.Sort

/-!
# Operational Semantics (Top-Down and Dynamic-Programming) for `S₁⁻`, `RS₁⁻`, and `RS₁.₁⁻`

This module formalizes Sections 3.3, 3.5, and 7 (evaluation rules) of Danner and Royer
(`arXiv:2205.10348`, Figures `fig:Smi:typing:eval` and `f:Rsmii:rev`).

## Main definitions

- `EvalTD`: top-down big-step operational semantics with derivation-tree cost.
- `EvalDP`, `EvalDPFold`: dynamic-programming big-step operational semantics with bottom-up
  memoized `fold_{μP}` over topologically sorted `recNodes`.

## Main results

- `EvalTD.prefix_le`, `EvalTD.det`, `EvalTD.cVerts_new_le_cost`.
- `EvalDP.prefix_le`, `EvalDP.det`, `EvalDP.eraseRS1`, `EvalDP.totality_and_hasType_RS`,
  `EvalDP.totality_and_hasType_S1`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Top-Down Operational Semantics `EvalTD` (Figure `fig:Smi:typing:eval`) -/

/-- Top-down big-step operational semantics `e θ, H ⇓_TD (r, H'), cost`
(Figure `fig:Smi:typing:eval`, `ms.tex:906-978`, Definition `d:cost`(a)). -/
inductive EvalTD : Expr → Env → Heap → ℕ → Heap → ℕ → Prop
  | var {x θ H r} :
      θ.lookup x = some r → r < H.len →
      EvalTD (.var x) θ H r H 1
  | app {x e₀ e₁ θ H r₁ H₁ c₁ r H₂ c₂} :
      EvalTD e₁ θ H r₁ H₁ c₁ →
      EvalTD e₀ (θ.extend x r₁) H₁ r H₂ c₂ →
      EvalTD (.app (.lam x e₀) e₁) θ H r H₂ (1 + c₁ + c₂)
  | unit {θ H} :
      EvalTD .unit θ H H.len (H.push .unit (children_unit_lt' H)) 1
  | pair {e₁ e₂ θ H r₁ H₁ c₁ r₂ H₂ c₂} :
      EvalTD e₁ θ H r₁ H₁ c₁ →
      EvalTD e₂ θ H₁ r₂ H₂ c₂ →
      (h₁ : r₁ < H₂.len) → (h₂ : r₂ < H₂.len) →
      EvalTD (.pair e₁ e₂) θ H H₂.len
        (H₂.push (.pair (H₂.nodeTy r₁) (H₂.nodeTy r₂) r₁ r₂) (children_pair_lt h₁ h₂))
        (1 + c₁ + c₂)
  | proj {fst e θ H r₁ H₁ c₁ t₁ t₂ a b} :
      EvalTD e θ H r₁ H₁ c₁ →
      H₁.nodes[r₁]? = some (.pair t₁ t₂ a b) →
      EvalTD (.proj fst e) θ H (if fst then a else b) H₁ (1 + c₁)
  | inj {left t₁ t₂ e θ H r₁ H₁ c₁} :
      EvalTD e θ H r₁ H₁ c₁ →
      (h₁ : r₁ < H₁.len) →
      EvalTD (.inj left t₁ t₂ e) θ H H₁.len
        (H₁.push (.inj left t₁ t₂ r₁) (children_inj_lt h₁))
        (1 + c₁)
  | case {e₀ x₁ e₁ x₂ e₂ θ H r₀ H₀ c₀ b t₁ t₂ a r H₁ c₁} :
      EvalTD e₀ θ H r₀ H₀ c₀ →
      H₀.nodes[r₀]? = some (.inj b t₁ t₂ a) →
      EvalTD (if b then e₁ else e₂) (θ.extend (if b then x₁ else x₂) a) H₀ r H₁ c₁ →
      EvalTD (.case e₀ x₁ e₁ x₂ e₂) θ H r H₁ (1 + c₀ + c₁)
  | constr {P e θ H r₁ H₁ c₁} :
      EvalTD e θ H r₁ H₁ c₁ →
      (h₁ : r₁ < H₁.len) →
      EvalTD (.constr P e) θ H H₁.len
        (H₁.push (.constr P r₁) (children_constr_lt h₁))
        (1 + c₁)
  | destr {P e θ H r₁ H₁ c₁ a} :
      EvalTD e θ H r₁ H₁ c₁ →
      H₁.nodes[r₁]? = some (.constr P a) →
      EvalTD (.destr P e) θ H a H₁ (1 + c₁)
  | fold {P γ z e₀ e₁ θ H r H' c} :
      EvalTD (.app (.lam z e₀)
        (.app (liftPTyped P P γ (.lam z e₀) (Expr.lam z e₀).varBound) (.destr P e₁)))
        θ H r H' c →
      EvalTD (.fold P γ (.lam z e₀) e₁) θ H r H' (1 + c)
  | constrS {P e θ H r₁ H₁ c₁} :
      EvalTD e θ H r₁ H₁ c₁ →
      (h₁ : r₁ < H₁.len) →
      EvalTD (.constrS P e) θ H H₁.len
        (H₁.push (.constr P r₁) (children_constr_lt h₁))
        (1 + c₁)
  | destrS {P e θ H r₁ H₁ c₁ a} :
      EvalTD e θ H r₁ H₁ c₁ →
      H₁.nodes[r₁]? = some (.constr P a) →
      EvalTD (.destrS P e) θ H a H₁ (1 + c₁)
  | toSafe {e θ H r H' c} :
      EvalTD e θ H r H' c →
      EvalTD (.toSafe e) θ H r H' c
  | toNorm {e θ H r H' c} :
      EvalTD e θ H r H' c →
      EvalTD (.toNorm e) θ H r H' c
  | prim {op e θ H r₁ H₁ c₁} :
      EvalTD e θ H r₁ H₁ c₁ →
      EvalTD (.prim op e) θ H
        (H₁.allocTree (op.evalTree (H₁.unfold r₁))).root
        (H₁.allocTree (op.evalTree (H₁.unfold r₁))).heap
        (1 + c₁ + (op.evalTree (H₁.unfold r₁)).cSize)

/-- Top-down evaluation extends the heap monotonically and yields an in-bounds root. -/
theorem EvalTD.prefix_and_root {e : Expr} {θ : Env} {H H' : Heap} {r c : ℕ}
    (h : EvalTD e θ H r H' c) : H.Prefix H' ∧ r < H'.len := by
  induction h with
  | var _ hlt => exact ⟨Heap.prefix_refl _, hlt⟩
  | app _ _ ih₁ ih₂ => exact ⟨Heap.prefix_trans ih₁.1 ih₂.1, ih₂.2⟩
  | unit => exact ⟨Heap.prefix_push _ _ _, Heap.lt_len_push _ _ _⟩
  | pair _ _ _ _ ih₁ ih₂ =>
    exact ⟨Heap.prefix_trans (Heap.prefix_trans ih₁.1 ih₂.1) (Heap.prefix_push _ _ _),
      Heap.lt_len_push _ _ _⟩
  | @proj fst _ _ _ r₁ H₁ _ t₁ t₂ a b _ hnd ih =>
    refine ⟨ih.1, ?_⟩
    have hr₁ : r₁ < H₁.len := ih.2
    rw [List.getElem?_eq_getElem hr₁, Option.some.injEq] at hnd
    have ha : a < H₁.len := Nat.lt_trans (H₁.acyclic r₁ hr₁ a (by simp [hnd])) hr₁
    have hb : b < H₁.len := Nat.lt_trans (H₁.acyclic r₁ hr₁ b (by simp [hnd])) hr₁
    cases fst <;> assumption
  | inj _ _ ih =>
    exact ⟨Heap.prefix_trans ih.1 (Heap.prefix_push _ _ _), Heap.lt_len_push _ _ _⟩
  | case _ _ _ ih₀ ih₁ => exact ⟨Heap.prefix_trans ih₀.1 ih₁.1, ih₁.2⟩
  | constr _ _ ih | constrS _ _ ih =>
    exact ⟨Heap.prefix_trans ih.1 (Heap.prefix_push _ _ _), Heap.lt_len_push _ _ _⟩
  | @destr P _ _ _ r₁ H₁ _ a _ hnd ih | @destrS P _ _ _ r₁ H₁ _ a _ hnd ih =>
    refine ⟨ih.1, ?_⟩
    have hr₁ : r₁ < H₁.len := ih.2
    rw [List.getElem?_eq_getElem hr₁, Option.some.injEq] at hnd
    exact Nat.lt_trans (H₁.acyclic r₁ hr₁ a (by simp [hnd])) hr₁
  | fold _ ih | toSafe _ ih | toNorm _ ih => exact ih
  | prim _ ih =>
    exact ⟨Heap.prefix_trans ih.1 (AllocRes.prefix_le _), AllocRes.root_lt _⟩

theorem EvalTD.prefix_le {e : Expr} {θ : Env} {H H' : Heap} {r c : ℕ}
    (h : EvalTD e θ H r H' c) : H.Prefix H' := h.prefix_and_root.1

theorem EvalTD.root_lt {e : Expr} {θ : Env} {H H' : Heap} {r c : ℕ}
    (h : EvalTD e θ H r H' c) : r < H'.len := h.prefix_and_root.2

/-- Top-down evaluation is deterministic. -/
theorem EvalTD.det {e : Expr} {θ : Env} {H H₁ H₂ : Heap} {r₁ r₂ c₁ c₂ : ℕ}
    (h₁ : EvalTD e θ H r₁ H₁ c₁) (h₂ : EvalTD e θ H r₂ H₂ c₂) :
    r₁ = r₂ ∧ H₁ = H₂ ∧ c₁ = c₂ := by
  induction h₁ generalizing r₂ H₂ c₂ with
  | var hlu _ =>
    cases h₂ with
    | var hlu' _ =>
      rw [hlu] at hlu'; injection hlu' with hr; exact ⟨hr, rfl, rfl⟩
  | app _ _ ih₁ ih₂ =>
    cases h₂ with
    | app ha hb =>
      obtain ⟨rfl, rfl, rfl⟩ := ih₁ ha
      obtain ⟨rfl, rfl, rfl⟩ := ih₂ hb
      exact ⟨rfl, rfl, rfl⟩
  | unit =>
    cases h₂ with
    | unit => exact ⟨rfl, rfl, rfl⟩
  | pair _ _ _ _ ih₁ ih₂ =>
    cases h₂ with
    | pair ha hb _ _ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih₁ ha
      obtain ⟨rfl, rfl, rfl⟩ := ih₂ hb
      exact ⟨rfl, rfl, rfl⟩
  | proj _ hnd ih =>
    cases h₂ with
    | proj ha hnd' =>
      obtain ⟨rfl, rfl, rfl⟩ := ih ha
      rw [hnd] at hnd'; injection hnd' with heq; injection heq with _ _ ha' hb'
      subst ha'; subst hb'; exact ⟨rfl, rfl, rfl⟩
  | inj _ _ ih =>
    cases h₂ with
    | inj ha _ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih ha
      exact ⟨rfl, rfl, rfl⟩
  | case _ hnd _ ih₀ ih₁ =>
    cases h₂ with
    | case ha hnd' hb =>
      obtain ⟨rfl, rfl, rfl⟩ := ih₀ ha
      rw [hnd] at hnd'; injection hnd' with heq; injection heq with hb' _ _ ha'
      subst hb'; subst ha'
      obtain ⟨rfl, rfl, rfl⟩ := ih₁ hb
      exact ⟨rfl, rfl, rfl⟩
  | constr _ _ ih =>
    cases h₂ with
    | constr ha _ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih ha
      exact ⟨rfl, rfl, rfl⟩
  | destr _ hnd ih =>
    cases h₂ with
    | destr ha hnd' =>
      obtain ⟨rfl, rfl, rfl⟩ := ih ha
      rw [hnd] at hnd'; injection hnd' with heq; injection heq with _ ha'
      subst ha'; exact ⟨rfl, rfl, rfl⟩
  | fold _ ih =>
    cases h₂ with
    | fold ha =>
      obtain ⟨rfl, rfl, rfl⟩ := ih ha
      exact ⟨rfl, rfl, rfl⟩
  | constrS _ _ ih =>
    cases h₂ with
    | constrS ha _ =>
      obtain ⟨rfl, rfl, rfl⟩ := ih ha
      exact ⟨rfl, rfl, rfl⟩
  | destrS _ hnd ih =>
    cases h₂ with
    | destrS ha hnd' =>
      obtain ⟨rfl, rfl, rfl⟩ := ih ha
      rw [hnd] at hnd'; injection hnd' with heq; injection heq with _ ha'
      subst ha'; exact ⟨rfl, rfl, rfl⟩
  | toSafe _ ih =>
    cases h₂ with
    | toSafe ha => exact ih ha
  | toNorm _ ih =>
    cases h₂ with
    | toNorm ha => exact ih ha
  | prim _ ih =>
    cases h₂ with
    | prim ha =>
      obtain ⟨rfl, rfl, rfl⟩ := ih ha
      exact ⟨rfl, rfl, rfl⟩

/-- Every newly allocated constructor vertex during `EvalTD` is charged to the derivation cost
(core of Lemma `l:costs`(a) for TD, `ms.tex:1375-1380`). -/
theorem EvalTD.cVerts_new_le_cost {e : Expr} {θ : Env} {H H' : Heap} {r c : ℕ}
    (h : EvalTD e θ H r H' c) :
    ((Finset.range H'.len).filter (fun u ↦ H.len ≤ u ∧ H'.isConstr u)).card ≤ c := by
  induction h with
  | @var x θ H r _ _ =>
    have hempty : (Finset.range H.len).filter (fun u ↦ H.len ≤ u ∧ H.isConstr u) = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [hempty]; simp
  | @unit θ H =>
    have hsub : (Finset.range (H.push .unit (children_unit_lt' H)).len).filter
        (fun u ↦ H.len ≤ u ∧ (H.push .unit (children_unit_lt' H)).isConstr u) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, Heap.len_push, Finset.notMem_empty,
        iff_false, not_and]
      intro hlt hge hcon
      have hueq : u = H.len := by omega
      subst hueq
      simp [Heap.isConstr_eq_getElem?, Heap.getElem_push_self] at hcon
    rw [hsub]; simp
  | @app _ _ _ _ H _ H₁ _ _ H₂ _ h₁ h₂ ih₁ ih₂ =>
    have hp₂ := h₂.prefix_le
    have hsplit : (Finset.range H₂.len).filter (fun u ↦ H.len ≤ u ∧ H₂.isConstr u) ⊆
        (Finset.range H₁.len).filter (fun u ↦ H.len ≤ u ∧ H₁.isConstr u) ∪
        (Finset.range H₂.len).filter (fun u ↦ H₁.len ≤ u ∧ H₂.isConstr u) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hu ⊢
      by_cases hu₁ : u < H₁.len
      · refine Or.inl ⟨hu₁, hu.2.1, ?_⟩
        have heq : H₂.isConstr u = H₁.isConstr u := by simp [Heap.isConstr_eq_getElem?,
          hp₂.getElem?_eq hu₁]
        rw [← heq]; exact hu.2.2
      · exact Or.inr ⟨hu.1, Nat.le_of_not_lt hu₁, hu.2.2⟩
    have := le_trans (Finset.card_le_card hsplit) (Finset.card_union_le _ _)
    omega
  | pair h₁ h₂ hlt₁ hlt₂ ih₁ ih₂ =>
    rename_i e₁ e₂ θ H r₁ H₁ c₁ r₂ H₂ c₂
    have hp₁ := h₁.prefix_le
    have hp₂ := h₂.prefix_le
    set Hp := H₂.push (.pair (H₂.nodeTy r₁) (H₂.nodeTy r₂) r₁ r₂) (children_pair_lt hlt₁ hlt₂)
    have hpp : H₂.Prefix Hp := H₂.prefix_push _ _
    have hp₁p : H₁.Prefix Hp := Heap.prefix_trans hp₂ hpp
    have hsub : (Finset.range Hp.len).filter (fun u ↦ H.len ≤ u ∧ Hp.isConstr u) ⊆
        (Finset.range H₁.len).filter (fun u ↦ H.len ≤ u ∧ H₁.isConstr u) ∪
        (Finset.range H₂.len).filter (fun u ↦ H₁.len ≤ u ∧ H₂.isConstr u) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hu ⊢
      have hlenp : Hp.len = H₂.len + 1 := Heap.len_push _ _ _
      by_cases hu₁ : u < H₁.len
      · refine Or.inl ⟨hu₁, hu.2.1, ?_⟩
        have heq : Hp.isConstr u = H₁.isConstr u := by simp [Heap.isConstr_eq_getElem?,
          hp₁p.getElem?_eq hu₁]
        rw [← heq]; exact hu.2.2
      · by_cases hu₂ : u < H₂.len
        · refine Or.inr ⟨hu₂, Nat.le_of_not_lt hu₁, ?_⟩
          have heq : Hp.isConstr u = H₂.isConstr u := by simp [Heap.isConstr_eq_getElem?,
            hpp.getElem?_eq hu₂]
          rw [← heq]; exact hu.2.2
        · have hueq : u = H₂.len := by omega
          subst hueq
          have hnot : Hp.isConstr H₂.len = false := by
            simp [Hp, Heap.isConstr_eq_getElem?, Heap.getElem_push_self]
          exact absurd hu.2.2 (by simp [hnot])
    have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  | proj _ _ ih | destr _ _ ih | destrS _ _ ih | fold _ ih => omega
  | toSafe _ ih | toNorm _ ih => exact ih
  | inj h₁ hlt₁ ih =>
    rename_i left t₁ t₂ e θ H r₁ H₁ c₁
    set Hp := H₁.push (.inj left t₁ t₂ r₁) (children_inj_lt hlt₁)
    have hpp : H₁.Prefix Hp := H₁.prefix_push _ _
    have hsub : (Finset.range Hp.len).filter (fun u ↦ H.len ≤ u ∧ Hp.isConstr u) ⊆
        (Finset.range H₁.len).filter (fun u ↦ H.len ≤ u ∧ H₁.isConstr u) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
      have hlenp : Hp.len = H₁.len + 1 := Heap.len_push _ _ _
      by_cases hu₁ : u < H₁.len
      · refine ⟨hu₁, hu.2.1, ?_⟩
        have heq : Hp.isConstr u = H₁.isConstr u := by simp [Heap.isConstr_eq_getElem?,
          hpp.getElem?_eq hu₁]
        rw [← heq]; exact hu.2.2
      · have hueq : u = H₁.len := by omega
        subst hueq
        have hnot : Hp.isConstr H₁.len = false := by
          simp [Hp, Heap.isConstr_eq_getElem?, Heap.getElem_push_self]
        exact absurd hu.2.2 (by simp [hnot])
    have := Finset.card_le_card hsub
    omega
  | @case _ _ _ _ _ _ H _ H₀ _ _ _ _ _ _ H₁ _ h₀ _ h₁ ih₀ ih₁ =>
    have hp₁ := h₁.prefix_le
    have hsub : (Finset.range H₁.len).filter (fun u ↦ H.len ≤ u ∧ H₁.isConstr u) ⊆
        (Finset.range H₀.len).filter (fun u ↦ H.len ≤ u ∧ H₀.isConstr u) ∪
        (Finset.range H₁.len).filter (fun u ↦ H₀.len ≤ u ∧ H₁.isConstr u) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hu ⊢
      by_cases hu₀ : u < H₀.len
      · refine Or.inl ⟨hu₀, hu.2.1, ?_⟩
        have heq : H₁.isConstr u = H₀.isConstr u := by simp [Heap.isConstr_eq_getElem?,
          hp₁.getElem?_eq hu₀]
        rw [← heq]; exact hu.2.2
      · exact Or.inr ⟨hu.1, Nat.le_of_not_lt hu₀, hu.2.2⟩
    have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  | @constr P e θ H r₁ H₁ c₁ h₁ hlt₁ ih | @constrS P e θ H r₁ H₁ c₁ h₁ hlt₁ ih =>
    set Hp := H₁.push (.constr P r₁) (children_constr_lt hlt₁)
    have hpp : H₁.Prefix Hp := H₁.prefix_push _ _
    have hsub : (Finset.range Hp.len).filter (fun u ↦ H.len ≤ u ∧ Hp.isConstr u) ⊆
        insert H₁.len ((Finset.range H₁.len).filter (fun u ↦ H.len ≤ u ∧ H₁.isConstr u)) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert] at hu ⊢
      have hlenp : Hp.len = H₁.len + 1 := Heap.len_push _ _ _
      by_cases hu₁ : u < H₁.len
      · refine Or.inr ⟨hu₁, hu.2.1, ?_⟩
        have heq : Hp.isConstr u = H₁.isConstr u := by simp [Heap.isConstr_eq_getElem?,
          hpp.getElem?_eq hu₁]
        rw [← heq]; exact hu.2.2
      · exact Or.inl (by omega)
    have := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    omega
  | @prim op e θ H r₁ H₁ c₁ h₁ ih =>
    set t := op.evalTree (H₁.unfold r₁)
    set res := H₁.allocTree t
    have hspec := H₁.allocTree_spec t
    have hp := res.prefix_le
    have hsub : (Finset.range res.heap.len).filter (fun u ↦ H.len ≤ u ∧ res.heap.isConstr u) ⊆
        (Finset.range H₁.len).filter (fun u ↦ H.len ≤ u ∧ H₁.isConstr u) ∪
        res.heap.cVerts res.root := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hu ⊢
      by_cases hu₁ : u < H₁.len
      · refine Or.inl ⟨hu₁, hu.2.1, ?_⟩
        have heq : res.heap.isConstr u = H₁.isConstr u := by
          simp [Heap.isConstr_eq_getElem?, hp.getElem?_eq hu₁]
        rw [← heq]; exact hu.2.2
      · refine Or.inr ?_
        simp only [Heap.cVerts_eq_filter, Finset.mem_filter]
        exact ⟨H₁.allocTree_new_mem_reach t (Nat.le_of_not_lt hu₁) hu.1, hu.2.2⟩
    have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hsz : (res.heap.cVerts res.root).card = t.cSize := hspec.2.2.1
    omega

/-! ### Dynamic-Programming Operational Semantics `EvalDP` (`§3.5`, `§A.2–A.4`) -/

mutual
/-- Dynamic-programming big-step operational semantics `e θ, H ⇓_DP (r, H'), cost`
evaluating `fold_{μP}` bottom-up with memoization over topologically sorted `recNodes`. -/
inductive EvalDP : Expr → Env → Heap → ℕ → Heap → ℕ → Prop
  | var {x θ H r} :
      θ.lookup x = some r → r < H.len →
      EvalDP (.var x) θ H r H 1
  | app {x e₀ e₁ θ H r₁ H₁ c₁ r H₂ c₂} :
      EvalDP e₁ θ H r₁ H₁ c₁ →
      EvalDP e₀ (θ.extend x r₁) H₁ r H₂ c₂ →
      EvalDP (.app (.lam x e₀) e₁) θ H r H₂ (1 + c₁ + c₂)
  | unit {θ H} :
      EvalDP .unit θ H H.len (H.push .unit (children_unit_lt' H)) 1
  | pair {e₁ e₂ θ H r₁ H₁ c₁ r₂ H₂ c₂} :
      EvalDP e₁ θ H r₁ H₁ c₁ →
      EvalDP e₂ θ H₁ r₂ H₂ c₂ →
      (h₁ : r₁ < H₂.len) → (h₂ : r₂ < H₂.len) →
      EvalDP (.pair e₁ e₂) θ H H₂.len
        (H₂.push (.pair (H₂.nodeTy r₁) (H₂.nodeTy r₂) r₁ r₂) (children_pair_lt h₁ h₂))
        (1 + c₁ + c₂)
  | proj {fst e θ H r₁ H₁ c₁ t₁ t₂ a b} :
      EvalDP e θ H r₁ H₁ c₁ →
      H₁.nodes[r₁]? = some (.pair t₁ t₂ a b) →
      EvalDP (.proj fst e) θ H (if fst then a else b) H₁ (1 + c₁)
  | inj {left t₁ t₂ e θ H r₁ H₁ c₁} :
      EvalDP e θ H r₁ H₁ c₁ →
      (h₁ : r₁ < H₁.len) →
      EvalDP (.inj left t₁ t₂ e) θ H H₁.len
        (H₁.push (.inj left t₁ t₂ r₁) (children_inj_lt h₁))
        (1 + c₁)
  | case {e₀ x₁ e₁ x₂ e₂ θ H r₀ H₀ c₀ b t₁ t₂ a r H₁ c₁} :
      EvalDP e₀ θ H r₀ H₀ c₀ →
      H₀.nodes[r₀]? = some (.inj b t₁ t₂ a) →
      EvalDP (if b then e₁ else e₂) (θ.extend (if b then x₁ else x₂) a) H₀ r H₁ c₁ →
      EvalDP (.case e₀ x₁ e₁ x₂ e₂) θ H r H₁ (1 + c₀ + c₁)
  | constr {P e θ H r₁ H₁ c₁} :
      EvalDP e θ H r₁ H₁ c₁ →
      (h₁ : r₁ < H₁.len) →
      EvalDP (.constr P e) θ H H₁.len
        (H₁.push (.constr P r₁) (children_constr_lt h₁))
        (1 + c₁)
  | destr {P e θ H r₁ H₁ c₁ a} :
      EvalDP e θ H r₁ H₁ c₁ →
      H₁.nodes[r₁]? = some (.constr P a) →
      EvalDP (.destr P e) θ H a H₁ (1 + c₁)
  | fold {P γ z e₀ e₁ θ H r₁ H₁ c₁ memo H₂ c₂} :
      EvalDP e₁ θ H r₁ H₁ c₁ →
      EvalDPFold H₁ P γ z e₀ θ ((H₁.recNodes P r₁).sort (· ≤ ·)) H₁ (fun _ ↦ 0) memo H₂ c₂ →
      r₁ ∈ H₁.recNodes P r₁ →
      EvalDP (.fold P γ (.lam z e₀) e₁) θ H (memo r₁) H₂ (1 + c₁ + c₂)
  | constrS {P e θ H r₁ H₁ c₁} :
      EvalDP e θ H r₁ H₁ c₁ →
      (h₁ : r₁ < H₁.len) →
      EvalDP (.constrS P e) θ H H₁.len
        (H₁.push (.constr P r₁) (children_constr_lt h₁))
        (1 + c₁)
  | destrS {P e θ H r₁ H₁ c₁ a} :
      EvalDP e θ H r₁ H₁ c₁ →
      H₁.nodes[r₁]? = some (.constr P a) →
      EvalDP (.destrS P e) θ H a H₁ (1 + c₁)
  | toSafe {e θ H r H' c} :
      EvalDP e θ H r H' c →
      EvalDP (.toSafe e) θ H r H' c
  | toNorm {e θ H r H' c} :
      EvalDP e θ H r H' c →
      EvalDP (.toNorm e) θ H r H' c
  | prim {op e θ H r₁ H₁ c₁} :
      EvalDP e θ H r₁ H₁ c₁ →
      EvalDP (.prim op e) θ H
        (H₁.allocTree (op.evalTree (H₁.unfold r₁))).root
        (H₁.allocTree (op.evalTree (H₁.unfold r₁))).heap
        (1 + c₁ + (op.evalTree (H₁.unfold r₁)).cSize)

/-- Step-by-step bottom-up memoized fold loop for `EvalDP`. -/
inductive EvalDPFold :
    Heap → PolyF → NormTy → ℕ → Expr → Env →
    List ℕ → Heap → (ℕ → ℕ) → (ℕ → ℕ) → Heap → ℕ → Prop
  | nil {H_src P γ z e₀ θ H memo} :
      EvalDPFold H_src P γ z e₀ θ [] H memo memo H 0
  | cons {H_src P γ z e₀ θ w ws H memo H_arg r_arg H_next r_w c_step memo' H_fin c_rest c_w} :
      H_src.nodes[w]? = some (.constr P c_w) →
      H_src.applyPHeap P γ memo c_w H = some (H_arg, r_arg) →
      EvalDP e₀ (θ.extend z r_arg) H_arg r_w H_next c_step →
      EvalDPFold H_src P γ z e₀ θ ws H_next (Function.update memo w r_w) memo' H_fin c_rest →
      EvalDPFold H_src P γ z e₀ θ (w :: ws) H memo memo' H_fin (1 + c_step + c_rest)
end

/-- Mutual prefix monotonicity and root bounds for `EvalDP` and `EvalDPFold`. -/
theorem EvalDP.prefix_and_root_mutual :
    (∀ {e θ H r H' c}, EvalDP e θ H r H' c → H.Prefix H' ∧ r < H'.len) ∧
    (∀ {H_src P γ z e₀ θ ws H memo memo' H_fin c},
      EvalDPFold H_src P γ z e₀ θ ws H memo memo' H_fin c →
      H.Prefix H_fin ∧
      (∀ w ∈ ws, memo' w < H_fin.len) ∧
      (∀ w, w ∉ ws → memo' w = memo w)) := by
  refine ⟨?_, ?_⟩
  · intro e θ H r H' c h
    exact (EvalDP.rec
      (motive_1 := fun _ _ H r H' _ _ ↦ H.Prefix H' ∧ r < H'.len)
      (motive_2 := fun _ _ _ _ _ _ ws H memo memo' H_fin _ _ ↦
        H.Prefix H_fin ∧ (∀ w ∈ ws, memo' w < H_fin.len) ∧ (∀ w, w ∉ ws → memo' w = memo w))
      (fun _ hlt ↦ ⟨Heap.prefix_refl _, hlt⟩)
      (fun _ _ ih₁ ih₂ ↦ ⟨Heap.prefix_trans ih₁.1 ih₂.1, ih₂.2⟩)
      ⟨Heap.prefix_push _ _ _, Heap.lt_len_push _ _ _⟩
      (fun _ _ _ _ ih₁ ih₂ ↦
        ⟨Heap.prefix_trans (Heap.prefix_trans ih₁.1 ih₂.1) (Heap.prefix_push _ _ _),
          Heap.lt_len_push _ _ _⟩)
      (fun {fst _ _ _ r₁ H₁ _ t₁ t₂ a b} _ hnd ih ↦ by
        refine ⟨ih.1, ?_⟩
        rw [List.getElem?_eq_getElem ih.2, Option.some.injEq] at hnd
        have ha : a < H₁.len :=
          Nat.lt_trans (H₁.acyclic r₁ ih.2 a (by simp [hnd])) ih.2
        have hb : b < H₁.len :=
          Nat.lt_trans (H₁.acyclic r₁ ih.2 b (by simp [hnd])) ih.2
        cases fst <;> assumption)
      (fun _ _ ih ↦ ⟨Heap.prefix_trans ih.1 (Heap.prefix_push _ _ _), Heap.lt_len_push _ _ _⟩)
      (fun _ _ _ ih₀ ih₁ ↦ ⟨Heap.prefix_trans ih₀.1 ih₁.1, ih₁.2⟩)
      (fun _ _ ih ↦ ⟨Heap.prefix_trans ih.1 (Heap.prefix_push _ _ _), Heap.lt_len_push _ _ _⟩)
      (fun {_ _ _ _ r₁ H₁ _ a} _ hnd ih ↦ by
        refine ⟨ih.1, ?_⟩
        rw [List.getElem?_eq_getElem ih.2, Option.some.injEq] at hnd
        exact Nat.lt_trans (H₁.acyclic r₁ ih.2 a (by simp [hnd])) ih.2)
      (fun {P _ _ _ _ _ _ r₁ H₁ _ _ _ _} _ _ hr₁ ih₁ ih₂ ↦
        ⟨Heap.prefix_trans ih₁.1 ih₂.1, ih₂.2.1 r₁ ((Finset.mem_sort _).mpr hr₁)⟩)
      (fun _ _ ih ↦ ⟨Heap.prefix_trans ih.1 (Heap.prefix_push _ _ _), Heap.lt_len_push _ _ _⟩)
      (fun {_ _ _ _ r₁ H₁ _ a} _ hnd ih ↦ by
        refine ⟨ih.1, ?_⟩
        rw [List.getElem?_eq_getElem ih.2, Option.some.injEq] at hnd
        exact Nat.lt_trans (H₁.acyclic r₁ ih.2 a (by simp [hnd])) ih.2)
      (fun _ ih ↦ ih)
      (fun _ ih ↦ ih)
      (fun _ ih ↦ ⟨Heap.prefix_trans ih.1 (AllocRes.prefix_le _), AllocRes.root_lt _⟩)
      (fun {_ _ _ _ _ _ _ _} ↦
        ⟨Heap.prefix_refl _, fun _ h ↦ False.elim (List.not_mem_nil h), fun _ _ ↦ rfl⟩)
      (fun {H_src P γ z e₀ θ w ws H memo H_arg r_arg H_next r_w _ memo' H_fin _ _}
          _ happ _ _ ih_step ih_rest ↦ by
        obtain ⟨hp_arg, _⟩ := Heap.applyPHeap_prefix_only happ
        refine ⟨Heap.prefix_trans (Heap.prefix_trans hp_arg ih_step.1) ih_rest.1, ?_, ?_⟩
        · intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with huw | huws
          · subst u
            by_cases hmem : w ∈ ws
            · exact ih_rest.2.1 w hmem
            · rw [ih_rest.2.2 w hmem, Function.update_self]
              exact Nat.lt_of_lt_of_le ih_step.2 ih_rest.1.len_le
          · exact ih_rest.2.1 u huws
        · intro u hu
          simp only [List.mem_cons, not_or] at hu
          rw [ih_rest.2.2 u hu.2, Function.update_of_ne hu.1])
      h)
  · intro H_src P γ z e₀ θ ws H memo memo' H_fin c h
    exact (EvalDPFold.rec
      (motive_1 := fun _ _ H r H' _ _ ↦ H.Prefix H' ∧ r < H'.len)
      (motive_2 := fun _ _ _ _ _ _ ws H memo memo' H_fin _ _ ↦
        H.Prefix H_fin ∧ (∀ w ∈ ws, memo' w < H_fin.len) ∧ (∀ w, w ∉ ws → memo' w = memo w))
      (fun _ hlt ↦ ⟨Heap.prefix_refl _, hlt⟩)
      (fun _ _ ih₁ ih₂ ↦ ⟨Heap.prefix_trans ih₁.1 ih₂.1, ih₂.2⟩)
      ⟨Heap.prefix_push _ _ _, Heap.lt_len_push _ _ _⟩
      (fun _ _ _ _ ih₁ ih₂ ↦
        ⟨Heap.prefix_trans (Heap.prefix_trans ih₁.1 ih₂.1) (Heap.prefix_push _ _ _),
          Heap.lt_len_push _ _ _⟩)
      (fun {fst _ _ _ r₁ H₁ _ t₁ t₂ a b} _ hnd ih ↦ by
        refine ⟨ih.1, ?_⟩
        rw [List.getElem?_eq_getElem ih.2, Option.some.injEq] at hnd
        have ha : a < H₁.len :=
          Nat.lt_trans (H₁.acyclic r₁ ih.2 a (by simp [hnd])) ih.2
        have hb : b < H₁.len :=
          Nat.lt_trans (H₁.acyclic r₁ ih.2 b (by simp [hnd])) ih.2
        cases fst <;> assumption)
      (fun _ _ ih ↦ ⟨Heap.prefix_trans ih.1 (Heap.prefix_push _ _ _), Heap.lt_len_push _ _ _⟩)
      (fun _ _ _ ih₀ ih₁ ↦ ⟨Heap.prefix_trans ih₀.1 ih₁.1, ih₁.2⟩)
      (fun _ _ ih ↦ ⟨Heap.prefix_trans ih.1 (Heap.prefix_push _ _ _), Heap.lt_len_push _ _ _⟩)
      (fun {_ _ _ _ r₁ H₁ _ a} _ hnd ih ↦ by
        refine ⟨ih.1, ?_⟩
        rw [List.getElem?_eq_getElem ih.2, Option.some.injEq] at hnd
        exact Nat.lt_trans (H₁.acyclic r₁ ih.2 a (by simp [hnd])) ih.2)
      (fun {P _ _ _ _ _ _ r₁ H₁ _ _ _ _} _ _ hr₁ ih₁ ih₂ ↦
        ⟨Heap.prefix_trans ih₁.1 ih₂.1, ih₂.2.1 r₁ ((Finset.mem_sort _).mpr hr₁)⟩)
      (fun _ _ ih ↦ ⟨Heap.prefix_trans ih.1 (Heap.prefix_push _ _ _), Heap.lt_len_push _ _ _⟩)
      (fun {_ _ _ _ r₁ H₁ _ a} _ hnd ih ↦ by
        refine ⟨ih.1, ?_⟩
        rw [List.getElem?_eq_getElem ih.2, Option.some.injEq] at hnd
        exact Nat.lt_trans (H₁.acyclic r₁ ih.2 a (by simp [hnd])) ih.2)
      (fun _ ih ↦ ih)
      (fun _ ih ↦ ih)
      (fun _ ih ↦ ⟨Heap.prefix_trans ih.1 (AllocRes.prefix_le _), AllocRes.root_lt _⟩)
      (fun {_ _ _ _ _ _ _ _} ↦
        ⟨Heap.prefix_refl _, fun _ h ↦ False.elim (List.not_mem_nil h), fun _ _ ↦ rfl⟩)
      (fun {H_src P γ z e₀ θ w ws H memo H_arg r_arg H_next r_w _ memo' H_fin _ _}
          _ happ _ _ ih_step ih_rest ↦ by
        obtain ⟨hp_arg, _⟩ := Heap.applyPHeap_prefix_only happ
        refine ⟨Heap.prefix_trans (Heap.prefix_trans hp_arg ih_step.1) ih_rest.1, ?_, ?_⟩
        · intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with huw | huws
          · subst u
            by_cases hmem : w ∈ ws
            · exact ih_rest.2.1 w hmem
            · rw [ih_rest.2.2 w hmem, Function.update_self]
              exact Nat.lt_of_lt_of_le ih_step.2 ih_rest.1.len_le
          · exact ih_rest.2.1 u huws
        · intro u hu
          simp only [List.mem_cons, not_or] at hu
          rw [ih_rest.2.2 u hu.2, Function.update_of_ne hu.1])
      h)

theorem EvalDP.prefix_le {e : Expr} {θ : Env} {H H' : Heap} {r c : ℕ}
    (h : EvalDP e θ H r H' c) : H.Prefix H' := (EvalDP.prefix_and_root_mutual.1 h).1

theorem EvalDP.root_lt {e : Expr} {θ : Env} {H H' : Heap} {r c : ℕ}
    (h : EvalDP e θ H r H' c) : r < H'.len := (EvalDP.prefix_and_root_mutual.1 h).2

theorem EvalDPFold.prefix_le {H_src : Heap} {P : PolyF} {γ : NormTy} {z : ℕ} {e₀ : Expr} {θ : Env}
    {ws : List ℕ} {H H_fin : Heap} {memo memo' : ℕ → ℕ} {c : ℕ}
    (h : EvalDPFold H_src P γ z e₀ θ ws H memo memo' H_fin c) : H.Prefix H_fin :=
  (EvalDP.prefix_and_root_mutual.2 h).1

/-- Mutual determinism of `EvalDP` and `EvalDPFold`. -/
theorem EvalDP.det_mutual :
    (∀ {e θ H r₁ H₁ c₁}, EvalDP e θ H r₁ H₁ c₁ →
      ∀ {r₂ H₂ c₂}, EvalDP e θ H r₂ H₂ c₂ → r₁ = r₂ ∧ H₁ = H₂ ∧ c₁ = c₂) ∧
    (∀ {H_src P γ z e₀ θ ws H memo memo₁ H₁ c₁},
      EvalDPFold H_src P γ z e₀ θ ws H memo memo₁ H₁ c₁ →
      ∀ {memo₂ H₂ c₂}, EvalDPFold H_src P γ z e₀ θ ws H memo memo₂ H₂ c₂ →
        memo₁ = memo₂ ∧ H₁ = H₂ ∧ c₁ = c₂) := by
  have hrec : ∀ {e θ H r₁ H₁ c₁}, EvalDP e θ H r₁ H₁ c₁ →
      ∀ {r₂ H₂ c₂}, EvalDP e θ H r₂ H₂ c₂ → r₁ = r₂ ∧ H₁ = H₂ ∧ c₁ = c₂ := by
    intro e θ H r₁ H₁ c₁ h₁
    exact EvalDP.rec
      (motive_1 := fun e θ H r₁ H₁ c₁ _ ↦
        ∀ {r₂ H₂ c₂}, EvalDP e θ H r₂ H₂ c₂ → r₁ = r₂ ∧ H₁ = H₂ ∧ c₁ = c₂)
      (motive_2 := fun H_src P γ z e₀ θ ws H memo memo₁ H₁ c₁ _ ↦
        ∀ {memo₂ H₂ c₂}, EvalDPFold H_src P γ z e₀ θ ws H memo memo₂ H₂ c₂ →
          memo₁ = memo₂ ∧ H₁ = H₂ ∧ c₁ = c₂)
      (fun hlu _ ↦ by
        intro r₂ H₂ c₂ h₂
        cases h₂ with | var hlu' _ =>
          rw [hlu] at hlu'; injection hlu' with hr; exact ⟨hr, rfl, rfl⟩)
      (fun _ _ ih₁ ih₂ ↦ by
        intro r₂ H₂ c₂ h₂
        cases h₂ with | app ha hb =>
          obtain ⟨rfl, rfl, rfl⟩ := ih₁ ha; obtain ⟨rfl, rfl, rfl⟩ := ih₂ hb; exact ⟨rfl, rfl, rfl⟩)
      (fun {_ _} ↦ by intro r₂ H₂ c₂ h₂; cases h₂ with | unit => exact ⟨rfl, rfl, rfl⟩)
      (fun _ _ _ _ ih₁ ih₂ ↦ by
        intro r₂ H₂ c₂ h₂
        cases h₂ with | pair ha hb _ _ =>
          obtain ⟨rfl, rfl, rfl⟩ := ih₁ ha; obtain ⟨rfl, rfl, rfl⟩ := ih₂ hb; exact ⟨rfl, rfl, rfl⟩)
      (fun _ hnd ih ↦ by
        intro r₂ H₂ c₂ h₂
        cases h₂ with | proj ha hnd' =>
          obtain ⟨rfl, rfl, rfl⟩ := ih ha
          rw [hnd] at hnd'; injection hnd' with heq; injection heq with _ _ ha' hb'
          subst ha'; subst hb'; exact ⟨rfl, rfl, rfl⟩)
      (fun _ _ ih ↦ by
        intro r₂ H₂ c₂ h₂
        cases h₂ with | inj ha _ => obtain ⟨rfl, rfl, rfl⟩ := ih ha; exact ⟨rfl, rfl, rfl⟩)
      (fun _ hnd _ ih₀ ih₁ ↦ by
        intro r₂ H₂ c₂ h₂
        cases h₂ with | case ha hnd' hb =>
          obtain ⟨rfl, rfl, rfl⟩ := ih₀ ha
          rw [hnd] at hnd'; injection hnd' with heq; injection heq with hb' _ _ ha'
          subst hb'; subst ha'; obtain ⟨rfl, rfl, rfl⟩ := ih₁ hb; exact ⟨rfl, rfl, rfl⟩)
      (fun _ _ ih ↦ by
        intro r₂ H₂ c₂ h₂
        cases h₂ with | constr ha _ => obtain ⟨rfl, rfl, rfl⟩ := ih ha; exact ⟨rfl, rfl, rfl⟩)
      (fun _ hnd ih ↦ by
        intro r₂ H₂ c₂ h₂
        cases h₂ with | destr ha hnd' =>
          obtain ⟨rfl, rfl, rfl⟩ := ih ha
          rw [hnd] at hnd'; injection hnd' with heq; injection heq with _ ha'
          subst ha'; exact ⟨rfl, rfl, rfl⟩)
      (fun _ _ _ ih₁ ih₂ ↦ by
        intro r₂ H₂ c₂ h₂
        cases h₂ with | fold ha hb _ =>
          obtain ⟨rfl, rfl, rfl⟩ := ih₁ ha; obtain ⟨rfl, rfl, rfl⟩ := ih₂ hb; exact ⟨rfl, rfl, rfl⟩)
      (fun _ _ ih ↦ by
        intro r₂ H₂ c₂ h₂
        cases h₂ with | constrS ha _ => obtain ⟨rfl, rfl, rfl⟩ := ih ha; exact ⟨rfl, rfl, rfl⟩)
      (fun _ hnd ih ↦ by
        intro r₂ H₂ c₂ h₂
        cases h₂ with | destrS ha hnd' =>
          obtain ⟨rfl, rfl, rfl⟩ := ih ha
          rw [hnd] at hnd'; injection hnd' with heq; injection heq with _ ha'
          subst ha'; exact ⟨rfl, rfl, rfl⟩)
      (fun _ ih ↦ by intro r₂ H₂ c₂ h₂; cases h₂ with | toSafe ha => exact ih ha)
      (fun _ ih ↦ by intro r₂ H₂ c₂ h₂; cases h₂ with | toNorm ha => exact ih ha)
      (fun _ ih ↦ by
        intro r₂ H₂ c₂ h₂
        cases h₂ with | prim ha => obtain ⟨rfl, rfl, rfl⟩ := ih ha; exact ⟨rfl, rfl, rfl⟩)
      (fun {_ _ _ _ _ _ _ _} ↦ by
        intro memo₂ H₂ c₂ h₂; cases h₂ with | nil => exact ⟨rfl, rfl, rfl⟩)
      (fun hnd happ _ _ ih_step ih_rest ↦ by
        intro memo₂ H₂ c₂ h₂
        cases h₂ with | cons hnd' happ' ha hb =>
          rw [hnd] at hnd'; injection hnd' with heq; injection heq with _ hcw; subst hcw
          rw [happ] at happ'; injection happ' with heq2; injection heq2 with hHa hra
          subst hHa; subst hra
          obtain ⟨rfl, rfl, rfl⟩ := ih_step ha
          obtain ⟨rfl, rfl, rfl⟩ := ih_rest hb
          exact ⟨rfl, rfl, rfl⟩)
      h₁
  refine ⟨hrec, ?_⟩
  intro H_src P γ z e₀ θ ws
  induction ws with
  | nil =>
    intro H memo memo₁ H₁ c₁ h₁ memo₂ H₂ c₂ h₂
    cases h₁ with | nil => cases h₂ with | nil => exact ⟨rfl, rfl, rfl⟩
  | cons w rest ih =>
    intro H memo memo₁ H₁ c₁ h₁ memo₂ H₂ c₂ h₂
    cases h₁ with
    | cons hnd happ ha hb =>
      cases h₂ with
      | cons hnd' happ' ha' hb' =>
        rw [hnd] at hnd'; injection hnd' with heq; injection heq with _ hcw; subst hcw
        rw [happ] at happ'; injection happ' with heq2; injection heq2 with hHa hra
        subst hHa; subst hra
        obtain ⟨rfl, rfl, rfl⟩ := hrec ha ha'
        obtain ⟨rfl, rfl, rfl⟩ := ih hb hb'
        exact ⟨rfl, rfl, rfl⟩

theorem EvalDP.det {e : Expr} {θ : Env} {H H₁ H₂ : Heap} {r₁ r₂ c₁ c₂ : ℕ}
    (h₁ : EvalDP e θ H r₁ H₁ c₁) (h₂ : EvalDP e θ H r₂ H₂ c₂) :
    r₁ = r₂ ∧ H₁ = H₂ ∧ c₁ = c₂ :=
  EvalDP.det_mutual.1 h₁ h₂

/-- `EvalDP` depends on `θ` only on free variables of `e`. -/
theorem EvalDP.env_congr_mutual :
    (∀ {e θ₁ H r H' c}, EvalDP e θ₁ H r H' c →
      ∀ {θ₂}, (∀ x ∈ e.fv, θ₁.lookup x = θ₂.lookup x) → EvalDP e θ₂ H r H' c) ∧
    (∀ {H_src P γ z e₀ θ₁ ws H memo memo' H_fin c},
      EvalDPFold H_src P γ z e₀ θ₁ ws H memo memo' H_fin c →
      ∀ {θ₂}, (∀ x ∈ e₀.fv.erase z, θ₁.lookup x = θ₂.lookup x) →
        EvalDPFold H_src P γ z e₀ θ₂ ws H memo memo' H_fin c) := by
  have h1 : ∀ {e θ₁ H r H' c}, EvalDP e θ₁ H r H' c →
      ∀ {θ₂}, (∀ x ∈ e.fv, θ₁.lookup x = θ₂.lookup x) → EvalDP e θ₂ H r H' c := by
    intro e θ₁ H r H' c h
    exact EvalDP.rec
      (motive_1 := fun e θ₁ H r H' c _ ↦
        ∀ {θ₂}, (∀ x ∈ e.fv, θ₁.lookup x = θ₂.lookup x) → EvalDP e θ₂ H r H' c)
      (motive_2 := fun H_src P γ z e₀ θ₁ ws H memo memo' H_fin c _ ↦
        ∀ {θ₂}, (∀ x ∈ e₀.fv.erase z, θ₁.lookup x = θ₂.lookup x) →
          EvalDPFold H_src P γ z e₀ θ₂ ws H memo memo' H_fin c)
      (fun hlu hlt ↦ by
        intro θ₂ heq
        exact .var (by rw [← heq _ (by simp)]; exact hlu) hlt)
      (fun {x _ _ _ _ _ _ _ _ _ _} _ _ ih₁ ih₂ ↦ by
        intro θ₂ heq
        exact .app (ih₁ fun y hy ↦ heq y (by simp [hy]))
          (ih₂ fun y hy ↦ by
            by_cases hyx : y = x
            · subst hyx; simp
            · simp only [Env.lookup_extend_ne _ hyx]
              exact heq y (by simp [hyx, hy])))
      (fun {_ _} ↦ by intro θ₂ _; exact .unit)
      (fun _ _ h₁ h₂ ih₁ ih₂ ↦ by
        intro θ₂ heq
        exact .pair (ih₁ fun y hy ↦ heq y (by simp [hy]))
          (ih₂ fun y hy ↦ heq y (by simp [hy])) h₁ h₂)
      (fun _ hnd ih ↦ by intro θ₂ heq; exact .proj (ih heq) hnd)
      (fun _ h₁ ih ↦ by intro θ₂ heq; exact .inj (ih heq) h₁)
      (fun {_ x₁ _ x₂ _ _ _ _ _ _ b _ _ _ _ _ _} _ hnd _ ih₀ ih₁ ↦ by
        intro θ₂ heq
        exact .case (ih₀ fun y hy ↦ heq y (by simp [hy])) hnd
          (ih₁ fun y hy ↦ by
            cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy ⊢
            · by_cases hyx : y = x₂
              · subst hyx; simp
              · simp only [Env.lookup_extend_ne _ hyx]
                exact heq y (by simp [hyx, hy])
            · by_cases hyx : y = x₁
              · subst hyx; simp
              · simp only [Env.lookup_extend_ne _ hyx]
                exact heq y (by simp [hyx, hy])))
      (fun _ h₁ ih ↦ by intro θ₂ heq; exact .constr (ih heq) h₁)
      (fun _ hnd ih ↦ by intro θ₂ heq; exact .destr (ih heq) hnd)
      (fun _ _ hr₁ ih₁ ih₂ ↦ by
        intro θ₂ heq
        exact .fold (ih₁ fun y hy ↦ heq y (by simp [hy]))
          (ih₂ fun y hy ↦ heq y (by simp [hy])) hr₁)
      (fun _ h₁ ih ↦ by intro θ₂ heq; exact .constrS (ih heq) h₁)
      (fun _ hnd ih ↦ by intro θ₂ heq; exact .destrS (ih heq) hnd)
      (fun _ ih ↦ by intro θ₂ heq; exact .toSafe (ih heq))
      (fun _ ih ↦ by intro θ₂ heq; exact .toNorm (ih heq))
      (fun _ ih ↦ by intro θ₂ heq; exact .prim (ih heq))
      (fun {_ _ _ _ _ _ _ _} ↦ by intro θ₂ _; exact .nil)
      (fun {_ _ _ z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hnd happ _ _ ih_s ih_r ↦ by
        intro θ₂ heq
        exact .cons hnd happ (ih_s fun y hy ↦ by
          by_cases hyz : y = z
          · subst hyz; simp
          · simp only [Env.lookup_extend_ne _ hyz]
            exact heq y (Finset.mem_erase.mpr ⟨hyz, hy⟩)) (ih_r heq))
      h
  refine ⟨h1, ?_⟩
  intro H_src P γ z e₀ θ₁ ws
  induction ws with
  | nil =>
    intro H memo memo' H_fin c hf θ₂ _
    cases hf with | nil => exact .nil
  | cons w rest ih =>
    intro H memo memo' H_fin c hf θ₂ heq
    cases hf with
    | cons hnd happ hs hrest =>
      exact .cons hnd happ (h1 hs fun y hy ↦ by
        by_cases hyz : y = z
        · subst hyz; simp
        · simp only [Env.lookup_extend_ne _ hyz]
          exact heq y (Finset.mem_erase.mpr ⟨hyz, hy⟩)) (ih hrest heq)

/-- `EvalDP` is invariant under erasing `RS₁⁻` annotations (`constrS`, `destrS`, `toSafe`,
`toNorm`). -/
theorem EvalDP.eraseRS1 {e : Expr} {θ : Env} {H H' : Heap} {r c : ℕ}
    (h : EvalDP e θ H r H' c) : EvalDP e.eraseRS1 θ H r H' c := by
  exact EvalDP.rec
    (motive_1 := fun e θ H r H' c _ ↦ EvalDP e.eraseRS1 θ H r H' c)
    (motive_2 := fun H_src P γ z e₀ θ ws H memo memo' H_fin c _ ↦
      EvalDPFold H_src P γ z e₀.eraseRS1 θ ws H memo memo' H_fin c)
    (fun hlu hlt ↦ .var hlu hlt)
    (fun _ _ ih₁ ih₂ ↦ .app ih₁ ih₂)
    .unit
    (fun _ _ h₁ h₂ ih₁ ih₂ ↦ .pair ih₁ ih₂ h₁ h₂)
    (fun _ hnd ih ↦ .proj ih hnd)
    (fun _ h₁ ih ↦ .inj ih h₁)
    (fun {_ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ _} _ hnd _ ih₀ ih₁ ↦
      .case ih₀ hnd (by cases b <;> exact ih₁))
    (fun _ h₁ ih ↦ .constr ih h₁)
    (fun _ hnd ih ↦ .destr ih hnd)
    (fun _ _ hr₁ ih₁ ih₂ ↦ .fold ih₁ ih₂ hr₁)
    (fun _ h₁ ih ↦ .constr ih h₁)
    (fun _ hnd ih ↦ .destr ih hnd)
    (fun _ ih ↦ ih)
    (fun _ ih ↦ ih)
    (fun _ ih ↦ .prim ih)
    .nil
    (fun hnd happ _ _ ih_s ih_r ↦ .cons hnd happ ih_s ih_r)
    h

/-- Existence and type preservation (totality and soundness) of `EvalDP` for `RS₁⁻ + I`
expressions. -/
theorem EvalDP.totality_and_hasType_RS {I : PrimOp → Prop} {Γ : Ctx RTy} {e : Expr} {γ : RTy}
    (ht : HasTypeRSExt I Γ e (.ground γ)) :
    ∀ {H : Heap} {θ : Env}, Env.WellTypedR H Γ θ →
      ∃ r H' c, EvalDP e θ H r H' c ∧ H'.HasType r γ.toNorm := by
  -- Use induction on the typing derivation generalized over all `τ : RS1Ty`.
  suffices hgen : ∀ {Γ : Ctx RTy} {e : Expr} {τ : RS1Ty},
      HasTypeRSExt I Γ e τ →
      match τ with
      | .ground γ =>
        ∀ {H : Heap} {θ : Env}, Env.WellTypedR H Γ θ →
          ∃ r H' c, EvalDP e θ H r H' c ∧ H'.HasType r γ.toNorm
      | .arrow γ₁ γ₀ =>
        ∃ x body, e = .lam x body ∧
          ∀ {H : Heap} {θ : Env} {r₁ : ℕ}, Env.WellTypedR H Γ θ → H.HasType r₁ γ₁.toNorm →
            ∃ r H' c, EvalDP body (θ.extend x r₁) H r H' c ∧ H'.HasType r γ₀.toNorm by
    intro H θ hwt
    exact hgen ht hwt
  intro Γ e τ hder
  induction hder with
  | var hlu _ =>
    intro H θ hwt
    obtain ⟨r, hr, hty⟩ := hwt _ _ (by rw [Ctx.lookup_toNorm, hlu]; rfl)
    exact ⟨r, H, 1, .var hr hty.lt_len, hty⟩
  | @lam _ x γ₁ γ₀ body _ _ ih =>
    exact ⟨x, body, rfl, fun hwt hr₁ ↦ ih (hwt.extend x hr₁)⟩
  | app _ _ ih₀ ih₁ =>
    intro H θ hwt
    obtain ⟨x, body, rfl, hfn⟩ := ih₀
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih₁ hwt
    obtain ⟨r, H₂, c₂, he₂, ht₂⟩ := hfn (hwt.mono he₁.prefix_le) ht₁
    exact ⟨r, H₂, 1 + c₁ + c₂, .app he₁ he₂, ht₂⟩
  | unit =>
    intro H θ _
    refine ⟨H.len, H.push .unit (children_unit_lt' H), 1, .unit, ?_⟩
    rw [Heap.hasType_eq (H.lt_len_push _ _), Heap.getElem_push_self]
    rfl
  | pair _ _ ih₁ ih₂ =>
    intro H θ hwt
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih₁ hwt
    obtain ⟨r₂, H₂, c₂, he₂, ht₂⟩ := ih₂ (hwt.mono he₁.prefix_le)
    have ht₁' := ht₁.mono he₂.prefix_le
    refine ⟨H₂.len, _, 1 + c₁ + c₂, .pair he₁ he₂ ht₁'.lt_len ht₂.lt_len, ?_⟩
    rw [Heap.hasType_eq (H₂.lt_len_push _ _), Heap.getElem_push_self]
    dsimp only
    rw [H₂.nodeTy_eq_of_hasType ht₁', H₂.nodeTy_eq_of_hasType ht₂]
    exact ⟨rfl, ht₁'.mono (H₂.prefix_push _ _), ht₂.mono (H₂.prefix_push _ _)⟩
  | @proj _ b _ γ₁ γ₂ _ ih =>
    intro H θ hwt
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih hwt
    have hlt := ht₁.lt_len
    have hwt1 := ht₁
    rw [H₁.hasType_eq hlt] at hwt1
    cases hnd : H₁.nodes[r₁]'hlt with
    | pair t₁ t₂ a b' =>
      rw [hnd] at hwt1
      simp only [RTy.toNorm_prod, NormTy.prod.injEq] at hwt1
      obtain ⟨⟨rfl, rfl⟩, ha, hb'⟩ := hwt1
      refine ⟨if b then a else b', H₁, 1 +
        c₁, .proj he₁ (by rw [List.getElem?_eq_getElem hlt, hnd]),
        ?_⟩
      cases b <;> assumption
    | _ => rw [hnd] at hwt1; simp at hwt1
  | @inj _ b _ γ₁ γ₂ _ _ _ ih =>
    intro H θ hwt
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih hwt
    refine ⟨H₁.len, _, 1 + c₁, .inj he₁ ht₁.lt_len, ?_⟩
    rw [Heap.hasType_eq (H₁.lt_len_push _ _), Heap.getElem_push_self]
    refine ⟨rfl, ?_⟩
    cases b <;> exact ht₁.mono (H₁.prefix_push _ _)
  | @case _ _ x₁ _ x₂ _ γ₁ γ₂ γ _ _ _ _ ih₀ ih₁ ih₂ =>
    intro H θ hwt
    obtain ⟨r₀, H₀, c₀, he₀, ht₀⟩ := ih₀ hwt
    have hlt := ht₀.lt_len
    have hwt0 := ht₀
    rw [H₀.hasType_eq hlt] at hwt0
    cases hnd : H₀.nodes[r₀]'hlt with
    | inj b t₁ t₂ a =>
      rw [hnd] at hwt0
      simp only [RTy.toNorm_sum, NormTy.sum.injEq] at hwt0
      obtain ⟨⟨rfl, rfl⟩, ha⟩ := hwt0
      cases b with
      | true =>
        obtain ⟨r, H₁, c₁, he₁, ht₁⟩ := ih₁ ((hwt.mono he₀.prefix_le).extend x₁ ha)
        exact ⟨r, H₁, 1 + c₀ + c₁,
          .case (b := true) he₀ (by rw [List.getElem?_eq_getElem hlt, hnd]) he₁, ht₁⟩
      | false =>
        obtain ⟨r, H₁, c₁, he₂, ht₂⟩ := ih₂ ((hwt.mono he₀.prefix_le).extend x₂ ha)
        exact ⟨r, H₁, 1 + c₀ + c₁,
          .case (b := false) he₀ (by rw [List.getElem?_eq_getElem hlt, hnd]) he₂, ht₂⟩
    | _ => rw [hnd] at hwt0; simp at hwt0
  | constr _ _ ih =>
    intro H θ hwt
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih hwt
    simp only [RTy.toNorm_ofNorm] at ht₁
    refine ⟨H₁.len, _, 1 + c₁, .constr he₁ ht₁.lt_len, ?_⟩
    rw [Heap.hasType_eq (H₁.lt_len_push _ _), Heap.getElem_push_self]
    exact ⟨rfl, ht₁.mono (H₁.prefix_push _ _)⟩
  | destr _ ih =>
    intro H θ hwt
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih hwt
    have hlt := ht₁.lt_len
    have hwt1 := ht₁
    rw [H₁.hasType_eq hlt] at hwt1
    cases hnd : H₁.nodes[r₁]'hlt with
    | constr P' a =>
      rw [hnd] at hwt1
      simp only [RTy.toNorm_normMu,
        NormTy.mu.injEq] at hwt1
      obtain ⟨rfl, ha⟩ := hwt1
      exact ⟨a, H₁, 1 + c₁, .destr he₁ (by rw [List.getElem?_eq_getElem hlt, hnd]),
        by simp only [RTy.toNorm_ofNorm]; exact ha⟩
    | _ => rw [hnd] at hwt1; simp at hwt1
  | constrS _ _ ih =>
    intro H θ hwt
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih hwt
    simp only [RTy.toNorm_toSafe, RTy.toNorm_ofNorm] at ht₁
    refine ⟨H₁.len, _, 1 + c₁, .constrS he₁ ht₁.lt_len, ?_⟩
    rw [Heap.hasType_eq (H₁.lt_len_push _ _), Heap.getElem_push_self]
    exact ⟨rfl, ht₁.mono (H₁.prefix_push _ _)⟩
  | destrS _ ih =>
    intro H θ hwt
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih hwt
    have hlt := ht₁.lt_len
    have hwt1 := ht₁
    rw [H₁.hasType_eq hlt] at hwt1
    cases hnd : H₁.nodes[r₁]'hlt with
    | constr P' a =>
      rw [hnd] at hwt1
      simp only [RTy.toNorm_safeMu,
        NormTy.mu.injEq] at hwt1
      obtain ⟨rfl, ha⟩ := hwt1
      exact ⟨a, H₁, 1 + c₁, .destrS he₁ (by rw [List.getElem?_eq_getElem hlt, hnd]),
        by simp only [RTy.toNorm_toSafe, RTy.toNorm_ofNorm]; exact ha⟩
    | _ => rw [hnd] at hwt1; simp at hwt1
  | @fold _ P z e₀ e₁ γ _ _ _ ih₀ ih₁ =>
    intro H θ hwt
    obtain ⟨z', e₀', heq, hstep⟩ := ih₀
    injection heq with hz he₀
    subst hz; subst he₀
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih₁ hwt
    simp only [RTy.toNorm_normMu] at ht₁
    have hwt₁ := hwt.mono he₁.prefix_le
    have hspec := H₁.recNodes_spec ht₁
    have hmem₁ := H₁.mem_recNodes_self ht₁
    -- Induct on sorted vertex list `ws` maintaining invariant that all `u < w` in `recNodes` are
    -- typed.
    have hloop : ∀ (ws : List ℕ) (Hc : Heap) (memo : ℕ → ℕ),
        H₁.Prefix Hc →
        ws.Pairwise (· < ·) →
        (∀ w ∈ ws, w ∈ H₁.recNodes P r₁) →
        (∀ u ∈ H₁.recNodes P r₁, u ∉ ws → Hc.HasType (memo u) γ.toNorm) →
        ∃ memo' H_fin c₂,
          EvalDPFold H₁ P γ.toNorm z e₀ θ ws Hc memo memo' H_fin c₂ ∧
          H_fin.HasType (memo' r₁) γ.toNorm := by
      intro ws
      induction ws with
      | nil =>
        intro Hc memo _ _ _ hinv
        exact ⟨memo, Hc, 0, .nil, hinv r₁ hmem₁ (by simp)⟩
      | cons w rest ihws =>
        intro Hc memo hsrc hpw hsub hinv
        rw [List.pairwise_cons] at hpw
        have hw_mem : w ∈ H₁.recNodes P r₁ := hsub w (by simp)
        obtain ⟨hw_ty, c_w, hcw_nd, hch_spec⟩ := hspec w hw_mem
        have hw_lt := hw_ty.lt_len
        have hcw_ty : H₁.HasType c_w (P.applyNorm (.mu P)) := by
          have h := hw_ty
          rw [H₁.hasType_eq hw_lt] at h
          rw [List.getElem?_eq_getElem hw_lt, Option.some.injEq] at hcw_nd
          rw [hcw_nd] at h
          exact h.2
        have hmemo_ch : ∀ u ∈ H₁.polyIdChildren P c_w, Hc.HasType (memo u) γ.toNorm := by
          intro u hu
          obtain ⟨huw, humem⟩ := hch_spec u hu
          have hunot : u ∉ w :: rest := by
            simp only [List.mem_cons, not_or]
            refine ⟨Nat.ne_of_lt huw, fun hmem ↦ ?_⟩
            have := hpw.1 u hmem
            omega
          exact hinv u humem hunot
        obtain ⟨H_arg, r_arg, happ, hp_arg, ht_arg, _, _⟩ :=
          H₁.applyPHeap_spec hsrc hcw_ty hmemo_ch
        have hwt_arg := hwt₁.mono (Heap.prefix_trans hsrc hp_arg)
        have ht_arg' : H_arg.HasType r_arg (P.applyRTy γ.toSafe).toNorm := by
          rw [PolyF.toNorm_applyRTy, RTy.toNorm_toSafe]; exact ht_arg
        obtain ⟨r_w, H_next, c_step, hstep_ev, ht_w⟩ := hstep hwt_arg ht_arg'
        simp only [RTy.toNorm_toSafe] at ht_w
        have hp_step := Heap.prefix_trans hp_arg hstep_ev.prefix_le
        obtain ⟨memo', H_fin, c_rest, hrest, hfin_ty⟩ :=
          ihws H_next (Function.update memo w r_w) (Heap.prefix_trans hsrc hp_step) hpw.2
            (fun u hu ↦ hsub u (by simp [hu]))
            (fun u humem hunot ↦ by
              by_cases huw : u = w
              · subst huw; rw [Function.update_self]; exact ht_w
              · rw [Function.update_of_ne huw]
                exact (hinv u humem (by simp [huw, hunot])).mono hp_step)
        exact ⟨memo', H_fin, 1 + c_step + c_rest, .cons hcw_nd happ hstep_ev hrest, hfin_ty⟩
    have hsort_lt : ((H₁.recNodes P r₁).sort (· ≤ ·)).Pairwise (· < ·) := by
      have hnd := (H₁.recNodes P r₁).sort_nodup (· ≤ ·)
      have hle := (H₁.recNodes P r₁).pairwise_sort (· ≤ ·)
      refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
        lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij) fun heq ↦ ?_
      have hfin : (⟨i, hi⟩ : Fin _) = ⟨j, hj⟩ := List.nodup_iff_injective_getElem.mp hnd heq
      simp only [Fin.mk.injEq] at hfin
      omega
    obtain ⟨memo', H₂, c₂, hfold, hty₂⟩ := hloop ((H₁.recNodes P r₁).sort (· ≤ ·)) H₁ (fun _ ↦ 0)
      (Heap.prefix_refl _) hsort_lt (fun w hw ↦ (Finset.mem_sort _).mp hw)
      (fun u humem hunot ↦ absurd ((Finset.mem_sort _).mpr humem) hunot)
    exact ⟨memo' r₁, H₂, 1 + c₁ + c₂, .fold he₁ hfold hmem₁,
      by simp only [RTy.toNorm_toSafe]; exact hty₂⟩
  | toSafe _ ih =>
    intro H θ hwt
    obtain ⟨r, H', c, he, hty⟩ := ih hwt
    exact ⟨r, H', c, .toSafe he, by simp only [RTy.toNorm_toSafe]; exact hty⟩
  | toNorm _ _ ih =>
    intro H θ hwt
    obtain ⟨r, H', c, he, hty⟩ := ih hwt
    exact ⟨r, H', c, .toNorm he,
      by simp only [RTy.toNormRTy_eq_ofNorm, RTy.toNorm_ofNorm]; exact hty⟩
  | @prim _ op _ _ _ _ ih =>
    intro H θ hwt
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih hwt
    let res := H₁.allocTree (op.evalTree (H₁.unfold r₁))
    refine ⟨res.root, res.heap, 1 + c₁ + (op.evalTree (H₁.unfold r₁)).cSize, .prim he₁, ?_⟩
    simp only [RTy.toNorm_ofNorm]
    exact (H₁.allocTree_spec _).2.2.2 _ (op.hasType_evalTree _)

/-- Type preservation of `EvalDP` for `RS₁⁻ + I` expressions (from totality and determinism). -/
theorem EvalDP.hasType_RS {I : PrimOp → Prop} {Γ : Ctx RTy} {e : Expr} {γ : RTy}
    {H H' : Heap} {θ : Env} {r c : ℕ}
    (ht : HasTypeRSExt I Γ e (.ground γ)) (hwt : Env.WellTypedR H Γ θ)
    (he : EvalDP e θ H r H' c) : H'.HasType r γ.toNorm := by
  obtain ⟨r', H'', c', he', hty'⟩ := EvalDP.totality_and_hasType_RS ht hwt
  obtain ⟨rfl, rfl, rfl⟩ := EvalDP.det he he'
  exact hty'

/-- Totality and type preservation of `EvalDP` for `S₁⁻` expressions. -/
theorem EvalDP.totality_and_hasType_S1 {Γ : Ctx NormTy} {e : Expr} {γ : NormTy}
    (ht : HasTypeS1 Γ e (.ground γ)) :
    ∀ {H : Heap} {θ : Env}, Env.WellTyped H Γ θ →
      ∃ r H' c, EvalDP e θ H r H' c ∧ H'.HasType r γ := by
  suffices hgen : ∀ {Γ : Ctx NormTy} {e : Expr} {τ : S1Ty},
      HasTypeS1 Γ e τ →
      match τ with
      | .ground γ =>
        ∀ {H : Heap} {θ : Env}, Env.WellTyped H Γ θ →
          ∃ r H' c, EvalDP e θ H r H' c ∧ H'.HasType r γ
      | .arrow γ₁ γ₀ =>
        ∃ x body, e = .lam x body ∧
          ∀ {H : Heap} {θ : Env} {r₁ : ℕ}, Env.WellTyped H Γ θ → H.HasType r₁ γ₁ →
            ∃ r H' c, EvalDP body (θ.extend x r₁) H r H' c ∧ H'.HasType r γ₀ by
    intro H θ hwt
    exact hgen ht hwt
  intro Γ e τ hder
  induction hder with
  | var hlu _ =>
    intro H θ hwt
    obtain ⟨r, hr, hty⟩ := hwt _ _ hlu
    exact ⟨r, H, 1, .var hr hty.lt_len, hty⟩
  | @lam _ x γ₁ γ₀ body _ _ ih =>
    exact ⟨x, body, rfl, fun hwt hr₁ ↦ ih (hwt.extend x hr₁)⟩
  | app _ _ ih₀ ih₁ =>
    intro H θ hwt
    obtain ⟨x, body, rfl, hfn⟩ := ih₀
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih₁ hwt
    obtain ⟨r, H₂, c₂, he₂, ht₂⟩ := hfn (hwt.mono he₁.prefix_le) ht₁
    exact ⟨r, H₂, 1 + c₁ + c₂, .app he₁ he₂, ht₂⟩
  | unit =>
    intro H θ _
    refine ⟨H.len, H.push .unit (children_unit_lt' H), 1, .unit, ?_⟩
    rw [Heap.hasType_eq (H.lt_len_push _ _), Heap.getElem_push_self]
  | pair _ _ ih₁ ih₂ =>
    intro H θ hwt
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih₁ hwt
    obtain ⟨r₂, H₂, c₂, he₂, ht₂⟩ := ih₂ (hwt.mono he₁.prefix_le)
    have ht₁' := ht₁.mono he₂.prefix_le
    refine ⟨H₂.len, _, 1 + c₁ + c₂, .pair he₁ he₂ ht₁'.lt_len ht₂.lt_len, ?_⟩
    rw [Heap.hasType_eq (H₂.lt_len_push _ _), Heap.getElem_push_self]
    dsimp only
    rw [H₂.nodeTy_eq_of_hasType ht₁', H₂.nodeTy_eq_of_hasType ht₂]
    exact ⟨rfl, ht₁'.mono (H₂.prefix_push _ _), ht₂.mono (H₂.prefix_push _ _)⟩
  | @proj _ b _ γ₁ γ₂ _ ih =>
    intro H θ hwt
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih hwt
    have hlt := ht₁.lt_len
    have hwt1 := ht₁
    rw [H₁.hasType_eq hlt] at hwt1
    cases hnd : H₁.nodes[r₁]'hlt with
    | pair t₁ t₂ a b' =>
      rw [hnd] at hwt1
      simp only [NormTy.prod.injEq] at hwt1
      obtain ⟨⟨rfl, rfl⟩, ha, hb'⟩ := hwt1
      refine ⟨if b then a else b', H₁, 1 +
        c₁, .proj he₁ (by rw [List.getElem?_eq_getElem hlt, hnd]),
        ?_⟩
      cases b <;> assumption
    | _ => rw [hnd] at hwt1; simp at hwt1
  | @inj _ b _ γ₁ γ₂ _ _ _ ih =>
    intro H θ hwt
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih hwt
    refine ⟨H₁.len, _, 1 + c₁, .inj he₁ ht₁.lt_len, ?_⟩
    rw [Heap.hasType_eq (H₁.lt_len_push _ _), Heap.getElem_push_self]
    refine ⟨rfl, ?_⟩
    cases b <;> exact ht₁.mono (H₁.prefix_push _ _)
  | @case _ _ x₁ _ x₂ _ γ₁ γ₂ γ _ _ _ ih₀ ih₁ ih₂ =>
    intro H θ hwt
    obtain ⟨r₀, H₀, c₀, he₀, ht₀⟩ := ih₀ hwt
    have hlt := ht₀.lt_len
    have hwt0 := ht₀
    rw [H₀.hasType_eq hlt] at hwt0
    cases hnd : H₀.nodes[r₀]'hlt with
    | inj b t₁ t₂ a =>
      rw [hnd] at hwt0
      simp only [NormTy.sum.injEq] at hwt0
      obtain ⟨⟨rfl, rfl⟩, ha⟩ := hwt0
      cases b with
      | true =>
        obtain ⟨r, H₁, c₁, he₁, ht₁⟩ := ih₁ ((hwt.mono he₀.prefix_le).extend x₁ ha)
        exact ⟨r, H₁, 1 + c₀ + c₁,
          .case (b := true) he₀ (by rw [List.getElem?_eq_getElem hlt, hnd]) he₁, ht₁⟩
      | false =>
        obtain ⟨r, H₁, c₁, he₂, ht₂⟩ := ih₂ ((hwt.mono he₀.prefix_le).extend x₂ ha)
        exact ⟨r, H₁, 1 + c₀ + c₁,
          .case (b := false) he₀ (by rw [List.getElem?_eq_getElem hlt, hnd]) he₂, ht₂⟩
    | _ => rw [hnd] at hwt0; simp at hwt0
  | constr _ _ ih =>
    intro H θ hwt
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih hwt
    refine ⟨H₁.len, _, 1 + c₁, .constr he₁ ht₁.lt_len, ?_⟩
    rw [Heap.hasType_eq (H₁.lt_len_push _ _), Heap.getElem_push_self]
    exact ⟨rfl, ht₁.mono (H₁.prefix_push _ _)⟩
  | destr _ ih =>
    intro H θ hwt
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih hwt
    have hlt := ht₁.lt_len
    have hwt1 := ht₁
    rw [H₁.hasType_eq hlt] at hwt1
    cases hnd : H₁.nodes[r₁]'hlt with
    | constr P' a =>
      rw [hnd] at hwt1
      simp only [NormTy.mu.injEq] at hwt1
      obtain ⟨rfl, ha⟩ := hwt1
      exact ⟨a, H₁, 1 + c₁, .destr he₁ (by rw [List.getElem?_eq_getElem hlt, hnd]), ha⟩
    | _ => rw [hnd] at hwt1; simp at hwt1
  | @fold _ P z e₀ e₁ γ _ _ _ ih₀ ih₁ =>
    intro H θ hwt
    obtain ⟨z', e₀', heq, hstep⟩ := ih₀
    injection heq with hz he₀
    subst hz; subst he₀
    obtain ⟨r₁, H₁, c₁, he₁, ht₁⟩ := ih₁ hwt
    have hwt₁ := hwt.mono he₁.prefix_le
    have hspec := H₁.recNodes_spec ht₁
    have hmem₁ := H₁.mem_recNodes_self ht₁
    have hloop : ∀ (ws : List ℕ) (Hc : Heap) (memo : ℕ → ℕ),
        H₁.Prefix Hc →
        ws.Pairwise (· < ·) →
        (∀ w ∈ ws, w ∈ H₁.recNodes P r₁) →
        (∀ u ∈ H₁.recNodes P r₁, u ∉ ws → Hc.HasType (memo u) γ) →
        ∃ memo' H_fin c₂,
          EvalDPFold H₁ P γ z e₀ θ ws Hc memo memo' H_fin c₂ ∧
          H_fin.HasType (memo' r₁) γ := by
      intro ws
      induction ws with
      | nil =>
        intro Hc memo _ _ _ hinv
        exact ⟨memo, Hc, 0, .nil, hinv r₁ hmem₁ (by simp)⟩
      | cons w rest ihws =>
        intro Hc memo hsrc hpw hsub hinv
        rw [List.pairwise_cons] at hpw
        have hw_mem : w ∈ H₁.recNodes P r₁ := hsub w (by simp)
        obtain ⟨hw_ty, c_w, hcw_nd, hch_spec⟩ := hspec w hw_mem
        have hw_lt := hw_ty.lt_len
        have hcw_ty : H₁.HasType c_w (P.applyNorm (.mu P)) := by
          have h := hw_ty
          rw [H₁.hasType_eq hw_lt] at h
          rw [List.getElem?_eq_getElem hw_lt, Option.some.injEq] at hcw_nd
          rw [hcw_nd] at h
          exact h.2
        have hmemo_ch : ∀ u ∈ H₁.polyIdChildren P c_w, Hc.HasType (memo u) γ := by
          intro u hu
          obtain ⟨huw, humem⟩ := hch_spec u hu
          have hunot : u ∉ w :: rest := by
            simp only [List.mem_cons, not_or]
            refine ⟨Nat.ne_of_lt huw, fun hmem ↦ ?_⟩
            have := hpw.1 u hmem
            omega
          exact hinv u humem hunot
        obtain ⟨H_arg, r_arg, happ, hp_arg, ht_arg, _, _⟩ :=
          H₁.applyPHeap_spec hsrc hcw_ty hmemo_ch
        have hwt_arg := hwt₁.mono (Heap.prefix_trans hsrc hp_arg)
        obtain ⟨r_w, H_next, c_step, hstep_ev, ht_w⟩ := hstep hwt_arg ht_arg
        have hp_step := Heap.prefix_trans hp_arg hstep_ev.prefix_le
        obtain ⟨memo', H_fin, c_rest, hrest, hfin_ty⟩ :=
          ihws H_next (Function.update memo w r_w) (Heap.prefix_trans hsrc hp_step) hpw.2
            (fun u hu ↦ hsub u (by simp [hu]))
            (fun u humem hunot ↦ by
              by_cases huw : u = w
              · subst huw; rw [Function.update_self]; exact ht_w
              · rw [Function.update_of_ne huw]
                exact (hinv u humem (by simp [huw, hunot])).mono hp_step)
        exact ⟨memo', H_fin, 1 + c_step + c_rest, .cons hcw_nd happ hstep_ev hrest, hfin_ty⟩
    have hsort_lt : ((H₁.recNodes P r₁).sort (· ≤ ·)).Pairwise (· < ·) := by
      have hnd := (H₁.recNodes P r₁).sort_nodup (· ≤ ·)
      have hle := (H₁.recNodes P r₁).pairwise_sort (· ≤ ·)
      refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
        lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij) fun heq ↦ ?_
      have hfin : (⟨i, hi⟩ : Fin _) = ⟨j, hj⟩ := List.nodup_iff_injective_getElem.mp hnd heq
      simp only [Fin.mk.injEq] at hfin
      omega
    obtain ⟨memo', H₂, c₂, hfold, hty₂⟩ := hloop ((H₁.recNodes P r₁).sort (· ≤ ·)) H₁ (fun _ ↦ 0)
      (Heap.prefix_refl _) hsort_lt (fun w hw ↦ (Finset.mem_sort _).mp hw)
      (fun u humem hunot ↦ absurd ((Finset.mem_sort _).mpr humem) hunot)
    exact ⟨memo' r₁, H₂, 1 + c₁ + c₂, .fold he₁ hfold hmem₁, hty₂⟩

theorem EvalDP.hasType_S1 {Γ : Ctx NormTy} {e : Expr} {γ : NormTy}
    {H H' : Heap} {θ : Env} {r c : ℕ}
    (ht : HasTypeS1 Γ e (.ground γ)) (hwt : Env.WellTyped H Γ θ)
    (he : EvalDP e θ H r H' c) : H'.HasType r γ := by
  obtain ⟨r', H'', c', he', hty'⟩ := EvalDP.totality_and_hasType_S1 ht hwt
  obtain ⟨rfl, rfl, rfl⟩ := EvalDP.det he he'
  exact hty'

end Papers.arxiv_2205_10348
