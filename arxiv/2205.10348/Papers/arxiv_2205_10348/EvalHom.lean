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

public import Papers.arxiv_2205_10348.Semantics
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Evaluation Size-Cost Bounds and Labeled DAG Homomorphisms

This module provides foundational evaluation-cost and DAG-homomorphism machinery supporting
Section 3.5 (Lemma `l:costs`) of Danner and Royer (`arXiv:2205.10348`).

## Main definitions

- `VNode.mapChildren`, `IsHomAt`, `EnvHomOn`: labeled DAG homomorphisms between rooted sub-VTGs.

## Main results

- `EvalDP.cVerts_new_le_cost`, `EvalTD.size_le_env_add_cost`, `EvalDP.size_le_env_add_cost`.
- `EvalDPFold.decomp_typed`, `IsHomAt.unfold_eq`, `IsHomAt.hasType_iff`, `IsHomAt.restrict_right`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Helper Lemmas on `applyPHeap`, `EvalDP`, and `EvalTD` -/

/-- `applyPHeap` never allocates constructor vertices, without requiring typing hypotheses. -/
theorem Heap.applyPHeap_no_new_constr {H_src H H' : Heap} {F : PolyF} {γ : NormTy}
    {memo : ℕ → ℕ} {u r : ℕ}
    (happ : H_src.applyPHeap F γ memo u H = some (H', r)) :
    ∀ i, H.len ≤ i → i < H'.len → H'.isConstr i = false := by
  induction F using PolyF.recOn' generalizing u H H' r with
  | id =>
    rw [Heap.applyPHeap_id] at happ
    split_ifs at happ with hlt
    injection happ with heq; injection heq with hH hr; subst hH; subst hr
    intro i h1 h2; omega
  | const _ =>
    rw [Heap.applyPHeap_const] at happ
    split_ifs at happ with hlt
    injection happ with heq; injection heq with hH hr; subst hH; subst hr
    intro i h1 h2; omega
  | prod F₁ F₂ ih₁ ih₂ =>
    rw [Heap.applyPHeap_prod] at happ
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
            obtain ⟨hp₁, _⟩ := Heap.applyPHeap_prefix_only ha₁
            obtain ⟨hp₂, _⟩ := Heap.applyPHeap_prefix_only ha₂
            have hnc₁ := ih₁ ha₁
            have hnc₂ := ih₂ ha₂
            have hp_push := H₂.prefix_push (.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁ r₂)
              (children_pair_lt h1 h2)
            have hp₁₂ := Heap.prefix_trans hp₂ hp_push
            intro i hi1 hi2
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
      | _ => simp at happ
  | sum F₁ F₂ ih₁ ih₂ =>
    rw [Heap.applyPHeap_sum] at happ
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
            have hnc₁ := ih₁ ha
            have hp_push := H₁.prefix_push (.inj true (F₁.applyNorm γ) (F₂.applyNorm γ) r₁)
              (children_inj_lt h1)
            intro i hi1 hi2
            rw [Heap.len_push] at hi2
            by_cases hiH₁ : i < H₁.len
            · rw [show (H₁.push _ (children_inj_lt h1)).isConstr i = H₁.isConstr i by
                simp [Heap.isConstr_eq_getElem?, hp_push.getElem?_eq hiH₁]]
              exact hnc₁ i hi1 hiH₁
            · have hieq : i = H₁.len := by omega
              subst hieq
              simp [Heap.isConstr_eq_getElem?, Heap.getElem_push_self]
        | false =>
          dsimp only at happ
          cases ha : H_src.applyPHeap F₂ γ memo c H with
          | none => rw [ha] at happ; simp at happ
          | some p =>
            rcases p with ⟨H₁, r₁⟩; rw [ha] at happ; dsimp only at happ
            split_ifs at happ with h1
            injection happ with heq; injection heq with hH hr; subst hH; subst hr
            have hnc₂ := ih₂ ha
            have hp_push := H₁.prefix_push (.inj false (F₁.applyNorm γ) (F₂.applyNorm γ) r₁)
              (children_inj_lt h1)
            intro i hi1 hi2
            rw [Heap.len_push] at hi2
            by_cases hiH₁ : i < H₁.len
            · rw [show (H₁.push _ (children_inj_lt h1)).isConstr i = H₁.isConstr i by
                simp [Heap.isConstr_eq_getElem?, hp_push.getElem?_eq hiH₁]]
              exact hnc₂ i hi1 hiH₁
            · have hieq : i = H₁.len := by omega
              subst hieq
              simp [Heap.isConstr_eq_getElem?, Heap.getElem_push_self]
      | _ => simp at happ

private theorem newConstr_trans {H H₁ H₂ : Heap} (_hp₁ : H.Prefix H₁) (hp₂ : H₁.Prefix H₂) :
    ((Finset.range H₂.len).filter (fun u ↦ H.len ≤ u ∧ H₂.isConstr u)).card ≤
    ((Finset.range H₁.len).filter (fun u ↦ H.len ≤ u ∧ H₁.isConstr u)).card +
    ((Finset.range H₂.len).filter (fun u ↦ H₁.len ≤ u ∧ H₂.isConstr u)).card := by
  have hsub : (Finset.range H₂.len).filter (fun u ↦ H.len ≤ u ∧ H₂.isConstr u) ⊆
      (Finset.range H₁.len).filter (fun u ↦ H.len ≤ u ∧ H₁.isConstr u) ∪
      (Finset.range H₂.len).filter (fun u ↦ H₁.len ≤ u ∧ H₂.isConstr u) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hu ⊢
    by_cases hlt : u < H₁.len
    · left
      refine ⟨hlt, hu.2.1, ?_⟩
      simpa [Heap.isConstr_eq_getElem?, hp₂.getElem?_eq hlt] using hu.2.2
    · exact Or.inr ⟨hu.1, Nat.le_of_not_lt hlt, hu.2.2⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem newConstr_push_nonConstr {H H₁ : Heap} (_hp : H.Prefix H₁)
    (nd : VNode) (hch : ∀ c ∈ nd.children, c < H₁.len) (hnc : nd.isConstr = false) :
    ((Finset.range (H₁.push nd hch).len).filter
      (fun u ↦ H.len ≤ u ∧ (H₁.push nd hch).isConstr u)).card ≤
    ((Finset.range H₁.len).filter (fun u ↦ H.len ≤ u ∧ H₁.isConstr u)).card := by
  have hsub : (Finset.range (H₁.push nd hch).len).filter
      (fun u ↦ H.len ≤ u ∧ (H₁.push nd hch).isConstr u) ⊆
      (Finset.range H₁.len).filter (fun u ↦ H.len ≤ u ∧ H₁.isConstr u) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_range, Heap.len_push] at hu ⊢
    have hne : u ≠ H₁.len := by
      intro heq; subst heq
      simp [Heap.isConstr_eq_getElem?, Heap.getElem_push_self, hnc] at hu
    have hlt : u < H₁.len := by omega
    refine ⟨hlt, hu.2.1, ?_⟩
    simpa [Heap.isConstr_eq_getElem?, (H₁.prefix_push nd hch).getElem?_eq hlt] using hu.2.2
  exact Finset.card_le_card hsub

private theorem newConstr_push_constr {H H₁ : Heap} (_hp : H.Prefix H₁)
    (P : PolyF) (r₁ : ℕ) (hch : ∀ c ∈ (VNode.constr P r₁).children, c < H₁.len) :
    ((Finset.range (H₁.push (.constr P r₁) hch).len).filter
      (fun u ↦ H.len ≤ u ∧ (H₁.push (.constr P r₁) hch).isConstr u)).card ≤
    1 + ((Finset.range H₁.len).filter (fun u ↦ H.len ≤ u ∧ H₁.isConstr u)).card := by
  have hsub : (Finset.range (H₁.push (.constr P r₁) hch).len).filter
      (fun u ↦ H.len ≤ u ∧ (H₁.push (.constr P r₁) hch).isConstr u) ⊆
      insert H₁.len ((Finset.range H₁.len).filter (fun u ↦ H.len ≤ u ∧ H₁.isConstr u)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_range, Heap.len_push, Finset.mem_insert] at hu ⊢
    by_cases hlt : u < H₁.len
    · right
      refine ⟨hlt, hu.2.1, ?_⟩
      simpa [Heap.isConstr_eq_getElem?, (H₁.prefix_push _ hch).getElem?_eq hlt] using hu.2.2
    · exact Or.inl (by omega)
  have hcard := Finset.card_insert_le H₁.len
    ((Finset.range H₁.len).filter (fun u ↦ H.len ≤ u ∧ H₁.isConstr u))
  exact le_trans (Finset.card_le_card hsub) (by omega)

/-- Every newly allocated constructor vertex during `EvalDP` is charged to the derivation cost
(core of Lemma `l:costs`(a) for DP, `ms.tex:1375-1380`). -/
theorem EvalDP.cVerts_new_le_cost {e : Expr} {θ : Env} {H H' : Heap} {r c : ℕ}
    (h : EvalDP e θ H r H' c) :
    ((Finset.range H'.len).filter (fun u ↦ H.len ≤ u ∧ H'.isConstr u)).card ≤ c := by
  exact EvalDP.rec
    (motive_1 := fun _ _ H _ H' c _ ↦
      ((Finset.range H'.len).filter (fun u ↦ H.len ≤ u ∧ H'.isConstr u)).card ≤ c)
    (motive_2 := fun _ _ _ _ _ _ _ H _ _ H' c _ ↦
      ((Finset.range H'.len).filter (fun u ↦ H.len ≤ u ∧ H'.isConstr u)).card ≤ c)
    (fun {_ _ H _} _ _ ↦ by
      have hempty : (Finset.range H.len).filter (fun u ↦ H.len ≤ u ∧ H.isConstr u) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        omega
      rw [hempty]; simp)
    (fun h₁ h₂ ih₁ ih₂ ↦ by
      have := newConstr_trans h₁.prefix_le h₂.prefix_le; omega)
    (fun {_ H} ↦ by
      have h1 := newConstr_push_nonConstr (Heap.prefix_refl H) .unit (children_unit_lt' H) rfl
      have hempty : (Finset.range H.len).filter (fun u ↦ H.len ≤ u ∧ H.isConstr u) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        omega
      rw [hempty] at h1; simp only [Finset.card_empty] at h1
      exact le_trans h1 (Nat.zero_le 1))
    (fun h₁ h₂ hr₁ hr₂ ih₁ ih₂ ↦ by
      have hp12 := Heap.prefix_trans h₁.prefix_le h₂.prefix_le
      have htr := newConstr_trans h₁.prefix_le h₂.prefix_le
      exact le_trans (newConstr_push_nonConstr hp12 _ (children_pair_lt hr₁ hr₂) rfl) (by omega))
    (fun _ _ ih ↦ by omega)
    (fun h₁ hr₁ ih ↦ by
      exact le_trans (newConstr_push_nonConstr h₁.prefix_le _ (children_inj_lt hr₁) rfl) (by omega))
    (fun h₀ _ h₁ ih₀ ih₁ ↦ by
      have := newConstr_trans h₀.prefix_le h₁.prefix_le; omega)
    (fun h₁ hr₁ ih ↦ by
      exact le_trans (newConstr_push_constr h₁.prefix_le _ _ (children_constr_lt hr₁)) (by omega))
    (fun _ _ ih ↦ by omega)
    (fun h₁ hf _ ih₁ ihf ↦ by
      have hpf := (EvalDP.prefix_and_root_mutual.2 hf).1
      have := newConstr_trans h₁.prefix_le hpf; omega)
    (fun h₁ hr₁ ih ↦ by
      exact le_trans (newConstr_push_constr h₁.prefix_le _ _ (children_constr_lt hr₁)) (by omega))
    (fun _ _ ih ↦ by omega)
    (fun _ ih ↦ ih)
    (fun _ ih ↦ ih)
    (fun {op _ _ H r₁ H₁ c₁} h₁ ih ↦ by
      set t := op.evalTree (H₁.unfold r₁)
      set res := H₁.allocTree t
      have htr := newConstr_trans h₁.prefix_le res.prefix_le
      have hsub : (Finset.range res.heap.len).filter
          (fun u ↦ H₁.len ≤ u ∧ res.heap.isConstr u) ⊆ res.heap.cVerts res.root := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_range, Heap.cVerts_eq_filter] at hu ⊢
        exact ⟨H₁.allocTree_new_mem_reach t hu.2.1 hu.1, hu.2.2⟩
      have hcard : ((Finset.range res.heap.len).filter
          (fun u ↦ H₁.len ≤ u ∧ res.heap.isConstr u)).card ≤ t.cSize := by
        have := (H₁.allocTree_spec t).2.2.1
        exact le_trans (Finset.card_le_card hsub)
          (by simpa [Heap.size_eq_card_cVerts] using le_of_eq this)
      omega)
    (fun {_ _ _ _ _ _ H _} ↦ by
      have hempty : (Finset.range H.len).filter (fun u ↦ H.len ≤ u ∧ H.isConstr u) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        omega
      rw [hempty]; simp)
    (fun {_ _ _ _ _ _ _ _ H _ H_arg _ _ _ _ _ _ _ _} _ happ hstep hrest ih_step ih_rest ↦ by
      obtain ⟨hp_arg, _⟩ := Heap.applyPHeap_prefix_only happ
      have hnc := Heap.applyPHeap_no_new_constr happ
      have harg_zero : ((Finset.range H_arg.len).filter
          (fun u ↦ H.len ≤ u ∧ H_arg.isConstr u)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_range] at hu
        have := hnc u hu.2.1 hu.1
        rw [this] at hu; exact Bool.false_ne_true hu.2.2
      have hpf := (EvalDP.prefix_and_root_mutual.2 hrest).1
      have htr1 := newConstr_trans hp_arg hstep.prefix_le
      have htr2 := newConstr_trans (Heap.prefix_trans hp_arg hstep.prefix_le) hpf
      omega)
    h

/-! ### `varBound`, `EvalTD.env_congr`, and `EvalTD.eraseRS1` -/

/-- `eraseRS1` preserves `varBound`. -/
theorem Expr.varBound_eraseRS1 (e : Expr) : e.eraseRS1.varBound = e.varBound := by
  induction e with
  | var _ | unit => rfl
  | lam _ _ ih | proj _ _ ih | inj _ _ _ _ ih | constr _ _ ih | destr _ _ ih
  | constrS _ _ ih | destrS _ _ ih | toSafe _ ih | toNorm _ ih | prim _ _ ih =>
    simp [ih]
  | app _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | fold _ _ _ _ ih₁ ih₂ =>
    simp [ih₁, ih₂]
  | case _ _ _ _ _ ih₀ ih₁ ih₂ =>
    simp [ih₀, ih₁, ih₂]

/-- `liftPTyped` commutes with `eraseRS1`. -/
theorem liftPTyped_eraseRS1 : ∀ (P Q : PolyF) (γ : NormTy) (step : Expr) (base : ℕ),
    (liftPTyped P Q γ step base).eraseRS1 = liftPTyped P Q γ step.eraseRS1 base
  | .id, _, _, _, _ => rfl
  | .const _, _, _, _, _ => rfl
  | .prod P₁ P₂, Q, γ, step, base => by
    simp [liftPTyped_eraseRS1 P₁, liftPTyped_eraseRS1 P₂]
  | .sum P₁ P₂, Q, γ, step, base => by
    simp [liftPTyped_eraseRS1 P₁, liftPTyped_eraseRS1 P₂]

/-- `EvalTD` is invariant under changing environment bindings outside `e.fv`. -/
theorem EvalTD.env_congr {e : Expr} {θ₁ θ₂ : Env} {H H' : Heap} {r c : ℕ}
    (h : EvalTD e θ₁ H r H' c) (hagree : ∀ x ∈ e.fv, θ₁.lookup x = θ₂.lookup x) :
    EvalTD e θ₂ H r H' c := by
  induction h generalizing θ₂ with
  | var hlu hlt =>
    exact .var (by rw [← hagree _ (by simp), hlu]) hlt
  | @app x e₀ e₁ θ H r₁ H₁ c₁ r H₂ c₂ _ _ ih₁ ih₂ =>
    refine .app (ih₁ fun y hy ↦ hagree y (by simp [hy]))
      (ih₂ fun y hy ↦ ?_)
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Env.lookup_extend_ne _ hyx]
      exact hagree y (by simp [hy, hyx])
  | unit => exact .unit
  | pair _ _ hr₁ hr₂ ih₁ ih₂ =>
    exact .pair (ih₁ fun y hy ↦ hagree y (by simp [hy]))
      (ih₂ fun y hy ↦ hagree y (by simp [hy])) hr₁ hr₂
  | proj _ hnd ih => exact .proj (ih fun y hy ↦ hagree y (by simpa using hy)) hnd
  | inj _ hr₁ ih => exact .inj (ih fun y hy ↦ hagree y (by simpa using hy)) hr₁
  | @case e₀ x₁ e₁ x₂ e₂ θ H r₀ H₀ c₀ b t₁ t₂ a r H₁ c₁ _ hnd _ ih₀ ih₁ =>
    refine .case (ih₀ fun y hy ↦ hagree y (by simp [hy])) hnd (ih₁ fun y hy ↦ ?_)
    cases b with
    | true =>
      simp only [↓reduceIte] at hy
      by_cases hyx : y = x₁
      · subst hyx; simp
      · simp only [↓reduceIte, Env.lookup_extend_ne _ hyx]
        exact hagree y (by simp [hy, hyx])
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hy
      by_cases hyx : y = x₂
      · subst hyx; simp
      · simp only [Bool.false_eq_true, ↓reduceIte, Env.lookup_extend_ne _ hyx]
        exact hagree y (by simp [hy, hyx])
  | constr _ hr₁ ih => exact .constr (ih fun y hy ↦ hagree y (by simpa using hy)) hr₁
  | destr _ hnd ih => exact .destr (ih fun y hy ↦ hagree y (by simpa using hy)) hnd
  | @fold P γ z e₀ e₁ θ H r H' c _ ih =>
    refine .fold (ih fun y hy ↦ hagree y ?_)
    simp only [Expr.fv_lam, Expr.fv_app,
      Expr.fv_destr, Expr.fv_fold,
      Finset.mem_union,
      Finset.mem_erase] at hy ⊢
    rcases hy with ⟨hyz, hy₀⟩ | hrest
    · exact Or.inl ⟨hyz, hy₀⟩
    · rcases hrest with hlift | hy₁
      · have hsub := fv_liftPTyped_subset P P γ (.lam z e₀) (Expr.lam z e₀).varBound hlift
        simp only [Expr.fv_lam,
          Finset.mem_erase] at hsub
        exact Or.inl hsub
      · exact Or.inr hy₁
  | constrS _ hr₁ ih => exact .constrS (ih fun y hy ↦ hagree y (by simpa using hy)) hr₁
  | destrS _ hnd ih => exact .destrS (ih fun y hy ↦ hagree y (by simpa using hy)) hnd
  | toSafe _ ih => exact .toSafe (ih fun y hy ↦ hagree y (by simpa using hy))
  | toNorm _ ih => exact .toNorm (ih fun y hy ↦ hagree y (by simpa using hy))
  | prim _ ih => exact .prim (ih fun y hy ↦ hagree y (by simpa using hy))

/-- Erasing ramified annotations preserves `EvalTD`. -/
theorem EvalTD.eraseRS1 {e : Expr} {θ : Env} {H H' : Heap} {r c : ℕ}
    (h : EvalTD e θ H r H' c) : EvalTD e.eraseRS1 θ H r H' c := by
  induction h with
  | var hlu hlt => exact .var hlu hlt
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | unit => exact .unit
  | pair _ _ h₁ h₂ ih₁ ih₂ => exact .pair ih₁ ih₂ h₁ h₂
  | proj _ hnd ih => exact .proj ih hnd
  | inj _ h₁ ih => exact .inj ih h₁
  | @case _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ _ _ hnd _ ih₀ ih₁ =>
    refine .case ih₀ hnd ?_
    cases b <;> simpa using ih₁
  | constr _ h₁ ih => exact .constr ih h₁
  | destr _ hnd ih => exact .destr ih hnd
  | @fold P γ z e₀ e₁ _ _ _ _ _ _ ih =>
    refine .fold ?_
    have hvb : (Expr.lam z e₀.eraseRS1).varBound = (Expr.lam z e₀).varBound := by
      simpa using (Expr.lam z e₀).varBound_eraseRS1
    simpa [liftPTyped_eraseRS1, hvb] using ih
  | constrS _ h₁ ih => exact .constr ih h₁
  | destrS _ hnd ih => exact .destr ih hnd
  | toSafe _ ih => exact ih
  | toNorm _ ih => exact ih
  | prim _ ih => exact .prim ih

/-! ### Decomposition of `EvalDPFold` -/

/-- Sorting a `Finset ℕ` by `≤` produces a strictly increasing list. -/
theorem sort_pairwise_lt (s : Finset ℕ) : (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hnd := s.sort_nodup (· ≤ ·)
  have hle := s.pairwise_sort (· ≤ ·)
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij) fun heq ↦ ?_
  have hfin : (⟨i, hi⟩ : Fin _) = ⟨j, hj⟩ := List.nodup_iff_injective_getElem.mp hnd heq
  simp only [Fin.mk.injEq] at hfin
  omega

/-- Summing `f` over a sorted `Finset ℕ` equals `Finset.sum`. -/
theorem sum_sort_eq (s : Finset ℕ) (f : ℕ → ℕ) :
    ((s.sort (· ≤ ·)).map f).sum = s.sum f := by
  have hnd := s.sort_nodup (· ≤ ·)
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext x
  simp

/-- Decompose a well-typed `EvalDPFold` derivation over a strictly increasing list `ws` into
per-vertex typed step evaluations and additive step costs. -/
theorem EvalDPFold.decomp_typed {H_src : Heap} {P : PolyF} {γ : NormTy} {z : ℕ} {e₀ : Expr}
    {θ : Env} {r₁ : ℕ} {ws : List ℕ} {H_init H_fin : Heap}
    {memo_init memo_fin : ℕ → ℕ} {c_tot : ℕ}
    (hf : EvalDPFold H_src P γ z e₀ θ ws H_init memo_init memo_fin H_fin c_tot)
    (hpw : ws.Pairwise (· < ·))
    (hsrc_ty : H_src.HasType r₁ (.mu P))
    (hinit : H_src.Prefix H_init)
    (hsub : ∀ w ∈ ws, w ∈ H_src.recNodes P r₁)
    (hinv : ∀ u ∈ H_src.recNodes P r₁, u ∉ ws → H_init.HasType (memo_init u) γ)
    (htstep : ∀ {Hc r_arg r_w Hn cs}, H_src.Prefix Hc → Hc.HasType r_arg (P.applyNorm γ) →
      EvalDP e₀ (θ.extend z r_arg) Hc r_w Hn cs → Hn.HasType r_w γ) :
    ∃ (stepCost : ℕ → ℕ),
      c_tot = (ws.map (fun w ↦ 1 + stepCost w)).sum ∧
      ∀ w ∈ ws,
        ∃ (c_w : ℕ) (H_bef H_arg H_next : Heap) (r_arg r_w : ℕ) (memo_bef : ℕ → ℕ),
          H_init.Prefix H_bef ∧ H_next.Prefix H_fin ∧
          H_src.nodes[w]? = some (.constr P c_w) ∧
          H_src.HasType c_w (P.applyNorm (.mu P)) ∧
          (∀ v, v < w → memo_bef v = memo_fin v) ∧
          (∀ v ∈ H_src.polyIdChildren P c_w, H_bef.HasType (memo_bef v) γ) ∧
          H_src.applyPHeap P γ memo_bef c_w H_bef = some (H_arg, r_arg) ∧
          H_arg.HasType r_arg (P.applyNorm γ) ∧
          EvalDP e₀ (θ.extend z r_arg) H_arg r_w H_next (stepCost w) ∧
          memo_fin w = r_w := by
  have hspec := H_src.recNodes_spec hsrc_ty
  induction ws generalizing H_init memo_init c_tot with
  | nil =>
    cases hf with
    | nil => exact ⟨fun _ ↦ 0, rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons w rest ih =>
    rw [List.pairwise_cons] at hpw
    cases hf with
    | @cons _ _ _ _ _ _ _ _ _ _ H_arg r_arg H_next r_w c_step _ _ c_rest c_w
        hnd happ hstep hrest =>
      have hw_mem : w ∈ H_src.recNodes P r₁ := hsub w (by simp)
      obtain ⟨hw_ty, c_w', hcw_nd, hch_spec⟩ := hspec w hw_mem
      rw [hnd] at hcw_nd; injection hcw_nd with hcw_eq; injection hcw_eq with _ hcw_eq
      subst hcw_eq
      have hw_lt := hw_ty.lt_len
      have hcw_ty : H_src.HasType c_w (P.applyNorm (.mu P)) := by
        have h := hw_ty; rw [H_src.hasType_eq hw_lt] at h
        rw [List.getElem?_eq_getElem hw_lt, Option.some.injEq] at hnd
        rw [hnd] at h; exact h.2
      have hmemo_ch : ∀ v ∈ H_src.polyIdChildren P c_w, H_init.HasType (memo_init v) γ := by
        intro v hv
        obtain ⟨hvw, hvmem⟩ := hch_spec v hv
        have hvnot : v ∉ w :: rest := by
          simp only [List.mem_cons, not_or]
          exact ⟨Nat.ne_of_lt hvw, fun hmem ↦ by have := hpw.1 v hmem; omega⟩
        exact hinv v hvmem hvnot
      obtain ⟨H_arg', r_arg', happ', hp_arg, ht_arg, _, _⟩ :=
        H_src.applyPHeap_spec hinit hcw_ty hmemo_ch
      rw [happ] at happ'; injection happ' with heq; injection heq with hHa hra
      subst hHa; subst hra
      have ht_w : H_next.HasType r_w γ :=
        htstep (Heap.prefix_trans hinit hp_arg) ht_arg hstep
      have hp_step := Heap.prefix_trans hp_arg hstep.prefix_le
      obtain ⟨stepCost_rest, hsum_rest, hall_rest⟩ := ih hrest hpw.2
        (Heap.prefix_trans hinit hp_step)
        (fun u hu ↦ hsub u (by simp [hu]))
        (fun u humem hunot ↦ by
          by_cases huw : u = w
          · subst huw; rw [Function.update_self]; exact ht_w
          · rw [Function.update_of_ne huw]
            exact (hinv u humem (by simp [huw, hunot])).mono hp_step)
      have hmut := EvalDP.prefix_and_root_mutual.2 hrest
      have hw_not_rest : w ∉ rest := fun hmem ↦ Nat.lt_irrefl w (hpw.1 w hmem)
      let sc : ℕ → ℕ := Function.update stepCost_rest w c_step
      have hmap_eq : rest.map (fun u ↦ 1 + sc u) = rest.map (fun u ↦ 1 + stepCost_rest u) := by
        apply List.map_congr_left
        intro u hu
        have hne : u ≠ w := fun heq ↦ hw_not_rest (heq ▸ hu)
        simp [sc, hne]
      refine ⟨sc, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, hmap_eq, ← hsum_rest, sc, Function.update_self]
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hurest
        · refine ⟨c_w, H_init, H_arg, H_next, r_arg, r_w, memo_init,
            Heap.prefix_refl _, hmut.1, hnd, hcw_ty, ?_, hmemo_ch, happ, ht_arg, ?_, ?_⟩
          · intro v hvw
            have hv_not : v ∉ rest := fun hmem ↦ by have := hpw.1 v hmem; omega
            rw [hmut.2.2 v hv_not, Function.update_of_ne (Nat.ne_of_lt hvw)]
          · simpa [sc] using hstep
          · rw [hmut.2.2 u hw_not_rest, Function.update_self]
        · obtain ⟨cu, H_bef, H_arg'', H_next', r_arg'', r_u, memo_bef,
            hp1, hp2, hnd', hcu_ty, hmb, hmc, happ'', ht_arg'', hstep', hmu⟩ := hall_rest u hurest
          have hne : u ≠ w := fun heq ↦ hw_not_rest (heq ▸ hurest)
          refine ⟨cu, H_bef, H_arg'', H_next', r_arg'', r_u, memo_bef,
            Heap.prefix_trans hp_step hp1, hp2, hnd', hcu_ty, hmb, hmc, happ'', ht_arg'', ?_, hmu⟩
          simpa [sc, hne] using hstep'

/-! ### Constructor Reachability Invariants and Lemma `l:costs`(a) -/

/-- Every constructor vertex reachable from `EvalTD`'s result is either newly allocated or
already reachable from the free variables of `e` in `θ`. -/
theorem EvalTD.cVerts_subset_env_or_new {e : Expr} {θ : Env} {H H' : Heap} {r c : ℕ}
    (h : EvalTD e θ H r H' c)
    (hib : ∀ x ∈ e.fv, ∀ rx, θ.lookup x = some rx → rx < H.len) :
    ∀ u ∈ H'.cVerts r, H.len ≤ u ∨ u ∈ Env.cVertsOf H θ e.fv := by
  induction h with
  | @var x θ H r hlu _ =>
    intro u hu
    right
    simp only [Env.cVertsOf_eq_biUnion, Finset.mem_biUnion, Expr.fv_var,
      Finset.mem_singleton]
    exact ⟨x, rfl, by simpa [hlu] using hu⟩
  | @app x e₀ e₁ θ H r₁ H₁ c₁ r H₂ c₂ h₁ h₂ ih₁ ih₂ =>
    have hib₁ : ∀ y ∈ e₁.fv, ∀ ry, θ.lookup y = some ry → ry < H.len :=
      fun y hy ↦ hib y (by simp [hy])
    have hib₂ : ∀ y ∈ e₀.fv, ∀ ry, (θ.extend x r₁).lookup y = some ry → ry < H₁.len := by
      intro y hy ry hlu
      by_cases hyx : y = x
      · subst hyx; simp only [Env.lookup_extend_self, Option.some.injEq] at hlu
        subst hlu; exact h₁.root_lt
      · simp only [Env.lookup_extend_ne _ hyx] at hlu
        exact Nat.lt_of_lt_of_le (hib y (by simp [hy, hyx]) ry hlu) h₁.prefix_le.len_le
    intro u hu
    rcases ih₂ hib₂ u hu with hge | henv
    · exact Or.inl (le_trans h₁.prefix_le.len_le hge)
    · have hsub := Env.cVertsOf_extend_subset H₁ θ x r₁ e₀.fv henv
      simp only [Finset.mem_union] at hsub
      rcases hsub with hrest | hr₁
      · rw [Env.cVertsOf_prefix_eq h₁.prefix_le (fun y hy ry hlu ↦
            hib y (by simp [Finset.mem_erase.mp hy]) ry hlu)] at hrest
        exact Or.inr (Env.cVertsOf_mono
          (by intro y hy; simp [Finset.mem_erase.mp hy]) hrest)
      · rcases ih₁ hib₁ u hr₁ with hge | he₁
        · exact Or.inl hge
        · exact Or.inr (Env.cVertsOf_mono (by intro y hy; simp [hy]) he₁)
  | @unit θ H =>
    intro u hu
    left
    have hlt := H.lt_len_push .unit (children_unit_lt' H)
    simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu
    rw [Heap.reach_eq hlt, Heap.getElem_push_self] at hu
    simp only [Finset.mem_singleton] at hu
    omega
  | @pair e₁ e₂ θ H r₁ H₁ c₁ r₂ H₂ c₂ h₁ h₂ hr₁ hr₂ ih₁ ih₂ =>
    have hib₁ : ∀ y ∈ e₁.fv, ∀ ry, θ.lookup y = some ry → ry < H.len :=
      fun y hy ↦ hib y (by simp [hy])
    have hib₂ : ∀ y ∈ e₂.fv, ∀ ry, θ.lookup y = some ry → ry < H₁.len := fun y hy ry hlu ↦
      Nat.lt_of_lt_of_le (hib y (by simp [hy]) ry hlu) h₁.prefix_le.len_le
    set nd := VNode.pair (H₂.nodeTy r₁) (H₂.nodeTy r₂) r₁ r₂
    set Hp := H₂.push nd (children_pair_lt hr₁ hr₂)
    have hlt := H₂.lt_len_push nd (children_pair_lt hr₁ hr₂)
    have hp := H₂.prefix_push nd (children_pair_lt hr₁ hr₂)
    intro u hu
    simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu
    rw [Hp.reach_eq hlt, Heap.getElem_push_self] at hu
    dsimp only [nd] at hu
    rw [H₂.reach_prefix_eq hp hr₁, H₂.reach_prefix_eq hp hr₂] at hu
    simp only [Finset.mem_insert, Finset.mem_union] at hu
    rcases hu.1 with rfl | hu₁ | hu₂
    · exact Or.inl (le_trans h₁.prefix_le.len_le h₂.prefix_le.len_le)
    · have hc₁ : u ∈ H₁.cVerts r₁ := by
        rw [← H₁.cVerts_prefix_eq h₂.prefix_le h₁.root_lt]
        simp only [Heap.cVerts_eq_filter, Finset.mem_filter]
        exact ⟨hu₁, by simpa [Heap.isConstr_eq_getElem?,
          hp.getElem?_eq (H₂.reach_lt_len hr₁ hu₁)] using
          (show (H₂.push nd (children_pair_lt hr₁ hr₂)).isConstr u = true from hu.2)⟩
      rcases ih₁ hib₁ u hc₁ with hge | he₁
      · exact Or.inl hge
      · exact Or.inr (Env.cVertsOf_mono (by intro y hy; simp [hy]) he₁)
    · have hc₂ : u ∈ H₂.cVerts r₂ := by
        simp only [Heap.cVerts_eq_filter, Finset.mem_filter]
        exact ⟨hu₂, by simpa [Heap.isConstr_eq_getElem?,
          hp.getElem?_eq (H₂.reach_lt_len hr₂ hu₂)] using
          (show (H₂.push nd (children_pair_lt hr₁ hr₂)).isConstr u = true from hu.2)⟩
      rcases ih₂ hib₂ u hc₂ with hge | he₂
      · exact Or.inl (le_trans h₁.prefix_le.len_le hge)
      · rw [Env.cVertsOf_prefix_eq h₁.prefix_le (fun y hy ry hlu ↦
            hib y (by simp [hy]) ry hlu)] at he₂
        exact Or.inr (Env.cVertsOf_mono (by intro y hy; simp [hy]) he₂)
  | @proj fst e θ H r₁ H₁ c₁ t₁ t₂ a b h₁ hnd ih =>
    have hlt := h₁.root_lt
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hnd
    intro u hu
    have hsub : u ∈ H₁.cVerts r₁ := by
      simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu ⊢
      refine ⟨?_, hu.2⟩
      rw [H₁.reach_eq hlt, hnd]
      cases fst
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hu.1)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hu.1)
    exact ih (by simpa using hib) u hsub
  | @inj left t₁ t₂ e θ H r₁ H₁ c₁ h₁ hr₁ ih =>
    set Hp := H₁.push (.inj left t₁ t₂ r₁) (children_inj_lt hr₁)
    have hlt := H₁.lt_len_push (.inj left t₁ t₂ r₁) (children_inj_lt hr₁)
    have hp := H₁.prefix_push (.inj left t₁ t₂ r₁) (children_inj_lt hr₁)
    intro u hu
    simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu
    rw [Hp.reach_eq hlt, Heap.getElem_push_self] at hu
    dsimp only at hu
    rw [H₁.reach_prefix_eq hp hr₁] at hu
    simp only [Finset.mem_insert] at hu
    rcases hu.1 with rfl | hu₁
    · exact Or.inl h₁.prefix_le.len_le
    · have hc₁ : u ∈ H₁.cVerts r₁ := by
        simp only [Heap.cVerts_eq_filter, Finset.mem_filter]
        exact ⟨hu₁, by simpa [Heap.isConstr_eq_getElem?,
          hp.getElem?_eq (H₁.reach_lt_len hr₁ hu₁)] using
          (show (H₁.push (.inj left t₁ t₂ r₁) (children_inj_lt hr₁)).isConstr u = true from hu.2)⟩
      exact ih (by simpa using hib) u hc₁
  | @case e₀ x₁ e₁ x₂ e₂ θ H r₀ H₀ c₀ b t₁ t₂ a r H₁ c₁ h₀ hnd h₁ ih₀ ih₁ =>
    have hib₀ : ∀ y ∈ e₀.fv, ∀ ry, θ.lookup y = some ry → ry < H.len :=
      fun y hy ↦ hib y (by simp [hy])
    have hr₀ := h₀.root_lt
    rw [List.getElem?_eq_getElem hr₀, Option.some.injEq] at hnd
    have ha_lt : a < H₀.len :=
      Nat.lt_trans (H₀.acyclic r₀ hr₀ a (by simp [hnd])) hr₀
    have ha_sub : H₀.cVerts a ⊆ H₀.cVerts r₀ := by
      intro u hu
      simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu ⊢
      rw [H₀.reach_eq hr₀, hnd]
      exact ⟨Finset.mem_insert_of_mem hu.1, hu.2⟩
    cases b with
    | true =>
      have hib₁ : ∀ y ∈ e₁.fv, ∀ ry, (θ.extend x₁ a).lookup y = some ry → ry < H₀.len := by
        intro y hy ry hlu
        by_cases hyx : y = x₁
        · subst hyx; simp only [Env.lookup_extend_self, Option.some.injEq] at hlu
          subst hlu; exact ha_lt
        · simp only [Env.lookup_extend_ne _ hyx] at hlu
          exact Nat.lt_of_lt_of_le (hib y (by simp [hy, hyx]) ry hlu) h₀.prefix_le.len_le
      intro u hu
      rcases ih₁ hib₁ u hu with hge | henv
      · exact Or.inl (le_trans h₀.prefix_le.len_le hge)
      · have hsub := Env.cVertsOf_extend_subset H₀ θ x₁ a e₁.fv henv
        simp only [Finset.mem_union] at hsub
        rcases hsub with hrest | ha
        · rw [Env.cVertsOf_prefix_eq h₀.prefix_le (fun y hy ry hlu ↦
              hib y (by simp [Finset.mem_erase.mp hy]) ry hlu)] at hrest
          exact Or.inr (Env.cVertsOf_mono
            (by intro y hy; simp [Finset.mem_erase.mp hy]) hrest)
        · rcases ih₀ hib₀ u (ha_sub ha) with hge | he₀
          · exact Or.inl hge
          · exact Or.inr (Env.cVertsOf_mono (by intro y hy; simp [hy]) he₀)
    | false =>
      have hib₂ : ∀ y ∈ e₂.fv, ∀ ry, (θ.extend x₂ a).lookup y = some ry → ry < H₀.len := by
        intro y hy ry hlu
        by_cases hyx : y = x₂
        · subst hyx; simp only [Env.lookup_extend_self, Option.some.injEq] at hlu
          subst hlu; exact ha_lt
        · simp only [Env.lookup_extend_ne _ hyx] at hlu
          exact Nat.lt_of_lt_of_le (hib y (by simp [hy, hyx]) ry hlu) h₀.prefix_le.len_le
      intro u hu
      rcases ih₁ hib₂ u hu with hge | henv
      · exact Or.inl (le_trans h₀.prefix_le.len_le hge)
      · have hsub := Env.cVertsOf_extend_subset H₀ θ x₂ a e₂.fv henv
        simp only [Finset.mem_union] at hsub
        rcases hsub with hrest | ha
        · rw [Env.cVertsOf_prefix_eq h₀.prefix_le (fun y hy ry hlu ↦
              hib y (by simp [Finset.mem_erase.mp hy]) ry hlu)] at hrest
          exact Or.inr (Env.cVertsOf_mono
            (by intro y hy; simp [Finset.mem_erase.mp hy]) hrest)
        · rcases ih₀ hib₀ u (ha_sub ha) with hge | he₀
          · exact Or.inl hge
          · exact Or.inr (Env.cVertsOf_mono (by intro y hy; simp [hy]) he₀)
  | @constr P e θ H r₁ H₁ c₁ h₁ hr₁ ih | @constrS P e θ H r₁ H₁ c₁ h₁ hr₁ ih =>
    set Hp := H₁.push (.constr P r₁) (children_constr_lt hr₁)
    have hlt := H₁.lt_len_push (.constr P r₁) (children_constr_lt hr₁)
    have hp := H₁.prefix_push (.constr P r₁) (children_constr_lt hr₁)
    intro u hu
    simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu
    rw [Hp.reach_eq hlt, Heap.getElem_push_self] at hu
    dsimp only at hu
    rw [H₁.reach_prefix_eq hp hr₁] at hu
    simp only [Finset.mem_insert] at hu
    rcases hu.1 with rfl | hu₁
    · exact Or.inl h₁.prefix_le.len_le
    · have hc₁ : u ∈ H₁.cVerts r₁ := by
        simp only [Heap.cVerts_eq_filter, Finset.mem_filter]
        exact ⟨hu₁, by simpa [Heap.isConstr_eq_getElem?,
          hp.getElem?_eq (H₁.reach_lt_len hr₁ hu₁)] using
          (show (H₁.push (.constr P r₁) (children_constr_lt hr₁)).isConstr u = true from hu.2)⟩
      exact ih (by simpa using hib) u hc₁
  | @destr P e θ H r₁ H₁ c₁ a h₁ hnd ih | @destrS P e θ H r₁ H₁ c₁ a h₁ hnd ih =>
    have hlt := h₁.root_lt
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hnd
    intro u hu
    have hsub : u ∈ H₁.cVerts r₁ := by
      simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu ⊢
      rw [H₁.reach_eq hlt, hnd]
      exact ⟨Finset.mem_insert_of_mem hu.1, hu.2⟩
    exact ih (by simpa using hib) u hsub
  | @fold P γ z e₀ e₁ θ H r H' c _ ih =>
    have hfv : (Expr.app (.lam z e₀)
        (.app (liftPTyped P P γ (.lam z e₀) (Expr.lam z e₀).varBound) (.destr P e₁))).fv ⊆
        (Expr.fold P γ (.lam z e₀) e₁).fv := by
      intro y hy
      simp only [Expr.fv_lam, Expr.fv_app,
        Expr.fv_destr, Expr.fv_fold,
        Finset.mem_union,
        Finset.mem_erase] at hy ⊢
      rcases hy with ⟨hyz, hy₀⟩ | hlift | hy₁
      · exact Or.inl ⟨hyz, hy₀⟩
      · have hsub := fv_liftPTyped_subset P P γ (.lam z e₀) (Expr.lam z e₀).varBound hlift
        simp only [Expr.fv_lam,
          Finset.mem_erase] at hsub
        exact Or.inl hsub
      · exact Or.inr hy₁
    intro u hu
    rcases ih (fun y hy ↦ hib y (hfv hy)) u hu with hge | henv
    · exact Or.inl hge
    · exact Or.inr (Env.cVertsOf_mono hfv henv)
  | toSafe _ ih | toNorm _ ih => exact ih (by simpa using hib)
  | @prim op e θ H r₁ H₁ c₁ h₁ _ =>
    intro u hu
    left
    have hge := (H₁.allocTree_spec (op.evalTree (H₁.unfold r₁))).2.1 u (Finset.mem_filter.mp hu).1
    exact le_trans h₁.prefix_le.len_le hge

/-- Size-cost bound for any `EvalTD` evaluation (general form of Lemma `l:costs`(a)). -/
theorem EvalTD.size_le_env_add_cost {e : Expr} {θ : Env} {H H' : Heap} {r c : ℕ}
    (h : EvalTD e θ H r H' c)
    (hib : ∀ x ∈ e.fv, ∀ rx, θ.lookup x = some rx → rx < H.len) :
    H'.size r ≤ (Env.cVertsOf H θ e.fv).card + c := by
  have hsub : H'.cVerts r ⊆ Env.cVertsOf H θ e.fv ∪
      (Finset.range H'.len).filter (fun u ↦ H.len ≤ u ∧ H'.isConstr u) := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    rcases h.cVerts_subset_env_or_new hib u hu with hge | henv
    · exact Or.inr ⟨H'.reach_lt_len h.root_lt (Finset.mem_filter.mp hu).1, hge,
        (Finset.mem_filter.mp hu).2⟩
    · exact Or.inl henv
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left h.cVerts_new_le_cost _))

/-- Every free variable of a well-typed `S₁⁻` expression is bound in its typing context. -/
theorem HasTypeS1.fv_mem_ctx {Γ : Ctx NormTy} {e : Expr} {τ : S1Ty}
    (h : HasTypeS1 Γ e τ) : ∀ {x}, x ∈ e.fv → ∃ σ, Γ.lookup x = some σ := by
  induction h with
  | var hlu _ =>
    intro x hx; simp only [Expr.fv_var,
      Finset.mem_singleton] at hx; subst hx; exact ⟨_, hlu⟩
  | @lam _ y _ _ _ _ _ ih =>
    intro x hx
    simp only [Expr.fv_lam,
      Finset.mem_erase] at hx
    obtain ⟨σ, hσ⟩ := ih hx.2
    rw [Ctx.lookup_extend_ne _ hx.1] at hσ
    exact ⟨σ, hσ⟩
  | app _ _ ih₀ ih₁ | pair _ _ ih₀ ih₁ | fold _ _ _ ih₀ ih₁ =>
    intro x hx
    simp only [Expr.fv_lam, Expr.fv_app, Expr.fv_pair,
      Expr.fv_fold,
      Finset.mem_union] at hx
    rcases hx with h0 | h1
    · exact ih₀ h0
    · exact ih₁ h1
  | unit => intro x hx; simp at hx
  | proj _ ih | inj _ _ _ ih | constr _ _ ih | destr _ ih =>
    intro x hx; exact ih (by simpa using hx)
  | @case _ _ x₁ _ x₂ _ _ _ _ _ _ _ ih₀ ih₁ ih₂ =>
    intro x hx
    simp only [Expr.fv_case,
      Finset.mem_union,
      Finset.mem_erase] at hx
    rcases hx with (h0 | ⟨hne1, h1⟩) | ⟨hne2, h2⟩
    · exact ih₀ h0
    · obtain ⟨σ, hσ⟩ := ih₁ h1; rw [Ctx.lookup_extend_ne _ hne1] at hσ; exact ⟨σ, hσ⟩
    · obtain ⟨σ, hσ⟩ := ih₂ h2; rw [Ctx.lookup_extend_ne _ hne2] at hσ; exact ⟨σ, hσ⟩

/-- Every constructor vertex reachable from a well-typed `EvalDP` result is either newly
allocated or already reachable from the free variables of `e` in `θ`. -/
theorem EvalDP.cVerts_subset_env_or_new {Γ : Ctx NormTy} {e : Expr} {γ : NormTy}
    (ht : HasTypeS1 Γ e (.ground γ)) :
    ∀ {H H' : Heap} {θ : Env} {r c : ℕ},
      Env.WellTyped H Γ θ → EvalDP e θ H r H' c →
      ∀ u ∈ H'.cVerts r, H.len ≤ u ∨ u ∈ Env.cVertsOf H θ e.fv := by
  suffices hgen : ∀ {Γ : Ctx NormTy} {e : Expr} {τ : S1Ty}, HasTypeS1 Γ e τ →
      match τ with
      | .ground γ =>
        ∀ {H H' : Heap} {θ : Env} {r c : ℕ},
          Env.WellTyped H Γ θ → EvalDP e θ H r H' c →
          ∀ u ∈ H'.cVerts r, H.len ≤ u ∨ u ∈ Env.cVertsOf H θ e.fv
      | .arrow γ₁ γ₀ =>
        ∃ x body, e = .lam x body ∧
          ∀ {H H' : Heap} {θ : Env} {r₁ r c : ℕ},
            Env.WellTyped H Γ θ → H.HasType r₁ γ₁ →
            EvalDP body (θ.extend x r₁) H r H' c →
            ∀ u ∈ H'.cVerts r, H.len ≤ u ∨ u ∈ Env.cVertsOf H (θ.extend x r₁) body.fv by
    intro H H' θ r c hwt he u hu
    exact hgen ht hwt he u hu
  intro Γ e τ hder
  have hwt_ib : ∀ {Γ : Ctx NormTy} {e : Expr} {τ : S1Ty}, HasTypeS1 Γ e τ →
      ∀ {H : Heap} {θ : Env}, Env.WellTyped H Γ θ →
      ∀ x ∈ e.fv, ∀ rx, θ.lookup x = some rx → rx < H.len := by
    intro Γ' e' τ' hd H' θ' hwt x hx rx hlu
    obtain ⟨σ, hσ⟩ := hd.fv_mem_ctx hx
    obtain ⟨r', hr', hty'⟩ := hwt x σ hσ
    rw [hlu] at hr'; injection hr' with hreq; subst hreq; exact hty'.lt_len
  induction hder with
  | var _ _ =>
    intro H H' θ r c _ he u hu
    cases he with
    | var hlu' _ =>
      right
      simp only [Env.cVertsOf_eq_biUnion, Finset.mem_biUnion, Expr.fv_var,
        Finset.mem_singleton]
      exact ⟨_, rfl, by simpa [hlu'] using hu⟩
  | @lam _ x γ₁ γ₀ body _ _ ih =>
    exact ⟨x, body, rfl, fun hwt hr₁ he ↦ ih (hwt.extend x hr₁) he⟩
  | @app _ _ _ _ _ hf ha ihf iha =>
    intro H H' θ r c hwt he u hu
    obtain ⟨x, body, rfl, hfn⟩ := ihf
    cases he with
    | app h₁ h₂ =>
      have ht₁ := EvalDP.hasType_S1 ha hwt h₁
      rcases hfn (hwt.mono h₁.prefix_le) ht₁ h₂ u hu with hge | henv
      · exact Or.inl (le_trans h₁.prefix_le.len_le hge)
      · have hsub := Env.cVertsOf_extend_subset _ θ x _ body.fv henv
        simp only [Finset.mem_union] at hsub
        rcases hsub with hrest | hr₁
        · rw [Env.cVertsOf_prefix_eq h₁.prefix_le (fun y hy rx hlu ↦
              hwt_ib hf hwt y (by simpa using hy) rx hlu)] at hrest
          exact Or.inr (Env.cVertsOf_mono
            (by intro y hy; simp [Finset.mem_erase.mp hy]) hrest)
        · rcases iha hwt h₁ u hr₁ with hge | he₁
          · exact Or.inl hge
          · exact Or.inr (Env.cVertsOf_mono (by intro y hy; simp [hy]) he₁)
  | unit =>
    intro H H' θ r c _ he u hu
    cases he with
    | unit =>
      left
      have hlt := H.lt_len_push .unit (children_unit_lt' H)
      simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu
      rw [Heap.reach_eq hlt, Heap.getElem_push_self] at hu
      simp only [Finset.mem_singleton] at hu; omega
  | @pair _ e₁ e₂ _ _ he₁ he₂ ih₁ ih₂ =>
    intro H H' θ r c hwt he u hu
    cases he with
    | @pair _ _ _ _ r₁ H₁ _ r₂ H₂ _ h₁ h₂ hr₁ hr₂ =>
      set nd := VNode.pair (H₂.nodeTy r₁) (H₂.nodeTy r₂) r₁ r₂
      set Hp := H₂.push nd (children_pair_lt hr₁ hr₂)
      have hlt := H₂.lt_len_push nd (children_pair_lt hr₁ hr₂)
      have hp := H₂.prefix_push nd (children_pair_lt hr₁ hr₂)
      simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu
      rw [Hp.reach_eq hlt, Heap.getElem_push_self] at hu
      dsimp only [nd] at hu
      rw [H₂.reach_prefix_eq hp hr₁, H₂.reach_prefix_eq hp hr₂] at hu
      simp only [Finset.mem_insert, Finset.mem_union] at hu
      rcases hu.1 with rfl | hu₁ | hu₂
      · exact Or.inl (le_trans h₁.prefix_le.len_le h₂.prefix_le.len_le)
      · have hc₁ : u ∈ H₁.cVerts r₁ := by
          rw [← H₁.cVerts_prefix_eq h₂.prefix_le h₁.root_lt]
          simp only [Heap.cVerts_eq_filter, Finset.mem_filter]
          exact ⟨hu₁, by simpa [Heap.isConstr_eq_getElem?,
            hp.getElem?_eq (H₂.reach_lt_len hr₁ hu₁)] using
            (show (H₂.push nd (children_pair_lt hr₁ hr₂)).isConstr u = true from hu.2)⟩
        rcases ih₁ hwt h₁ u hc₁ with hge | he₁'
        · exact Or.inl hge
        · exact Or.inr (Env.cVertsOf_mono (by intro y hy; simp [hy]) he₁')
      · have hc₂ : u ∈ H₂.cVerts r₂ := by
          simp only [Heap.cVerts_eq_filter, Finset.mem_filter]
          exact ⟨hu₂, by simpa [Heap.isConstr_eq_getElem?,
            hp.getElem?_eq (H₂.reach_lt_len hr₂ hu₂)] using
            (show (H₂.push nd (children_pair_lt hr₁ hr₂)).isConstr u = true from hu.2)⟩
        rcases ih₂ (hwt.mono h₁.prefix_le) h₂ u hc₂ with hge | he₂'
        · exact Or.inl (le_trans h₁.prefix_le.len_le hge)
        · rw [Env.cVertsOf_prefix_eq h₁.prefix_le (fun y hy rx hlu ↦
              hwt_ib he₂ hwt y hy rx hlu)] at he₂'
          exact Or.inr (Env.cVertsOf_mono (by intro y hy; simp [hy]) he₂')
  | @proj _ b _ _ _ _ ih =>
    intro H H' θ r c hwt he u hu
    cases he with
    | @proj _ _ _ _ r₁ _ _ _ _ _ _ h₁ hnd =>
      have hlt := h₁.root_lt
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hnd
      have hsub : u ∈ H'.cVerts r₁ := by
        simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu ⊢
        refine ⟨?_, hu.2⟩
        rw [H'.reach_eq hlt, hnd]
        cases b
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hu.1)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hu.1)
      exact ih hwt h₁ u hsub
  | @inj _ left _ t₁ t₂ _ _ _ ih =>
    intro H H' θ r c hwt he u hu
    cases he with
    | @inj _ _ _ _ _ _ r₁ H₁ _ h₁ hr₁ =>
      set Hp := H₁.push (.inj left t₁ t₂ r₁) (children_inj_lt hr₁)
      have hlt := H₁.lt_len_push (.inj left t₁ t₂ r₁) (children_inj_lt hr₁)
      have hp := H₁.prefix_push (.inj left t₁ t₂ r₁) (children_inj_lt hr₁)
      simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu
      rw [Hp.reach_eq hlt, Heap.getElem_push_self] at hu
      dsimp only at hu
      rw [H₁.reach_prefix_eq hp hr₁] at hu
      simp only [Finset.mem_insert] at hu
      rcases hu.1 with rfl | hu₁
      · exact Or.inl h₁.prefix_le.len_le
      · have hc₁ : u ∈ H₁.cVerts r₁ := by
          simp only [Heap.cVerts_eq_filter, Finset.mem_filter]
          exact ⟨hu₁, by simpa [Heap.isConstr_eq_getElem?,
            hp.getElem?_eq (H₁.reach_lt_len hr₁ hu₁)] using
            (show (H₁.push (.inj left t₁ t₂ r₁) (children_inj_lt hr₁)).isConstr u = true from hu.2)⟩
        exact ih hwt h₁ u hc₁
  | @case _ e₀ x₁ e₁ x₂ e₂ γ₁ γ₂ γ h₀ h₁ h₂ ih₀ ih₁ ih₂ =>
    intro H H' θ r c hwt he u hu
    cases he with
    | @case _ _ _ _ _ _ _ r₀ H₀ _ b _ _ a _ _ _ he₀ hnd he_b =>
      have ht₀ := EvalDP.hasType_S1 h₀ hwt he₀
      have hr₀ := ht₀.lt_len
      rw [H₀.hasType_eq hr₀] at ht₀
      rw [List.getElem?_eq_getElem hr₀, Option.some.injEq] at hnd
      rw [hnd] at ht₀
      have ha_sub : H₀.cVerts a ⊆ H₀.cVerts r₀ := by
        intro v hv
        simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hv ⊢
        rw [H₀.reach_eq hr₀, hnd]
        exact ⟨Finset.mem_insert_of_mem hv.1, hv.2⟩
      cases b with
      | true =>
        simp only [↓reduceIte, NormTy.sum.injEq] at ht₀ he_b
        obtain ⟨⟨rfl, rfl⟩, ha_ty⟩ := ht₀
        rcases ih₁ ((hwt.mono he₀.prefix_le).extend x₁ ha_ty) he_b u hu with hge | henv
        · exact Or.inl (le_trans he₀.prefix_le.len_le hge)
        · have hsub := Env.cVertsOf_extend_subset H₀ θ x₁ a e₁.fv henv
          simp only [Finset.mem_union] at hsub
          rcases hsub with hrest | ha
          · rw [Env.cVertsOf_prefix_eq he₀.prefix_le (fun y hy rx hlu ↦
                hwt_ib (HasTypeS1.case h₀ h₁ h₂) hwt y
                  (by simp [Finset.mem_erase.mp hy]) rx hlu)] at hrest
            exact Or.inr (Env.cVertsOf_mono
              (by intro y hy; simp [Finset.mem_erase.mp hy]) hrest)
          · rcases ih₀ hwt he₀ u (ha_sub ha) with hge | he₀'
            · exact Or.inl hge
            · exact Or.inr (Env.cVertsOf_mono (by intro y hy; simp [hy]) he₀')
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, NormTy.sum.injEq] at ht₀ he_b
        obtain ⟨⟨rfl, rfl⟩, ha_ty⟩ := ht₀
        rcases ih₂ ((hwt.mono he₀.prefix_le).extend x₂ ha_ty) he_b u hu with hge | henv
        · exact Or.inl (le_trans he₀.prefix_le.len_le hge)
        · have hsub := Env.cVertsOf_extend_subset H₀ θ x₂ a e₂.fv henv
          simp only [Finset.mem_union] at hsub
          rcases hsub with hrest | ha
          · rw [Env.cVertsOf_prefix_eq he₀.prefix_le (fun y hy rx hlu ↦
                hwt_ib (HasTypeS1.case h₀ h₁ h₂) hwt y
                  (by simp [Finset.mem_erase.mp hy]) rx hlu)] at hrest
            exact Or.inr (Env.cVertsOf_mono
              (by intro y hy; simp [Finset.mem_erase.mp hy]) hrest)
          · rcases ih₀ hwt he₀ u (ha_sub ha) with hge | he₀'
            · exact Or.inl hge
            · exact Or.inr (Env.cVertsOf_mono (by intro y hy; simp [hy]) he₀')
  | @constr _ P _ _ _ ih =>
    intro H H' θ r c hwt he u hu
    cases he with
    | @constr _ _ _ _ r₁ H₁ _ h₁ hr₁ =>
      set Hp := H₁.push (.constr P r₁) (children_constr_lt hr₁)
      have hlt := H₁.lt_len_push (.constr P r₁) (children_constr_lt hr₁)
      have hp := H₁.prefix_push (.constr P r₁) (children_constr_lt hr₁)
      simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu
      rw [Hp.reach_eq hlt, Heap.getElem_push_self] at hu
      dsimp only at hu
      rw [H₁.reach_prefix_eq hp hr₁] at hu
      simp only [Finset.mem_insert] at hu
      rcases hu.1 with rfl | hu₁
      · exact Or.inl h₁.prefix_le.len_le
      · have hc₁ : u ∈ H₁.cVerts r₁ := by
          simp only [Heap.cVerts_eq_filter, Finset.mem_filter]
          exact ⟨hu₁, by simpa [Heap.isConstr_eq_getElem?,
            hp.getElem?_eq (H₁.reach_lt_len hr₁ hu₁)] using
            (show (H₁.push (.constr P r₁) (children_constr_lt hr₁)).isConstr u = true from hu.2)⟩
        exact ih hwt h₁ u hc₁
  | @destr _ P _ _ ih =>
    intro H H' θ r c hwt he u hu
    cases he with
    | @destr _ _ _ _ r₁ _ _ a h₁ hnd =>
      have hlt := h₁.root_lt
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hnd
      have hsub : u ∈ H'.cVerts r₁ := by
        simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hu ⊢
        rw [H'.reach_eq hlt, hnd]
        exact ⟨Finset.mem_insert_of_mem hu.1, hu.2⟩
      exact ih hwt h₁ u hsub
  | @fold Γ₀ P z e₀ e₁ γ _ hstep he₁ ih₀ ih₁ =>
    intro H H' θ r c hwt he u hu
    obtain ⟨z', e₀', heq, hfn⟩ := ih₀
    injection heq with hz he₀'
    subst hz; subst he₀'
    cases he with
    | @fold _ _ _ _ _ _ _ r₁ H₁ _ memo H_fin_dp _ h₁ hfold hr₁ =>
      have ht₁ := EvalDP.hasType_S1 he₁ hwt h₁
      have hspec := H₁.recNodes_spec ht₁
      have hstep_body : HasTypeS1 (Γ₀.extend z (P.applyNorm γ)) e₀ (.ground γ) := by
        cases hstep with | lam _ hb => exact hb
      have hloop : ∀ (ws : List ℕ) (Hc H_fin : Heap) (memo_i memo_f : ℕ → ℕ) (c₂ : ℕ),
          H₁.Prefix Hc →
          ws.Pairwise (· < ·) →
          (∀ w ∈ ws, w ∈ H₁.recNodes P r₁) →
          (∀ q ∈ H₁.recNodes P r₁, q ∉ ws →
            Hc.HasType (memo_i q) γ ∧
            ∀ v ∈ Hc.cVerts (memo_i q), H.len ≤ v ∨
              v ∈ Env.cVertsOf H θ (Expr.fold P γ (.lam z e₀) e₁).fv) →
          EvalDPFold H₁ P γ z e₀ θ ws Hc memo_i memo_f H_fin c₂ →
          ∀ q ∈ H₁.recNodes P r₁,
            H_fin.HasType (memo_f q) γ ∧
            ∀ v ∈ H_fin.cVerts (memo_f q), H.len ≤ v ∨
              v ∈ Env.cVertsOf H θ (Expr.fold P γ (.lam z e₀) e₁).fv := by
        intro ws
        induction ws with
        | nil =>
          intro Hc H_fin memo_i memo_f c₂ _ _ _ hinv hf
          cases hf with
          | nil => exact fun q hq ↦ hinv q hq (by simp)
        | cons w rest ihws =>
          intro Hc H_fin memo_i memo_f c₂ hsrc hpw hsub hinv hf
          rw [List.pairwise_cons] at hpw
          cases hf with
          | @cons _ _ _ _ _ _ _ _ _ _ H_arg r_arg H_next r_w _ _ _ _ c_w
              hnd happ hst hrest =>
            have hw_mem : w ∈ H₁.recNodes P r₁ := hsub w (by simp)
            obtain ⟨hw_ty, c_w', hcw_nd, hch_spec⟩ := hspec w hw_mem
            rw [hnd] at hcw_nd; injection hcw_nd with hcw_eq; injection hcw_eq with _ hcw_eq
            subst hcw_eq
            have hw_lt := hw_ty.lt_len
            have hcw_ty : H₁.HasType c_w (P.applyNorm (.mu P)) := by
              have h := hw_ty; rw [H₁.hasType_eq hw_lt] at h
              rw [List.getElem?_eq_getElem hw_lt, Option.some.injEq] at hnd
              rw [hnd] at h; exact h.2
            have hch_inv : ∀ q ∈ H₁.polyIdChildren P c_w,
                Hc.HasType (memo_i q) γ ∧
                ∀ v ∈ Hc.cVerts (memo_i q), H.len ≤ v ∨
                  v ∈ Env.cVertsOf H θ (Expr.fold P γ (.lam z e₀) e₁).fv := by
              intro q hq
              obtain ⟨hqw, hqmem⟩ := hch_spec q hq
              exact hinv q hqmem (by
                simp only [List.mem_cons, not_or]
                exact ⟨Nat.ne_of_lt hqw, fun hm ↦ by have := hpw.1 q hm; omega⟩)
            obtain ⟨H_arg', r_arg', happ', hp_arg, ht_arg, _, _⟩ :=
              H₁.applyPHeap_spec hsrc hcw_ty (fun q hq ↦ (hch_inv q hq).1)
            rw [happ] at happ'; injection happ' with heq2; injection heq2 with hHa hra
            subst hHa; subst hra
            obtain ⟨_, _, _, hcv_arg⟩ :=
              H₁.applyPHeap_prefix_and_cVerts hsrc hcw_ty.lt_len
                (fun q hq ↦ (hch_inv q hq).1.lt_len) happ
            have hwt_arg :=
              hwt.mono (Heap.prefix_trans h₁.prefix_le (Heap.prefix_trans hsrc hp_arg))
            have ht_w := EvalDP.hasType_S1 hstep_body (hwt_arg.extend z ht_arg) hst
            have hw_good : ∀ v ∈ H_next.cVerts r_w, H.len ≤ v ∨
                v ∈ Env.cVertsOf H θ (Expr.fold P γ (.lam z e₀) e₁).fv := by
              intro v hv
              rcases hfn hwt_arg ht_arg hst v hv with hge | henv
              · exact Or.inl (le_trans (Heap.prefix_trans h₁.prefix_le
                  (Heap.prefix_trans hsrc hp_arg)).len_le hge)
              · have hsub2 := Env.cVertsOf_extend_subset H_arg θ z r_arg e₀.fv henv
                simp only [Finset.mem_union] at hsub2
                rcases hsub2 with hrest_e | hr_arg
                · rw [Env.cVertsOf_prefix_eq
                    (Heap.prefix_trans h₁.prefix_le (Heap.prefix_trans hsrc hp_arg))
                    (fun y hy rx hlu ↦ hwt_ib hstep hwt y (by simpa using hy) rx hlu)]
                    at hrest_e
                  exact Or.inr (Env.cVertsOf_mono
                    (by intro y hy; simp [Finset.mem_erase.mp hy]) hrest_e)
                · have hmem_arg := hcv_arg hr_arg
                  simp only [Finset.mem_union, Finset.mem_biUnion] at hmem_arg
                  rcases hmem_arg with hcw_v | ⟨q, hq, hqv⟩
                  · have hcw_sub : H₁.cVerts c_w ⊆ H₁.cVerts r₁ := by
                      have hw_reach : w ∈ H₁.reach r₁ :=
                        (Finset.mem_filter.mp (H₁.recNodes_subset_cVerts P r₁ hw_mem)).1
                      intro x hx
                      simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hx ⊢
                      have hc_reach : c_w ∈ H₁.reach w := by
                        rw [H₁.reach_eq hw_lt]
                        rw [List.getElem?_eq_getElem hw_lt, Option.some.injEq] at hnd
                        rw [hnd]
                        exact Finset.mem_insert_of_mem (H₁.mem_reach_self hcw_ty.lt_len)
                      exact ⟨H₁.reach_trans (H₁.reach_trans hw_reach hc_reach) hx.1, hx.2⟩
                    rcases ih₁ hwt h₁ v (hcw_sub hcw_v) with hge | he₁'
                    · exact Or.inl hge
                    · exact Or.inr (Env.cVertsOf_mono (by intro y hy; simp [hy]) he₁')
                  · exact (hch_inv q hq).2 v hqv
            have hp_step := Heap.prefix_trans hp_arg hst.prefix_le
            exact ihws H_next H_fin (Function.update memo_i w r_w) memo_f _
              (Heap.prefix_trans hsrc hp_step) hpw.2 (fun q hq ↦ hsub q (by simp [hq]))
              (fun q hqmem hqnot ↦ by
                by_cases hqw : q = w
                · subst hqw; rw [Function.update_self]; exact ⟨ht_w, hw_good⟩
                · rw [Function.update_of_ne hqw]
                  obtain ⟨hq_ty, hq_g⟩ := hinv q hqmem (by simp [hqw, hqnot])
                  refine ⟨hq_ty.mono hp_step, fun v hv ↦ ?_⟩
                  rw [Hc.cVerts_prefix_eq hp_step hq_ty.lt_len] at hv
                  exact hq_g v hv)
              hrest
      exact (hloop ((H₁.recNodes P r₁).sort (· ≤ ·)) H₁ H' (fun _ ↦ 0) memo _
        (Heap.prefix_refl _) (sort_pairwise_lt _) (fun w hw ↦ (Finset.mem_sort _).mp hw)
        (fun q hq hnot ↦ absurd ((Finset.mem_sort _).mpr hq) hnot) hfold r₁ hr₁).2 u hu

/-- Size-cost bound for any well-typed `EvalDP` evaluation (general form of Lemma `l:costs`(a)). -/
theorem EvalDP.size_le_env_add_cost {Γ : Ctx NormTy} {e : Expr} {γ : NormTy}
    (ht : HasTypeS1 Γ e (.ground γ)) {H H' : Heap} {θ : Env} {r c : ℕ}
    (hwt : Env.WellTyped H Γ θ) (h : EvalDP e θ H r H' c) :
    H'.size r ≤ (Env.cVertsOf H θ e.fv).card + c := by
  have hsub : H'.cVerts r ⊆ Env.cVertsOf H θ e.fv ∪
      (Finset.range H'.len).filter (fun u ↦ H.len ≤ u ∧ H'.isConstr u) := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    rcases EvalDP.cVerts_subset_env_or_new ht hwt h u hu with hge | henv
    · exact Or.inr ⟨H'.reach_lt_len h.root_lt (Finset.mem_filter.mp hu).1, hge,
        (Finset.mem_filter.mp hu).2⟩
    · exact Or.inl henv
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left h.cVerts_new_le_cost _))

/-! ### Labeled DAG Homomorphisms `IsHomAt` -/

/-- Apply a vertex map `φ : ℕ → ℕ` to the outgoing child pointers of a `VNode`. -/
@[expose] def VNode.mapChildren (φ : ℕ → ℕ) : VNode → VNode
  | .unit => .unit
  | .inj b t₁ t₂ c => .inj b t₁ t₂ (φ c)
  | .pair t₁ t₂ c₁ c₂ => .pair t₁ t₂ (φ c₁) (φ c₂)
  | .constr P c => .constr P (φ c)

@[simp] theorem VNode.ty_mapChildren (φ : ℕ → ℕ) (nd : VNode) :
    (nd.mapChildren φ).ty = nd.ty := by
  cases nd <;> rfl

/-- `φ` is a labeled DAG homomorphism on all vertices reachable from `u` in `H₁` into `H₂`. -/
@[expose] def IsHomAt (H₁ H₂ : Heap) (φ : ℕ → ℕ) (u : ℕ) : Prop :=
  u < H₁.len ∧
  ∀ v ∈ H₁.reach u, ∃ (hv : v < H₁.len) (hφ : φ v < H₂.len),
    (H₁.nodes[v]'hv).mapChildren φ = H₂.nodes[φ v]'hφ

/-- Pointwise environment homomorphism on variable set `X`. -/
@[expose] def EnvHomOn (H₁ H₂ : Heap) (φ : ℕ → ℕ) (θ₁ θ₂ : Env) (X : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∃ r₁ r₂, θ₁.lookup x = some r₁ ∧ θ₂.lookup x = some r₂ ∧
    φ r₁ = r₂ ∧ IsHomAt H₁ H₂ φ r₁

theorem IsHomAt.lt_len {H₁ H₂ : Heap} {φ : ℕ → ℕ} {u : ℕ} (h : IsHomAt H₁ H₂ φ u) :
    u < H₁.len := h.1

theorem IsHomAt.map_lt_len {H₁ H₂ : Heap} {φ : ℕ → ℕ} {u : ℕ} (h : IsHomAt H₁ H₂ φ u) :
    φ u < H₂.len := by
  obtain ⟨_, hφ, _⟩ := h.2 u (H₁.mem_reach_self h.1)
  exact hφ

theorem IsHomAt.node_eq {H₁ H₂ : Heap} {φ : ℕ → ℕ} {u : ℕ} (h : IsHomAt H₁ H₂ φ u) :
    (H₁.nodes[u]'h.lt_len).mapChildren φ = H₂.nodes[φ u]'h.map_lt_len := by
  obtain ⟨_, _, heq⟩ := h.2 u (H₁.mem_reach_self h.1)
  exact heq

theorem IsHomAt.nodeTy_eq {H₁ H₂ : Heap} {φ : ℕ → ℕ} {u : ℕ} (h : IsHomAt H₁ H₂ φ u) :
    H₁.nodeTy u = H₂.nodeTy (φ u) := by
  simp only [Heap.nodeTy_eq_getElem?]
  rw [List.getElem?_eq_getElem h.lt_len, List.getElem?_eq_getElem h.map_lt_len]
  dsimp only
  rw [← h.node_eq, VNode.ty_mapChildren]

theorem IsHomAt.id (H : Heap) {u : ℕ} (hu : u < H.len) : IsHomAt H H id u := by
  refine ⟨hu, fun v hv ↦ ⟨H.reach_lt_len hu hv, H.reach_lt_len hu hv, ?_⟩⟩
  cases hnd : H.nodes[v]'(H.reach_lt_len hu hv) <;> simp [VNode.mapChildren, hnd]

theorem IsHomAt.mono_left {H₁ H₁' H₂ : Heap} {φ : ℕ → ℕ} {u : ℕ}
    (hp : H₁.Prefix H₁') (h : IsHomAt H₁ H₂ φ u) : IsHomAt H₁' H₂ φ u := by
  refine ⟨Nat.lt_of_lt_of_le h.1 hp.len_le, fun v hv ↦ ?_⟩
  rw [H₁.reach_prefix_eq hp h.1] at hv
  obtain ⟨hv1, hφ, heq⟩ := h.2 v hv
  refine ⟨Nat.lt_of_lt_of_le hv1 hp.len_le, hφ, ?_⟩
  rw [hp.getElem_eq hv1]
  exact heq

theorem IsHomAt.mono_right {H₁ H₂ H₂' : Heap} {φ : ℕ → ℕ} {u : ℕ}
    (hp : H₂.Prefix H₂') (h : IsHomAt H₁ H₂ φ u) : IsHomAt H₁ H₂' φ u := by
  refine ⟨h.1, fun v hv ↦ ?_⟩
  obtain ⟨hv1, hφ, heq⟩ := h.2 v hv
  refine ⟨hv1, Nat.lt_of_lt_of_le hφ hp.len_le, ?_⟩
  rw [hp.getElem_eq hφ]
  exact heq

theorem IsHomAt.congr_map {H₁ H₂ : Heap} {φ φ' : ℕ → ℕ} {u : ℕ}
    (h : IsHomAt H₁ H₂ φ u) (hagree : ∀ v < H₁.len, φ' v = φ v) :
    IsHomAt H₁ H₂ φ' u := by
  refine ⟨h.1, fun v hv ↦ ?_⟩
  obtain ⟨hv1, hφ, heq⟩ := h.2 v hv
  have hφv : φ' v = φ v := hagree v hv1
  refine ⟨hv1, hφv ▸ hφ, ?_⟩
  have hmc : (H₁.nodes[v]'hv1).mapChildren φ' = (H₁.nodes[v]'hv1).mapChildren φ := by
    cases hnd : H₁.nodes[v]'hv1 with
    | unit => rfl
    | inj b t₁ t₂ c =>
      have hc : c < H₁.len := Nat.lt_trans (H₁.acyclic v hv1 c (by simp [hnd])) hv1
      simp [VNode.mapChildren, hagree c hc]
    | pair t₁ t₂ c₁ c₂ =>
      have hc₁ : c₁ < H₁.len :=
        Nat.lt_trans (H₁.acyclic v hv1 c₁ (by simp [hnd])) hv1
      have hc₂ : c₂ < H₁.len :=
        Nat.lt_trans (H₁.acyclic v hv1 c₂ (by simp [hnd])) hv1
      simp [VNode.mapChildren, hagree c₁ hc₁, hagree c₂ hc₂]
    | constr P c =>
      have hc : c < H₁.len := Nat.lt_trans (H₁.acyclic v hv1 c (by simp [hnd])) hv1
      simp [VNode.mapChildren, hagree c hc]
  rw [hmc]
  simpa [hφv] using heq

theorem IsHomAt.of_mem_reach {H₁ H₂ : Heap} {φ : ℕ → ℕ} {u v : ℕ}
    (h : IsHomAt H₁ H₂ φ u) (hv : v ∈ H₁.reach u) : IsHomAt H₁ H₂ φ v :=
  ⟨H₁.reach_lt_len h.1 hv, fun w hw ↦ h.2 w (H₁.reach_trans hv hw)⟩

/-- If `φ u` lies in an earlier prefix `H₂'` of `H₂`, then the entire homomorphic image of
`H₁.reach u` lies inside `H₂'` by acyclicity. -/
theorem IsHomAt.restrict_right {H₁ H₂' H₂ : Heap} {φ : ℕ → ℕ} {u : ℕ}
    (hp : H₂'.Prefix H₂) (h : IsHomAt H₁ H₂ φ u) (hlt : φ u < H₂'.len) :
    IsHomAt H₁ H₂' φ u := by
  have hall : ∀ u, IsHomAt H₁ H₂ φ u → φ u < H₂'.len → IsHomAt H₁ H₂' φ u := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hu hult
      have hu1 := hu.lt_len
      have hnd_eq := hu.node_eq
      rw [hp.getElem_eq hult] at hnd_eq
      refine ⟨hu1, fun v hv ↦ ?_⟩
      rw [H₁.reach_eq hu1] at hv
      cases hnd : H₁.nodes[u]'hu1 with
      | unit =>
        rw [hnd] at hv; simp only [Finset.mem_singleton] at hv; subst hv
        exact ⟨hu1, hult, by simpa [hnd] using hnd_eq⟩
      | inj b t₁ t₂ c =>
        rw [hnd] at hv hnd_eq
        simp only [Finset.mem_insert] at hv
        rcases hv with rfl | hcv
        · exact ⟨hu1, hult, by simpa [hnd] using hnd_eq⟩
        · have hc : c < u := H₁.acyclic u hu1 c (by simp [hnd])
          have hφc : φ c < H₂'.len := Nat.lt_trans
            (H₂'.acyclic (φ u) hult (φ c) (by simp [← hnd_eq, VNode.mapChildren]))
            hult
          have hcmem : c ∈ H₁.reach u := by
            rw [H₁.reach_eq hu1, hnd]
            exact Finset.mem_insert_of_mem (H₁.mem_reach_self (Nat.lt_trans hc hu1))
          exact (ih c hc (hu.of_mem_reach hcmem) hφc).2 v hcv
      | pair t₁ t₂ c₁ c₂ =>
        rw [hnd] at hv hnd_eq
        simp only [Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | hcv | hcv
        · exact ⟨hu1, hult, by simpa [hnd] using hnd_eq⟩
        · have hc₁ : c₁ < u := H₁.acyclic u hu1 c₁ (by simp [hnd])
          have hφc₁ : φ c₁ < H₂'.len := Nat.lt_trans
            (H₂'.acyclic (φ u) hult (φ c₁) (by simp [← hnd_eq, VNode.mapChildren]))
            hult
          have hcmem : c₁ ∈ H₁.reach u := by
            rw [H₁.reach_eq hu1, hnd]
            exact Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (H₁.mem_reach_self (Nat.lt_trans hc₁ hu1)))
          exact (ih c₁ hc₁ (hu.of_mem_reach hcmem) hφc₁).2 v hcv
        · have hc₂ : c₂ < u := H₁.acyclic u hu1 c₂ (by simp [hnd])
          have hφc₂ : φ c₂ < H₂'.len := Nat.lt_trans
            (H₂'.acyclic (φ u) hult (φ c₂) (by simp [← hnd_eq, VNode.mapChildren]))
            hult
          have hcmem : c₂ ∈ H₁.reach u := by
            rw [H₁.reach_eq hu1, hnd]
            exact Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (H₁.mem_reach_self (Nat.lt_trans hc₂ hu1)))
          exact (ih c₂ hc₂ (hu.of_mem_reach hcmem) hφc₂).2 v hcv
      | constr P c =>
        rw [hnd] at hv hnd_eq
        simp only [Finset.mem_insert] at hv
        rcases hv with rfl | hcv
        · exact ⟨hu1, hult, by simpa [hnd] using hnd_eq⟩
        · have hc : c < u := H₁.acyclic u hu1 c (by simp [hnd])
          have hφc : φ c < H₂'.len := Nat.lt_trans
            (H₂'.acyclic (φ u) hult (φ c) (by simp [← hnd_eq, VNode.mapChildren]))
            hult
          have hcmem : c ∈ H₁.reach u := by
            rw [H₁.reach_eq hu1, hnd]
            exact Finset.mem_insert_of_mem (H₁.mem_reach_self (Nat.lt_trans hc hu1))
          exact (ih c hc (hu.of_mem_reach hcmem) hφc).2 v hcv
  exact hall u h hlt

/-- A labeled DAG homomorphism preserves tree unfolding identically. -/
theorem IsHomAt.unfold_eq {H₁ H₂ : Heap} {φ : ℕ → ℕ} {u : ℕ} (h : IsHomAt H₁ H₂ φ u) :
    H₁.unfold u = H₂.unfold (φ u) := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    have hu1 := h.lt_len
    have hu2 := h.map_lt_len
    have hnd_eq := h.node_eq
    rw [H₁.unfold_eq hu1, H₂.unfold_eq hu2, ← hnd_eq]
    cases hnd : H₁.nodes[u]'hu1 with
    | unit => rfl
    | inj b t₁ t₂ c =>
      have hc : c < u := H₁.acyclic u hu1 c (by simp [hnd])
      have hcmem : c ∈ H₁.reach u := by
        rw [H₁.reach_eq hu1, hnd]
        exact Finset.mem_insert_of_mem (H₁.mem_reach_self (Nat.lt_trans hc hu1))
      simp [VNode.mapChildren, ih c hc (h.of_mem_reach hcmem)]
    | pair t₁ t₂ c₁ c₂ =>
      have hc₁ : c₁ < u := H₁.acyclic u hu1 c₁ (by simp [hnd])
      have hc₂ : c₂ < u := H₁.acyclic u hu1 c₂ (by simp [hnd])
      have hcmem₁ : c₁ ∈ H₁.reach u := by
        rw [H₁.reach_eq hu1, hnd]
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (H₁.mem_reach_self (Nat.lt_trans hc₁ hu1)))
      have hcmem₂ : c₂ ∈ H₁.reach u := by
        rw [H₁.reach_eq hu1, hnd]
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (H₁.mem_reach_self (Nat.lt_trans hc₂ hu1)))
      simp [VNode.mapChildren, ih c₁ hc₁ (h.of_mem_reach hcmem₁), ih c₂ hc₂ (h.of_mem_reach hcmem₂)]
    | constr P c =>
      have hc : c < u := H₁.acyclic u hu1 c (by simp [hnd])
      have hcmem : c ∈ H₁.reach u := by
        rw [H₁.reach_eq hu1, hnd]
        exact Finset.mem_insert_of_mem (H₁.mem_reach_self (Nat.lt_trans hc hu1))
      simp [VNode.mapChildren, ih c hc (h.of_mem_reach hcmem)]

/-- A labeled DAG homomorphism preserves `HasType` backwards and forwards. -/
theorem IsHomAt.hasType_iff {H₁ H₂ : Heap} {φ : ℕ → ℕ} {u : ℕ} (h : IsHomAt H₁ H₂ φ u)
    (τ : NormTy) : H₁.HasType u τ ↔ H₂.HasType (φ u) τ := by
  induction u using Nat.strong_induction_on generalizing τ with
  | ind u ih =>
    have hu1 := h.lt_len
    have hu2 := h.map_lt_len
    have hnd_eq := h.node_eq
    rw [H₁.hasType_eq hu1, H₂.hasType_eq hu2, ← hnd_eq]
    cases hnd : H₁.nodes[u]'hu1 with
    | unit => simp [VNode.mapChildren]
    | inj b t₁ t₂ c =>
      have hc : c < u := H₁.acyclic u hu1 c (by simp [hnd])
      have hcmem : c ∈ H₁.reach u := by
        rw [H₁.reach_eq hu1, hnd]
        exact Finset.mem_insert_of_mem (H₁.mem_reach_self (Nat.lt_trans hc hu1))
      simp only [VNode.mapChildren]
      cases b <;> exact and_congr_right fun _ ↦ ih c hc (h.of_mem_reach hcmem) _
    | pair t₁ t₂ c₁ c₂ =>
      have hc₁ : c₁ < u := H₁.acyclic u hu1 c₁ (by simp [hnd])
      have hc₂ : c₂ < u := H₁.acyclic u hu1 c₂ (by simp [hnd])
      have hcmem₁ : c₁ ∈ H₁.reach u := by
        rw [H₁.reach_eq hu1, hnd]
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (H₁.mem_reach_self (Nat.lt_trans hc₁ hu1)))
      have hcmem₂ : c₂ ∈ H₁.reach u := by
        rw [H₁.reach_eq hu1, hnd]
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (H₁.mem_reach_self (Nat.lt_trans hc₂ hu1)))
      simp only [VNode.mapChildren]
      exact and_congr_right fun _ ↦
        and_congr (ih c₁ hc₁ (h.of_mem_reach hcmem₁) _) (ih c₂ hc₂ (h.of_mem_reach hcmem₂) _)
    | constr P c =>
      have hc : c < u := H₁.acyclic u hu1 c (by simp [hnd])
      have hcmem : c ∈ H₁.reach u := by
        rw [H₁.reach_eq hu1, hnd]
        exact Finset.mem_insert_of_mem (H₁.mem_reach_self (Nat.lt_trans hc hu1))
      simp only [VNode.mapChildren]
      exact and_congr_right fun _ ↦ ih c hc (h.of_mem_reach hcmem) _

/-- `IsHomAt` is preserved by pushing matching nodes onto `H₁` and `H₂`. -/
theorem IsHomAt.push {H₁ H₂ : Heap} {φ : ℕ → ℕ} (nd₁ : VNode)
    (hch₁ : ∀ c ∈ nd₁.children, c < H₁.len)
    (hch₂ : ∀ c ∈ (nd₁.mapChildren φ).children, c < H₂.len)
    (hsub : ∀ c ∈ nd₁.children, IsHomAt H₁ H₂ φ c) :
    IsHomAt (H₁.push nd₁ hch₁) (H₂.push (nd₁.mapChildren φ) hch₂)
      (Function.update φ H₁.len H₂.len) H₁.len := by
  set H₁' := H₁.push nd₁ hch₁
  set H₂' := H₂.push (nd₁.mapChildren φ) hch₂
  set φ' := Function.update φ H₁.len H₂.len
  have hagree : ∀ v < H₁.len, φ' v = φ v := fun v hv ↦ Function.update_of_ne (Nat.ne_of_lt hv) _ _
  have hlt1 := H₁.lt_len_push nd₁ hch₁
  have hlt2 := H₂.lt_len_push (nd₁.mapChildren φ) hch₂
  have hp1 := H₁.prefix_push nd₁ hch₁
  have hp2 := H₂.prefix_push (nd₁.mapChildren φ) hch₂
  have hmc_eq : nd₁.mapChildren φ' = nd₁.mapChildren φ := by
    cases nd₁ with
    | unit => rfl
    | inj b t₁ t₂ c =>
      simp [VNode.mapChildren, hagree c (hch₁ c (by simp))]
    | pair t₁ t₂ c₁ c₂ =>
      simp [VNode.mapChildren,
        hagree c₁ (hch₁ c₁ (by simp)),
        hagree c₂ (hch₁ c₂ (by simp))]
    | constr P c =>
      simp [VNode.mapChildren, hagree c (hch₁ c (by simp))]
  refine ⟨hlt1, fun v hv ↦ ?_⟩
  rw [H₁'.reach_eq hlt1, Heap.getElem_push_self] at hv
  cases nd₁ with
  | unit =>
    simp only [Finset.mem_singleton] at hv; subst hv
    exact ⟨hlt1, by simp [φ', H₂'], by
      simp [φ', H₁', H₂', Heap.getElem_push_self, VNode.mapChildren]⟩
  | inj b t₁ t₂ c =>
    dsimp only at hv
    have hc := hch₁ c (by simp)
    rw [H₁.reach_prefix_eq hp1 hc] at hv
    simp only [Finset.mem_insert] at hv
    rcases hv with rfl | hcv
    · exact ⟨hlt1, by simp [φ', H₂'], by
        simpa [φ', H₁', H₂', Heap.getElem_push_self] using hmc_eq⟩
    · exact (((hsub c (by simp)).congr_map hagree).mono_left hp1
        |>.mono_right hp2).2 v (by rw [H₁.reach_prefix_eq hp1 hc]; exact hcv)
  | pair t₁ t₂ c₁ c₂ =>
    dsimp only at hv
    have hc₁ := hch₁ c₁ (by simp)
    have hc₂ := hch₁ c₂ (by simp)
    rw [H₁.reach_prefix_eq hp1 hc₁, H₁.reach_prefix_eq hp1 hc₂] at hv
    simp only [Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | hcv | hcv
    · exact ⟨hlt1, by simp [φ', H₂'], by
        simpa [φ', H₁', H₂', Heap.getElem_push_self] using hmc_eq⟩
    · exact (((hsub c₁ (by simp)).congr_map hagree).mono_left hp1
        |>.mono_right hp2).2 v (by rw [H₁.reach_prefix_eq hp1 hc₁]; exact hcv)
    · exact (((hsub c₂ (by simp)).congr_map hagree).mono_left hp1
        |>.mono_right hp2).2 v (by rw [H₁.reach_prefix_eq hp1 hc₂]; exact hcv)
  | constr P c =>
    dsimp only at hv
    have hc := hch₁ c (by simp)
    rw [H₁.reach_prefix_eq hp1 hc] at hv
    simp only [Finset.mem_insert] at hv
    rcases hv with rfl | hcv
    · exact ⟨hlt1, by simp [φ', H₂'], by
        simpa [φ', H₁', H₂', Heap.getElem_push_self] using hmc_eq⟩
    · exact (((hsub c (by simp)).congr_map hagree).mono_left hp1
        |>.mono_right hp2).2 v (by rw [H₁.reach_prefix_eq hp1 hc]; exact hcv)

/-- A homomorphism maps `polyIdChildren` onto `polyIdChildren`. -/
theorem IsHomAt.polyIdChildren_image {H₁ H₂ : Heap} {φ : ℕ → ℕ} {u : ℕ}
    (h : IsHomAt H₁ H₂ φ u) (F : PolyF) :
    (H₁.polyIdChildren F u).image φ = H₂.polyIdChildren F (φ u) := by
  induction F using PolyF.recOn' generalizing u with
  | id => simp
  | const _ => simp
  | prod F₁ F₂ ih₁ ih₂ =>
    have hu1 := h.lt_len
    have hu2 := h.map_lt_len
    have hnd_eq := h.node_eq
    simp only [Heap.polyIdChildren_prod]
    rw [List.getElem?_eq_getElem hu1, List.getElem?_eq_getElem hu2, ← hnd_eq]
    cases hnd : H₁.nodes[u]'hu1 with
    | pair t₁ t₂ c₁ c₂ =>
      simp only [VNode.mapChildren, Finset.image_union]
      have hc₁_lt : c₁ < H₁.len :=
        Nat.lt_trans (H₁.acyclic u hu1 c₁ (by simp [hnd])) hu1
      have hc₂_lt : c₂ < H₁.len :=
        Nat.lt_trans (H₁.acyclic u hu1 c₂ (by simp [hnd])) hu1
      have hc₁ : c₁ ∈ H₁.reach u := by
        rw [H₁.reach_eq hu1, hnd]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (H₁.mem_reach_self hc₁_lt))
      have hc₂ : c₂ ∈ H₁.reach u := by
        rw [H₁.reach_eq hu1, hnd]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (H₁.mem_reach_self hc₂_lt))
      rw [ih₁ (h.of_mem_reach hc₁), ih₂ (h.of_mem_reach hc₂)]
    | unit | inj _ _ _ _ | constr _ _ => simp [VNode.mapChildren]
  | sum F₁ F₂ ih₁ ih₂ =>
    have hu1 := h.lt_len
    have hu2 := h.map_lt_len
    have hnd_eq := h.node_eq
    simp only [Heap.polyIdChildren_sum]
    rw [List.getElem?_eq_getElem hu1, List.getElem?_eq_getElem hu2, ← hnd_eq]
    cases hnd : H₁.nodes[u]'hu1 with
    | inj b t₁ t₂ c =>
      have hc_lt : c < H₁.len :=
        Nat.lt_trans (H₁.acyclic u hu1 c (by simp [hnd])) hu1
      have hc : c ∈ H₁.reach u := by
        rw [H₁.reach_eq hu1, hnd]
        exact Finset.mem_insert_of_mem (H₁.mem_reach_self hc_lt)
      cases b with
      | true => exact ih₁ (h.of_mem_reach hc)
      | false => exact ih₂ (h.of_mem_reach hc)
    | unit | pair _ _ _ _ | constr _ _ => simp [VNode.mapChildren]

theorem EnvHomOn.mono {H₁ H₁' H₂ H₂' : Heap} {φ φ' : ℕ → ℕ} {θ₁ θ₂ : Env} {X Y : Finset ℕ}
    (h : EnvHomOn H₁ H₂ φ θ₁ θ₂ X) (hYX : Y ⊆ X)
    (hp₁ : H₁.Prefix H₁') (hp₂ : H₂.Prefix H₂')
    (hagree : ∀ v < H₁.len, φ' v = φ v) : EnvHomOn H₁' H₂' φ' θ₁ θ₂ Y := by
  intro x hx
  obtain ⟨r₁, r₂, hlu₁, hlu₂, hφ, hhom⟩ := h x (hYX hx)
  exact ⟨r₁, r₂, hlu₁, hlu₂, by rw [hagree r₁ hhom.lt_len, hφ],
    (hhom.congr_map hagree).mono_left hp₁ |>.mono_right hp₂⟩

theorem EnvHomOn.extend {H₁ H₂ : Heap} {φ : ℕ → ℕ} {θ₁ θ₂ : Env} {X : Finset ℕ}
    {x r₁ r₂ : ℕ} (h : EnvHomOn H₁ H₂ φ θ₁ θ₂ (X.erase x))
    (hφ : φ r₁ = r₂) (hhom : IsHomAt H₁ H₂ φ r₁) :
    EnvHomOn H₁ H₂ φ (θ₁.extend x r₁) (θ₂.extend x r₂) X := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; exact ⟨r₁, r₂, by simp, by simp, hφ, hhom⟩
  · obtain ⟨u₁, u₂, hl₁, hl₂, hφu, hhu⟩ := h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
    exact ⟨u₁, u₂, by simp [hyx, hl₁], by simp [hyx, hl₂], hφu, hhu⟩

/-- `VNode.mapChildren` on `.unit`. -/
@[simp] theorem VNode.mapChildren_unit (φ : ℕ → ℕ) : VNode.unit.mapChildren φ = .unit := rfl
/-- `VNode.mapChildren` on `.inj`. -/
@[simp] theorem VNode.mapChildren_inj (φ : ℕ → ℕ) (b : Bool) (t₁ t₂ : NormTy) (c : ℕ) :
    (VNode.inj b t₁ t₂ c).mapChildren φ = .inj b t₁ t₂ (φ c) := rfl
/-- `VNode.mapChildren` on `.pair`. -/
@[simp] theorem VNode.mapChildren_pair (φ : ℕ → ℕ) (t₁ t₂ : NormTy) (l r : ℕ) :
    (VNode.pair t₁ t₂ l r).mapChildren φ = .pair t₁ t₂ (φ l) (φ r) := rfl
/-- `VNode.mapChildren` on `.constr`. -/
@[simp] theorem VNode.mapChildren_constr (φ : ℕ → ℕ) (P : PolyF) (c : ℕ) :
    (VNode.constr P c).mapChildren φ = .constr P (φ c) := rfl

end Papers.arxiv_2205_10348
