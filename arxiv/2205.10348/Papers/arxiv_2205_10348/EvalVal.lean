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

public import Papers.arxiv_2205_10348.Soundness

/-!
# Pure Value-Tree Big-Step Semantics and Soundness Bridge

This module defines a pure value-tree big-step semantics `EvalVal` on `ValTree` mirroring `EvalDP`
up to VTG unfolding (`Heap.unfold`), proves determinism and agreement with `EvalDP` for both
`S₁⁻` and `RS₁⁻ + I` expressions, and provides clean `computesFun_of_evalVal_*` bridges for
proving `ComputesFun` of concrete combinators and translations in Sections 5–7 of Danner and Royer
(`arXiv:2205.10348`).

## Main definitions

- `ValTree.tyOf`: root `NormTy` carried by a `ValTree`.
- `ValEnv`: pure value-tree environment `List (ℕ × ValTree)`.
- `EvalVal`, `EvalValFold`, `EvalValApplyP`: big-step value-tree evaluation relations.

## Main results

- `EvalVal.det`: `EvalVal` is deterministic.
- `EvalVal.env_congr`: `EvalVal` depends only on the bindings of free variables.
- `EvalDP.toEvalVal_S1`, `EvalDP.toEvalVal_RS`: every well-typed `EvalDP` derivation unfolds to an
  `EvalVal` derivation.
- `computesFun_of_evalVal_S1`, `computesFun_of_evalVal_RS`: reduce `ComputesFun` to `EvalVal`.
-/

public section

namespace Papers.arxiv_2205_10348

/-- Root ground type encoded by a `ValTree` constructor. -/
@[expose] def ValTree.tyOf : ValTree → NormTy
  | .unit => .unit
  | .inj _ t₁ t₂ _ => .sum t₁ t₂
  | .pair t₁ t₂ _ _ => .prod t₁ t₂
  | .constr P _ => .mu P

/-- Every well-typed `ValTree` has `tyOf = τ`. -/
theorem ValTree.tyOf_eq_of_hasType {t : ValTree} {τ : NormTy} (h : t.HasType τ) :
    t.tyOf = τ := by
  cases h <;> rfl

/-- For every in-bounds heap vertex, `(H.unfold r).tyOf = H.nodeTy r`. -/
theorem Heap.unfold_tyOf (H : Heap) {r : ℕ} (hr : r < H.len) :
    (H.unfold r).tyOf = H.nodeTy r := by
  rw [H.unfold_eq hr]
  rw [Heap.nodeTy_eq_getElem?]
  rw [List.getElem?_eq_getElem hr]
  cases H.nodes[r]'hr <;> rfl

/-- Pure value-tree environment mapping variable identifiers to `ValTree`s. -/
abbrev ValEnv := List (ℕ × ValTree)

/-- Lookup in a pure value-tree environment (most recent binding wins). -/
@[expose] def ValEnv.lookup : ValEnv → ℕ → Option ValTree
  | [], _ => none
  | (y, v) :: rest, x => if x = y then some v else ValEnv.lookup rest x

/-- Extend a pure value-tree environment. -/
@[expose] def ValEnv.extend (ρ : ValEnv) (x : ℕ) (v : ValTree) : ValEnv := (x, v) :: ρ

@[simp] theorem ValEnv.lookup_extend_self (ρ : ValEnv) (x : ℕ) (v : ValTree) :
    (ρ.extend x v).lookup x = some v := by
  simp [ValEnv.extend, ValEnv.lookup]

@[simp] theorem ValEnv.lookup_extend_ne (ρ : ValEnv) {x y : ℕ} (v : ValTree) (h : x ≠ y) :
    (ρ.extend y v).lookup x = ρ.lookup x := by
  simp [ValEnv.extend, ValEnv.lookup, h]

/-- Unfold a heap environment `θ` into a `ValEnv` via `H.unfold`. -/
@[expose] def Env.unfold (H : Heap) (θ : Env) : ValEnv :=
  θ.map fun p ↦ (p.1, H.unfold p.2)

theorem Env.lookup_unfold (H : Heap) (θ : Env) (x : ℕ) :
    (θ.unfold H).lookup x = (θ.lookup x).map H.unfold := by
  induction θ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, r⟩
    simp only [Env.unfold, List.map_cons, ValEnv.lookup, Env.lookup_cons]
    split_ifs
    · rfl
    · exact ih

theorem Env.unfold_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) {θ : Env}
    (hlt : ∀ p ∈ θ, p.2 < H₁.len) : θ.unfold H₂ = θ.unfold H₁ := by
  induction θ with
  | nil => rfl
  | cons p rest ih =>
    simp only [Env.unfold, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and]
    exact ⟨H₁.unfold_prefix_eq hp (hlt p List.mem_cons_self),
      ih (fun q hq ↦ hlt q (List.mem_cons_of_mem _ hq))⟩

mutual
  /-- Pure big-step `ValTree` evaluation relation mirroring `EvalDP` up to `Heap.unfold`. -/
  inductive EvalVal : Expr → ValEnv → ValTree → Prop
    | var {x ρ v} :
        ρ.lookup x = some v → EvalVal (.var x) ρ v
    | app {z body e₁ ρ v₁ v} :
        EvalVal e₁ ρ v₁ →
        EvalVal body (ρ.extend z v₁) v →
        EvalVal (.app (.lam z body) e₁) ρ v
    | unit {ρ} :
        EvalVal .unit ρ .unit
    | pair {e₁ e₂ ρ v₁ v₂} :
        EvalVal e₁ ρ v₁ →
        EvalVal e₂ ρ v₂ →
        EvalVal (.pair e₁ e₂) ρ (.pair v₁.tyOf v₂.tyOf v₁ v₂)
    | proj {b e ρ t₁ t₂ v₁ v₂} :
        EvalVal e ρ (.pair t₁ t₂ v₁ v₂) →
        EvalVal (.proj b e) ρ (if b then v₁ else v₂)
    | inj {b t₁ t₂ e ρ v} :
        EvalVal e ρ v →
        EvalVal (.inj b t₁ t₂ e) ρ (.inj b t₁ t₂ v)
    | case {e₀ x₁ e₁ x₂ e₂ ρ b t₁ t₂ v r} :
        EvalVal e₀ ρ (.inj b t₁ t₂ v) →
        EvalVal (if b then e₁ else e₂) (ρ.extend (if b then x₁ else x₂) v) r →
        EvalVal (.case e₀ x₁ e₁ x₂ e₂) ρ r
    | constr {P e ρ v} :
        EvalVal e ρ v → EvalVal (.constr P e) ρ (.constr P v)
    | destr {P e ρ v} :
        EvalVal e ρ (.constr P v) → EvalVal (.destr P e) ρ v
    | constrS {P e ρ v} :
        EvalVal e ρ v → EvalVal (.constrS P e) ρ (.constr P v)
    | destrS {P e ρ v} :
        EvalVal e ρ (.constr P v) → EvalVal (.destrS P e) ρ v
    | toSafe {e ρ v} :
        EvalVal e ρ v → EvalVal (.toSafe e) ρ v
    | toNorm {e ρ v} :
        EvalVal e ρ v → EvalVal (.toNorm e) ρ v
    | prim {op e ρ v} :
        EvalVal e ρ v → EvalVal (.prim op e) ρ (op.evalTree v)
    | fold {P γ z e₀ e₁ ρ v r} :
        EvalVal e₁ ρ v →
        EvalValFold P γ z e₀ ρ v r →
        EvalVal (.fold P γ (.lam z e₀) e₁) ρ r

  /-- Structural fold step on `ValTree` for `fold_{μP, γ} (λ z. e₀)`. -/
  inductive EvalValFold : PolyF → NormTy → ℕ → Expr → ValEnv → ValTree → ValTree → Prop
    | constr {P γ z e₀ ρ u arg r} :
        EvalValApplyP P P γ z e₀ ρ u arg →
        EvalVal e₀ (ρ.extend z arg) r →
        EvalValFold P γ z e₀ ρ (.constr P u) r

  /-- Polynomial functor map `F(fold_{μP, γ} (λ z. e₀))` on `ValTree`. -/
  inductive EvalValApplyP : PolyF → PolyF → NormTy → ℕ → Expr → ValEnv →
      ValTree → ValTree → Prop
    | id {P γ z e₀ ρ v r} :
        EvalValFold P γ z e₀ ρ v r →
        EvalValApplyP P .id γ z e₀ ρ v r
    | const {P A γ z e₀ ρ v} :
        EvalValApplyP P (.const A) γ z e₀ ρ v v
    | prod {P F₁ F₂ γ z e₀ ρ t₁ t₂ v₁ v₂ r₁ r₂} :
        EvalValApplyP P F₁ γ z e₀ ρ v₁ r₁ →
        EvalValApplyP P F₂ γ z e₀ ρ v₂ r₂ →
        EvalValApplyP P (.prod F₁ F₂) γ z e₀ ρ (.pair t₁ t₂ v₁ v₂)
          (.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁ r₂)
    | sum {P F₁ F₂ γ z e₀ ρ b t₁ t₂ v r} :
        EvalValApplyP P (if b then F₁ else F₂) γ z e₀ ρ v r →
        EvalValApplyP P (.sum F₁ F₂) γ z e₀ ρ (.inj b t₁ t₂ v)
          (.inj b (F₁.applyNorm γ) (F₂.applyNorm γ) r)
end

/-- Mutual determinism for `EvalVal`, `EvalValFold`, and `EvalValApplyP`. -/
theorem EvalVal.det_mutual :
    (∀ {e ρ v₁}, EvalVal e ρ v₁ → ∀ {v₂}, EvalVal e ρ v₂ → v₁ = v₂) ∧
    (∀ {P γ z e₀ ρ v r₁}, EvalValFold P γ z e₀ ρ v r₁ →
      ∀ {r₂}, EvalValFold P γ z e₀ ρ v r₂ → r₁ = r₂) ∧
    (∀ {P F γ z e₀ ρ v r₁}, EvalValApplyP P F γ z e₀ ρ v r₁ →
      ∀ {r₂}, EvalValApplyP P F γ z e₀ ρ v r₂ → r₁ = r₂) := by
  have hrec := @EvalVal.rec
    (motive_1 := fun e ρ v₁ _ ↦ ∀ v₂, EvalVal e ρ v₂ → v₁ = v₂)
    (motive_2 := fun P γ z e₀ ρ v r₁ _ ↦ ∀ r₂, EvalValFold P γ z e₀ ρ v r₂ → r₁ = r₂)
    (motive_3 := fun P F γ z e₀ ρ v r₁ _ ↦ ∀ r₂, EvalValApplyP P F γ z e₀ ρ v r₂ → r₁ = r₂)
    (fun hlu _ h₂ ↦ by cases h₂ with | var hlu' => rw [hlu] at hlu'; exact Option.some.inj hlu')
    (fun _ _ ih₁ ih₂ _ h₂ ↦ by
      cases h₂ with | app h₁' h₂' => have hv := ih₁ _ h₁'; subst hv; exact ih₂ _ h₂')
    (fun _ h₂ ↦ by cases h₂; rfl)
    (fun _ _ ih₁ ih₂ _ h₂ ↦ by cases h₂ with | pair h₁' h₂' => rw [ih₁ _ h₁', ih₂ _ h₂'])
    (fun _ ih _ h₂ ↦ by
      cases h₂ with | proj h' =>
        have := ih _ h'; injection this with _ _ h1 h2; subst h1; subst h2; rfl)
    (fun _ ih _ h₂ ↦ by cases h₂ with | inj h' => rw [ih _ h'])
    (fun _ _ ih₀ ihb _ h₂ ↦ by
      cases h₂ with | case h₀' hb' =>
        have := ih₀ _ h₀'; injection this with hb _ _ hv; subst hb; subst hv; exact ihb _ hb')
    (fun _ ih _ h₂ ↦ by cases h₂ with | constr h' => rw [ih _ h'])
    (fun _ ih _ h₂ ↦ by cases h₂ with | destr h' => exact (ValTree.constr.inj (ih _ h')).2)
    (fun _ ih _ h₂ ↦ by cases h₂ with | constrS h' => rw [ih _ h'])
    (fun _ ih _ h₂ ↦ by cases h₂ with | destrS h' => exact (ValTree.constr.inj (ih _ h')).2)
    (fun _ ih _ h₂ ↦ by cases h₂ with | toSafe h' => exact ih _ h')
    (fun _ ih _ h₂ ↦ by cases h₂ with | toNorm h' => exact ih _ h')
    (fun _ ih _ h₂ ↦ by cases h₂ with | prim h' => rw [ih _ h'])
    (fun _ _ ih₁ ihf _ h₂ ↦ by
      cases h₂ with | fold h₁' hf' => have hv := ih₁ _ h₁'; subst hv; exact ihf _ hf')
    (fun _ _ iha ihe _ h₂ ↦ by
      cases h₂ with | constr ha' he' => have hv := iha _ ha'; subst hv; exact ihe _ he')
    (fun _ ih _ h₂ ↦ by cases h₂ with | id h' => exact ih _ h')
    (fun _ h₂ ↦ by cases h₂; rfl)
    (fun _ _ ih₁ ih₂ _ h₂ ↦ by cases h₂ with | prod h₁' h₂' => rw [ih₁ _ h₁', ih₂ _ h₂'])
    (fun _ ih _ h₂ ↦ by cases h₂ with | sum h' => rw [ih _ h'])
  refine ⟨?_, ?_, ?_⟩
  · intro e ρ v₁ h₁ v₂ h₂
    exact hrec h₁ v₂ h₂
  · intro P γ z e₀ ρ v r₁ h₁ r₂ h₂
    exact @EvalValFold.rec
      (motive_1 := fun e ρ v₁ _ ↦ ∀ v₂, EvalVal e ρ v₂ → v₁ = v₂)
      (motive_2 := fun P γ z e₀ ρ v r₁ _ ↦ ∀ r₂, EvalValFold P γ z e₀ ρ v r₂ → r₁ = r₂)
      (motive_3 := fun P F γ z e₀ ρ v r₁ _ ↦ ∀ r₂, EvalValApplyP P F γ z e₀ ρ v r₂ → r₁ = r₂)
      (fun hlu _ h₂ ↦ by cases h₂ with | var hlu' => rw [hlu] at hlu'; exact Option.some.inj hlu')
      (fun _ _ ih₁ ih₂ _ h₂ ↦ by
        cases h₂ with | app h₁' h₂' => have hv := ih₁ _ h₁'; subst hv; exact ih₂ _ h₂')
      (fun _ h₂ ↦ by cases h₂; rfl)
      (fun _ _ ih₁ ih₂ _ h₂ ↦ by cases h₂ with | pair h₁' h₂' => rw [ih₁ _ h₁', ih₂ _ h₂'])
      (fun _ ih _ h₂ ↦ by
        cases h₂ with | proj h' =>
          have := ih _ h'; injection this with _ _ h1 h2; subst h1; subst h2; rfl)
      (fun _ ih _ h₂ ↦ by cases h₂ with | inj h' => rw [ih _ h'])
      (fun _ _ ih₀ ihb _ h₂ ↦ by
        cases h₂ with | case h₀' hb' =>
          have := ih₀ _ h₀'; injection this with hb _ _ hv; subst hb; subst hv; exact ihb _ hb')
      (fun _ ih _ h₂ ↦ by cases h₂ with | constr h' => rw [ih _ h'])
      (fun _ ih _ h₂ ↦ by cases h₂ with | destr h' => exact (ValTree.constr.inj (ih _ h')).2)
      (fun _ ih _ h₂ ↦ by cases h₂ with | constrS h' => rw [ih _ h'])
      (fun _ ih _ h₂ ↦ by cases h₂ with | destrS h' => exact (ValTree.constr.inj (ih _ h')).2)
      (fun _ ih _ h₂ ↦ by cases h₂ with | toSafe h' => exact ih _ h')
      (fun _ ih _ h₂ ↦ by cases h₂ with | toNorm h' => exact ih _ h')
      (fun _ ih _ h₂ ↦ by cases h₂ with | prim h' => rw [ih _ h'])
      (fun _ _ ih₁ ihf _ h₂ ↦ by
        cases h₂ with | fold h₁' hf' => have hv := ih₁ _ h₁'; subst hv; exact ihf _ hf')
      (fun _ _ iha ihe _ h₂ ↦ by
        cases h₂ with | constr ha' he' => have hv := iha _ ha'; subst hv; exact ihe _ he')
      (fun _ ih _ h₂ ↦ by cases h₂ with | id h' => exact ih _ h')
      (fun _ h₂ ↦ by cases h₂; rfl)
      (fun _ _ ih₁ ih₂ _ h₂ ↦ by cases h₂ with | prod h₁' h₂' => rw [ih₁ _ h₁', ih₂ _ h₂'])
      (fun _ ih _ h₂ ↦ by cases h₂ with | sum h' => rw [ih _ h']) P γ z e₀ ρ v r₁ h₁ r₂ h₂
  · intro P F γ z e₀ ρ v r₁ h₁ r₂ h₂
    exact @EvalValApplyP.rec
      (motive_1 := fun e ρ v₁ _ ↦ ∀ v₂, EvalVal e ρ v₂ → v₁ = v₂)
      (motive_2 := fun P γ z e₀ ρ v r₁ _ ↦ ∀ r₂, EvalValFold P γ z e₀ ρ v r₂ → r₁ = r₂)
      (motive_3 := fun P F γ z e₀ ρ v r₁ _ ↦ ∀ r₂, EvalValApplyP P F γ z e₀ ρ v r₂ → r₁ = r₂)
      (fun hlu _ h₂ ↦ by cases h₂ with | var hlu' => rw [hlu] at hlu'; exact Option.some.inj hlu')
      (fun _ _ ih₁ ih₂ _ h₂ ↦ by
        cases h₂ with | app h₁' h₂' => have hv := ih₁ _ h₁'; subst hv; exact ih₂ _ h₂')
      (fun _ h₂ ↦ by cases h₂; rfl)
      (fun _ _ ih₁ ih₂ _ h₂ ↦ by cases h₂ with | pair h₁' h₂' => rw [ih₁ _ h₁', ih₂ _ h₂'])
      (fun _ ih _ h₂ ↦ by
        cases h₂ with | proj h' =>
          have := ih _ h'; injection this with _ _ h1 h2; subst h1; subst h2; rfl)
      (fun _ ih _ h₂ ↦ by cases h₂ with | inj h' => rw [ih _ h'])
      (fun _ _ ih₀ ihb _ h₂ ↦ by
        cases h₂ with | case h₀' hb' =>
          have := ih₀ _ h₀'; injection this with hb _ _ hv; subst hb; subst hv; exact ihb _ hb')
      (fun _ ih _ h₂ ↦ by cases h₂ with | constr h' => rw [ih _ h'])
      (fun _ ih _ h₂ ↦ by cases h₂ with | destr h' => exact (ValTree.constr.inj (ih _ h')).2)
      (fun _ ih _ h₂ ↦ by cases h₂ with | constrS h' => rw [ih _ h'])
      (fun _ ih _ h₂ ↦ by cases h₂ with | destrS h' => exact (ValTree.constr.inj (ih _ h')).2)
      (fun _ ih _ h₂ ↦ by cases h₂ with | toSafe h' => exact ih _ h')
      (fun _ ih _ h₂ ↦ by cases h₂ with | toNorm h' => exact ih _ h')
      (fun _ ih _ h₂ ↦ by cases h₂ with | prim h' => rw [ih _ h'])
      (fun _ _ ih₁ ihf _ h₂ ↦ by
        cases h₂ with | fold h₁' hf' => have hv := ih₁ _ h₁'; subst hv; exact ihf _ hf')
      (fun _ _ iha ihe _ h₂ ↦ by
        cases h₂ with | constr ha' he' => have hv := iha _ ha'; subst hv; exact ihe _ he')
      (fun _ ih _ h₂ ↦ by cases h₂ with | id h' => exact ih _ h')
      (fun _ h₂ ↦ by cases h₂; rfl)
      (fun _ _ ih₁ ih₂ _ h₂ ↦ by cases h₂ with | prod h₁' h₂' => rw [ih₁ _ h₁', ih₂ _ h₂'])
      (fun _ ih _ h₂ ↦ by cases h₂ with | sum h' => rw [ih _ h']) P F γ z e₀ ρ v r₁ h₁ r₂ h₂

/-- Determinism of `EvalVal`. -/
theorem EvalVal.det {e : Expr} {ρ : ValEnv} {v₁ v₂ : ValTree}
    (h₁ : EvalVal e ρ v₁) (h₂ : EvalVal e ρ v₂) : v₁ = v₂ :=
  EvalVal.det_mutual.1 h₁ h₂

/-- `EvalVal` depends only on the bindings of `e.fv`. -/
theorem EvalVal.env_congr {e : Expr} {ρ₁ ρ₂ : ValEnv} {v : ValTree}
    (h : EvalVal e ρ₁ v) (hcg : ∀ x ∈ e.fv, ρ₁.lookup x = ρ₂.lookup x) : EvalVal e ρ₂ v := by
  exact @EvalVal.rec
    (motive_1 := fun e ρ₁ v _ ↦
      ∀ (ρ₂ : ValEnv), (∀ x ∈ e.fv, ρ₁.lookup x = ρ₂.lookup x) → EvalVal e ρ₂ v)
    (motive_2 := fun P γ z e₀ ρ₁ v r _ ↦
      ∀ (ρ₂ : ValEnv), (∀ x ∈ (Expr.lam z e₀).fv, ρ₁.lookup x = ρ₂.lookup x) →
        EvalValFold P γ z e₀ ρ₂ v r)
    (motive_3 := fun P F γ z e₀ ρ₁ v r _ ↦
      ∀ (ρ₂ : ValEnv), (∀ x ∈ (Expr.lam z e₀).fv, ρ₁.lookup x = ρ₂.lookup x) →
        EvalValApplyP P F γ z e₀ ρ₂ v r)
    (fun hlu _ hcg ↦ .var (by rw [← hcg _ (by simp)]; exact hlu))
    (fun {z _ _ _ _ _} _ _ ih₁ ih₂ ρ₂ hcg ↦
      .app (ih₁ ρ₂ fun x hx ↦ hcg x (by simp [hx]))
        (ih₂ (ρ₂.extend z _) fun x hx ↦ by
          by_cases hxz : x = z
          · subst hxz; simp
          · simp only [ValEnv.lookup_extend_ne _ _ hxz]
            exact hcg x (by simp [hxz, hx])))
    (fun _ _ ↦ .unit)
    (fun _ _ ih₁ ih₂ ρ₂ hcg ↦
      .pair (ih₁ ρ₂ fun x hx ↦ hcg x (by simp [hx]))
        (ih₂ ρ₂ fun x hx ↦ hcg x (by simp [hx])))
    (fun _ ih ρ₂ hcg ↦ .proj (ih ρ₂ fun x hx ↦ hcg x (by simpa using hx)))
    (fun _ ih ρ₂ hcg ↦ .inj (ih ρ₂ fun x hx ↦ hcg x (by simpa using hx)))
    (fun {_ x₁ _ x₂ _ _ b _ _ _ _} _ _ ih₀ ihb ρ₂ hcg ↦
      .case (ih₀ ρ₂ fun x hx ↦ hcg x (by simp [hx]))
        (ihb (ρ₂.extend (if b then x₁ else x₂) _) fun x hx ↦ by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
            by_cases hxx : x = x₂
            · subst hxx; simp
            · simp only [ValEnv.lookup_extend_ne _ _ hxx]
              exact hcg x (by simp [hxx, hx])
          · simp only [↓reduceIte] at hx ⊢
            by_cases hxx : x = x₁
            · subst hxx; simp
            · simp only [ValEnv.lookup_extend_ne _ _ hxx]
              exact hcg x (by simp [hxx, hx])))
    (fun _ ih ρ₂ hcg ↦ .constr (ih ρ₂ fun x hx ↦ hcg x (by simpa using hx)))
    (fun _ ih ρ₂ hcg ↦ .destr (ih ρ₂ fun x hx ↦ hcg x (by simpa using hx)))
    (fun _ ih ρ₂ hcg ↦ .constrS (ih ρ₂ fun x hx ↦ hcg x (by simpa using hx)))
    (fun _ ih ρ₂ hcg ↦ .destrS (ih ρ₂ fun x hx ↦ hcg x (by simpa using hx)))
    (fun _ ih ρ₂ hcg ↦ .toSafe (ih ρ₂ fun x hx ↦ hcg x (by simpa using hx)))
    (fun _ ih ρ₂ hcg ↦ .toNorm (ih ρ₂ fun x hx ↦ hcg x (by simpa using hx)))
    (fun _ ih ρ₂ hcg ↦ .prim (ih ρ₂ fun x hx ↦ hcg x (by simpa using hx)))
    (fun _ _ ih₁ ihf ρ₂ hcg ↦
      .fold (ih₁ ρ₂ fun x hx ↦ hcg x (by simp [hx]))
        (ihf ρ₂ fun x hx ↦ hcg x (Finset.mem_union_left _ hx)))
    (fun {_ _ z _ _ _ _ _} _ _ iha ihe ρ₂ hcg ↦
      .constr (iha ρ₂ hcg) (ihe (ρ₂.extend z _) fun x hx ↦ by
        by_cases hxz : x = z
        · subst hxz; simp
        · simp only [ValEnv.lookup_extend_ne _ _ hxz]
          exact hcg x (by simp [hxz, hx])))
    (fun _ ih ρ₂ hcg ↦ .id (ih ρ₂ hcg))
    (fun _ _ ↦ .const)
    (fun _ _ ih₁ ih₂ ρ₂ hcg ↦ .prod (ih₁ ρ₂ hcg) (ih₂ ρ₂ hcg))
    (fun _ ih ρ₂ hcg ↦ .sum (ih ρ₂ hcg))
    e ρ₁ v h ρ₂ hcg

/-! ### Unified Erased Typing & Bridge from `EvalDP` to `EvalVal` -/

/-- Type-erased typing relation subsuming both `HasTypeS1` and `HasTypeRSExt` (used solely to
unify the `EvalDP → EvalVal` soundness bridge). -/
inductive HasTypeErased : Ctx NormTy → Expr → S1Ty → Prop
  | var {Γ x γ} : Γ.lookup x = some γ → γ.isInhabited = true → HasTypeErased Γ (.var x) (.ground γ)
  | lam {Γ x γ₁ γ₀ e} : γ₁.isInhabited = true →
      HasTypeErased (Γ.extend x γ₁) e (.ground γ₀) →
      HasTypeErased Γ (.lam x e) (.arrow γ₁ γ₀)
  | app {Γ e₀ e₁ γ₁ γ₀} :
      HasTypeErased Γ e₀ (.arrow γ₁ γ₀) → HasTypeErased Γ e₁ (.ground γ₁) →
      HasTypeErased Γ (.app e₀ e₁) (.ground γ₀)
  | unit {Γ} : HasTypeErased Γ .unit (.ground .unit)
  | pair {Γ e₁ e₂ γ₁ γ₂} :
      HasTypeErased Γ e₁ (.ground γ₁) → HasTypeErased Γ e₂ (.ground γ₂) →
      HasTypeErased Γ (.pair e₁ e₂) (.ground (.prod γ₁ γ₂))
  | proj {Γ b e γ₁ γ₂} :
      HasTypeErased Γ e (.ground (.prod γ₁ γ₂)) →
      HasTypeErased Γ (.proj b e) (.ground (if b then γ₁ else γ₂))
  | inj {Γ b e γ₁ γ₂} : γ₁.isInhabited = true → γ₂.isInhabited = true →
      HasTypeErased Γ e (.ground (if b then γ₁ else γ₂)) →
      HasTypeErased Γ (.inj b γ₁ γ₂ e) (.ground (.sum γ₁ γ₂))
  | case {Γ e₀ x₁ e₁ x₂ e₂ γ₁ γ₂ γ} :
      HasTypeErased Γ e₀ (.ground (.sum γ₁ γ₂)) →
      HasTypeErased (Γ.extend x₁ γ₁) e₁ (.ground γ) →
      HasTypeErased (Γ.extend x₂ γ₂) e₂ (.ground γ) →
      HasTypeErased Γ (.case e₀ x₁ e₁ x₂ e₂) (.ground γ)
  | constr {Γ P e} : (NormTy.mu P).isInhabited = true →
      HasTypeErased Γ e (.ground (P.applyNorm (.mu P))) →
      HasTypeErased Γ (.constr P e) (.ground (.mu P))
  | destr {Γ P e} :
      HasTypeErased Γ e (.ground (.mu P)) →
      HasTypeErased Γ (.destr P e) (.ground (P.applyNorm (.mu P)))
  | constrS {Γ P e} : (NormTy.mu P).isInhabited = true →
      HasTypeErased Γ e (.ground (P.applyNorm (.mu P))) →
      HasTypeErased Γ (.constrS P e) (.ground (.mu P))
  | destrS {Γ P e} :
      HasTypeErased Γ e (.ground (.mu P)) →
      HasTypeErased Γ (.destrS P e) (.ground (P.applyNorm (.mu P)))
  | toSafe {Γ e γ} :
      HasTypeErased Γ e (.ground γ) → HasTypeErased Γ (.toSafe e) (.ground γ)
  | toNorm {Γ e γ} :
      HasTypeErased Γ e (.ground γ) → HasTypeErased Γ (.toNorm e) (.ground γ)
  | prim {Γ op e} :
      HasTypeErased Γ e (.ground op.domTy) → HasTypeErased Γ (.prim op e) (.ground op.codTy)
  | fold {Γ P z e₀ e₁ γ} : (NormTy.mu P).isInhabited = true →
      HasTypeErased Γ (.lam z e₀) (.arrow (P.applyNorm γ) γ) →
      HasTypeErased Γ e₁ (.ground (.mu P)) →
      HasTypeErased Γ (.fold P γ (.lam z e₀) e₁) (.ground γ)

theorem HasTypeS1.toErased {Γ : Ctx NormTy} {e : Expr} {τ : S1Ty}
    (h : HasTypeS1 Γ e τ) : HasTypeErased Γ e τ := by
  induction h with
  | var hlu hi => exact .var hlu hi
  | lam hi _ ih => exact .lam hi ih
  | app _ _ ih₀ ih₁ => exact .app ih₀ ih₁
  | unit => exact .unit
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | proj _ ih => exact .proj ih
  | inj h₁ h₂ _ ih => exact .inj h₁ h₂ ih
  | case _ _ _ ih₀ ih₁ ih₂ => exact .case ih₀ ih₁ ih₂
  | constr hi _ ih => exact .constr hi ih
  | destr _ ih => exact .destr ih
  | fold hi _ _ ih₀ ih₁ => exact .fold hi ih₀ ih₁

/-- Strip normal/safe ramification annotations from an `RS1Ty` to obtain an `S1Ty`. -/
@[expose] def RS1Ty.toS1 : RS1Ty → S1Ty
  | .ground g => .ground g.toNorm
  | .arrow g₁ g₀ => .arrow g₁.toNorm g₀.toNorm

theorem HasTypeRSExt.toErased {I : PrimOp → Prop} {Γ : Ctx RTy} {e : Expr} {τ : RS1Ty}
    (h : HasTypeRSExt I Γ e τ) : HasTypeErased Γ.toNorm e τ.toS1 := by
  induction h with
  | var hlu hi =>
    exact .var (by rw [Ctx.lookup_toNorm, hlu]; rfl) hi
  | lam hi _ ih => exact .lam hi (by simpa [Ctx.lookup_extend, RS1Ty.toS1] using ih)
  | app _ _ ih₀ ih₁ => exact .app ih₀ ih₁
  | unit => exact .unit
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | proj _ ih =>
    rename_i b _ γ₁ γ₂ _
    have hite : (if b then γ₁ else γ₂).toNorm = if b then γ₁.toNorm else γ₂.toNorm := by
      cases b <;> rfl
    simpa [RS1Ty.toS1, hite] using HasTypeErased.proj ih
  | @inj _ b _ γ₁ γ₂ h₁ h₂ _ ih =>
    have hite : (if b then γ₁ else γ₂).toNorm = if b then γ₁.toNorm else γ₂.toNorm := by
      cases b <;> rfl
    exact .inj h₁ h₂ (by simpa [RS1Ty.toS1, hite] using ih)
  | case _ _ _ _ ih₀ ih₁ ih₂ =>
    exact .case ih₀ (by simpa [Ctx.lookup_extend, RS1Ty.toS1] using ih₁)
      (by simpa [Ctx.lookup_extend, RS1Ty.toS1] using ih₂)
  | constr hi _ ih =>
    exact .constr hi (by simpa [RS1Ty.toS1, RTy.toNorm_ofNorm] using ih)
  | destr _ ih =>
    simpa [RS1Ty.toS1, RTy.toNorm_ofNorm] using HasTypeErased.destr ih
  | constrS hi _ ih =>
    exact .constrS hi (by simpa [RS1Ty.toS1, RTy.toNorm_toSafe, RTy.toNorm_ofNorm] using ih)
  | destrS _ ih =>
    simpa [RS1Ty.toS1, RTy.toNorm_toSafe, RTy.toNorm_ofNorm] using HasTypeErased.destrS ih
  | toSafe _ ih =>
    exact .toSafe (by simpa [RS1Ty.toS1, RTy.toNorm_toSafe] using ih)
  | toNorm _ _ ih =>
    exact .toNorm (by simpa [RS1Ty.toS1, RTy.toNormRTy_eq_ofNorm, RTy.toNorm_ofNorm] using ih)
  | prim _ _ _ ih =>
    simpa [RS1Ty.toS1, RTy.toNorm_ofNorm] using
      HasTypeErased.prim (by simpa [RS1Ty.toS1, RTy.toNorm_ofNorm] using ih)
  | fold hi _ _ ih₀ ih₁ =>
    simpa [RS1Ty.toS1, RTy.toNorm_toSafe] using HasTypeErased.fold hi
      (by simpa [RS1Ty.toS1, PolyF.toNorm_applyRTy, RTy.toNorm_toSafe] using ih₀) ih₁

private theorem applyPHeap_toEvalVal {H_src H H' : Heap} {P F : PolyF} {γ : NormTy}
    {z : ℕ} {e₀ : Expr} {ρ : ValEnv} {memo : ℕ → ℕ} {u r : ℕ}
    (hsrc : H_src.Prefix H) (hu : H_src.HasType u (F.applyNorm (.mu P)))
    (hmemo_lt : ∀ w ∈ H_src.polyIdChildren F u, memo w < H.len)
    (hmemo : ∀ w ∈ H_src.polyIdChildren F u,
      EvalValFold P γ z e₀ ρ (H_src.unfold w) (H.unfold (memo w)))
    (happ : H_src.applyPHeap F γ memo u H = some (H', r)) :
    EvalValApplyP P F γ z e₀ ρ (H_src.unfold u) (H'.unfold r) := by
  induction F using PolyF.recOn' generalizing H H' u r with
  | id =>
    rw [Heap.applyPHeap_id] at happ
    split_ifs at happ with hlt
    injection happ with e; injection e with hH hr; subst hH; subst hr
    exact .id (hmemo u (by simp))
  | const A =>
    rw [Heap.applyPHeap_const] at happ
    split_ifs at happ with hlt
    injection happ with e; injection e with hH hr; subst hH; subst hr
    rw [H_src.unfold_prefix_eq hsrc hu.lt_len]
    exact .const
  | prod F₁ F₂ ih₁ ih₂ =>
    have hl := hu.lt_len
    have hw := hu; rw [H_src.hasType_eq hl] at hw
    rw [Heap.applyPHeap_prod] at happ
    rw [List.getElem?_eq_getElem hl] at happ
    rw [H_src.unfold_eq hl]
    cases hnd : H_src.nodes[u]'hl with
    | pair t₁ t₂ c₁ c₂ =>
      rw [hnd] at hw happ; dsimp only at happ
      simp only [
        PolyF.applyNorm_prod,
        NormTy.prod.injEq] at hw
      obtain ⟨⟨rfl, rfl⟩, hc₁, hc₂⟩ := hw
      have hch₁ : ∀ w ∈ H_src.polyIdChildren F₁ c₁,
          w ∈ H_src.polyIdChildren (.prod F₁ F₂) u := fun w hw ↦ by
        rw [Heap.polyIdChildren_prod]; rw [List.getElem?_eq_getElem hl, hnd]
        exact Finset.mem_union_left _ hw
      have hch₂ : ∀ w ∈ H_src.polyIdChildren F₂ c₂,
          w ∈ H_src.polyIdChildren (.prod F₁ F₂) u := fun w hw ↦ by
        rw [Heap.polyIdChildren_prod]; rw [List.getElem?_eq_getElem hl, hnd]
        exact Finset.mem_union_right _ hw
      cases ha : H_src.applyPHeap F₁ γ memo c₁ H with
      | none => simp [ha] at happ
      | some p₁ =>
        rcases p₁ with ⟨H₁, r₁⟩; rw [ha] at happ; dsimp only at happ
        obtain ⟨hp₁, hr₁⟩ := Heap.applyPHeap_prefix_only ha
        cases hb : H_src.applyPHeap F₂ γ memo c₂ H₁ with
        | none => simp [hb] at happ
        | some p₂ =>
          rcases p₂ with ⟨H₂, r₂⟩; rw [hb] at happ; dsimp only at happ
          obtain ⟨hp₂, hr₂⟩ := Heap.applyPHeap_prefix_only hb
          split_ifs at happ with h1
          injection happ with e; injection e with hH hr; subst hH; subst hr
          have hev₁ := ih₁ hsrc hc₁ (fun w hw ↦ hmemo_lt w (hch₁ w hw))
            (fun w hw ↦ hmemo w (hch₁ w hw)) ha
          have hev₂ := ih₂ (Heap.prefix_trans hsrc hp₁) hc₂
            (fun w hw ↦ Nat.lt_of_lt_of_le (hmemo_lt w (hch₂ w hw)) hp₁.len_le)
            (fun w hw ↦ by
              rw [H.unfold_prefix_eq hp₁ (hmemo_lt w (hch₂ w hw))]
              exact hmemo w (hch₂ w hw)) hb
          have hlt_p := H₂.lt_len_push (.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁ r₂)
            (children_pair_lt h1 hr₂)
          have hpp := H₂.prefix_push (.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁ r₂)
            (children_pair_lt h1 hr₂)
          rw [Heap.unfold_eq hlt_p, Heap.getElem_push_self]
          dsimp only
          rw [H₂.unfold_prefix_eq hpp h1, H₁.unfold_prefix_eq hp₂ hr₁,
            H₂.unfold_prefix_eq hpp hr₂]
          exact .prod hev₁ hev₂
    | _ => rw [hnd] at hw; simp at hw
  | sum F₁ F₂ ih₁ ih₂ =>
    have hl := hu.lt_len
    have hw := hu; rw [H_src.hasType_eq hl] at hw
    rw [Heap.applyPHeap_sum] at happ
    rw [List.getElem?_eq_getElem hl] at happ
    rw [H_src.unfold_eq hl]
    cases hnd : H_src.nodes[u]'hl with
    | inj b t₁ t₂ c =>
      rw [hnd] at hw happ
      simp only [PolyF.applyNorm_sum,
        NormTy.sum.injEq] at hw
      obtain ⟨⟨rfl, rfl⟩, hc⟩ := hw
      cases b with
      | true =>
        dsimp only at happ hc
        have hch : ∀ w ∈ H_src.polyIdChildren F₁ c,
            w ∈ H_src.polyIdChildren (.sum F₁ F₂) u := fun w hw ↦ by
          rw [Heap.polyIdChildren_sum]; rw [List.getElem?_eq_getElem hl, hnd]; exact hw
        cases ha : H_src.applyPHeap F₁ γ memo c H with
        | none => simp [ha] at happ
        | some p₁ =>
          rcases p₁ with ⟨H₁, r₁⟩; rw [ha] at happ; dsimp only at happ
          split_ifs at happ with h1
          injection happ with e; injection e with hH hr; subst hH; subst hr
          have hev := ih₁ hsrc hc (fun w hw ↦ hmemo_lt w (hch w hw))
            (fun w hw ↦ hmemo w (hch w hw)) ha
          have hlt_p := H₁.lt_len_push (.inj true (F₁.applyNorm γ) (F₂.applyNorm γ) r₁)
            (children_inj_lt h1)
          have hpp := H₁.prefix_push (.inj true (F₁.applyNorm γ) (F₂.applyNorm γ) r₁)
            (children_inj_lt h1)
          rw [Heap.unfold_eq hlt_p, Heap.getElem_push_self]
          dsimp only; rw [H₁.unfold_prefix_eq hpp h1]
          exact .sum (b := true) hev
      | false =>
        dsimp only at happ hc
        have hch : ∀ w ∈ H_src.polyIdChildren F₂ c,
            w ∈ H_src.polyIdChildren (.sum F₁ F₂) u := fun w hw ↦ by
          rw [Heap.polyIdChildren_sum]; rw [List.getElem?_eq_getElem hl, hnd]; exact hw
        cases ha : H_src.applyPHeap F₂ γ memo c H with
        | none => simp [ha] at happ
        | some p₁ =>
          rcases p₁ with ⟨H₁, r₁⟩; rw [ha] at happ; dsimp only at happ
          split_ifs at happ with h1
          injection happ with e; injection e with hH hr; subst hH; subst hr
          have hev := ih₂ hsrc hc (fun w hw ↦ hmemo_lt w (hch w hw))
            (fun w hw ↦ hmemo w (hch w hw)) ha
          have hlt_p := H₁.lt_len_push (.inj false (F₁.applyNorm γ) (F₂.applyNorm γ) r₁)
            (children_inj_lt h1)
          have hpp := H₁.prefix_push (.inj false (F₁.applyNorm γ) (F₂.applyNorm γ) r₁)
            (children_inj_lt h1)
          rw [Heap.unfold_eq hlt_p, Heap.getElem_push_self]
          dsimp only; rw [H₁.unfold_prefix_eq hpp h1]
          exact .sum (b := false) hev
    | _ => rw [hnd] at hw; simp at hw

private theorem hasTypeErased_fv_mem {Γ : Ctx NormTy} {e : Expr} {τ : S1Ty}
    (ht : HasTypeErased Γ e τ) : ∀ x ∈ e.fv, ∃ σ, Γ.lookup x = some σ := by
  induction ht with
  | var hlu _ =>
    intro x hx; simp only [Expr.fv_var,
      Finset.mem_singleton] at hx; subst hx; exact ⟨_, hlu⟩
  | @lam _ z _ _ _ _ _ ih =>
    intro x hx; simp only [Expr.fv_lam,
      Finset.mem_erase] at hx
    obtain ⟨σ, hσ⟩ := ih x hx.2; rw [Ctx.lookup_extend_ne _ hx.1] at hσ; exact ⟨σ, hσ⟩
  | app _ _ ih₀ ih₁ | pair _ _ ih₀ ih₁ | fold _ _ _ ih₀ ih₁ =>
    intro x hx; simp only [Expr.fv_lam, Expr.fv_app, Expr.fv_pair,
      Expr.fv_fold,
                  Finset.mem_union] at hx
    exact hx.elim (ih₀ x) (ih₁ x)
  | unit => intro x hx; simp at hx
  | proj _ ih | inj _ _ _ ih | constr _ _ ih | destr _ ih | constrS _ _ ih | destrS _ ih
  | toSafe _ ih | toNorm _ ih | prim _ ih =>
    intro x hx; exact ih x (by simpa using hx)
  | @case _ _ x₁ _ x₂ _ _ _ _ _ _ _ ih₀ ih₁ ih₂ =>
    intro x hx; simp only [
      Expr.fv_case,
                  Finset.mem_union, Finset.mem_erase] at hx
    rcases hx with (h0 | ⟨h1, hx1⟩) | ⟨h2, hx2⟩
    · exact ih₀ x h0
    · obtain ⟨σ, hσ⟩ := ih₁ x hx1; rw [Ctx.lookup_extend_ne _ h1] at hσ; exact ⟨σ, hσ⟩
    · obtain ⟨σ, hσ⟩ := ih₂ x hx2; rw [Ctx.lookup_extend_ne _ h2] at hσ; exact ⟨σ, hσ⟩

private theorem evalDP_toEvalVal_erased {Γ : Ctx NormTy} {e : Expr} {τ : S1Ty}
    (ht : HasTypeErased Γ e τ) :
    match τ with
    | .ground γ =>
      ∀ {H H' : Heap} {θ : Env} {r c : ℕ},
        Env.WellTyped H Γ θ → EvalDP e θ H r H' c →
        H'.HasType r γ ∧ EvalVal e (θ.unfold H) (H'.unfold r)
    | .arrow γ₁ γ₀ =>
      ∃ z body, e = .lam z body ∧
        ∀ {H H' : Heap} {θ : Env} {a r c : ℕ},
          Env.WellTyped H Γ θ → H.HasType a γ₁ →
          EvalDP body (θ.extend z a) H r H' c →
          H'.HasType r γ₀ ∧ EvalVal body ((θ.unfold H).extend z (H.unfold a)) (H'.unfold r) := by
  induction ht with
  | @var Γ x γ hlu _ =>
    intro H H' θ r c hwt he
    cases he with
    | var hθ _ =>
      obtain ⟨r', hθ', hty⟩ := hwt x γ hlu
      rw [hθ] at hθ'; injection hθ' with hreq; subst hreq
      exact ⟨hty, .var (by rw [Env.lookup_unfold, hθ]; rfl)⟩
  | @lam Γ z γ₁ γ₀ body _ _ ih =>
    refine ⟨z, body, rfl, fun hwt ha he ↦ ?_⟩
    simpa [Env.unfold, Env.extend_eq_cons, ValEnv.extend] using ih (hwt.extend z ha) he
  | @app Γ e₀ e₁ γ₁ γ₀ h₀ h₁ ih₀ ih₁ =>
    intro H H' θ r c hwt he
    obtain ⟨z, body, rfl, hfn⟩ := ih₀
    cases he with
    | app he₁ he₂ =>
      obtain ⟨ht₁, hv₁⟩ := ih₁ hwt he₁
      obtain ⟨ht₂, hv₂⟩ := hfn (hwt.mono he₁.prefix_le) ht₁ he₂
      refine ⟨ht₂, .app hv₁ (hv₂.env_congr fun x hx ↦ ?_)⟩
      by_cases hxz : x = z
      · subst hxz; simp
      · simp only [ValEnv.lookup_extend_ne _ _ hxz, Env.lookup_unfold]
        obtain ⟨σ, hσ⟩ := hasTypeErased_fv_mem h₀ x (by simp [hxz, hx])
        obtain ⟨rx, hlu, htx⟩ := hwt x σ hσ
        simp only [hlu, Option.map_some]
        exact congrArg some (H.unfold_prefix_eq he₁.prefix_le htx.lt_len)
  | unit =>
    intro H H' θ r c _ he
    cases he with
    | unit =>
      have hlt := H.lt_len_push .unit (children_unit_lt' H)
      refine ⟨by rw [Heap.hasType_eq hlt, Heap.getElem_push_self], ?_⟩
      rw [Heap.unfold_eq hlt, Heap.getElem_push_self]; exact .unit
  | @pair Γ e₁ e₂ γ₁ γ₂ h₁ h₂ ih₁ ih₂ =>
    intro H H' θ r c hwt he
    cases he with
    | pair he₁ he₂ hlt₁ hlt₂ =>
      rename_i r₁ H₁ c₁ r₂ H₂ c₂
      obtain ⟨ht₁, hv₁⟩ := ih₁ hwt he₁
      obtain ⟨ht₂, hv₂⟩ := ih₂ (hwt.mono he₁.prefix_le) he₂
      have hv₂' : EvalVal e₂ (θ.unfold H) _ := hv₂.env_congr fun x hx ↦ by
        obtain ⟨σ, hσ⟩ := hasTypeErased_fv_mem h₂ x hx
        obtain ⟨rx, hlu, htx⟩ := hwt x σ hσ
        simp only [Env.lookup_unfold, hlu, Option.map_some]
        exact congrArg some (H.unfold_prefix_eq he₁.prefix_le htx.lt_len)
      have ht₁' := ht₁.mono he₂.prefix_le
      have hnt₁ := Heap.nodeTy_eq_of_hasType ht₁'
      have hnt₂ := Heap.nodeTy_eq_of_hasType ht₂
      have hlt_p := H₂.lt_len_push (.pair (H₂.nodeTy r₁) (H₂.nodeTy r₂) r₁ r₂)
        (children_pair_lt hlt₁ hlt₂)
      have hpp := H₂.prefix_push (.pair (H₂.nodeTy r₁) (H₂.nodeTy r₂) r₁ r₂)
        (children_pair_lt hlt₁ hlt₂)
      refine ⟨?_, ?_⟩
      · rw [Heap.hasType_eq hlt_p, Heap.getElem_push_self]
        exact ⟨by simp [hnt₁, hnt₂], by convert ht₁'.mono hpp using 1,
          by convert ht₂.mono hpp using 1⟩
      · rw [Heap.unfold_eq hlt_p, Heap.getElem_push_self]
        dsimp only
        rw [Heap.unfold_prefix_eq hpp hlt₁, Heap.unfold_prefix_eq he₂.prefix_le ht₁.lt_len,
          Heap.unfold_prefix_eq hpp hlt₂, hnt₁, hnt₂,
          ← ValTree.tyOf_eq_of_hasType (Heap.hasType_unfold ht₁),
          ← ValTree.tyOf_eq_of_hasType (Heap.hasType_unfold ht₂)]
        exact .pair hv₁ hv₂'
  | @proj Γ b e γ₁ γ₂ _ ih =>
    intro H H' θ r c hwt he
    cases he with
    | proj he' hnd =>
      obtain ⟨ht', hv'⟩ := ih hwt he'
      have hl := ht'.lt_len
      have hw := ht'; rw [H'.hasType_eq hl] at hw
      rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hnd
      rw [hnd] at hw; obtain ⟨⟨rfl, rfl⟩, ha, hb⟩ := hw
      rw [H'.unfold_eq hl, hnd] at hv'; dsimp only at hv'
      cases b
      · exact ⟨hb, .proj (b := false) hv'⟩
      · exact ⟨ha, .proj (b := true) hv'⟩
  | @inj Γ b e γ₁ γ₂ _ _ _ ih =>
    intro H H' θ r c hwt he
    cases he with
    | inj he' hlt =>
      rename_i r₁ H₁ c₁
      obtain ⟨ht', hv'⟩ := ih hwt he'
      have hlt_p := H₁.lt_len_push (.inj b γ₁ γ₂ r₁) (children_inj_lt hlt)
      have hpp := H₁.prefix_push (.inj b γ₁ γ₂ r₁) (children_inj_lt hlt)
      refine ⟨?_, ?_⟩
      · rw [Heap.hasType_eq hlt_p, Heap.getElem_push_self]
        exact ⟨rfl, ht'.mono hpp⟩
      · rw [Heap.unfold_eq hlt_p, Heap.getElem_push_self]
        dsimp only; rw [Heap.unfold_prefix_eq hpp hlt]
        exact .inj hv'
  | @case Γ e₀ x₁ e₁ x₂ e₂ γ₁ γ₂ γ h₀ h₁ h₂ ih₀ ih₁ ih₂ =>
    intro H H' θ r c hwt he
    cases he with
    | case he₀ hnd heb =>
      rename_i s H₀ c₀ b t₁ t₂ a c₁
      obtain ⟨hs_ty, hv₀⟩ := ih₀ hwt he₀
      have hl := hs_ty.lt_len
      have hw := hs_ty; rw [H₀.hasType_eq hl] at hw
      rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hnd
      rw [hnd] at hw; obtain ⟨⟨rfl, rfl⟩, ha⟩ := hw
      rw [H₀.unfold_eq hl, hnd] at hv₀; dsimp only at hv₀
      cases b with
      | true =>
        obtain ⟨hr_ty, hvb⟩ := ih₁ ((hwt.mono he₀.prefix_le).extend x₁ ha) heb
        refine ⟨hr_ty, .case (b := true) hv₀ (hvb.env_congr fun x hx ↦ ?_)⟩
        simp only [↓reduceIte]
        by_cases hxx : x = x₁
        · subst hxx; simp [Env.unfold, Env.extend_eq_cons, ValEnv.extend, ValEnv.lookup]
        · have h1' : (Env.unfold H₀ (θ.extend x₁ a)).lookup x = (θ.unfold H₀).lookup x := by
            simp only [Env.unfold, Env.extend_eq_cons, List.map_cons]
            exact ValEnv.lookup_extend_ne _ _ hxx
          have h2' : (ValEnv.extend (θ.unfold H) x₁ (H₀.unfold a)).lookup x =
              (θ.unfold H).lookup x := ValEnv.lookup_extend_ne _ _ hxx
          rw [h1', h2', Env.lookup_unfold, Env.lookup_unfold]
          obtain ⟨σ, hσ⟩ := hasTypeErased_fv_mem h₁ x hx
          rw [Ctx.lookup_extend_ne _ hxx] at hσ
          obtain ⟨rx, hlu, htx⟩ := hwt x σ hσ
          simp only [hlu, Option.map_some]
          exact congrArg some (H.unfold_prefix_eq he₀.prefix_le htx.lt_len)
      | false =>
        obtain ⟨hr_ty, hvb⟩ := ih₂ ((hwt.mono he₀.prefix_le).extend x₂ ha) heb
        refine ⟨hr_ty, .case (b := false) hv₀ (hvb.env_congr fun x hx ↦ ?_)⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hxx : x = x₂
        · subst hxx; simp [Env.unfold, Env.extend_eq_cons, ValEnv.extend, ValEnv.lookup]
        · have h1' : (Env.unfold H₀ (θ.extend x₂ a)).lookup x = (θ.unfold H₀).lookup x := by
            simp only [Env.unfold, Env.extend_eq_cons, List.map_cons]
            exact ValEnv.lookup_extend_ne _ _ hxx
          have h2' : (ValEnv.extend (θ.unfold H) x₂ (H₀.unfold a)).lookup x =
              (θ.unfold H).lookup x := ValEnv.lookup_extend_ne _ _ hxx
          rw [h1', h2', Env.lookup_unfold, Env.lookup_unfold]
          obtain ⟨σ, hσ⟩ := hasTypeErased_fv_mem h₂ x hx
          rw [Ctx.lookup_extend_ne _ hxx] at hσ
          obtain ⟨rx, hlu, htx⟩ := hwt x σ hσ
          simp only [hlu, Option.map_some]
          exact congrArg some (H.unfold_prefix_eq he₀.prefix_le htx.lt_len)
  | @constr Γ P e _ _ ih =>
    intro H H' θ r c hwt he
    cases he with
    | constr he' hlt =>
      rename_i r₁ H₁ c₁
      obtain ⟨ht', hv'⟩ := ih hwt he'
      have hlt_p := H₁.lt_len_push (.constr P r₁) (children_constr_lt hlt)
      have hpp := H₁.prefix_push (.constr P r₁) (children_constr_lt hlt)
      refine ⟨?_, ?_⟩
      · rw [Heap.hasType_eq hlt_p, Heap.getElem_push_self]; exact ⟨rfl, ht'.mono hpp⟩
      · rw [Heap.unfold_eq hlt_p, Heap.getElem_push_self]
        dsimp only; rw [Heap.unfold_prefix_eq hpp hlt]; exact .constr hv'
  | @constrS Γ P e _ _ ih =>
    intro H H' θ r c hwt he
    cases he with
    | constrS he' hlt =>
      rename_i r₁ H₁ c₁
      obtain ⟨ht', hv'⟩ := ih hwt he'
      have hlt_p := H₁.lt_len_push (.constr P r₁) (children_constr_lt hlt)
      have hpp := H₁.prefix_push (.constr P r₁) (children_constr_lt hlt)
      refine ⟨?_, ?_⟩
      · rw [Heap.hasType_eq hlt_p, Heap.getElem_push_self]; exact ⟨rfl, ht'.mono hpp⟩
      · rw [Heap.unfold_eq hlt_p, Heap.getElem_push_self]
        dsimp only; rw [Heap.unfold_prefix_eq hpp hlt]; exact .constrS hv'
  | destr _ ih =>
    intro H H' θ r c hwt he
    cases he with
    | destr he' hnd =>
      obtain ⟨ht', hv'⟩ := ih hwt he'
      have hl := ht'.lt_len
      have hw := ht'; rw [H'.hasType_eq hl] at hw
      rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hnd
      rw [hnd] at hw; obtain ⟨_, hc⟩ := hw
      rw [H'.unfold_eq hl, hnd] at hv'; dsimp only at hv'
      exact ⟨hc, .destr hv'⟩
  | destrS _ ih =>
    intro H H' θ r c hwt he
    cases he with
    | destrS he' hnd =>
      obtain ⟨ht', hv'⟩ := ih hwt he'
      have hl := ht'.lt_len
      have hw := ht'; rw [H'.hasType_eq hl] at hw
      rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hnd
      rw [hnd] at hw; obtain ⟨_, hc⟩ := hw
      rw [H'.unfold_eq hl, hnd] at hv'; dsimp only at hv'
      exact ⟨hc, .destrS hv'⟩
  | toSafe _ ih =>
    intro H H' θ r c hwt he
    cases he with | toSafe he' =>
      obtain ⟨ht', hv'⟩ := ih hwt he'; exact ⟨ht', .toSafe hv'⟩
  | toNorm _ ih =>
    intro H H' θ r c hwt he
    cases he with | toNorm he' =>
      obtain ⟨ht', hv'⟩ := ih hwt he'; exact ⟨ht', .toNorm hv'⟩
  | @prim Γ op e _ ih =>
    intro H H' θ r c hwt he
    cases he with
    | prim he' =>
      rename_i r₁ H₁ c₁
      obtain ⟨_, hv'⟩ := ih hwt he'
      have hspec := H₁.allocTree_spec (op.evalTree (H₁.unfold r₁))
      have hpt : (op.evalTree (H₁.unfold r₁)).HasType op.codTy := by
        cases op <;> exact ValTree.hasType_ofNat _
      exact ⟨hspec.2.2.2 _ hpt, by rw [hspec.1]; exact .prim hv'⟩
  | @fold Γ P z e₀ e₁ γ _ hlam _ ih₀ ih₁ =>
    intro H H' θ r c hwt he
    obtain ⟨z', body, hleq, hfn⟩ := ih₀
    injection hleq with hz hb; subst hz; subst hb
    cases he with
    | fold he₁ hfold hs_rec =>
      rename_i s H₁ c₁ memo c₂
      obtain ⟨hs_ty, hv₁⟩ := ih₁ hwt he₁
      have hloop : ∀ (ws : List ℕ) (H_i H_f : Heap) (m_i m_f : ℕ → ℕ) (c_f : ℕ),
          H₁.Prefix H_i → ws.Pairwise (· < ·) →
          (∀ w ∈ ws, w ∈ H₁.recNodes P s) →
          (∀ u ∈ H₁.recNodes P s, u ∉ ws →
            H_i.HasType (m_i u) γ ∧
            EvalValFold P γ z e₀ (θ.unfold H) (H₁.unfold u) (H_i.unfold (m_i u))) →
          EvalDPFold H₁ P γ z e₀ θ ws H_i m_i m_f H_f c_f →
          ∀ u ∈ H₁.recNodes P s,
            H_f.HasType (m_f u) γ ∧
            EvalValFold P γ z e₀ (θ.unfold H) (H₁.unfold u) (H_f.unfold (m_f u)) := by
        intro ws
        induction ws with
        | nil =>
          intro H_i H_f m_i m_f c_f _ _ _ hinv hf u hu
          cases hf; exact hinv u hu (by simp)
        | cons w rest ihws =>
          intro H_i H_f m_i m_f c_f hsrc hpw hsub hinv hf
          cases hf with
          | @cons _ _ _ _ _ _ _ _ _ _ H_arg r_arg H_next r_w c_step _ _ c_rest c_w
              hnd happ hst hrest =>
            have hw_rec : w ∈ H₁.recNodes P s := hsub w List.mem_cons_self
            obtain ⟨hw_ty, c_w', hnd', hch⟩ := H₁.recNodes_spec hs_ty w hw_rec
            rw [hnd, Option.some.injEq] at hnd'; injection hnd' with _ hce; subst hce
            have hcw_ty : H₁.HasType c_w (P.applyNorm (.mu P)) := by
              have hl := hw_ty.lt_len; have hw' := hw_ty; rw [H₁.hasType_eq hl] at hw'
              rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hnd
              rw [hnd] at hw'; exact hw'.2
            have hq_not_mem : ∀ q ∈ H₁.polyIdChildren P c_w, q ∉ w :: rest := by
              intro q hq hmem
              obtain ⟨hqw, _⟩ := hch q hq
              rcases List.mem_cons.mp hmem with rfl | hqr
              · exact Nat.lt_irrefl _ hqw
              · have := (List.pairwise_cons.mp hpw).1 q hqr; omega
            have hm_ty : ∀ q ∈ H₁.polyIdChildren P c_w, H_i.HasType (m_i q) γ := fun q hq ↦
              (hinv q (hch q hq).2 (hq_not_mem q hq)).1
            have hm_ev : ∀ q ∈ H₁.polyIdChildren P c_w,
                EvalValFold P γ z e₀ (θ.unfold H) (H₁.unfold q) (H_i.unfold (m_i q)) :=
              fun q hq ↦ (hinv q (hch q hq).2 (hq_not_mem q hq)).2
            have harg_ev := applyPHeap_toEvalVal hsrc hcw_ty (fun q hq ↦ (hm_ty q hq).lt_len)
              hm_ev happ
            obtain ⟨H_arg', r_arg', happ', hp_arg, harg_ty, _, _⟩ :=
              Heap.applyPHeap_spec hsrc hcw_ty hm_ty
            rw [happ, Option.some.injEq] at happ'
            injection happ' with h1' h2'; subst h1'; subst h2'
            have hp_H_arg : H.Prefix H_arg :=
              Heap.prefix_trans he₁.prefix_le (Heap.prefix_trans hsrc hp_arg)
            obtain ⟨hrw_ty, hrw_ev⟩ := hfn (hwt.mono hp_H_arg) harg_ty hst
            have hrw_ev' : EvalVal e₀ ((θ.unfold H).extend z (H_arg.unfold r_arg))
                (H_next.unfold r_w) := hrw_ev.env_congr fun x hx ↦ by
              by_cases hxz : x = z
              · subst hxz; simp
              · simp only [ValEnv.lookup_extend_ne _ _ hxz, Env.lookup_unfold]
                obtain ⟨σ, hσ⟩ := hasTypeErased_fv_mem hlam x (by simp [hxz, hx])
                obtain ⟨rx, hlu, htx⟩ := hwt x σ hσ
                simp only [hlu, Option.map_some]
                exact congrArg some (H.unfold_prefix_eq hp_H_arg htx.lt_len)
            have hw_ev : EvalValFold P γ z e₀ (θ.unfold H) (H₁.unfold w) (H_next.unfold r_w) := by
              rw [H₁.unfold_eq hw_ty.lt_len]
              rw [List.getElem?_eq_getElem hw_ty.lt_len, Option.some.injEq] at hnd
              rw [hnd]; dsimp only
              exact .constr harg_ev hrw_ev'
            have hp_step : H_i.Prefix H_next := Heap.prefix_trans hp_arg hst.prefix_le
            exact ihws H_next H_f (Function.update m_i w r_w) m_f c_rest
              (Heap.prefix_trans hsrc hp_step) (List.pairwise_cons.mp hpw).2
              (fun u hu ↦ hsub u (List.mem_cons_of_mem _ hu))
              (fun u hu hunot ↦ by
                by_cases huw : u = w
                · subst huw; rw [Function.update_self]; exact ⟨hrw_ty, hw_ev⟩
                · rw [Function.update_of_ne huw]
                  obtain ⟨hty, hev⟩ := hinv u hu (by simp [huw, hunot])
                  exact ⟨hty.mono hp_step, by
                    rw [H_i.unfold_prefix_eq hp_step hty.lt_len]; exact hev⟩)
              hrest
      have hpw_sort : ((H₁.recNodes P s).sort (· ≤ ·)).Pairwise (· < ·) := by
        have hnd := Finset.sort_nodup (H₁.recNodes P s) (· ≤ ·)
        have hle := Finset.pairwise_sort (H₁.recNodes P s) (· ≤ ·)
        rw [List.pairwise_iff_getElem] at hle ⊢
        intro i j hi hj hij
        have h1 := hle i j hi hj hij
        have hne : ((H₁.recNodes P s).sort (· ≤ ·))[i] ≠ ((H₁.recNodes P s).sort (· ≤ ·))[j] :=
          fun heq ↦ Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).mp heq)
        omega
      obtain ⟨hres_ty, hres_ev⟩ := hloop ((H₁.recNodes P s).sort (· ≤ ·)) H₁ H' (fun _ ↦ 0) memo _
        (Heap.prefix_refl _) hpw_sort (fun w hw ↦ (Finset.mem_sort _).mp hw)
        (fun u hu hnot ↦ absurd ((Finset.mem_sort _).mpr hu) hnot) hfold s hs_rec
      exact ⟨hres_ty, .fold hv₁ hres_ev⟩

/-- Every `EvalDP` evaluation of a well-typed `S₁⁻` expression unfolds to `EvalVal`. -/
theorem EvalDP.toEvalVal_S1 {Γ : Ctx NormTy} {e : Expr} {γ : NormTy}
    (ht : HasTypeS1 Γ e (.ground γ)) {H H' : Heap} {θ : Env} {r c : ℕ}
    (hwt : Env.WellTyped H Γ θ) (he : EvalDP e θ H r H' c) :
    EvalVal e (θ.unfold H) (H'.unfold r) :=
  (evalDP_toEvalVal_erased ht.toErased hwt he).2

/-- Every `EvalDP` evaluation of a well-typed `RS₁⁻ + I` expression unfolds to `EvalVal`. -/
theorem EvalDP.toEvalVal_RS {I : PrimOp → Prop} {Γ : Ctx RTy} {e : Expr} {γ : RTy}
    (ht : HasTypeRSExt I Γ e (.ground γ)) {H H' : Heap} {θ : Env} {r c : ℕ}
    (hwt : Env.WellTypedR H Γ θ) (he : EvalDP e θ H r H' c) :
    EvalVal e (θ.unfold H) (H'.unfold r) :=
  (evalDP_toEvalVal_erased ht.toErased hwt he).2

/-- Reduce `ComputesFun` for a closed `RS₁⁻ + I` lambda to pure `EvalVal` on `ValTree`. -/
theorem computesFun_of_evalVal_RS {I : PrimOp → Prop} {x : ℕ} {body : Expr}
    {γ₁ γ₀ : NormTy} {F : ValTree → ValTree}
    (hf : HasTypeRSExt I [] (.lam x body) (.arrow (RTy.ofNorm γ₁) (RTy.ofNorm γ₀)))
    (hev : ∀ t : ValTree, t.HasType γ₁ → EvalVal body [(x, t)] (F t)) :
    ComputesFun (.lam x body) γ₁ γ₀ F := by
  intro H x₁ r₁ hr₁
  cases hf with
  | @lam _ _ _ _ _ _ hbody =>
    have hwt : Env.WellTypedR H (Ctx.extend [] x (RTy.ofNorm γ₁)) (Env.extend [(x₁, r₁)] x r₁) := by
      intro y τ hlu
      rw [Ctx.lookup_toNorm] at hlu
      by_cases hyx : y = x
      · subst hyx
        simp only [Ctx.lookup_extend_self, Option.map_some, Option.some.injEq,
          RTy.toNorm_ofNorm] at hlu
        subst hlu; exact ⟨r₁, by simp, hr₁⟩
      · simp [Ctx.lookup_extend_ne _ hyx] at hlu
    obtain ⟨r₀, H', c, he_b, hty₀⟩ := EvalDP.totality_and_hasType_RS hbody hwt
    have he_app : EvalDP (.app (.lam x body) (.var x₁)) [(x₁, r₁)] H r₀ H' (1 + 1 + c) :=
      .app (.var (by simp) hr₁.lt_len) he_b
    have hv_dp := EvalDP.toEvalVal_RS hbody hwt he_b
    have hv_spec : EvalVal body (Env.unfold H (Env.extend [(x₁, r₁)] x r₁)) (F (H.unfold r₁)) :=
      (hev (H.unfold r₁) (Heap.hasType_unfold hr₁)).env_congr fun y hy ↦ by
        obtain ⟨σ, hσ⟩ := hasTypeErased_fv_mem hbody.toErased y hy
        by_cases hyx : y = x
        · subst hyx
          simp [Env.unfold, Env.extend_eq_cons, ValEnv.lookup]
        · rw [Ctx.lookup_toNorm, Ctx.lookup_extend_ne _ hyx] at hσ; simp at hσ
    exact ⟨r₀, H', 1 + 1 + c, he_app, by simpa [RTy.toNorm_ofNorm] using hty₀,
      EvalVal.det hv_dp hv_spec⟩

/-- Reduce `ComputesFun` for a closed `S₁⁻` lambda to pure `EvalVal` on `ValTree`. -/
theorem computesFun_of_evalVal_S1 {x : ℕ} {body : Expr}
    {γ₁ γ₀ : NormTy} {F : ValTree → ValTree}
    (hf : HasTypeS1 [] (.lam x body) (.arrow γ₁ γ₀))
    (hev : ∀ t : ValTree, t.HasType γ₁ → EvalVal body [(x, t)] (F t)) :
    ComputesFun (.lam x body) γ₁ γ₀ F := by
  intro H x₁ r₁ hr₁
  cases hf with
  | @lam _ _ _ _ _ _ hbody =>
    have hwt : Env.WellTyped H (Ctx.extend [] x γ₁) (Env.extend [(x₁, r₁)] x r₁) := by
      intro y τ hlu
      by_cases hyx : y = x
      · subst hyx
        simp only [Ctx.lookup_extend_self, Option.some.injEq] at hlu
        subst hlu; exact ⟨r₁, by simp, hr₁⟩
      · simp [Ctx.lookup_extend_ne _ hyx] at hlu
    obtain ⟨r₀, H', c, he_b, hty₀⟩ := EvalDP.totality_and_hasType_S1 hbody hwt
    have he_app : EvalDP (.app (.lam x body) (.var x₁)) [(x₁, r₁)] H r₀ H' (1 + 1 + c) :=
      .app (.var (by simp) hr₁.lt_len) he_b
    have hv_dp := EvalDP.toEvalVal_S1 hbody hwt he_b
    have hv_spec : EvalVal body (Env.unfold H (Env.extend [(x₁, r₁)] x r₁)) (F (H.unfold r₁)) :=
      (hev (H.unfold r₁) (Heap.hasType_unfold hr₁)).env_congr fun y hy ↦ by
        obtain ⟨σ, hσ⟩ := hasTypeErased_fv_mem hbody.toErased y hy
        by_cases hyx : y = x
        · subst hyx
          simp [Env.unfold, Env.extend_eq_cons, ValEnv.lookup]
        · simp [Ctx.lookup_extend_ne _ hyx] at hσ
    exact ⟨r₀, H', 1 + 1 + c, he_app, hty₀, EvalVal.det hv_dp hv_spec⟩

/-! ### Constructor Equations and Semantic API -/

/-- `ValEnv.lookup` on empty value environment. -/
@[simp] theorem ValEnv.lookup_nil (x : ℕ) : ValEnv.lookup [] x = none := rfl
/-- `ValEnv.lookup` on cons value environment. -/
@[simp] theorem ValEnv.lookup_cons (y : ℕ) (v : ValTree) (rest : ValEnv) (x : ℕ) :
    ValEnv.lookup ((y, v) :: rest) x = if x = y then some v else ValEnv.lookup rest x := rfl
/-- `ValEnv.lookup` after `ValEnv.extend`. -/
theorem ValEnv.lookup_extend (ρ : ValEnv) (x y : ℕ) (v : ValTree) :
    (ρ.extend x v).lookup y = if y = x then some v else ρ.lookup y := rfl
/-- Semantic equation for `ValEnv.extend`. -/
theorem ValEnv.extend_eq_cons (ρ : ValEnv) (x : ℕ) (v : ValTree) :
    ρ.extend x v = (x, v) :: ρ := rfl
/-- `Env.unfold` on empty environment. -/
@[simp] theorem Env.unfold_nil (H : Heap) : Env.unfold H [] = [] := rfl
/-- `Env.unfold` on cons environment. -/
@[simp] theorem Env.unfold_cons (H : Heap) (x r : ℕ) (rest : Env) :
    Env.unfold H ((x, r) :: rest) = (x, H.unfold r) :: Env.unfold H rest := rfl
/-- `Env.unfold` commutes with `Env.extend`. -/
@[simp] theorem Env.unfold_extend (H : Heap) (θ : Env) (x r : ℕ) :
    Env.unfold H (θ.extend x r) = (Env.unfold H θ).extend x (H.unfold r) := rfl
/-- `ValTree.tyOf` on `.unit`. -/
@[simp] theorem ValTree.tyOf_unit : ValTree.unit.tyOf = .unit := rfl
/-- `ValTree.tyOf` on `.inj`. -/
@[simp] theorem ValTree.tyOf_inj (b : Bool) (t₁ t₂ : NormTy) (c : ValTree) :
    (ValTree.inj b t₁ t₂ c).tyOf = .sum t₁ t₂ := rfl
/-- `ValTree.tyOf` on `.pair`. -/
@[simp] theorem ValTree.tyOf_pair (t₁ t₂ : NormTy) (l r : ValTree) :
    (ValTree.pair t₁ t₂ l r).tyOf = .prod t₁ t₂ := rfl
/-- `ValTree.tyOf` on `.constr`. -/
@[simp] theorem ValTree.tyOf_constr (P : PolyF) (c : ValTree) :
    (ValTree.constr P c).tyOf = .mu P := rfl

end Papers.arxiv_2205_10348
