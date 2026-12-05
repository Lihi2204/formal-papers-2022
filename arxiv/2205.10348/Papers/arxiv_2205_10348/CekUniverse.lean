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

public import Papers.arxiv_2205_10348.CekMachine

/-!
# Finite Ground-Type Universes and CEK Simulation of `EvalTD`

This module bounds the ground types reachable during an `S₁⁻`-CEK execution inside a finite
inhabited type universe `U : Finset NormTy` (`HasTypeS1In U`) and proves the exact simulation
`evalTD_to_cekRun` of top-down `EvalTD` derivations in at most `3 · cost_TD` steps
(`ms.tex:2106-2110`).

## Main definitions

- `HasTypeS1In`: `S₁⁻` typing derivations whose ground types all lie in a finite inhabited type
  universe `U : Finset NormTy`.
- `ValInU`, `CekState.InTable`: static invariant that every expression, variable, and value in a
  CEK state belongs to the finite tables `(exprs, vars, U)`.

## Main results

- `HasTypeS1.exists_type_universe`: every `S₁⁻` derivation has a finite inhabited ground-type
  universe `U` supporting `HasTypeS1In U`.
- `hasTypeS1In_liftPTyped`: R10 `fold` expansion stays inside the same type universe `U`.
- `evalTD_to_cekRun`: every `EvalTD` derivation is simulated by `cekRun` in `n ≤ 3 · c` steps,
  staying inside `CekState.InTable` at every intermediate step `t ≤ n`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Finite Inhabited Type Universe (`HasTypeS1In`) -/

mutual
  /-- Exposed finite set of ground sub-types of `t` (mirroring `tyFinset`). -/
  @[expose] def tyFinset : NormTy → Finset NormTy
    | .unit => {.unit}
    | .mu P => insert (.mu P) (polyFinset P (.mu P))
    | .sum t₁ t₂ => insert (.sum t₁ t₂) (tyFinset t₁ ∪ tyFinset t₂)
    | .prod t₁ t₂ => insert (.prod t₁ t₂) (tyFinset t₁ ∪ tyFinset t₂)

  /-- Exposed finite set of ground types produced by `P.applyNorm x` and its sub-functors. -/
  @[expose] def polyFinset : PolyF → NormTy → Finset NormTy
    | .id, x => {x}
    | .const c, _ => tyFinset c
    | .sum P₁ P₂, x => insert (.sum (P₁.applyNorm x) (P₂.applyNorm x))
        (polyFinset P₁ x ∪ polyFinset P₂ x)
    | .prod P₁ P₂, x => insert (.prod (P₁.applyNorm x) (P₂.applyNorm x))
        (polyFinset P₁ x ∪ polyFinset P₂ x)
end

/-- `t ∈ tyFinset t`. -/
theorem mem_tyFinset_self (t : NormTy) : t ∈ tyFinset t := by
  cases t <;> simp [tyFinset]

/-- `P.applyNorm x ∈ polyFinset P x`. -/
theorem applyNorm_mem_polyFinset (P : PolyF) (x : NormTy) :
    P.applyNorm x ∈ polyFinset P x := by
  cases P <;> simp [polyFinset, mem_tyFinset_self]

/-- `S₁⁻` typing derivation whose ground types all lie in a finite universe `U : Finset NormTy`,
and whose `fold_{μP, γ}` nodes have `tyFinset (.mu P) ⊆ U` and `polyFinset P γ ⊆ U`. -/
inductive HasTypeS1In (U : Finset NormTy) : Ctx NormTy → Expr → S1Ty → Prop
  | var {Γ x γ} :
      Γ.lookup x = some γ → γ.isInhabited = true → γ ∈ U →
      HasTypeS1In U Γ (.var x) (.ground γ)
  | lam {Γ x γ₁ γ₀ e} :
      γ₁.isInhabited = true → γ₁ ∈ U →
      HasTypeS1In U (Γ.extend x γ₁) e (.ground γ₀) →
      HasTypeS1In U Γ (.lam x e) (.arrow γ₁ γ₀)
  | app {Γ e₀ e₁ γ₁ γ₀} :
      HasTypeS1In U Γ e₀ (.arrow γ₁ γ₀) →
      HasTypeS1In U Γ e₁ (.ground γ₁) →
      HasTypeS1In U Γ (.app e₀ e₁) (.ground γ₀)
  | unit {Γ} :
      NormTy.unit ∈ U → HasTypeS1In U Γ .unit (.ground .unit)
  | pair {Γ e₁ e₂ γ₁ γ₂} :
      NormTy.prod γ₁ γ₂ ∈ U →
      HasTypeS1In U Γ e₁ (.ground γ₁) →
      HasTypeS1In U Γ e₂ (.ground γ₂) →
      HasTypeS1In U Γ (.pair e₁ e₂) (.ground (.prod γ₁ γ₂))
  | proj {Γ b e γ₁ γ₂} :
      γ₁ ∈ U → γ₂ ∈ U →
      HasTypeS1In U Γ e (.ground (.prod γ₁ γ₂)) →
      HasTypeS1In U Γ (.proj b e) (.ground (if b then γ₁ else γ₂))
  | inj {Γ b e γ₁ γ₂} :
      γ₁.isInhabited = true → γ₂.isInhabited = true →
      NormTy.sum γ₁ γ₂ ∈ U →
      HasTypeS1In U Γ e (.ground (if b then γ₁ else γ₂)) →
      HasTypeS1In U Γ (.inj b γ₁ γ₂ e) (.ground (.sum γ₁ γ₂))
  | case {Γ e₀ x₁ e₁ x₂ e₂ γ₁ γ₂ γ} :
      γ₁ ∈ U → γ₂ ∈ U →
      HasTypeS1In U Γ e₀ (.ground (.sum γ₁ γ₂)) →
      HasTypeS1In U (Γ.extend x₁ γ₁) e₁ (.ground γ) →
      HasTypeS1In U (Γ.extend x₂ γ₂) e₂ (.ground γ) →
      HasTypeS1In U Γ (.case e₀ x₁ e₁ x₂ e₂) (.ground γ)
  | constr {Γ P e} :
      (NormTy.mu P).isInhabited = true → NormTy.mu P ∈ U →
      HasTypeS1In U Γ e (.ground (P.applyNorm (.mu P))) →
      HasTypeS1In U Γ (.constr P e) (.ground (.mu P))
  | destr {Γ P e} :
      P.applyNorm (.mu P) ∈ U →
      HasTypeS1In U Γ e (.ground (.mu P)) →
      HasTypeS1In U Γ (.destr P e) (.ground (P.applyNorm (.mu P)))
  | fold {Γ P z e₀ e₁ γ} :
      (NormTy.mu P).isInhabited = true →
      tyFinset (.mu P) ⊆ U →
      polyFinset P γ ⊆ U →
      HasTypeS1In U Γ (.lam z e₀) (.arrow (P.applyNorm γ) γ) →
      HasTypeS1In U Γ e₁ (.ground (.mu P)) →
      HasTypeS1In U Γ (.fold P γ (.lam z e₀) e₁) (.ground γ)

/-- Monotonicity of `HasTypeS1In` in the ground-type universe `U`. -/
theorem HasTypeS1In.mono {U₁ U₂ : Finset NormTy} (hsub : U₁ ⊆ U₂)
    {Γ : Ctx NormTy} {e : Expr} {τ : S1Ty} (h : HasTypeS1In U₁ Γ e τ) :
    HasTypeS1In U₂ Γ e τ := by
  induction h with
  | var hlu hi hm => exact .var hlu hi (hsub hm)
  | lam hi hm _ ih => exact .lam hi (hsub hm) ih
  | app _ _ ih₀ ih₁ => exact .app ih₀ ih₁
  | unit hm => exact .unit (hsub hm)
  | pair hm _ _ ih₁ ih₂ => exact .pair (hsub hm) ih₁ ih₂
  | proj hm₁ hm₂ _ ih => exact .proj (hsub hm₁) (hsub hm₂) ih
  | inj h₁ h₂ hm _ ih => exact .inj h₁ h₂ (hsub hm) ih
  | case hm₁ hm₂ _ _ _ ih₀ ih₁ ih₂ => exact .case (hsub hm₁) (hsub hm₂) ih₀ ih₁ ih₂
  | constr hi hm _ ih => exact .constr hi (hsub hm) ih
  | destr hm _ ih => exact .destr (hsub hm) ih
  | fold hi hs₁ hs₂ _ _ ih₀ ih₁ =>
    exact .fold hi (Finset.Subset.trans hs₁ hsub) (Finset.Subset.trans hs₂ hsub) ih₀ ih₁

/-- Forgetting the universe bound yields a standard `HasTypeS1` derivation. -/
theorem HasTypeS1In.toS1 {U : Finset NormTy} {Γ : Ctx NormTy} {e : Expr} {τ : S1Ty}
    (h : HasTypeS1In U Γ e τ) : HasTypeS1 Γ e τ := by
  induction h with
  | var hlu hi _ => exact .var hlu hi
  | lam hi _ _ ih => exact .lam hi ih
  | app _ _ ih₀ ih₁ => exact .app ih₀ ih₁
  | unit _ => exact .unit
  | pair _ _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | proj _ _ _ ih => exact .proj ih
  | inj h₁ h₂ _ _ ih => exact .inj h₁ h₂ ih
  | case _ _ _ _ _ ih₀ ih₁ ih₂ => exact .case ih₀ ih₁ ih₂
  | constr hi _ _ ih => exact .constr hi ih
  | destr _ _ ih => exact .destr ih
  | fold hi _ _ _ _ ih₀ ih₁ => exact .fold hi ih₀ ih₁

/-- Context congruence for `HasTypeS1In`. -/
theorem HasTypeS1In.ctx_congr {U : Finset NormTy} {Γ₁ Γ₂ : Ctx NormTy} {e : Expr} {τ : S1Ty}
    (h : HasTypeS1In U Γ₁ e τ) (heq : ∀ x ∈ e.fv, Γ₁.lookup x = Γ₂.lookup x) :
    HasTypeS1In U Γ₂ e τ := by
  induction h generalizing Γ₂ with
  | var hlu hi hm =>
    rw [heq _ (by simp)] at hlu; exact .var hlu hi hm
  | @lam _ x _ _ _ hi hm _ ih =>
    refine .lam hi hm (ih fun y hy ↦ ?_)
    by_cases hxy : y = x
    · subst hxy; simp
    · rw [Ctx.lookup_extend_ne _ hxy, Ctx.lookup_extend_ne _ hxy]
      exact heq y (by simp [hxy, hy])
  | app _ _ ih₀ ih₁ =>
    exact .app (ih₀ fun x hx ↦ heq x (by simp [hx]))
      (ih₁ fun x hx ↦ heq x (by simp [hx]))
  | unit hm => exact .unit hm
  | pair hm _ _ ih₁ ih₂ =>
    exact .pair hm (ih₁ fun x hx ↦ heq x (by simp [hx]))
      (ih₂ fun x hx ↦ heq x (by simp [hx]))
  | proj hm₁ hm₂ _ ih =>
    exact .proj hm₁ hm₂ (ih fun x hx ↦ heq x (by simpa using hx))
  | inj h₁ h₂ hm _ ih =>
    exact .inj h₁ h₂ hm (ih fun x hx ↦ heq x (by simpa using hx))
  | @case _ _ x₁ _ x₂ _ _ _ _ hm₁ hm₂ _ _ _ ih₀ ih₁ ih₂ =>
    refine .case hm₁ hm₂ (ih₀ fun x hx ↦ heq x (by simp [hx])) (ih₁ fun x hx ↦ ?_)
      (ih₂ fun x hx ↦ ?_)
    · by_cases hxx : x = x₁
      · subst hxx; simp
      · rw [Ctx.lookup_extend_ne _ hxx, Ctx.lookup_extend_ne _ hxx]
        exact heq x (by simp [hxx, hx])
    · by_cases hxx : x = x₂
      · subst hxx; simp
      · rw [Ctx.lookup_extend_ne _ hxx, Ctx.lookup_extend_ne _ hxx]
        exact heq x (by simp [hxx, hx])
  | constr hi hm _ ih =>
    exact .constr hi hm (ih fun x hx ↦ heq x (by simpa using hx))
  | destr hm _ ih =>
    exact .destr hm (ih fun x hx ↦ heq x (by simpa using hx))
  | fold hi hs₁ hs₂ _ _ ih₀ ih₁ =>
    exact .fold hi hs₁ hs₂ (ih₀ fun x hx ↦ heq x (Finset.mem_union_left _ hx))
      (ih₁ fun x hx ↦ heq x (by simp [hx]))

/-- Every type in `tyFinset t` is inhabited when `t` is inhabited, and every type in
`polyFinset P x` is inhabited when `P.constsInhabited = true` and `x.isInhabited = true`. -/
theorem isInhabited_of_mem_subTypes :
    (∀ t : NormTy, t.isInhabited = true → ∀ s ∈ tyFinset t, s.isInhabited = true) ∧
    (∀ P : PolyF, P.constsInhabited = true → ∀ x : NormTy, x.isInhabited = true →
      ∀ s ∈ polyFinset P x, s.isInhabited = true) := by
  refine ⟨fun t ↦ ?_, fun P ↦ ?_⟩
  · refine @NormTy.rec
      (motive_1 := fun t ↦ t.isInhabited = true → ∀ s ∈ tyFinset t, s.isInhabited = true)
      (motive_2 := fun P ↦ P.constsInhabited = true → ∀ x : NormTy, x.isInhabited = true →
        ∀ s ∈ polyFinset P x, s.isInhabited = true)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
    · intro _ s hs; simp only [tyFinset, Finset.mem_singleton] at hs; subst hs; rfl
    · intro P ihP h s hs
      have hP := h; simp only [NormTy.isInhabited, Bool.and_eq_true] at hP
      simp only [tyFinset, Finset.mem_insert] at hs
      rcases hs with rfl | hs
      · exact h
      · exact ihP hP.2 (.mu P) h s hs
    · intro t₁ t₂ ih₁ ih₂ h s hs
      have ht := h; simp only [NormTy.isInhabited, Bool.and_eq_true] at ht
      simp only [tyFinset, Finset.mem_insert, Finset.mem_union] at hs
      rcases hs with rfl | h1 | h2
      · exact h
      · exact ih₁ ht.1 s h1
      · exact ih₂ ht.2 s h2
    · intro t₁ t₂ ih₁ ih₂ h s hs
      have ht := h; simp only [NormTy.isInhabited, Bool.and_eq_true] at ht
      simp only [tyFinset, Finset.mem_insert, Finset.mem_union] at hs
      rcases hs with rfl | h1 | h2
      · exact h
      · exact ih₁ ht.1 s h1
      · exact ih₂ ht.2 s h2
    · intro _ x hx s hs
      simp only [polyFinset, Finset.mem_singleton] at hs; subst hs; exact hx
    · intro t iht h x _ s hs
      exact iht h s (by simpa [polyFinset] using hs)
    · intro P₁ P₂ ih₁ ih₂ h x hx s hs
      simp only [PolyF.constsInhabited, Bool.and_eq_true] at h
      simp only [polyFinset, Finset.mem_insert, Finset.mem_union] at hs
      rcases hs with rfl | h1 | h2
      · simp [NormTy.isInhabited, PolyF.isInhabited_applyNorm h.1 hx,
          PolyF.isInhabited_applyNorm h.2 hx]
      · exact ih₁ h.1 x hx s h1
      · exact ih₂ h.2 x hx s h2
    · intro P₁ P₂ ih₁ ih₂ h x hx s hs
      simp only [PolyF.constsInhabited, Bool.and_eq_true] at h
      simp only [polyFinset, Finset.mem_insert, Finset.mem_union] at hs
      rcases hs with rfl | h1 | h2
      · simp [NormTy.isInhabited, PolyF.isInhabited_applyNorm h.1 hx,
          PolyF.isInhabited_applyNorm h.2 hx]
      · exact ih₁ h.1 x hx s h1
      · exact ih₂ h.2 x hx s h2
  · refine @PolyF.rec
      (motive_1 := fun t ↦ t.isInhabited = true → ∀ s ∈ tyFinset t, s.isInhabited = true)
      (motive_2 := fun P ↦ P.constsInhabited = true → ∀ x : NormTy, x.isInhabited = true →
        ∀ s ∈ polyFinset P x, s.isInhabited = true)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ P
    · intro _ s hs; simp only [tyFinset, Finset.mem_singleton] at hs; subst hs; rfl
    · intro P ihP h s hs
      have hP := h; simp only [NormTy.isInhabited, Bool.and_eq_true] at hP
      simp only [tyFinset, Finset.mem_insert] at hs
      rcases hs with rfl | hs
      · exact h
      · exact ihP hP.2 (.mu P) h s hs
    · intro t₁ t₂ ih₁ ih₂ h s hs
      have ht := h; simp only [NormTy.isInhabited, Bool.and_eq_true] at ht
      simp only [tyFinset, Finset.mem_insert, Finset.mem_union] at hs
      rcases hs with rfl | h1 | h2
      · exact h
      · exact ih₁ ht.1 s h1
      · exact ih₂ ht.2 s h2
    · intro t₁ t₂ ih₁ ih₂ h s hs
      have ht := h; simp only [NormTy.isInhabited, Bool.and_eq_true] at ht
      simp only [tyFinset, Finset.mem_insert, Finset.mem_union] at hs
      rcases hs with rfl | h1 | h2
      · exact h
      · exact ih₁ ht.1 s h1
      · exact ih₂ ht.2 s h2
    · intro _ x hx s hs
      simp only [polyFinset, Finset.mem_singleton] at hs; subst hs; exact hx
    · intro t iht h x _ s hs
      exact iht h s (by simpa [polyFinset] using hs)
    · intro P₁ P₂ ih₁ ih₂ h x hx s hs
      simp only [PolyF.constsInhabited, Bool.and_eq_true] at h
      simp only [polyFinset, Finset.mem_insert, Finset.mem_union] at hs
      rcases hs with rfl | h1 | h2
      · simp [NormTy.isInhabited, PolyF.isInhabited_applyNorm h.1 hx,
          PolyF.isInhabited_applyNorm h.2 hx]
      · exact ih₁ h.1 x hx s h1
      · exact ih₂ h.2 x hx s h2
    · intro P₁ P₂ ih₁ ih₂ h x hx s hs
      simp only [PolyF.constsInhabited, Bool.and_eq_true] at h
      simp only [polyFinset, Finset.mem_insert, Finset.mem_union] at hs
      rcases hs with rfl | h1 | h2
      · simp [NormTy.isInhabited, PolyF.isInhabited_applyNorm h.1 hx,
          PolyF.isInhabited_applyNorm h.2 hx]
      · exact ih₁ h.1 x hx s h1
      · exact ih₂ h.2 x hx s h2

/-- Every `HasTypeS1` derivation admits a finite inhabited ground-type universe `U`. -/
theorem HasTypeS1.exists_type_universe {Γ : Ctx NormTy} {e : Expr} {τ : S1Ty}
    (ht : HasTypeS1 Γ e τ) :
    ∃ U : Finset NormTy, (∀ t ∈ U, t.isInhabited = true) ∧ HasTypeS1In U Γ e τ := by
  induction ht with
  | @var _ _ γ hlu hi =>
    exact ⟨{γ}, fun t ht ↦ by simp only [Finset.mem_singleton] at ht; subst ht; exact hi,
      .var hlu hi (Finset.mem_singleton_self _)⟩
  | @lam _ _ γ₁ _ _ hi _ ih =>
    obtain ⟨U, hU, hder⟩ := ih
    refine ⟨insert γ₁ U, fun t ht ↦ ?_, .lam hi (Finset.mem_insert_self _ _)
      (hder.mono (Finset.subset_insert _ _))⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hi
    · exact hU t ht
  | app _ _ ih₀ ih₁ =>
    obtain ⟨U₀, hU₀, hd₀⟩ := ih₀
    obtain ⟨U₁, hU₁, hd₁⟩ := ih₁
    exact ⟨U₀ ∪ U₁, fun t ht ↦ (Finset.mem_union.mp ht).elim (hU₀ t) (hU₁ t),
      .app (hd₀.mono Finset.subset_union_left) (hd₁.mono Finset.subset_union_right)⟩
  | unit =>
    exact ⟨{.unit}, fun t ht ↦ by simp only [Finset.mem_singleton] at ht; subst ht; rfl,
      .unit (Finset.mem_singleton_self _)⟩
  | @pair _ _ _ γ₁ γ₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨U₁, hU₁, hd₁⟩ := ih₁
    obtain ⟨U₂, hU₂, hd₂⟩ := ih₂
    have hi : (NormTy.prod γ₁ γ₂).isInhabited = true := by
      simp [NormTy.isInhabited, h₁.inhabited, h₂.inhabited]
    refine ⟨insert (.prod γ₁ γ₂) (U₁ ∪ U₂), fun t ht ↦ ?_,
      .pair (Finset.mem_insert_self _ _)
        (hd₁.mono (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _)))
        (hd₂.mono (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _)))⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hi
    · exact (Finset.mem_union.mp ht).elim (hU₁ t) (hU₂ t)
  | @proj _ _ _ γ₁ γ₂ he ih =>
    obtain ⟨U, hU, hd⟩ := ih
    have hi := he.inhabited; simp only [NormTy.isInhabited, Bool.and_eq_true] at hi
    refine ⟨insert γ₁ (insert γ₂ U), fun t ht ↦ ?_,
      .proj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (hd.mono (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)))⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hi.1
    · rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hi.2
      · exact hU t ht
  | @inj _ _ _ γ₁ γ₂ h₁ h₂ _ ih =>
    obtain ⟨U, hU, hd⟩ := ih
    have hi : (NormTy.sum γ₁ γ₂).isInhabited = true := by simp [NormTy.isInhabited, h₁, h₂]
    refine ⟨insert (.sum γ₁ γ₂) U, fun t ht ↦ ?_,
      .inj h₁ h₂ (Finset.mem_insert_self _ _) (hd.mono (Finset.subset_insert _ _))⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hi
    · exact hU t ht
  | @case _ _ _ _ _ _ γ₁ γ₂ _ h₀ _ _ ih₀ ih₁ ih₂ =>
    obtain ⟨U₀, hU₀, hd₀⟩ := ih₀
    obtain ⟨U₁, hU₁, hd₁⟩ := ih₁
    obtain ⟨U₂, hU₂, hd₂⟩ := ih₂
    have hi := h₀.inhabited; simp only [NormTy.isInhabited, Bool.and_eq_true] at hi
    let U := insert γ₁ (insert γ₂ (U₀ ∪ U₁ ∪ U₂))
    have hU : ∀ t ∈ U, t.isInhabited = true := by
      intro t ht
      simp only [U, Finset.mem_insert, Finset.mem_union] at ht
      rcases ht with rfl | rfl | (h | h) | h
      · exact hi.1
      · exact hi.2
      · exact hU₀ t h
      · exact hU₁ t h
      · exact hU₂ t h
    refine ⟨U, hU, .case (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (hd₀.mono fun x hx ↦ by simp [U, hx])
      (hd₁.mono fun x hx ↦ by simp [U, hx])
      (hd₂.mono fun x hx ↦ by simp [U, hx])⟩
  | @constr _ P _ hi _ ih =>
    obtain ⟨U, hU, hd⟩ := ih
    refine ⟨insert (.mu P) U, fun t ht ↦ ?_,
      .constr hi (Finset.mem_insert_self _ _) (hd.mono (Finset.subset_insert _ _))⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hi
    · exact hU t ht
  | @destr _ P _ he ih =>
    obtain ⟨U, hU, hd⟩ := ih
    have hi := he.inhabited
    have hPc : P.constsInhabited = true := by
      simp only [NormTy.isInhabited, Bool.and_eq_true] at hi; exact hi.2
    have hi' := PolyF.isInhabited_applyNorm hPc hi
    refine ⟨insert (P.applyNorm (.mu P)) U, fun t ht ↦ ?_,
      .destr (Finset.mem_insert_self _ _) (hd.mono (Finset.subset_insert _ _))⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hi'
    · exact hU t ht
  | @fold _ P _ _ _ γ hi hstep _ ih₀ ih₁ =>
    obtain ⟨U₀, hU₀, hd₀⟩ := ih₀
    obtain ⟨U₁, hU₁, hd₁⟩ := ih₁
    have hPc : P.constsInhabited = true := by
      simp only [NormTy.isInhabited, Bool.and_eq_true] at hi; exact hi.2
    have hγi : γ.isInhabited = true := hstep.inhabited.2
    let U := U₀ ∪ U₁ ∪ tyFinset (.mu P) ∪ polyFinset P γ
    have hU : ∀ t ∈ U, t.isInhabited = true := by
      intro t ht
      simp only [U, Finset.mem_union] at ht
      rcases ht with ((h | h) | h) | h
      · exact hU₀ t h
      · exact hU₁ t h
      · exact isInhabited_of_mem_subTypes.1 (.mu P) hi t h
      · exact isInhabited_of_mem_subTypes.2 P hPc γ hγi t h
    refine ⟨U, hU, .fold hi (fun x hx ↦ by simp [U, hx]) (fun x hx ↦ by simp [U, hx])
      (hd₀.mono fun x hx ↦ by simp [U, hx]) (hd₁.mono fun x hx ↦ by simp [U, hx])⟩

/-- `liftPTyped F Q γ (.lam z e₀) base` stays inside the same type universe `U` whenever
`polyFinset (μQ) ⊆ U`, `polyFinset γ ⊆ U`, `(μQ).subTypes ⊆ U`, and
`polyFinset Q γ ⊆ U`. -/
theorem hasTypeS1In_liftPTyped : ∀ (F : PolyF) {U : Finset NormTy} {Q : PolyF}
    {Γ : Ctx NormTy} {z : ℕ} {e₀ : Expr} {γ : NormTy} {base : ℕ},
    F.constsInhabited = true →
    (NormTy.mu Q).isInhabited = true →
    tyFinset (.mu Q) ⊆ U →
    polyFinset Q γ ⊆ U →
    polyFinset F (.mu Q) ⊆ U →
    polyFinset F γ ⊆ U →
    HasTypeS1In U Γ (.lam z e₀) (.arrow (Q.applyNorm γ) γ) →
    (Expr.lam z e₀).varBound ≤ base →
    HasTypeS1In U Γ (liftPTyped F Q γ (.lam z e₀) base)
      (.arrow (F.applyNorm (.mu Q)) (F.applyNorm γ))
  | .id, U, Q, Γ, z, e₀, γ, base, _, hQ, hQsub, hQunf, _, _, hstep, hbase => by
    dsimp only [liftPTyped_id, PolyF.applyNorm_id]
    have hQmem : NormTy.mu Q ∈ U := hQsub (mem_tyFinset_self _)
    refine .lam hQ hQmem (.fold hQ hQsub hQunf ?_ (.var (by simp) hQ hQmem))
    exact hstep.ctx_congr fun x hx ↦ by
      have hlt : x < base := lt_of_lt_of_le (Expr.lt_varBound_of_mem_fv hx) hbase
      simp [Nat.ne_of_lt hlt]
  | .const c, U, _, _, _, _, _, _, hF, _, _, _, hFsub, _, _, _ => by
    dsimp only [liftPTyped_const, PolyF.applyNorm_const]
    have hc : c ∈ U := hFsub (by simp [polyFinset, mem_tyFinset_self])
    exact .lam hF hc (.var (by simp) hF hc)
  | .prod P₁ P₂, U, Q, Γ, z, e₀, γ, base, hF, hQ, hQsub, hQunf, hFsub, hFunf, hstep, hbase => by
    dsimp only [liftPTyped_prod, PolyF.applyNorm_prod]
    simp only [PolyF.constsInhabited, Bool.and_eq_true] at hF
    have hdom₁ := PolyF.isInhabited_applyNorm hF.1 hQ
    have hdom₂ := PolyF.isInhabited_applyNorm hF.2 hQ
    have hdom : (NormTy.prod (P₁.applyNorm (.mu Q)) (P₂.applyNorm (.mu Q))).isInhabited = true := by
      simp [NormTy.isInhabited, hdom₁, hdom₂]
    have hdm : NormTy.prod (P₁.applyNorm (.mu Q)) (P₂.applyNorm (.mu Q)) ∈ U :=
      hFsub (by simp [polyFinset])
    have hcm : NormTy.prod (P₁.applyNorm γ) (P₂.applyNorm γ) ∈ U :=
      hFunf (by simp [polyFinset])
    have hP1s : polyFinset P₁ (.mu Q) ⊆ U :=
      fun x hx ↦ hFsub (by simp [polyFinset, hx])
    have hP2s : polyFinset P₂ (.mu Q) ⊆ U :=
      fun x hx ↦ hFsub (by simp [polyFinset, hx])
    have hP1u : polyFinset P₁ γ ⊆ U :=
      fun x hx ↦ hFunf (by simp [polyFinset, hx])
    have hP2u : polyFinset P₂ γ ⊆ U :=
      fun x hx ↦ hFunf (by simp [polyFinset, hx])
    refine .lam hdom hdm ?_
    have hstep' : HasTypeS1In U
        (Γ.extend base (.prod (P₁.applyNorm (.mu Q)) (P₂.applyNorm (.mu Q))))
        (.lam z e₀) (.arrow (Q.applyNorm γ) γ) :=
      hstep.ctx_congr fun x hx ↦ by
        have hlt : x < base := lt_of_lt_of_le (Expr.lt_varBound_of_mem_fv hx) hbase
        simp [Nat.ne_of_lt hlt]
    have hg₁ := hasTypeS1In_liftPTyped P₁ (base := base + 1)
      hF.1 hQ hQsub hQunf hP1s hP1u hstep' (by omega)
    have hg₂ := hasTypeS1In_liftPTyped P₂ (base := base + 1 + P₁.binderSpan)
      hF.2 hQ hQsub hQunf hP2s hP2u hstep' (by omega)
    have hd1m : P₁.applyNorm (.mu Q) ∈ U := hP1s (applyNorm_mem_polyFinset P₁ _)
    have hd2m : P₂.applyNorm (.mu Q) ∈ U := hP2s (applyNorm_mem_polyFinset P₂ _)
    exact .pair hcm (.app hg₁ (.proj (b := true) hd1m hd2m (.var (by simp) hdom hdm)))
      (.app hg₂ (.proj (b := false) hd1m hd2m (.var (by simp) hdom hdm)))
  | .sum P₁ P₂, U, Q, Γ, z, e₀, γ, base, hF, hQ, hQsub, hQunf, hFsub, hFunf, hstep, hbase => by
    dsimp only [liftPTyped_sum, PolyF.applyNorm_sum]
    simp only [PolyF.constsInhabited, Bool.and_eq_true] at hF
    have hγ : γ.isInhabited = true := hstep.toS1.inhabited.2
    have hdom₁ := PolyF.isInhabited_applyNorm hF.1 hQ
    have hdom₂ := PolyF.isInhabited_applyNorm hF.2 hQ
    have hcod₁ := PolyF.isInhabited_applyNorm hF.1 hγ
    have hcod₂ := PolyF.isInhabited_applyNorm hF.2 hγ
    have hdom : (NormTy.sum (P₁.applyNorm (.mu Q)) (P₂.applyNorm (.mu Q))).isInhabited = true := by
      simp [NormTy.isInhabited, hdom₁, hdom₂]
    have hdm : NormTy.sum (P₁.applyNorm (.mu Q)) (P₂.applyNorm (.mu Q)) ∈ U :=
      hFsub (by simp [polyFinset])
    have hcm : NormTy.sum (P₁.applyNorm γ) (P₂.applyNorm γ) ∈ U :=
      hFunf (by simp [polyFinset])
    have hP1s : polyFinset P₁ (.mu Q) ⊆ U :=
      fun x hx ↦ hFsub (by simp [polyFinset, hx])
    have hP2s : polyFinset P₂ (.mu Q) ⊆ U :=
      fun x hx ↦ hFsub (by simp [polyFinset, hx])
    have hP1u : polyFinset P₁ γ ⊆ U :=
      fun x hx ↦ hFunf (by simp [polyFinset, hx])
    have hP2u : polyFinset P₂ γ ⊆ U :=
      fun x hx ↦ hFunf (by simp [polyFinset, hx])
    have hd1m : P₁.applyNorm (.mu Q) ∈ U := hP1s (applyNorm_mem_polyFinset P₁ _)
    have hd2m : P₂.applyNorm (.mu Q) ∈ U := hP2s (applyNorm_mem_polyFinset P₂ _)
    refine .lam hdom hdm (.case hd1m hd2m (.var (by simp) hdom hdm) ?_ ?_)
    · let sDom := NormTy.sum (P₁.applyNorm (.mu Q)) (P₂.applyNorm (.mu Q))
      have hstep₁ : HasTypeS1In U ((Γ.extend base sDom).extend (base + 1) (P₁.applyNorm (.mu Q)))
          (.lam z e₀) (.arrow (Q.applyNorm γ) γ) :=
        hstep.ctx_congr fun x hx ↦ by
          have hlt : x < base := lt_of_lt_of_le (Expr.lt_varBound_of_mem_fv hx) hbase
          simp [Nat.ne_of_lt hlt, show x ≠ base + 1 by omega]
      have hg₁ := hasTypeS1In_liftPTyped P₁ (base := base + 3)
        hF.1 hQ hQsub hQunf hP1s hP1u hstep₁ (by omega)
      exact .inj (b := true) hcod₁ hcod₂ hcm (.app hg₁ (.var (by simp) hdom₁ hd1m))
    · let sDom := NormTy.sum (P₁.applyNorm (.mu Q)) (P₂.applyNorm (.mu Q))
      have hstep₂ : HasTypeS1In U ((Γ.extend base sDom).extend (base + 2) (P₂.applyNorm (.mu Q)))
          (.lam z e₀) (.arrow (Q.applyNorm γ) γ) :=
        hstep.ctx_congr fun x hx ↦ by
          have hlt : x < base := lt_of_lt_of_le (Expr.lt_varBound_of_mem_fv hx) hbase
          simp [Nat.ne_of_lt hlt, show x ≠ base + 2 by omega]
      have hg₂ := hasTypeS1In_liftPTyped P₂ (base := base + 3 + P₁.binderSpan)
        hF.2 hQ hQsub hQunf hP2s hP2u hstep₂ (by omega)
      exact .inj (b := false) hcod₁ hcod₂ hcm (.app hg₂ (.var (by simp) hdom₂ hd2m))

/-! ### `InTable` Invariant and Exact `EvalTD` → `cekRun` Simulation -/

private theorem cekRun_one (s : CekState) : cekRun 1 s = cekStepTotal s := rfl

/-- A `ValTree` is well-typed with its top-level type in `U`. -/
@[expose] def ValInU (U : Finset NormTy) (v : ValTree) : Prop :=
  v.HasType v.tyOf ∧ v.tyOf ∈ U

/-- Every expression, variable, and value in a `CekState` belongs to `(exprs, vars, U)`. -/
@[expose] def CekState.InTable (exprs : List Expr) (vars : List ℕ) (U : Finset NormTy)
    (s : CekState) : Prop :=
  (match s.ctrl with
   | .expr e => e ∈ exprs
   | .val v => ValInU U v) ∧
  (∀ p ∈ s.env, p.1 ∈ vars ∧ ValInU U p.2) ∧
  (∀ fr ∈ s.kont, match fr with
   | .exprFrame e => e ∈ exprs
   | .pair₂ v => ValInU U v
   | .popEnv => True)

/-- **CEK Simulation of Top-Down `S₁⁻` Evaluation (`ms.tex:2106-2110`)**:
every `EvalTD e θ H r H' c` derivation of a well-typed `S₁⁻` expression is simulated by `cekRun`
in `n ≤ 3 · c` steps, preserving the exact unfolded result `H'.unfold r`, restoring the stack
`(θ.unfold H, kont)`, and staying inside `CekState.InTable exprs vars U` at every step `t ≤ n`. -/
theorem evalTD_to_cekRun {exprs : List Expr} {vars : List ℕ} {U : Finset NormTy}
    (hcl : ExprTableClosed exprs)
    (hvars : ∀ e ∈ exprs, ∀ x ∈ exprVars e, x ∈ vars)
    {e : Expr} {θ : Env} {H H' : Heap} {r c : ℕ}
    (he : EvalTD e θ H r H' c) :
    ∀ {Γ : Ctx NormTy} {γ : NormTy} {kont : List CekFrame},
      HasTypeS1In U Γ e (.ground γ) →
      Env.WellTyped H Γ θ →
      (∀ p ∈ θ, p.2 < H.len) →
      e ∈ exprs →
      (∀ p ∈ θ.unfold H, p.1 ∈ vars ∧ ValInU U p.2) →
      (∀ fr ∈ kont, match fr with
        | .exprFrame e' => e' ∈ exprs
        | .pair₂ v => ValInU U v
        | .popEnv => True) →
      ∃ n ≤ 3 * c,
        cekRun n ⟨.expr e, θ.unfold H, kont⟩ = ⟨.val (H'.unfold r), θ.unfold H, kont⟩ ∧
        H'.HasType r γ ∧ γ ∈ U ∧
        ∀ t ≤ n, (cekRun t ⟨.expr e, θ.unfold H, kont⟩).InTable exprs vars U := by
  induction he with
  | @var x θ H r hlu hlt =>
    intro Γ γ kont ht hwt _ hem hρ hk
    cases ht with
    | var hΓ _ hγU =>
      obtain ⟨r', hlu', hty⟩ := hwt x γ hΓ
      rw [hlu, Option.some.injEq] at hlu'; subst hlu'
      have hstep : cekStepTotal ⟨.expr (.var x), θ.unfold H, kont⟩ =
          ⟨.val (H.unfold r), θ.unfold H, kont⟩ := by
        simp [cekStepTotal_eq_getD, Env.lookup_unfold, hlu]
      refine ⟨1, by omega, by simp [cekRun_succ, hstep], hty, hγU, fun t ht' ↦ ?_⟩
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · exact ⟨hem, hρ, hk⟩
      · have ht1 : t = 1 := by omega
        subst ht1
        simp only [cekRun_succ, cekRun_zero, hstep]
        have hvu : ValInU U (H.unfold r) := by
          have hunf_ty := Heap.hasType_unfold hty
          exact ⟨ValTree.hasType_tyOf hunf_ty,
            by rw [ValTree.tyOf_eq_of_hasType hunf_ty]; exact hγU⟩
        exact ⟨hvu, hρ, hk⟩
  | @app z body e₁ θ H r₁ H₁ c₁ r H₂ c₂ he₁ he₂ ih₁ ih₂ =>
    intro Γ γ kont ht hwt hθlt hem hρ hk
    cases ht with
    | @app _ _ _ γ₁ _ hlam h₁ =>
      cases hlam with
      | lam _ hγ₁U hbody =>
        have hsub := hcl.1 z body e₁ hem
        have hz_vars : z ∈ vars := hvars _ hem z (by simp)
        have hk1 : ∀ fr ∈ CekFrame.exprFrame (.app (.lam z body) e₁) :: kont,
            match fr with
          | .exprFrame e' => e' ∈ exprs | .pair₂ v => ValInU U v | .popEnv => True := by
          intro fr hfr; rcases List.mem_cons.mp hfr with rfl | hfr
          · exact hem
          · exact hk fr hfr
        obtain ⟨n₁, hn₁, hrun₁, hr₁_ty, hγ₁U', hinv₁⟩ :=
          ih₁ h₁ hwt hθlt hsub.2 hρ hk1
        have hθlt₁ : ∀ p ∈ θ.extend z r₁, p.2 < H₁.len := by
          intro p hp; rcases List.mem_cons.mp hp with rfl | hp
          · exact hr₁_ty.lt_len
          · exact Nat.lt_of_lt_of_le (hθlt p hp) he₁.prefix_le.len_le
        have hunf_eq₁ : θ.unfold H₁ = θ.unfold H := Env.unfold_prefix_eq he₁.prefix_le hθlt
        have hr₁_vu : ValInU U (H₁.unfold r₁) := by
          have hu := Heap.hasType_unfold hr₁_ty
          exact ⟨ValTree.hasType_tyOf hu, by rw [ValTree.tyOf_eq_of_hasType hu]; exact hγ₁U⟩
        have hρ₁ : ∀ p ∈ (θ.extend z r₁).unfold H₁, p.1 ∈ vars ∧ ValInU U p.2 := by
          intro p hp
          simp only [Env.extend_eq_cons, Env.unfold_cons,
            List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨hz_vars, hr₁_vu⟩
          · exact hρ p (by rw [← hunf_eq₁]; exact hp)
        have hk2 : ∀ fr ∈ CekFrame.popEnv :: kont,
            match fr with
          | .exprFrame e' => e' ∈ exprs | .pair₂ v => ValInU U v | .popEnv => True := by
          intro fr hfr; rcases List.mem_cons.mp hfr with rfl | hfr
          · trivial
          · exact hk fr hfr
        obtain ⟨n₂, hn₂, hrun₂, hr_ty, hγU, hinv₂⟩ :=
          ih₂ hbody ((hwt.mono he₁.prefix_le).extend z hr₁_ty) hθlt₁ hsub.1 hρ₁ hk2
        have hst_a : cekStepTotal ⟨.expr (.app (.lam z body) e₁), θ.unfold H, kont⟩ =
            ⟨.expr e₁, θ.unfold H, .exprFrame (.app (.lam z body) e₁) :: kont⟩ := rfl
        have hext_eq : (θ.extend z r₁).unfold H₁ = (θ.unfold H).extend z (H₁.unfold r₁) := by
          simp only [Env.extend_eq_cons, Env.unfold_cons,
            ValEnv.extend_eq_cons]
          exact congrArg _ hunf_eq₁
        have hst_b : cekStepTotal ⟨.val (H₁.unfold r₁), θ.unfold H,
              .exprFrame (.app (.lam z body) e₁) :: kont⟩ =
            ⟨.expr body, (θ.extend z r₁).unfold H₁, .popEnv :: kont⟩ := by
          rw [hext_eq]; rfl
        have hst_c : cekStepTotal ⟨.val (H₂.unfold r), (θ.extend z r₁).unfold H₁,
              .popEnv :: kont⟩ = ⟨.val (H₂.unfold r), θ.unfold H, kont⟩ := by
          rw [hext_eq]; rfl
        refine ⟨1 + n₁ + 1 + n₂ + 1, by omega, ?_, hr_ty, hγU, fun t ht' ↦ ?_⟩
        · rw [cekRun_add, cekRun_add, cekRun_add, cekRun_add]
          simp only [cekRun_succ, cekRun_zero, hst_a, hrun₁, hst_b, hrun₂, hst_c]
        · by_cases h0 : t = 0
          · subst h0; exact ⟨hem, hρ, hk⟩
          · by_cases hle1 : t ≤ 1 + n₁
            · have : t = 1 + (t - 1) := by omega
              rw [this, cekRun_add, cekRun_succ, cekRun_zero, hst_a]
              exact hinv₁ (t - 1) (by omega)
            · by_cases hle2 : t ≤ 1 + n₁ + 1 + n₂
              · have : t = (1 + n₁ + 1) + (t - (1 + n₁ + 1)) := by omega
                rw [this]
                simp only [cekRun_add, cekRun_one, hst_a, hrun₁, hst_b]
                exact hinv₂ (t - (1 + n₁ + 1)) (by omega)
              · have : t = 1 + n₁ + 1 + n₂ + 1 := by omega
                rw [this, cekRun_add, cekRun_add, cekRun_add, cekRun_add]
                simp only [cekRun_succ, cekRun_zero, hst_a, hrun₁, hst_b, hrun₂, hst_c]
                have hvu : ValInU U (H₂.unfold r) := by
                  have hu := Heap.hasType_unfold hr_ty
                  exact ⟨ValTree.hasType_tyOf hu, by rw [ValTree.tyOf_eq_of_hasType hu]; exact hγU⟩
                exact ⟨hvu, hρ, hk⟩
  | @unit θ H =>
    intro Γ γ kont ht _ _ hem hρ hk
    cases ht with
    | unit huU =>
      have hlt := H.lt_len_push .unit (children_unit_lt' H)
      have hty : (H.push .unit (children_unit_lt' H)).HasType H.len .unit := by
        rw [Heap.hasType_eq hlt, Heap.getElem_push_self]
      have hunf : (H.push .unit (children_unit_lt' H)).unfold H.len = .unit := by
        rw [Heap.unfold_eq hlt, Heap.getElem_push_self]
      have hst : cekStepTotal ⟨.expr .unit, θ.unfold H, kont⟩ = ⟨.val .unit, θ.unfold H, kont⟩ :=
        rfl
      refine ⟨1, by omega, by simp [cekRun_succ, hst, hunf], hty, huU, fun t ht' ↦ ?_⟩
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · exact ⟨hem, hρ, hk⟩
      · have : t = 1 := by omega
        subst this
        exact ⟨⟨ValTree.HasType.unit, huU⟩, hρ, hk⟩
  | @pair e₁ e₂ θ H r₁ H₁ c₁ r₂ H₂ c₂ he₁ he₂ hlt₁ hlt₂ ih₁ ih₂ =>
    intro Γ γ kont ht hwt hθlt hem hρ hk
    cases ht with
    | @pair _ _ _ γ₁ γ₂ hpU h₁ h₂ =>
      have hsub := hcl.2.1 e₁ e₂ hem
      have hk1 : ∀ fr ∈ CekFrame.exprFrame (.pair e₁ e₂) :: kont,
          match fr with
          | .exprFrame e' => e' ∈ exprs | .pair₂ v => ValInU U v | .popEnv => True := by
        intro fr hfr; rcases List.mem_cons.mp hfr with rfl | hfr
        · exact hem
        · exact hk fr hfr
      obtain ⟨n₁, hn₁, hrun₁, hr₁_ty, hγ₁U, hinv₁⟩ := ih₁ h₁ hwt hθlt hsub.1 hρ hk1
      have hθlt₁ : ∀ p ∈ θ, p.2 < H₁.len := fun p hp ↦
        Nat.lt_of_lt_of_le (hθlt p hp) he₁.prefix_le.len_le
      have hunf_eq₁ : θ.unfold H₁ = θ.unfold H := Env.unfold_prefix_eq he₁.prefix_le hθlt
      have hr₁_vu : ValInU U (H₁.unfold r₁) := by
        have hu := Heap.hasType_unfold hr₁_ty
        exact ⟨ValTree.hasType_tyOf hu, by rw [ValTree.tyOf_eq_of_hasType hu]; exact hγ₁U⟩
      have hk2 : ∀ fr ∈ CekFrame.pair₂ (H₁.unfold r₁) :: kont,
          match fr with
          | .exprFrame e' => e' ∈ exprs | .pair₂ v => ValInU U v | .popEnv => True := by
        intro fr hfr; rcases List.mem_cons.mp hfr with rfl | hfr
        · exact hr₁_vu
        · exact hk fr hfr
      obtain ⟨n₂, hn₂, hrun₂, hr₂_ty, _, hinv₂⟩ :=
        ih₂ h₂ (hwt.mono he₁.prefix_le) hθlt₁ hsub.2 (by rw [hunf_eq₁]; exact hρ) hk2
      rw [hunf_eq₁] at hrun₂ hinv₂
      have hr₁_ty' := hr₁_ty.mono he₂.prefix_le
      have hnt₁ : H₂.nodeTy r₁ = γ₁ := H₂.nodeTy_eq_of_hasType hr₁_ty'
      have hnt₂ : H₂.nodeTy r₂ = γ₂ := H₂.nodeTy_eq_of_hasType hr₂_ty
      have hltp := H₂.lt_len_push (.pair (H₂.nodeTy r₁) (H₂.nodeTy r₂) r₁ r₂)
        (children_pair_lt hlt₁ hlt₂)
      have hpp := H₂.prefix_push (.pair (H₂.nodeTy r₁) (H₂.nodeTy r₂) r₁ r₂)
        (children_pair_lt hlt₁ hlt₂)
      have hp_ty : (H₂.push (.pair (H₂.nodeTy r₁) (H₂.nodeTy r₂) r₁ r₂)
          (children_pair_lt hlt₁ hlt₂)).HasType H₂.len (.prod γ₁ γ₂) := by
        rw [Heap.hasType_eq hltp, Heap.getElem_push_self]
        exact ⟨by simp [hnt₁, hnt₂], by convert hr₁_ty'.mono hpp using 1,
          by convert hr₂_ty.mono hpp using 1⟩
      have hp_unf : (H₂.push (.pair (H₂.nodeTy r₁) (H₂.nodeTy r₂) r₁ r₂)
          (children_pair_lt hlt₁ hlt₂)).unfold H₂.len =
          .pair (H₁.unfold r₁).tyOf (H₂.unfold r₂).tyOf (H₁.unfold r₁) (H₂.unfold r₂) := by
        rw [Heap.unfold_eq hltp, Heap.getElem_push_self]
        dsimp only
        rw [H₂.unfold_prefix_eq hpp hlt₁, H₁.unfold_prefix_eq he₂.prefix_le hr₁_ty.lt_len,
          H₂.unfold_prefix_eq hpp hlt₂, H₂.unfold_tyOf hlt₂,
          ← H₁.unfold_prefix_eq he₂.prefix_le hr₁_ty.lt_len, H₂.unfold_tyOf hlt₁]
      have hst_a : cekStepTotal ⟨.expr (.pair e₁ e₂), θ.unfold H, kont⟩ =
          ⟨.expr e₁, θ.unfold H, .exprFrame (.pair e₁ e₂) :: kont⟩ := rfl
      have hst_b : cekStepTotal ⟨.val (H₁.unfold r₁), θ.unfold H,
            .exprFrame (.pair e₁ e₂) :: kont⟩ =
          ⟨.expr e₂, θ.unfold H, .pair₂ (H₁.unfold r₁) :: kont⟩ := rfl
      have hst_c : cekStepTotal ⟨.val (H₂.unfold r₂), θ.unfold H,
            .pair₂ (H₁.unfold r₁) :: kont⟩ =
          ⟨.val (.pair (H₁.unfold r₁).tyOf (H₂.unfold r₂).tyOf (H₁.unfold r₁) (H₂.unfold r₂)),
            θ.unfold H, kont⟩ := rfl
      refine ⟨1 + n₁ + 1 + n₂ + 1, by omega, ?_, hp_ty, hpU, fun t ht' ↦ ?_⟩
      · rw [cekRun_add, cekRun_add, cekRun_add, cekRun_add]
        simp only [cekRun_succ, cekRun_zero, hst_a, hrun₁, hst_b, hrun₂, hst_c, hp_unf]
      · by_cases h0 : t = 0
        · subst h0; exact ⟨hem, hρ, hk⟩
        · by_cases hle1 : t ≤ 1 + n₁
          · have : t = 1 + (t - 1) := by omega
            rw [this, cekRun_add, cekRun_succ, cekRun_zero, hst_a]
            exact hinv₁ (t - 1) (by omega)
          · by_cases hle2 : t ≤ 1 + n₁ + 1 + n₂
            · have : t = (1 + n₁ + 1) + (t - (1 + n₁ + 1)) := by omega
              rw [this]
              simp only [cekRun_add, cekRun_one, hst_a, hrun₁, hst_b]
              exact hinv₂ (t - (1 + n₁ + 1)) (by omega)
            · have : t = 1 + n₁ + 1 + n₂ + 1 := by omega
              rw [this, cekRun_add, cekRun_add, cekRun_add, cekRun_add]
              simp only [cekRun_succ, cekRun_zero, hst_a, hrun₁, hst_b, hrun₂, hst_c, ← hp_unf]
              have hvu : ValInU U ((H₂.push (.pair (H₂.nodeTy r₁) (H₂.nodeTy r₂) r₁ r₂)
                  (children_pair_lt hlt₁ hlt₂)).unfold H₂.len) := by
                have hu := Heap.hasType_unfold hp_ty
                exact ⟨ValTree.hasType_tyOf hu, by rw [ValTree.tyOf_eq_of_hasType hu]; exact hpU⟩
              exact ⟨hvu, hρ, hk⟩
  | @proj fst e θ H r₁ H₁ c₁ t₁ t₂ a b he₁ hnd ih =>
    intro Γ γ kont ht hwt hθlt hem hρ hk
    cases ht with
    | @proj _ _ _ γ₁ γ₂ hγ₁U hγ₂U h₁ =>
      have hsub := hcl.2.2.1 fst e hem
      have hk1 : ∀ fr ∈ CekFrame.exprFrame (.proj fst e) :: kont,
          match fr with
          | .exprFrame e' => e' ∈ exprs | .pair₂ v => ValInU U v | .popEnv => True := by
        intro fr hfr; rcases List.mem_cons.mp hfr with rfl | hfr
        · exact hem
        · exact hk fr hfr
      obtain ⟨n₁, hn₁, hrun₁, hr₁_ty, _, hinv₁⟩ := ih h₁ hwt hθlt hsub hρ hk1
      have hl := hr₁_ty.lt_len
      have hw := hr₁_ty; rw [H₁.hasType_eq hl] at hw
      rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hnd
      rw [hnd] at hw; obtain ⟨⟨rfl, rfl⟩, ha_ty, hb_ty⟩ := hw
      have hunf₁ : H₁.unfold r₁ = .pair t₁ t₂ (H₁.unfold a) (H₁.unfold b) := by
        rw [H₁.unfold_eq hl, hnd]
      have hres_ty : H₁.HasType (if fst then a else b) (if fst then t₁ else t₂) := by
        cases fst <;> assumption
      have hres_U : (if fst then t₁ else t₂) ∈ U := by cases fst <;> assumption
      have hst_a : cekStepTotal ⟨.expr (.proj fst e), θ.unfold H, kont⟩ =
          ⟨.expr e, θ.unfold H, .exprFrame (.proj fst e) :: kont⟩ := rfl
      have hst_b : cekStepTotal ⟨.val (H₁.unfold r₁), θ.unfold H,
            .exprFrame (.proj fst e) :: kont⟩ =
          ⟨.val (H₁.unfold (if fst then a else b)), θ.unfold H, kont⟩ := by
        rw [hunf₁]; cases fst <;> rfl
      refine ⟨1 + n₁ + 1, by omega, ?_, hres_ty, hres_U, fun t ht' ↦ ?_⟩
      · rw [cekRun_add, cekRun_add]
        simp only [cekRun_succ, cekRun_zero, hst_a, hrun₁, hst_b]
      · by_cases h0 : t = 0
        · subst h0; exact ⟨hem, hρ, hk⟩
        · by_cases hle1 : t ≤ 1 + n₁
          · have : t = 1 + (t - 1) := by omega
            rw [this, cekRun_add, cekRun_succ, cekRun_zero, hst_a]
            exact hinv₁ (t - 1) (by omega)
          · have : t = 1 + n₁ + 1 := by omega
            rw [this, cekRun_add, cekRun_add]
            simp only [cekRun_succ, cekRun_zero, hst_a, hrun₁, hst_b]
            have hvu : ValInU U (H₁.unfold (if fst then a else b)) := by
              have hu := Heap.hasType_unfold hres_ty
              exact ⟨ValTree.hasType_tyOf hu, by rw [ValTree.tyOf_eq_of_hasType hu]; exact hres_U⟩
            exact ⟨hvu, hρ, hk⟩
  | @inj left t₁ t₂ e θ H r₁ H₁ c₁ he₁ hlt ih =>
    intro Γ γ kont ht hwt hθlt hem hρ hk
    cases ht with
    | inj _ _ hsU h₁ =>
      have hsub := hcl.2.2.2.1 left t₁ t₂ e hem
      have hk1 : ∀ fr ∈ CekFrame.exprFrame (.inj left t₁ t₂ e) :: kont,
          match fr with
          | .exprFrame e' => e' ∈ exprs | .pair₂ v => ValInU U v | .popEnv => True := by
        intro fr hfr; rcases List.mem_cons.mp hfr with rfl | hfr
        · exact hem
        · exact hk fr hfr
      obtain ⟨n₁, hn₁, hrun₁, hr₁_ty, _, hinv₁⟩ := ih h₁ hwt hθlt hsub hρ hk1
      have hltp := H₁.lt_len_push (.inj left t₁ t₂ r₁) (children_inj_lt hlt)
      have hpp := H₁.prefix_push (.inj left t₁ t₂ r₁) (children_inj_lt hlt)
      have hres_ty : (H₁.push (.inj left t₁ t₂ r₁) (children_inj_lt hlt)).HasType H₁.len
          (.sum t₁ t₂) := by
        rw [Heap.hasType_eq hltp, Heap.getElem_push_self]
        exact ⟨rfl, hr₁_ty.mono hpp⟩
      have hres_unf : (H₁.push (.inj left t₁ t₂ r₁) (children_inj_lt hlt)).unfold H₁.len =
          .inj left t₁ t₂ (H₁.unfold r₁) := by
        rw [Heap.unfold_eq hltp, Heap.getElem_push_self]
        dsimp only; rw [H₁.unfold_prefix_eq hpp hlt]
      have hst_a : cekStepTotal ⟨.expr (.inj left t₁ t₂ e), θ.unfold H, kont⟩ =
          ⟨.expr e, θ.unfold H, .exprFrame (.inj left t₁ t₂ e) :: kont⟩ := rfl
      have hst_b : cekStepTotal ⟨.val (H₁.unfold r₁), θ.unfold H,
            .exprFrame (.inj left t₁ t₂ e) :: kont⟩ =
          ⟨.val (.inj left t₁ t₂ (H₁.unfold r₁)), θ.unfold H, kont⟩ := rfl
      refine ⟨1 + n₁ + 1, by omega, ?_, hres_ty, hsU, fun t ht' ↦ ?_⟩
      · rw [cekRun_add, cekRun_add]
        simp only [cekRun_succ, cekRun_zero, hst_a, hrun₁, hst_b, hres_unf]
      · by_cases h0 : t = 0
        · subst h0; exact ⟨hem, hρ, hk⟩
        · by_cases hle1 : t ≤ 1 + n₁
          · have : t = 1 + (t - 1) := by omega
            rw [this, cekRun_add, cekRun_succ, cekRun_zero, hst_a]
            exact hinv₁ (t - 1) (by omega)
          · have : t = 1 + n₁ + 1 := by omega
            rw [this, cekRun_add, cekRun_add]
            simp only [cekRun_succ, cekRun_zero, hst_a, hrun₁, hst_b, ← hres_unf]
            have hvu : ValInU U
                ((H₁.push (.inj left t₁ t₂ r₁) (children_inj_lt hlt)).unfold H₁.len) := by
              have hu := Heap.hasType_unfold hres_ty
              exact ⟨ValTree.hasType_tyOf hu, by rw [ValTree.tyOf_eq_of_hasType hu]; exact hsU⟩
            exact ⟨hvu, hρ, hk⟩
  | @case e₀ x₁ e₁ x₂ e₂ θ H r₀ H₀ c₀ b t₁ t₂ a r H₁ c₁ he₀ hnd heb ih₀ ihb =>
    intro Γ γ kont ht hwt hθlt hem hρ hk
    cases ht with
    | @case _ _ _ _ _ _ γ₁ γ₂ _ hγ₁U hγ₂U h₀ h₁ h₂ =>
      have hsub := hcl.2.2.2.2.1 e₀ x₁ e₁ x₂ e₂ hem
      have hx1_vars : x₁ ∈ vars := hvars _ hem x₁ (by simp)
      have hx2_vars : x₂ ∈ vars := hvars _ hem x₂ (by simp)
      have hk1 : ∀ fr ∈ CekFrame.exprFrame (.case e₀ x₁ e₁ x₂ e₂) :: kont,
          match fr with
          | .exprFrame e' => e' ∈ exprs | .pair₂ v => ValInU U v | .popEnv => True := by
        intro fr hfr; rcases List.mem_cons.mp hfr with rfl | hfr
        · exact hem
        · exact hk fr hfr
      obtain ⟨n₀, hn₀, hrun₀, hr₀_ty, _, hinv₀⟩ := ih₀ h₀ hwt hθlt hsub.1 hρ hk1
      have hl := hr₀_ty.lt_len
      have hw := hr₀_ty; rw [H₀.hasType_eq hl] at hw
      rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hnd
      rw [hnd] at hw; obtain ⟨⟨rfl, rfl⟩, ha_ty⟩ := hw
      have hunf₀ : H₀.unfold r₀ = .inj b t₁ t₂ (H₀.unfold a) := by
        rw [H₀.unfold_eq hl, hnd]
      have hunf_eq₀ : θ.unfold H₀ = θ.unfold H := Env.unfold_prefix_eq he₀.prefix_le hθlt
      have hθlt₀ : ∀ p ∈ θ.extend (if b then x₁ else x₂) a, p.2 < H₀.len := by
        intro p hp; rcases List.mem_cons.mp hp with rfl | hp
        · exact ha_ty.lt_len
        · exact Nat.lt_of_lt_of_le (hθlt p hp) he₀.prefix_le.len_le
      have ha_vu : ValInU U (H₀.unfold a) := by
        have hu := Heap.hasType_unfold ha_ty
        refine ⟨ValTree.hasType_tyOf hu, ?_⟩
        rw [ValTree.tyOf_eq_of_hasType hu]
        cases b <;> assumption
      have hρ₀ : ∀ p ∈ (θ.extend (if b then x₁ else x₂) a).unfold H₀,
          p.1 ∈ vars ∧ ValInU U p.2 := by
        intro p hp
        simp only [Env.extend_eq_cons, Env.unfold_cons,
          List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨by cases b <;> assumption, ha_vu⟩
        · exact hρ p (by rw [← hunf_eq₀]; exact hp)
      have hk2 : ∀ fr ∈ CekFrame.popEnv :: kont,
          match fr with
          | .exprFrame e' => e' ∈ exprs | .pair₂ v => ValInU U v | .popEnv => True := by
        intro fr hfr; rcases List.mem_cons.mp hfr with rfl | hfr
        · trivial
        · exact hk fr hfr
      have hbr_ty : HasTypeS1In U (Γ.extend (if b then x₁ else x₂) (if b then t₁ else t₂))
          (if b then e₁ else e₂) (.ground γ) := by cases b <;> assumption
      have hbr_mem : (if b then e₁ else e₂) ∈ exprs := by
        cases b
        · exact hsub.2.2
        · exact hsub.2.1
      obtain ⟨n₁, hn₁, hrun₁, hr_ty, hγU, hinv₁⟩ :=
        ihb hbr_ty ((hwt.mono he₀.prefix_le).extend _ ha_ty) hθlt₀ hbr_mem hρ₀ hk2
      have hst_a : cekStepTotal ⟨.expr (.case e₀ x₁ e₁ x₂ e₂), θ.unfold H, kont⟩ =
          ⟨.expr e₀, θ.unfold H, .exprFrame (.case e₀ x₁ e₁ x₂ e₂) :: kont⟩ := rfl
      have hext_eq : (θ.extend (if b then x₁ else x₂) a).unfold H₀ =
          (θ.unfold H).extend (if b then x₁ else x₂) (H₀.unfold a) := by
        simp only [Env.extend_eq_cons, Env.unfold_cons,
          ValEnv.extend_eq_cons]
        exact congrArg _ hunf_eq₀
      have hst_b : cekStepTotal ⟨.val (H₀.unfold r₀), θ.unfold H,
            .exprFrame (.case e₀ x₁ e₁ x₂ e₂) :: kont⟩ =
          ⟨.expr (if b then e₁ else e₂), (θ.extend (if b then x₁ else x₂) a).unfold H₀,
            .popEnv :: kont⟩ := by
        rw [hunf₀, hext_eq]; rfl
      have hst_c : cekStepTotal ⟨.val (H₁.unfold r),
            (θ.extend (if b then x₁ else x₂) a).unfold H₀, .popEnv :: kont⟩ =
          ⟨.val (H₁.unfold r), θ.unfold H, kont⟩ := by
        rw [hext_eq]; rfl
      refine ⟨1 + n₀ + 1 + n₁ + 1, by omega, ?_, hr_ty, hγU, fun t ht' ↦ ?_⟩
      · rw [cekRun_add, cekRun_add, cekRun_add, cekRun_add]
        simp only [cekRun_succ, cekRun_zero, hst_a, hrun₀, hst_b, hrun₁, hst_c]
      · by_cases h0 : t = 0
        · subst h0; exact ⟨hem, hρ, hk⟩
        · by_cases hle1 : t ≤ 1 + n₀
          · have : t = 1 + (t - 1) := by omega
            rw [this, cekRun_add, cekRun_succ, cekRun_zero, hst_a]
            exact hinv₀ (t - 1) (by omega)
          · by_cases hle2 : t ≤ 1 + n₀ + 1 + n₁
            · have : t = (1 + n₀ + 1) + (t - (1 + n₀ + 1)) := by omega
              rw [this]
              simp only [cekRun_add, cekRun_one, hst_a, hrun₀, hst_b]
              exact hinv₁ (t - (1 + n₀ + 1)) (by omega)
            · have : t = 1 + n₀ + 1 + n₁ + 1 := by omega
              rw [this, cekRun_add, cekRun_add, cekRun_add, cekRun_add]
              simp only [cekRun_succ, cekRun_zero, hst_a, hrun₀, hst_b, hrun₁, hst_c]
              have hvu : ValInU U (H₁.unfold r) := by
                have hu := Heap.hasType_unfold hr_ty
                exact ⟨ValTree.hasType_tyOf hu, by rw [ValTree.tyOf_eq_of_hasType hu]; exact hγU⟩
              exact ⟨hvu, hρ, hk⟩
  | @constr P e θ H r₁ H₁ c₁ he₁ hlt ih =>
    intro Γ γ kont ht hwt hθlt hem hρ hk
    cases ht with
    | constr _ hmU h₁ =>
      have hsub := hcl.2.2.2.2.2.1 P e hem
      have hk1 : ∀ fr ∈ CekFrame.exprFrame (.constr P e) :: kont,
          match fr with
          | .exprFrame e' => e' ∈ exprs | .pair₂ v => ValInU U v | .popEnv => True := by
        intro fr hfr; rcases List.mem_cons.mp hfr with rfl | hfr
        · exact hem
        · exact hk fr hfr
      obtain ⟨n₁, hn₁, hrun₁, hr₁_ty, _, hinv₁⟩ := ih h₁ hwt hθlt hsub hρ hk1
      have hltp := H₁.lt_len_push (.constr P r₁) (children_constr_lt hlt)
      have hpp := H₁.prefix_push (.constr P r₁) (children_constr_lt hlt)
      have hres_ty : (H₁.push (.constr P r₁) (children_constr_lt hlt)).HasType H₁.len (.mu P) := by
        rw [Heap.hasType_eq hltp, Heap.getElem_push_self]
        exact ⟨rfl, hr₁_ty.mono hpp⟩
      have hres_unf : (H₁.push (.constr P r₁) (children_constr_lt hlt)).unfold H₁.len =
          .constr P (H₁.unfold r₁) := by
        rw [Heap.unfold_eq hltp, Heap.getElem_push_self]
        dsimp only; rw [H₁.unfold_prefix_eq hpp hlt]
      have hst_a : cekStepTotal ⟨.expr (.constr P e), θ.unfold H, kont⟩ =
          ⟨.expr e, θ.unfold H, .exprFrame (.constr P e) :: kont⟩ := rfl
      have hst_b : cekStepTotal ⟨.val (H₁.unfold r₁), θ.unfold H,
            .exprFrame (.constr P e) :: kont⟩ =
          ⟨.val (.constr P (H₁.unfold r₁)), θ.unfold H, kont⟩ := rfl
      refine ⟨1 + n₁ + 1, by omega, ?_, hres_ty, hmU, fun t ht' ↦ ?_⟩
      · rw [cekRun_add, cekRun_add]
        simp only [cekRun_succ, cekRun_zero, hst_a, hrun₁, hst_b, hres_unf]
      · by_cases h0 : t = 0
        · subst h0; exact ⟨hem, hρ, hk⟩
        · by_cases hle1 : t ≤ 1 + n₁
          · have : t = 1 + (t - 1) := by omega
            rw [this, cekRun_add, cekRun_succ, cekRun_zero, hst_a]
            exact hinv₁ (t - 1) (by omega)
          · have : t = 1 + n₁ + 1 := by omega
            rw [this, cekRun_add, cekRun_add]
            simp only [cekRun_succ, cekRun_zero, hst_a, hrun₁, hst_b, ← hres_unf]
            have hvu : ValInU U
                ((H₁.push (.constr P r₁) (children_constr_lt hlt)).unfold H₁.len) := by
              have hu := Heap.hasType_unfold hres_ty
              exact ⟨ValTree.hasType_tyOf hu, by rw [ValTree.tyOf_eq_of_hasType hu]; exact hmU⟩
            exact ⟨hvu, hρ, hk⟩
  | @destr P e θ H r₁ H₁ c₁ a he₁ hnd ih =>
    intro Γ γ kont ht hwt hθlt hem hρ hk
    cases ht with
    | destr hPU h₁ =>
      have hsub := hcl.2.2.2.2.2.2.1 P e hem
      have hk1 : ∀ fr ∈ CekFrame.exprFrame (.destr P e) :: kont,
          match fr with
          | .exprFrame e' => e' ∈ exprs | .pair₂ v => ValInU U v | .popEnv => True := by
        intro fr hfr; rcases List.mem_cons.mp hfr with rfl | hfr
        · exact hem
        · exact hk fr hfr
      obtain ⟨n₁, hn₁, hrun₁, hr₁_ty, _, hinv₁⟩ := ih h₁ hwt hθlt hsub hρ hk1
      have hl := hr₁_ty.lt_len
      have hw := hr₁_ty; rw [H₁.hasType_eq hl] at hw
      rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hnd
      rw [hnd] at hw; obtain ⟨_, ha_ty⟩ := hw
      have hunf₁ : H₁.unfold r₁ = .constr P (H₁.unfold a) := by
        rw [H₁.unfold_eq hl, hnd]
      have hst_a : cekStepTotal ⟨.expr (.destr P e), θ.unfold H, kont⟩ =
          ⟨.expr e, θ.unfold H, .exprFrame (.destr P e) :: kont⟩ := rfl
      have hst_b : cekStepTotal ⟨.val (H₁.unfold r₁), θ.unfold H,
            .exprFrame (.destr P e) :: kont⟩ =
          ⟨.val (H₁.unfold a), θ.unfold H, kont⟩ := by
        rw [hunf₁]; rfl
      refine ⟨1 + n₁ + 1, by omega, ?_, ha_ty, hPU, fun t ht' ↦ ?_⟩
      · rw [cekRun_add, cekRun_add]
        simp only [cekRun_succ, cekRun_zero, hst_a, hrun₁, hst_b]
      · by_cases h0 : t = 0
        · subst h0; exact ⟨hem, hρ, hk⟩
        · by_cases hle1 : t ≤ 1 + n₁
          · have : t = 1 + (t - 1) := by omega
            rw [this, cekRun_add, cekRun_succ, cekRun_zero, hst_a]
            exact hinv₁ (t - 1) (by omega)
          · have : t = 1 + n₁ + 1 := by omega
            rw [this, cekRun_add, cekRun_add]
            simp only [cekRun_succ, cekRun_zero, hst_a, hrun₁, hst_b]
            have hvu : ValInU U (H₁.unfold a) := by
              have hu := Heap.hasType_unfold ha_ty
              exact ⟨ValTree.hasType_tyOf hu, by rw [ValTree.tyOf_eq_of_hasType hu]; exact hPU⟩
            exact ⟨hvu, hρ, hk⟩
  | @fold P γ' z e₀ e₁ θ H r H' c he' ih =>
    intro Γ γ kont ht hwt hθlt hem hρ hk
    cases ht with
    | fold hP hPsub hPunf hstep h₁ =>
      have hPc : P.constsInhabited = true := by
        simp only [NormTy.isInhabited, Bool.and_eq_true] at hP; exact hP.2
      have hPu_sub : polyFinset P (.mu P) ⊆ U :=
        fun x hx ↦ hPsub (by simp [tyFinset, hx])
      have hlift := hasTypeS1In_liftPTyped P hPc hP hPsub hPunf hPu_sub hPunf hstep (le_refl _)
      have hdestr : HasTypeS1In U Γ (.destr P e₁) (.ground (P.applyNorm (.mu P))) :=
        .destr (hPu_sub (applyNorm_mem_polyFinset P _)) h₁
      have hexp_ty : HasTypeS1In U Γ (expandFold P γ' z e₀ e₁) (.ground γ') :=
        .app hstep (.app hlift hdestr)
      have hexp_mem : expandFold P γ' z e₀ e₁ ∈ exprs := hcl.2.2.2.2.2.2.2 P γ' z e₀ e₁ hem
      obtain ⟨n', hn', hrun', hr_ty, hγU, hinv'⟩ := ih hexp_ty hwt hθlt hexp_mem hρ hk
      have hst : cekStepTotal ⟨.expr (.fold P γ' (.lam z e₀) e₁), θ.unfold H, kont⟩ =
          ⟨.expr (expandFold P γ' z e₀ e₁), θ.unfold H, kont⟩ := rfl
      refine ⟨1 + n', by omega, ?_, hr_ty, hγU, fun t ht' ↦ ?_⟩
      · rw [cekRun_add, cekRun_one, hst]
        exact hrun'
      · by_cases h0 : t = 0
        · subst h0; exact ⟨hem, hρ, hk⟩
        · have : t = 1 + (t - 1) := by omega
          rw [this, cekRun_add, cekRun_one, hst]
          exact hinv' (t - 1) (by omega)
  | constrS _ _ | destrS _ _ | toSafe _ | toNorm _ | prim _ =>
    intro Γ γ kont ht; cases ht

end Papers.arxiv_2205_10348
