module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémie Koenig, "Grounding Game Semantics
   in Categorical Algebra", arXiv:2211.01841, https://arxiv.org/abs/2211.01841, DOI:
   https://doi.org/10.4204/EPTCS.372.26. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01841.Costrategies

/-!
# Costrategies and Partial Coterms

This module formalizes the canonical bijection $\bar{S}_E(X) \simeq E^\infty(X_\bot)$ between
costrategies and partial coterms noted at the end of Section 3.5 (`main.tex:1475-1483`) of
Jérémie Koenig, *"Grounding Game Semantics in Categorical Algebra"* (`arXiv:2211.01841`).
Unlike the ideal-completion isomorphism of Theorem `\ref{thm:idealstrat}`, this bijection holds
unconditionally for every effect signature $E$ (including signatures with infinite arities) and
every set $X$.

## Main definitions

* `Papers.arxiv_2211_01841.cotermOfCostrategy`: coinductive map
  $\bar{S}_E(X) \to E^\infty(X_\bot)$.
* `Papers.arxiv_2211_01841.costrategyOfCoterm`: prefix-extraction map
  $E^\infty(X_\bot) \to \bar{S}_E(X)$.
* `Papers.arxiv_2211_01841.costrategyEquivCoterm`: canonical bijection
  $\bar{S}_E(X) \simeq E^\infty(X_\bot)$.
-/

public section

universe u

namespace Papers.arxiv_2211_01841

/-- Set-level coalgebra on $\bar{S}_E(X)$ for $Y \mapsto E Y + X_\bot$, used to map costrategies
to partial coterms $E^\infty(X_\bot)$ (`main.tex:1475-1483`). -/
@[expose]
noncomputable def costrategySetCoalg (E : EffectSignature.{u}) (X : Type u)
    (σ : Costrategy E X) : E.Obj (Costrategy E X) ⊕ Flat X := by
  classical
  exact if hm : ∃ m : E.A, Coplay.op m ∈ σ then
    let m := Classical.choose hm
    Sum.inl ⟨m, fun n ↦ Costrategy.residual σ m n⟩
  else if hx : ∃ x : X, Coplay.ret x ∈ σ then
    Sum.inr (Lifted.up ⟨Classical.choose hx⟩)
  else
    Sum.inr Lifted.bot

/-- Coinductive map $\bar{S}_E(X) \to E^\infty(X_\bot)$ sending a costrategy to its partial
coterm (`main.tex:1475-1483`). -/
@[expose]
noncomputable def cotermOfCostrategy (E : EffectSignature.{u}) (X : Type u) :
    Costrategy E X → Coterm E (Flat X) :=
  cotermCorec (costrategySetCoalg E X)

private lemma cotermDest_cotermOfCostrategy (E : EffectSignature.{u}) (X : Type u)
    (σ : Costrategy E X) :
    cotermDest E (Flat X) (cotermOfCostrategy E X σ) =
      Sum.map (E.map (cotermOfCostrategy E X)) id (costrategySetCoalg E X σ) :=
  cotermDest_cotermCorec (costrategySetCoalg E X) σ

private lemma dest_eq_of_cotermDest_eq {E : EffectSignature.{u}} {Y : Type u}
    {t : Coterm E Y} {v : E.Obj (Coterm E Y) ⊕ Y} (h : cotermDest E Y t = v) :
    PFunctor.M.dest t = (plusConstObjEquiv E Y (Coterm E Y)).symm v := by
  rw [← h]
  exact ((plusConstObjEquiv E Y (Coterm E Y)).symm_apply_apply (PFunctor.M.dest t)).symm

/-- Predicate testing whether a coplay $s \in \bar{P}_E(X)$ is realized by a partial coterm
$t \in E^\infty(X_\bot)$. -/
@[expose]
def Coplay.InCoterm {E : EffectSignature.{u}} {X : Type u} :
    Coplay E X → Coterm E (Flat X) → Prop
  | .ret x, t => cotermDest E (Flat X) t = Sum.inr (Lifted.up ⟨x⟩)
  | .op m, t => ∃ f, cotermDest E (Flat X) t = Sum.inl ⟨m, f⟩
  | .step m n s, t => ∃ f, cotermDest E (Flat X) t = Sum.inl ⟨m, f⟩ ∧ InCoterm s (f n)

/-- Costrategy extracted from a partial coterm $t \in E^\infty(X_\bot)$. -/
@[expose]
def costrategyOfCoterm (E : EffectSignature.{u}) (X : Type u)
    (t : Coterm E (Flat X)) : Costrategy E X where
  carrier := {s | s.InCoterm t}
  down_closed := fun s₁ s₂ hle hs₂ ↦ by
    induction hle generalizing t with
    | ret _ => exact hs₂
    | op _ => exact hs₂
    | op_step m n _ =>
      obtain ⟨f, hf, _⟩ := hs₂
      exact ⟨f, hf⟩
    | step _ ih =>
      obtain ⟨f, hf, hs'⟩ := hs₂
      exact ⟨f, hf, ih _ hs'⟩
  coherent := fun s₁ s₂ hs₁ hs₂ ↦ by
    induction s₁ generalizing s₂ t with
    | ret x₁ =>
      cases s₂ with
      | ret x₂ =>
        have hEq : Sum.inr (Lifted.up ⟨x₁⟩) = (Sum.inr (Lifted.up ⟨x₂⟩) :
            E.Obj (Coterm E (Flat X)) ⊕ Flat X) := hs₁.symm.trans hs₂
        cases hEq
        exact Coplay.Coherent.ret x₁
      | op m₂ =>
        obtain ⟨f, hf⟩ := hs₂
        have hEq := hs₁.symm.trans hf
        cases hEq
      | step m₂ _ _ =>
        obtain ⟨f, hf, _⟩ := hs₂
        have hEq := hs₁.symm.trans hf
        cases hEq
    | op m₁ =>
      obtain ⟨f₁, hf₁⟩ := hs₁
      cases s₂ with
      | ret x₂ =>
        have hEq := hf₁.symm.trans hs₂
        cases hEq
      | op m₂ =>
        obtain ⟨f₂, hf₂⟩ := hs₂
        have hEq := hf₁.symm.trans hf₂
        cases hEq
        exact Coplay.Coherent.op m₁
      | step m₂ n₂ s₂ =>
        obtain ⟨f₂, hf₂, _⟩ := hs₂
        have hEq := hf₁.symm.trans hf₂
        cases hEq
        exact Coplay.Coherent.op_step m₁ n₂ s₂
    | step m₁ n₁ s₁ ih =>
      obtain ⟨f₁, hf₁, hs₁'⟩ := hs₁
      cases s₂ with
      | ret x₂ =>
        have hEq := hf₁.symm.trans hs₂
        cases hEq
      | op m₂ =>
        obtain ⟨f₂, hf₂⟩ := hs₂
        have hEq := hf₁.symm.trans hf₂
        cases hEq
        exact Coplay.Coherent.step_op m₁ n₁ s₁
      | step m₂ n₂ s₂ =>
        obtain ⟨f₂, hf₂, hs₂'⟩ := hs₂
        have hEq := hf₁.symm.trans hf₂
        cases hEq
        exact Coplay.Coherent.step fun hEqn ↦ by
          subst hEqn
          exact ih _ _ hs₁' hs₂'

private lemma inCoterm_cotermOfCostrategy_iff (E : EffectSignature.{u}) (X : Type u)
    (s : Coplay E X) (σ : Costrategy E X) :
    s.InCoterm (cotermOfCostrategy E X σ) ↔ s ∈ σ := by
  induction s generalizing σ with
  | ret x =>
    change cotermDest E (Flat X) (cotermOfCostrategy E X σ) = Sum.inr (Lifted.up ⟨x⟩) ↔ _
    rw [cotermDest_cotermOfCostrategy]
    classical
    unfold costrategySetCoalg
    by_cases hm : ∃ m : E.A, Coplay.op m ∈ σ
    · rw [dite_eq_left_of_eq_true (eq_true hm)]
      constructor
      · intro h; cases h
      · intro hx
        exact (Costrategy.not_ret_and_op hx (Classical.choose_spec hm)).elim
    · rw [dite_eq_right_of_eq_false (eq_false hm)]
      by_cases hx : ∃ y : X, Coplay.ret y ∈ σ
      · rw [dite_eq_left_of_eq_true (eq_true hx)]
        constructor
        · intro h
          cases h
          exact Classical.choose_spec hx
        · intro hmem
          have hEq : Classical.choose hx = x :=
            Costrategy.ret_unique (Classical.choose_spec hx) hmem
          rw [hEq]
          rfl
      · rw [dite_eq_right_of_eq_false (eq_false hx)]
        constructor
        · intro h; cases h
        · intro hmem; exact (hx ⟨x, hmem⟩).elim
  | op m =>
    change (∃ f, cotermDest E (Flat X) (cotermOfCostrategy E X σ) = Sum.inl ⟨m, f⟩) ↔ _
    rw [cotermDest_cotermOfCostrategy]
    classical
    unfold costrategySetCoalg
    by_cases hm : ∃ m' : E.A, Coplay.op m' ∈ σ
    · rw [dite_eq_left_of_eq_true (eq_true hm)]
      constructor
      · rintro ⟨f, hf⟩
        cases hf
        exact Classical.choose_spec hm
      · intro hmem
        have hEq : Classical.choose hm = m :=
          Costrategy.op_unique (Classical.choose_spec hm) hmem
        generalize Classical.choose hm = m' at hEq ⊢
        subst m'
        exact ⟨_, rfl⟩
    · rw [dite_eq_right_of_eq_false (eq_false hm)]
      by_cases hx : ∃ y : X, Coplay.ret y ∈ σ
      · rw [dite_eq_left_of_eq_true (eq_true hx)]
        constructor
        · rintro ⟨_, h⟩; cases h
        · intro hmem; exact (hm ⟨m, hmem⟩).elim
      · rw [dite_eq_right_of_eq_false (eq_false hx)]
        constructor
        · rintro ⟨_, h⟩; cases h
        · intro hmem; exact (hm ⟨m, hmem⟩).elim
  | step m n s ih =>
    change (∃ f, cotermDest E (Flat X) (cotermOfCostrategy E X σ) = Sum.inl ⟨m, f⟩ ∧
        s.InCoterm (f n)) ↔ _
    rw [cotermDest_cotermOfCostrategy]
    classical
    unfold costrategySetCoalg
    by_cases hm : ∃ m' : E.A, Coplay.op m' ∈ σ
    · rw [dite_eq_left_of_eq_true (eq_true hm)]
      constructor
      · rintro ⟨f, hf, hs⟩
        cases hf
        exact (ih (Costrategy.residual σ _ n)).mp hs
      · intro hmem
        have hEq : Classical.choose hm = m :=
          Costrategy.op_unique (Classical.choose_spec hm) (Costrategy.op_mem_of_step_mem hmem)
        generalize Classical.choose hm = m' at hEq ⊢
        subst m'
        exact ⟨_, rfl, (ih (Costrategy.residual σ m n)).mpr hmem⟩
    · rw [dite_eq_right_of_eq_false (eq_false hm)]
      by_cases hx : ∃ y : X, Coplay.ret y ∈ σ
      · rw [dite_eq_left_of_eq_true (eq_true hx)]
        constructor
        · rintro ⟨_, h, _⟩; cases h
        · intro hmem; exact (hm ⟨m, Costrategy.op_mem_of_step_mem hmem⟩).elim
      · rw [dite_eq_right_of_eq_false (eq_false hx)]
        constructor
        · rintro ⟨_, h, _⟩; cases h
        · intro hmem; exact (hm ⟨m, Costrategy.op_mem_of_step_mem hmem⟩).elim

/-- Canonical bijection $\bar{S}_E(X) \simeq E^\infty(X_\bot)$ valid unconditionally for every
effect signature $E$ (including infinite arities) and every set $X$ (`main.tex:1475-1483`). -/
@[expose]
noncomputable def costrategyEquivCoterm (E : EffectSignature.{u}) (X : Type u) :
    Costrategy E X ≃ Coterm E (Flat X) where
  toFun := cotermOfCostrategy E X
  invFun := costrategyOfCoterm E X
  left_inv σ := by
    ext s
    exact inCoterm_cotermOfCostrategy_iff E X s σ
  right_inv t := by
    apply PFunctor.M.bisim (fun t₁ t₂ ↦ t₁ = cotermOfCostrategy E X (costrategyOfCoterm E X t₂))
    · rintro t₁ t₂ rfl
      have hdest : cotermDest E (Flat X) (cotermOfCostrategy E X (costrategyOfCoterm E X t₂)) =
          Sum.map (E.map (cotermOfCostrategy E X)) id
            (costrategySetCoalg E X (costrategyOfCoterm E X t₂)) :=
        cotermDest_cotermOfCostrategy E X _
      cases ht₂ : cotermDest E (Flat X) t₂ with
      | inl p =>
        rcases p with ⟨m, f⟩
        have hm : ∃ m' : E.A, Coplay.op m' ∈ costrategyOfCoterm E X t₂ := ⟨m, f, ht₂⟩
        have hcoalg : costrategySetCoalg E X (costrategyOfCoterm E X t₂) =
            Sum.inl ⟨m, fun n ↦ costrategyOfCoterm E X (f n)⟩ := by
          classical
          unfold costrategySetCoalg
          rw [dite_eq_left_of_eq_true (eq_true hm)]
          have hEq : Classical.choose hm = m := by
            obtain ⟨g, hg⟩ := Classical.choose_spec hm
            have h := hg.symm.trans ht₂
            cases h
            rfl
          generalize Classical.choose hm = m' at hEq ⊢
          subst m'
          have hfun : (fun n ↦ Costrategy.residual (costrategyOfCoterm E X t₂) m n) =
              fun n ↦ costrategyOfCoterm E X (f n) := by
            funext n
            ext s
            constructor
            · rintro ⟨g, hg, hs⟩
              have h := hg.symm.trans ht₂
              cases h
              exact hs
            · intro hs
              exact ⟨f, ht₂, hs⟩
          exact congrArg
            (fun k : E.B m → Costrategy E X ↦
              (Sum.inl ⟨m, k⟩ : E.Obj (Costrategy E X) ⊕ Flat X)) hfun
        rw [hcoalg] at hdest
        exact ⟨Sum.inl m, fun n ↦ cotermOfCostrategy E X (costrategyOfCoterm E X (f n)), f,
          dest_eq_of_cotermDest_eq hdest, dest_eq_of_cotermDest_eq ht₂, fun _ ↦ rfl⟩
      | inr v =>
        cases v with
        | bot =>
          have hnom : ¬ ∃ m : E.A, Coplay.op m ∈ costrategyOfCoterm E X t₂ := by
            rintro ⟨m, f, hf⟩
            have h := hf.symm.trans ht₂
            cases h
          have hnox : ¬ ∃ x : X, Coplay.ret x ∈ costrategyOfCoterm E X t₂ := by
            rintro ⟨x, hx⟩
            have h := hx.symm.trans ht₂
            cases h
          have hcoalg : costrategySetCoalg E X (costrategyOfCoterm E X t₂) =
              Sum.inr Lifted.bot := by
            classical
            unfold costrategySetCoalg
            rw [dite_eq_right_of_eq_false (eq_false hnom),
              dite_eq_right_of_eq_false (eq_false hnox)]
          rw [hcoalg] at hdest
          exact ⟨Sum.inr Lifted.bot, PEmpty.elim, PEmpty.elim,
            dest_eq_of_cotermDest_eq hdest, dest_eq_of_cotermDest_eq ht₂, fun e ↦ PEmpty.elim e⟩
        | up x =>
          have hnom : ¬ ∃ m : E.A, Coplay.op m ∈ costrategyOfCoterm E X t₂ := by
            rintro ⟨m, f, hf⟩
            have h := hf.symm.trans ht₂
            cases h
          have hex : ∃ y : X, Coplay.ret y ∈ costrategyOfCoterm E X t₂ := ⟨x.val, ht₂⟩
          have hcoalg : costrategySetCoalg E X (costrategyOfCoterm E X t₂) =
              Sum.inr (Lifted.up x) := by
            classical
            unfold costrategySetCoalg
            rw [dite_eq_right_of_eq_false (eq_false hnom),
              dite_eq_left_of_eq_true (eq_true hex)]
            have hEq : Classical.choose hex = x.val := by
              have h := (Classical.choose_spec hex).symm.trans ht₂
              cases h
              rfl
            rw [hEq]
          rw [hcoalg] at hdest
          exact ⟨Sum.inr (Lifted.up x), PEmpty.elim, PEmpty.elim,
            dest_eq_of_cotermDest_eq hdest, dest_eq_of_cotermDest_eq ht₂, fun e ↦ PEmpty.elim e⟩
    · rfl

end Papers.arxiv_2211_01841
