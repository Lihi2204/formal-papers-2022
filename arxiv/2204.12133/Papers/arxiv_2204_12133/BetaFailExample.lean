module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Răzvan Diaconescu, "Non-determinsitic
   algebraic rewriting as adjunction", arXiv:2204.12133v1, https://arxiv.org/abs/2204.12133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.AddSub
public import Papers.arxiv_2204_12133.Completeness

/-!
# `BETA-FAIL` Modulo AC: Coherence Failure and Non-Monotonicity

Formalization of the `BETA-FAIL` AC-rewriting counterexample ( and
) from Sections 5.2 and 5.3 of Răzvan Diaconescu, *Non-deterministic Algebraic
Rewriting as Adjunction* (`arXiv:2204.12133v1`), under standard Lean axioms: initial-algebra
isomorphism with non-empty multisets `betaFailACMS` (`betaFailInitialIso`), termination and
confluence modulo AC (`betaFail_isTerminating`, `betaFail_isConfluent`), failure of `β`-coherence
(`betaFail_coherence_counterexample`, `betaFail_not_isCoherent`), and failure of multiset-union
monotonicity for `nfRewRel` (`betaFail_not_monotone_union`).

## Main declarations

- `Papers.arxiv_2204_12133.betaFailSig`, `Papers.arxiv_2204_12133.betaFailE0`,
  `Papers.arxiv_2204_12133.betaFailE1`, `Papers.arxiv_2204_12133.betaFailGamma`,
  `Papers.arxiv_2204_12133.betaFailACMS`, `Papers.arxiv_2204_12133.betaFailInitialIso`,
  `Papers.arxiv_2204_12133.betaFail_isTerminating`,
  `Papers.arxiv_2204_12133.betaFail_isConfluent`,
  `Papers.arxiv_2204_12133.betaFail_coherence_counterexample`,
  `Papers.arxiv_2204_12133.betaFail_not_isCoherent`,
  `Papers.arxiv_2204_12133.betaFail_not_monotone_union`

## Source correspondence

- `RewAdj.tex` (`arXiv:2204.12133v1`), Sections 5.2–5.3:
  - Examples (, lines 2117–2146; , lines 2226–2254):
    `betaFail*`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_12133

open ManySortedAlgebra

/-! ### 4. `BETA-FAIL` Modulo AC: Coherence Failure and Non-Monotonicity -/

/-- Three-element tag sort `U = {a, b, c}` for `BETA-FAIL`. -/
inductive ThreeU : Type where
  /-- Constant `a`. -/ | a : ThreeU
  /-- Constant `b`. -/ | b : ThreeU
  /-- Constant `c`. -/ | c : ThreeU
  deriving DecidableEq

/-- Two-element bit sort `B = {0, 1}` for `BETA-FAIL`. -/
inductive TwoB : Type where
  /-- Constant `0`. -/ | b0 : TwoB | /-- Constant `1`. -/ b1 : TwoB
  deriving DecidableEq

/-- Data sorts `{uSort, bSort}` of `BETA-FAIL`. -/
inductive BetaDataSort : Type where
  /-- Tag sort `U`. -/ | uSort : BetaDataSort | /-- Bit sort `B`. -/ bSort : BetaDataSort
  deriving DecidableEq

/-- Operations of `BETA-FAIL` (`a, b, c, 0, 1, [_, _], union`). -/
inductive BetaFailOp : List (BetaDataSort ⊕ Unit) → BetaDataSort ⊕ Unit → Type where
  /-- Constant `a : → U`. -/ | ca : BetaFailOp [] (.inl .uSort)
  /-- Constant `b : → U`. -/ | cb : BetaFailOp [] (.inl .uSort)
  /-- Constant `c : → U`. -/ | cc : BetaFailOp [] (.inl .uSort)
  /-- Constant `0 : → B`. -/ | c0 : BetaFailOp [] (.inl .bSort)
  /-- Constant `1 : → B`. -/ | c1 : BetaFailOp [] (.inl .bSort)
  /-- Singleton pair `[_, _] : U × B → M`. -/
  | pair : BetaFailOp [.inl .uSort, .inl .bSort] (.inr ())
  /-- Multiset union `__ : M × M → M`. -/ | union : BetaFailOp [.inr (), .inr ()] (.inr ())

/-- Preordered signature of `BETA-FAIL`. -/
@[reducible] def betaFailSig : POASignature.{0} := ⟨BetaDataSort, Unit, BetaFailOp⟩
/-- Variable family with `n` system-sort variables over `betaFailSig`. -/
abbrev BetaSysVars (n : ℕ) : BetaDataSort ⊕ Unit → Type | .inr () => Fin n | .inl _ => PEmpty

/-- Singleton pair open term `[fu, fb]` over `betaFailSig` and variables `X`. -/
def bfOpenPair {X : BetaDataSort ⊕ Unit → Type}
    (fu : BetaFailOp [] (.inl .uSort)) (fb : BetaFailOp [] (.inl .bSort)) :
    MSTerm betaFailSig.toMS X (.inr ()) :=
  .app BetaFailOp.pair (.cons (.app fu .nil) (.cons (.app fb .nil) .nil))

/-- Closed singleton pair term `[fu, fb]` over `betaFailSig.addConstants X`. -/
@[reducible] def bfPairTerm {X : BetaDataSort ⊕ Unit → Type}
    (fu : BetaFailOp [] (.inl .uSort)) (fb : BetaFailOp [] (.inl .bSort)) :
    GroundTerm (betaFailSig.addConstants X).toMS (.inr ()) :=
  closeCompTerm (msig := betaFailSig.toMS) (X := X) (bfOpenPair fu fb)

/-- Closed binary union term `t₁ ∪ t₂` over `betaFailSig.addConstants X`. -/
@[reducible] def bfUnionTerm {X : BetaDataSort ⊕ Unit → Type}
    (t₁ t₂ : MSTerm betaFailSig.toMS X (.inr ())) :
    GroundTerm (betaFailSig.addConstants X).toMS (.inr ()) :=
  closeCompTerm (msig := betaFailSig.toMS) (X := X)
    (.app BetaFailOp.union (.cons t₁ (.cons t₂ .nil)))

/-- Associativity equation `(x ∪ y) ∪ z = x ∪ (y ∪ z)` of `BETA-FAIL`. -/
@[reducible] def betaAssocEq : CondEq betaFailSig.toMS where
  vars := BetaSysVars 3; premises := []; sort := .inr ()
  lhs := bfUnionTerm
    (.app BetaFailOp.union (.cons (.var (0 : Fin 3)) (.cons (.var (1 : Fin 3)) .nil)))
    (.var (2 : Fin 3))
  rhs := bfUnionTerm (.var (0 : Fin 3))
    (.app BetaFailOp.union (.cons (.var (1 : Fin 3)) (.cons (.var (2 : Fin 3)) .nil)))

/-- Commutativity equation `x ∪ y = y ∪ x` of `BETA-FAIL`. -/
@[reducible] def betaCommEq : CondEq betaFailSig.toMS where
  vars := BetaSysVars 2; premises := []; sort := .inr ()
  lhs := bfUnionTerm (.var (0 : Fin 2)) (.var (1 : Fin 2))
  rhs := bfUnionTerm (.var (1 : Fin 2)) (.var (0 : Fin 2))

/-- Structural AC equations `E₀ = {assoc, comm}` of `BETA-FAIL`. -/
def betaFailE0 : Set (CondEq betaFailSig.toMS) := {betaAssocEq, betaCommEq}

/-- Left-hand open term of `betaEq1`. -/
@[reducible] def bfLhs1 : MSTerm betaFailSig.toMS (BetaSysVars 0) (.inr ()) :=
  .app BetaFailOp.union (.cons (.app BetaFailOp.union
    (.cons (bfOpenPair .ca .c0) (.cons (bfOpenPair .cb .c1) .nil)))
    (.cons (bfOpenPair .cc .c0) .nil))
/-- Right-hand open term of `betaEq1`. -/
@[reducible] def bfRhs1 : MSTerm betaFailSig.toMS (BetaSysVars 0) (.inr ()) :=
  .app BetaFailOp.union (.cons (bfOpenPair .ca .c0) (.cons (bfOpenPair .cb .c1) .nil))
/-- Left-hand open term of `betaEq2`. -/
@[reducible] def bfLhs2 : MSTerm betaFailSig.toMS (BetaSysVars 0) (.inr ()) :=
  .app BetaFailOp.union (.cons (.app BetaFailOp.union
    (.cons (bfOpenPair .ca .c1) (.cons (bfOpenPair .cb .c0) .nil)))
    (.cons (bfOpenPair .cc .c1) .nil))
/-- Right-hand open term of `betaEq2`. -/
@[reducible] def bfRhs2 : MSTerm betaFailSig.toMS (BetaSysVars 0) (.inr ()) :=
  .app BetaFailOp.union (.cons (bfOpenPair .ca .c1) (.cons (bfOpenPair .cb .c0) .nil))

/-- Executable equation `[a 0] [b 1] [c 0] = [a 0] [b 1]`. -/
@[reducible] def betaEq1 : CondEq betaFailSig.toMS where
  vars := BetaSysVars 0; premises := []; sort := .inr ()
  lhs := closeCompTerm (msig := betaFailSig.toMS) bfLhs1
  rhs := closeCompTerm (msig := betaFailSig.toMS) bfRhs1

/-- Executable equation `[a 1] [b 0] [c 1] = [a 1] [b 0]`. -/
@[reducible] def betaEq2 : CondEq betaFailSig.toMS where
  vars := BetaSysVars 0; premises := []; sort := .inr ()
  lhs := closeCompTerm (msig := betaFailSig.toMS) bfLhs2
  rhs := closeCompTerm (msig := betaFailSig.toMS) bfRhs2

/-- Executable equation set `E₁ = {betaEq1, betaEq2}` of `BETA-FAIL`. -/
def betaFailE1 : Set (CondEq betaFailSig.toMS) := {betaEq1, betaEq2}
/-- Unconditional transition `[b 0] => [b 1]`. -/
@[reducible] def betaRl1 : CondTrans betaFailSig :=
  ⟨BetaSysVars 0, [], (), bfPairTerm .cb .c0, bfPairTerm .cb .c1⟩
/-- Unconditional transition `[b 1] => [b 0]`. -/
@[reducible] def betaRl2 : CondTrans betaFailSig :=
  ⟨BetaSysVars 0, [], (), bfPairTerm .cb .c1, bfPairTerm .cb .c0⟩
/-- Unconditional transition `[a 0] [b 0] => [a 1] [b 1]`. -/
@[reducible] def betaRl3 : CondTrans betaFailSig :=
  ⟨BetaSysVars 0, [], (), bfUnionTerm (bfOpenPair .ca .c0) (bfOpenPair .cb .c0),
    bfUnionTerm (bfOpenPair .ca .c1) (bfOpenPair .cb .c1)⟩
/-- Unconditional transition `[a 1] [b 1] => [a 0] [b 0]`. -/
@[reducible] def betaRl4 : CondTrans betaFailSig :=
  ⟨BetaSysVars 0, [], (), bfUnionTerm (bfOpenPair .ca .c1) (bfOpenPair .cb .c1),
    bfUnionTerm (bfOpenPair .ca .c0) (bfOpenPair .cb .c0)⟩
/-- Transition set `Γ = {betaRl1, betaRl2, betaRl3, betaRl4}` of `BETA-FAIL`. -/
def betaFailGamma : Set (CondTrans betaFailSig) := {betaRl1, betaRl2, betaRl3, betaRl4}

/-- Carrier family of the non-empty multiset model `betaFailACMS` of `betaFailE0`. -/
abbrev BetaACCarrier : BetaDataSort ⊕ Unit → Type
  | .inl .uSort => ThreeU | .inl .bSort => TwoB
  | .inr () => { m : Multiset (ThreeU × TwoB) // m ≠ 0 }

lemma bfAdd_ne_zero {m₁ m₂ : Multiset (ThreeU × TwoB)} (hm₁ : m₁ ≠ 0) : m₁ + m₂ ≠ 0 :=
  fun h ↦ hm₁ (Multiset.card_eq_zero.mp (by
    have hc := congrArg Multiset.card h; rw [Multiset.card_add, Multiset.card_zero] at hc; omega))

/-- Canonical non-empty finite multiset algebra modeling `betaFailE0`. -/
@[reducible] def betaFailACMS : MSAlgebra.{0, 0} betaFailSig.toMS where
  carrier := BetaACCarrier
  op {w s} fn args := match w, s, fn, args with
    | _, _, .ca, .nil => .a | _, _, .cb, .nil => .b | _, _, .cc, .nil => .c
    | _, _, .c0, .nil => .b0 | _, _, .c1, .nil => .b1
    | _, _, .pair, .cons u (.cons b .nil) => ⟨{(u, b)}, Multiset.singleton_ne_zero _⟩
    | _, _, .union, .cons m₁ (.cons m₂ .nil) => ⟨m₁.1 + m₂.1, bfAdd_ne_zero m₁.2⟩

lemma betaFailE0_holdsIn_ac : ∀ e ∈ betaFailE0, e.HoldsIn betaFailACMS := by
  rintro e (rfl | rfl) θ _ <;> rw [eval_closeCompTerm, eval_closeCompTerm]
  · exact Subtype.ext (add_assoc _ _ _)
  · exact Subtype.ext (add_comm _ _)

private def bfReifyU : ThreeU → GroundTerm betaFailSig.toMS (.inl .uSort)
  | .a => .app BetaFailOp.ca .nil | .b => .app BetaFailOp.cb .nil | .c => .app BetaFailOp.cc .nil

private def bfReifyB : TwoB → GroundTerm betaFailSig.toMS (.inl .bSort)
  | .b0 => .app BetaFailOp.c0 .nil | .b1 => .app BetaFailOp.c1 .nil

private def bfReifyPair (p : ThreeU × TwoB) : GroundTerm betaFailSig.toMS (.inr ()) :=
  .app BetaFailOp.pair (.cons (bfReifyU p.1) (.cons (bfReifyB p.2) .nil))

private def bfReifyList :
    (l : List (ThreeU × TwoB)) → l ≠ [] → GroundTerm betaFailSig.toMS (.inr ())
  | [], h => False.elim (h rfl) | [p], _ => bfReifyPair p
  | p :: q :: ps, _ =>
      .app BetaFailOp.union (.cons (bfReifyPair p) (.cons (bfReifyList (q :: ps) (by simp)) .nil))

private lemma bfEqCon_assoc (t₁ t₂ t₃ : GroundTerm betaFailSig.toMS (.inr ())) :
    EqCon betaFailE0 (.inr ())
      (.app BetaFailOp.union (.cons (.app BetaFailOp.union (.cons t₁ (.cons t₂ .nil)))
        (.cons t₃ .nil)))
      (.app BetaFailOp.union (.cons t₁ (.cons (.app BetaFailOp.union (.cons t₂ (.cons t₃ .nil)))
        .nil))) :=
  eqCon_closeRule (E := betaFailE0) (Or.inl rfl)
    (fun | .inl _, e => e.elim | .inr (), 0 => t₁ | .inr (), 1 => t₂ | .inr (), 2 => t₃)

private lemma bfEqCon_comm (t₁ t₂ : GroundTerm betaFailSig.toMS (.inr ())) :
    EqCon betaFailE0 (.inr ())
      (.app BetaFailOp.union (.cons t₁ (.cons t₂ .nil)))
      (.app BetaFailOp.union (.cons t₂ (.cons t₁ .nil))) :=
  eqCon_closeRule (E := betaFailE0) (Or.inr rfl)
    (fun | .inl _, e => e.elim | .inr (), 0 => t₁ | .inr (), 1 => t₂)

private lemma bfEqCon_append :
    ∀ (l₁ l₂ : List (ThreeU × TwoB)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      EqCon betaFailE0 (.inr ())
        (.app BetaFailOp.union (.cons (bfReifyList l₁ h₁) (.cons (bfReifyList l₂ h₂) .nil)))
        (bfReifyList (l₁ ++ l₂) (by simp [h₁]))
  | [], _, h₁, _ => False.elim (h₁ rfl) | [_], _ :: _, _, _ => .refl _
  | p :: q :: ps, l₂, _, h₂ =>
      (bfEqCon_assoc (bfReifyPair p) (bfReifyList (q :: ps) (by simp))
        (bfReifyList l₂ h₂)).trans
        (.cong BetaFailOp.union (.cons (.refl _)
          (.cons (bfEqCon_append (q :: ps) l₂ (by simp) h₂) .nil)))

private lemma bfEqCon_swap_head (p q : ThreeU × TwoB) : ∀ (r : List (ThreeU × TwoB)),
    EqCon betaFailE0 (.inr ()) (bfReifyList (p :: q :: r) (by simp))
      (bfReifyList (q :: p :: r) (by simp))
  | [] => bfEqCon_comm (bfReifyPair p) (bfReifyPair q)
  | s :: rs =>
      ((bfEqCon_assoc (bfReifyPair p) (bfReifyPair q)
          (bfReifyList (s :: rs) (by simp))).symm.trans
        (.cong BetaFailOp.union (.cons (bfEqCon_comm (bfReifyPair p) (bfReifyPair q))
          (.cons (.refl _) .nil)))).trans
        (bfEqCon_assoc (bfReifyPair q) (bfReifyPair p) (bfReifyList (s :: rs) (by simp)))

private lemma bfEqCon_perm {l₁ l₂ : List (ThreeU × TwoB)} (hp : List.Perm l₁ l₂) :
    ∀ (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      EqCon betaFailE0 (.inr ()) (bfReifyList l₁ h₁) (bfReifyList l₂ h₂) := by
  induction hp with
  | nil => intro h₁ _; exact False.elim (h₁ rfl)
  | @cons x l₁ l₂ hp' ih =>
      intro _ _
      cases l₁ with
      | nil => cases hp'.nil_eq; exact .refl _
      | cons y ys =>
          cases l₂ with
          | nil => cases hp'.symm.nil_eq
          | cons z zs =>
              exact .cong BetaFailOp.union (.cons (.refl _) (.cons (ih (by simp) (by simp)) .nil))
  | swap x y l => intro _ _; exact bfEqCon_swap_head y x l
  | @trans l₁ l₂ l₃ hp₁ hp₂ ih₁ ih₂ =>
      intro h₁ h₃
      have h₂ : l₂ ≠ [] := fun h ↦ by subst h; exact h₁ hp₁.symm.nil_eq.symm
      exact (ih₁ h₁ h₂).trans (ih₂ h₂ h₃)

private def bfReifyQuot (m : BetaACCarrier (.inr ())) :
    (initialAlgebra betaFailE0).carrier (.inr ()) :=
  Quot.liftOn m.1
    (fun l ↦ if hl : l = [] then Quot.mk (EqCon betaFailE0 (.inr ())) (bfReifyPair (.a, .b0))
      else Quot.mk (EqCon betaFailE0 (.inr ())) (bfReifyList l hl))
    (fun l₁ l₂ hp ↦ by
      by_cases h₁ : l₁ = []
      · subst h₁; have h₂ := hp.nil_eq; subst h₂; rfl
      · have h₂ : l₂ ≠ [] := fun h ↦ by subst h; exact h₁ hp.symm.nil_eq.symm
        simp only [h₁, h₂, ↓reduceDIte]; exact Quot.sound (bfEqCon_perm hp h₁ h₂))

private lemma bfEval_reifyList : ∀ (l : List (ThreeU × TwoB)) (hl : l ≠ []),
    betaFailACMS.eval (bfReifyList l hl) = ⟨(l : Multiset (ThreeU × TwoB)), by simp [hl]⟩
  | [], hl => False.elim (hl rfl) | [(u, b)], _ => by cases u <;> cases b <;> rfl
  | (u, b) :: q :: ps, _ => Subtype.ext <| by
      have hu : betaFailACMS.eval (bfReifyPair (u, b)) =
          ⟨{(u, b)}, Multiset.singleton_ne_zero _⟩ := by cases u <;> cases b <;> rfl
      change (betaFailACMS.eval (bfReifyPair (u, b))).1 +
          (betaFailACMS.eval (bfReifyList (q :: ps) (by simp))).1 = ((u, b) :: q :: ps : Multiset _)
      rw [hu, bfEval_reifyList (q :: ps) (by simp)]; exact Multiset.singleton_add (u, b) _

private def bfTermProp : ∀ u, GroundTerm betaFailSig.toMS u → Prop
  | .inl .uSort, t => Quot.mk (EqCon betaFailE0 _) t = Quot.mk _ (bfReifyU (betaFailACMS.eval t))
  | .inl .bSort, t => Quot.mk (EqCon betaFailE0 _) t = Quot.mk _ (bfReifyB (betaFailACMS.eval t))
  | .inr (), t => Quot.mk (EqCon betaFailE0 _) t = bfReifyQuot (betaFailACMS.eval t)

private lemma bfQuot_union_reify (m₁ m₂ : BetaACCarrier (.inr ())) :
    (initialAlgebra betaFailE0).op BetaFailOp.union
      (.cons (bfReifyQuot m₁) (.cons (bfReifyQuot m₂) .nil)) =
    bfReifyQuot ⟨m₁.1 + m₂.1, bfAdd_ne_zero m₁.2⟩ := by
  rcases m₁ with ⟨m₁, hm₁⟩; rcases m₂ with ⟨m₂, hm₂⟩
  obtain ⟨l₁, rfl⟩ := Quot.exists_rep m₁; obtain ⟨l₂, rfl⟩ := Quot.exists_rep m₂
  have hl₁ : l₁ ≠ [] := by simpa using hm₁
  have hl₂ : l₂ ≠ [] := by simpa using hm₂
  have hl₁₂ : l₁ ++ l₂ ≠ [] := by simp [hl₁]
  change (initialAlgebra betaFailE0).op BetaFailOp.union
      (.cons (if h : l₁ = [] then _ else Quot.mk _ (bfReifyList l₁ h))
        (.cons (if h : l₂ = [] then _ else Quot.mk _ (bfReifyList l₂ h)) .nil)) =
    if h : l₁ ++ l₂ = [] then _ else Quot.mk _ (bfReifyList (l₁ ++ l₂) h)
  simp only [hl₁, hl₂, hl₁₂, ↓reduceDIte]; exact Quot.sound (bfEqCon_append l₁ l₂ hl₁ hl₂)

private lemma bfTermProp_holds {u} (t : GroundTerm betaFailSig.toMS u) : bfTermProp u t := by
  refine MSTerm.recOn_term (P := bfTermProp) (fun e ↦ e.elim) (fun fn args ih ↦ ?_) t
  match fn, args, ih with
  | .ca, .nil, .nil | .cb, .nil, .nil | .cc, .nil, .nil | .c0, .nil, .nil | .c1, .nil, .nil => rfl
  | .pair, .cons tu (.cons tb .nil), .cons hu (.cons hb .nil) =>
      change (initialAlgebra betaFailE0).op BetaFailOp.pair
          (.cons (Quot.mk _ tu) (.cons (Quot.mk _ tb) .nil)) =
        Quot.mk _ (bfReifyPair (betaFailACMS.eval tu, betaFailACMS.eval tb))
      rw [hu, hb]; rfl
  | .union, .cons t₁ (.cons t₂ .nil), .cons h₁ (.cons h₂ .nil) =>
      change (initialAlgebra betaFailE0).op BetaFailOp.union
        (.cons (Quot.mk _ t₁) (.cons (Quot.mk _ t₂) .nil)) =
        bfReifyQuot ⟨(betaFailACMS.eval t₁).1 + (betaFailACMS.eval t₂).1,
          bfAdd_ne_zero (betaFailACMS.eval t₁).2⟩
      rw [h₁, h₂]; exact bfQuot_union_reify _ _

/-- Canonical isomorphism `initialAlgebra betaFailE0 ≅ betaFailACMS` identifying `0_{E₀}` with
non-empty finite multisets over `ThreeU × TwoB`. -/
noncomputable def betaFailInitialIso : MSIso (initialAlgebra betaFailE0) betaFailACMS :=
  msIsoOfBijective (initialAlgebra.lift betaFailE0 betaFailE0_holdsIn_ac) (fun u ↦ ⟨by
    intro q₁ q₂ hq
    obtain ⟨t₁, rfl⟩ := Quot.exists_rep q₁; obtain ⟨t₂, rfl⟩ := Quot.exists_rep q₂
    rw [initialAlgebra.lift_mk, initialAlgebra.lift_mk] at hq
    rcases u with (_ | _) | ⟨⟩ <;>
      exact (bfTermProp_holds t₁).trans (by rw [hq]; exact (bfTermProp_holds t₂).symm),
    fun y ↦ by
      rcases u with (_ | _) | ⟨⟩
      · exact ⟨Quot.mk _ (bfReifyU y), by cases y <;> rfl⟩
      · exact ⟨Quot.mk _ (bfReifyB y), by cases y <;> rfl⟩
      · refine ⟨bfReifyQuot y, ?_⟩
        rcases y with ⟨m, hm⟩; obtain ⟨l, rfl⟩ := Quot.exists_rep m
        have hl : l ≠ [] := by simpa using hm
        change (initialAlgebra.lift betaFailE0 betaFailE0_holdsIn_ac) (Sum.inr ())
          (if h : l = [] then _ else Quot.mk (EqCon betaFailE0 (Sum.inr ())) (bfReifyList l h)) = _
        simp only [hl, ↓reduceDIte, initialAlgebra.lift_mk]; exact bfEval_reifyList l hl⟩)

private lemma bf_op_eq_union : ∀ {w s}, BetaFailOp w s → .inr () ∈ w →
    w = [.inr (), .inr ()] ∧ s = .inr ()
  | _, _, .ca, h | _, _, .cb, h | _, _, .cc, h | _, _, .c0, h | _, _, .c1, h => by cases h
  | _, _, .pair, h => by simp at h
  | _, _, .union, _ => ⟨rfl, rfl⟩

private lemma bfAlgCtx_eval : ∀ {hole out : BetaDataSort ⊕ Unit}
    (c : AlgContext betaFailSig.toMS betaFailACMS hole out) (hhole : hole = .inr ()),
    ∃ hout : out = .inr (), ∃ r : Multiset (ThreeU × TwoB),
      ∀ m : BetaACCarrier hole,
        (cast (congrArg BetaACCarrier hout) (c.eval m)).1 =
          (cast (congrArg BetaACCarrier hhole) m).1 + r
  | _, _, .hole, hhole => ⟨hhole, 0, fun m ↦ (add_zero _).symm⟩
  | hole, _, @AlgContext.step _ _ _ w₁ w₂ _ _ f left sub right, hhole => by
      obtain ⟨rfl, r₀, hr₀⟩ := bfAlgCtx_eval sub hhole
      obtain ⟨hw, rfl⟩ := bf_op_eq_union f (by simp)
      cases w₁ with
      | nil =>
          simp only [List.nil_append, List.cons.injEq, true_and] at hw
          subst hw; cases left; cases right with
          | cons mr rr =>
              cases rr; cases f
              refine ⟨rfl, r₀ + mr.1, fun m ↦ ?_⟩
              have hstep : (AlgContext.step (hole := hole) BetaFailOp.union .nil sub
                  (.cons mr .nil)).eval m =
                  ⟨(sub.eval m).1 + mr.1, bfAdd_ne_zero (sub.eval m).2⟩ := rfl
              have h1 := hr₀ m; rw [cast_eq] at h1
              rw [cast_eq, hstep]; dsimp only; rw [h1, add_assoc]
      | cons u₁ w₁' =>
          cases w₁' with
          | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw
              rcases hw with ⟨rfl, _, rfl⟩
              cases left with | cons ml ll => cases ll; cases right with
              | nil =>
                  cases f
                  refine ⟨rfl, r₀ + ml.1, fun m ↦ ?_⟩
                  have hstep : (AlgContext.step (hole := hole) BetaFailOp.union (.cons ml .nil)
                      sub .nil).eval m = ⟨ml.1 + (sub.eval m).1, bfAdd_ne_zero ml.2⟩ := rfl
                  have h1 := hr₀ m; rw [cast_eq] at h1
                  rw [cast_eq, hstep]; dsimp only; rw [h1, add_comm ml.1, add_assoc]
          | cons _ _ => simp at hw

private def bfPat1 : Multiset (ThreeU × TwoB) := {(.a, .b0), (.b, .b1)}
private def bfPat2 : Multiset (ThreeU × TwoB) := {(.a, .b1), (.b, .b0)}

private lemma bfEqStep_of_rule {lhs rhs : MSTerm betaFailSig.toMS (BetaSysVars 0) (.inr ())}
    (he : CondEq.mk (BetaSysVars 0) [] (Sum.inr ()) (closeCompTerm lhs) (closeCompTerm rhs)
      ∈ betaFailE1)
    {x y : BetaACCarrier (.inr ())} (r : Multiset (ThreeU × TwoB))
    (hx : x.1 = (betaFailACMS.evalTerm (fun | .inl _, e => e.elim | .inr (), i => Fin.elim0 i)
      lhs).1 + r)
    (hy : y.1 = (betaFailACMS.evalTerm (fun | .inl _, e => e.elim | .inr (), i => Fin.elim0 i)
      rhs).1 + r) :
    eqStep betaFailE1 betaFailACMS (.inr ()) x y := by
  let θ : ∀ t, BetaSysVars 0 t → BetaACCarrier t | .inl _, e => e.elim | .inr (), i => Fin.elim0 i
  rcases eq_or_ne r 0 with rfl | hr0
  · have hs := eqStep_closeRule (E₁ := betaFailE1) (B := betaFailACMS) he θ .hole
    have hx' : x = betaFailACMS.evalTerm θ lhs := Subtype.ext (hx.trans (add_zero _))
    have hy' : y = betaFailACMS.evalTerm θ rhs := Subtype.ext (hy.trans (add_zero _))
    rw [hx', hy']; exact hs
  · let c : AlgContext betaFailSig.toMS betaFailACMS (.inr ()) (.inr ()) :=
      @AlgContext.step betaFailSig.toMS betaFailACMS (.inr ()) [] [Sum.inr ()]
        (.inr ()) (.inr ()) BetaFailOp.union .nil .hole (.cons ⟨r, hr0⟩ .nil)
    have hs := eqStep_closeRule (E₁ := betaFailE1) (B := betaFailACMS) he θ c
    have hx' : x = c.eval (betaFailACMS.evalTerm θ lhs) := Subtype.ext hx
    have hy' : y = c.eval (betaFailACMS.evalTerm θ rhs) := Subtype.ext hy
    rw [hx', hy']; exact hs

private lemma bfEqStep_iff {u : BetaDataSort ⊕ Unit} {x y : BetaACCarrier u} :
    eqStep betaFailE1 betaFailACMS u x y ↔
      ∃ h : u = .inr (),
        let xm := (cast (congrArg BetaACCarrier h) x).1
        let ym := (cast (congrArg BetaACCarrier h) y).1
        (∃ r, xm = bfPat1 + {(.c, .b0)} + r ∧ ym = bfPat1 + r) ∨
        (∃ r, xm = bfPat2 + {(.c, .b1)} + r ∧ ym = bfPat2 + r) := by
  constructor
  · rintro ⟨e, he, θ, c, _, hx, hy⟩
    have hstep_val : ∀ {lhs : MSTerm betaFailSig.toMS (BetaSysVars 0) (.inr ())}
        {θ : ∀ t, BetaSysVars 0 t → BetaACCarrier t}
        {c : AlgContext betaFailSig.toMS betaFailACMS (.inr ()) (.inr ())}
        {z : BetaACCarrier (.inr ())}
        (hz : z = c.eval ((betaFailACMS.expandConstants θ).eval (closeCompTerm lhs)))
        {r₀ : Multiset (ThreeU × TwoB)} (hr₀ : ∀ m, (c.eval m).1 = m.1 + r₀)
        (pat : Multiset (ThreeU × TwoB))
        (hp : (betaFailACMS.evalTerm
          (fun | .inl _, e => e.elim | .inr (), i => Fin.elim0 i) lhs).1 = pat),
        z.1 = pat + r₀ := fun {lhs θ c z} hz {r₀} hr₀ pat hp ↦ by
      rw [hz, eval_closeCompTerm, hr₀]
      have hθ : θ = (fun | .inl _, e => e.elim | .inr (), i => Fin.elim0 i) :=
        funext fun t ↦ funext fun i ↦ by
          rcases t with _ | _ <;> first | exact PEmpty.elim i | exact Fin.elim0 i
      rw [hθ]; exact congrArg (· + r₀) hp
    rcases he with rfl | rfl
    · obtain ⟨rfl, r, hr⟩ := bfAlgCtx_eval c rfl; refine ⟨rfl, Or.inl ⟨r, ?_, ?_⟩⟩
      · exact hstep_val hx (fun m ↦ by simpa only [cast_eq] using hr m) _ (by decide)
      · exact hstep_val hy (fun m ↦ by simpa only [cast_eq] using hr m) _ (by decide)
    · obtain ⟨rfl, r, hr⟩ := bfAlgCtx_eval c rfl; refine ⟨rfl, Or.inr ⟨r, ?_, ?_⟩⟩
      · exact hstep_val hx (fun m ↦ by simpa only [cast_eq] using hr m) _ (by decide)
      · exact hstep_val hy (fun m ↦ by simpa only [cast_eq] using hr m) _ (by decide)
  · rintro ⟨rfl, ⟨r, hx, hy⟩ | ⟨r, hx, hy⟩⟩
    · have hl : (betaFailACMS.evalTerm (fun | .inl _, e => e.elim | .inr (), i => Fin.elim0 i)
          bfLhs1).1 = bfPat1 + {(.c, .b0)} := by decide
      have hr : (betaFailACMS.evalTerm (fun | .inl _, e => e.elim | .inr (), i => Fin.elim0 i)
          bfRhs1).1 = bfPat1 := by decide
      exact bfEqStep_of_rule (Or.inl rfl) r (hx.trans (congrArg (· + r) hl.symm))
        (hy.trans (congrArg (· + r) hr.symm))
    · have hl : (betaFailACMS.evalTerm (fun | .inl _, e => e.elim | .inr (), i => Fin.elim0 i)
          bfLhs2).1 = bfPat2 + {(.c, .b1)} := by decide
      have hr : (betaFailACMS.evalTerm (fun | .inl _, e => e.elim | .inr (), i => Fin.elim0 i)
          bfRhs2).1 = bfPat2 := by decide
      exact bfEqStep_of_rule (Or.inr rfl) r (hx.trans (congrArg (· + r) hl.symm))
        (hy.trans (congrArg (· + r) hr.symm))

private lemma bfAC_isTerminating : IsTerminating betaFailE1 betaFailACMS := by
  intro u; rcases u with (_ | _) | ⟨⟩
  · exact wf_of_empty fun _ _ h ↦ by obtain ⟨h', _⟩ := bfEqStep_iff.mp h; cases h'
  · exact wf_of_empty fun _ _ h ↦ by obtain ⟨h', _⟩ := bfEqStep_iff.mp h; cases h'
  · exact Subrelation.wf (fun {y x} h ↦ by
      obtain ⟨_, ⟨r, hx, hy⟩ | ⟨r, hx, hy⟩⟩ := bfEqStep_iff.mp h <;>
        (change Multiset.card y.1 < Multiset.card x.1
         have hx' : x.1 = _ := hx; have hy' : y.1 = _ := hy
         rw [hx', hy']; simp [bfPat1, bfPat2]))
      (InvImage.wf (fun m : BetaACCarrier (.inr ()) ↦ Multiset.card m.1) Nat.lt_wfRel.wf)

private lemma bfMem_of_count_zero {p : ThreeU × TwoB} {q r : Multiset (ThreeU × TwoB)}
    (h0 : Multiset.count p q = 0) (hc : 0 < Multiset.count p (q + r)) : p ∈ r := by
  rw [Multiset.count_add, h0, zero_add] at hc; exact Multiset.count_pos.mp hc

private lemma bfJoin12 {x y z : BetaACCarrier (.inr ())} {r₁ r₂ : Multiset (ThreeU × TwoB)}
    (hx₁ : x.1 = bfPat1 + {(.c, .b0)} + r₁) (hy : y.1 = bfPat1 + r₁)
    (hx₂ : x.1 = bfPat2 + {(.c, .b1)} + r₂) (hz : z.1 = bfPat2 + r₂) :
    ∃ d, eqRewRel betaFailE1 betaFailACMS (.inr ()) y d ∧
      eqRewRel betaFailE1 betaFailACMS (.inr ()) z d := by
  have hc1 : (.c, .b1) ∈ r₁ := by
    have hc : 0 < Multiset.count (.c, .b1) x.1 := by rw [hx₂]; simp [bfPat2]
    rw [hx₁] at hc; exact bfMem_of_count_zero (by decide) hc
  have ha1 : (.a, .b1) ∈ r₁ := by
    have ha : 0 < Multiset.count (.a, .b1) x.1 := by rw [hx₂]; simp [bfPat2]
    rw [hx₁] at ha; exact bfMem_of_count_zero (by decide) ha
  have hb0 : (.b, .b0) ∈ r₁ := by
    have hb : 0 < Multiset.count (.b, .b0) x.1 := by rw [hx₂]; simp [bfPat2]
    rw [hx₁] at hb; exact bfMem_of_count_zero (by decide) hb
  let r' : Multiset (ThreeU × TwoB) := ((r₁.erase (.c, .b1)).erase (.a, .b1)).erase (.b, .b0)
  have ha' : (ThreeU.a, TwoB.b1) ∈ r₁.erase (.c, .b1) :=
    (Multiset.mem_erase_of_ne (by decide)).mpr ha1
  have hb' : (ThreeU.b, TwoB.b0) ∈ (r₁.erase (.c, .b1)).erase (.a, .b1) :=
    (Multiset.mem_erase_of_ne (by decide)).mpr ((Multiset.mem_erase_of_ne (by decide)).mpr hb0)
  have hr₁_split : r₁ = bfPat2 + {(.c, .b1)} + r' := by
    have hp2 : bfPat2 = {(.a, .b1)} + {(.b, .b0)} := by decide
    rw [hp2]
    conv_lhs =>
      rw [(Multiset.cons_erase hc1).symm, (Multiset.cons_erase ha').symm,
          (Multiset.cons_erase hb').symm]
    simp only [← Multiset.singleton_add]; ac_rfl
  have hr₁_eq : bfPat1 + r₁ = (bfPat1 + bfPat2) + {(.c, .b1)} + r' := by rw [hr₁_split]; ac_rfl
  have hr₂_eq : bfPat2 + r₂ = (bfPat1 + bfPat2) + {(.c, .b0)} + r' := by
    have heq' : (bfPat2 + r₂) + {(.c, .b1)} =
        ((bfPat1 + bfPat2) + {(.c, .b0)} + r') + {(.c, .b1)} := by
      calc (bfPat2 + r₂) + {(.c, .b1)} = bfPat2 + {(.c, .b1)} + r₂ := by ac_rfl
        _ = bfPat1 + {(.c, .b0)} + (bfPat2 + {(.c, .b1)} + r') := by rw [← hx₂, hx₁, hr₁_split]
        _ = ((bfPat1 + bfPat2) + {(.c, .b0)} + r') + {(.c, .b1)} := by ac_rfl
    exact Multiset.add_left_inj.mp heq'
  let d : BetaACCarrier (.inr ()) :=
    ⟨(bfPat1 + bfPat2) + r', bfAdd_ne_zero (bfAdd_ne_zero (by simp [bfPat1]))⟩
  refine ⟨d, .single (bfEqStep_iff.mpr ⟨rfl, Or.inr ⟨bfPat1 + r', ?_, ?_⟩⟩),
    .single (bfEqStep_iff.mpr ⟨rfl, Or.inl ⟨bfPat2 + r', ?_, ?_⟩⟩)⟩
  · change y.1 = _; rw [hy, hr₁_eq]; ac_rfl
  · change (bfPat1 + bfPat2) + r' = _; ac_rfl
  · change z.1 = _; rw [hz, hr₂_eq]; ac_rfl
  · change (bfPat1 + bfPat2) + r' = _; ac_rfl

private lemma bfAC_localConfluent : IsLocallyConfluent betaFailE1 betaFailACMS := by
  intro u x y z hxy hxz
  obtain ⟨h, h1⟩ := bfEqStep_iff.mp hxy; subst h; obtain ⟨_, h2⟩ := bfEqStep_iff.mp hxz
  rcases h1 with ⟨r₁, hx₁, hy⟩ | ⟨r₁, hx₁, hy⟩ <;> rcases h2 with ⟨r₂, hx₂, hz⟩ | ⟨r₂, hx₂, hz⟩
  · have hr : r₁ + (bfPat1 + {(.c, .b0)}) = r₂ + (bfPat1 + {(.c, .b0)}) := by
      rw [add_comm r₁, add_comm r₂]; exact hx₁.symm.trans hx₂
    obtain rfl := Multiset.add_left_inj.mp hr
    have hyz : y = z := Subtype.ext (hy.trans hz.symm); subst hyz; exact ⟨y, .refl, .refl⟩
  · exact bfJoin12 hx₁ hy hx₂ hz
  · obtain ⟨d, hzd, hyd⟩ := bfJoin12 hx₂ hz hx₁ hy; exact ⟨d, hyd, hzd⟩
  · have hr : r₁ + (bfPat2 + {(.c, .b1)}) = r₂ + (bfPat2 + {(.c, .b1)}) := by
      rw [add_comm r₁, add_comm r₂]; exact hx₁.symm.trans hx₂
    obtain rfl := Multiset.add_left_inj.mp hr
    have hyz : y = z := Subtype.ext (hy.trans hz.symm); subst hyz; exact ⟨y, .refl, .refl⟩

private lemma bfAC_isConfluent : IsConfluent betaFailE1 betaFailACMS :=
  bfAC_isTerminating.isConfluent_of_isLocallyConfluent bfAC_localConfluent

/-- `betaFailE1` is strongly normalizing modulo AC (`initialAlgebra betaFailE0`). -/
theorem betaFail_isTerminating : IsTerminating betaFailE1 (initialAlgebra betaFailE0) :=
  (msIso_isTerminating_iff betaFailInitialIso).mpr bfAC_isTerminating

/-- `betaFailE1` is confluent modulo AC (`initialAlgebra betaFailE0`). -/
theorem betaFail_isConfluent : IsConfluent betaFailE1 (initialAlgebra betaFailE0) :=
  (msIso_isConfluent_iff betaFailInitialIso).mpr bfAC_isConfluent

private lemma bfSysCtx_eval : ∀ (c : SysAlgContext betaFailSig betaFailACMS () ()),
    ∃ r : Multiset (ThreeU × TwoB), ∀ m : BetaACCarrier (.inr ()), (c.eval m).1 = m.1 + r
  | .hole => ⟨0, fun m ↦ (add_zero _).symm⟩
  | @SysAlgContext.step _ _ _ w₁ w₂ _ _ f left sub right => by
      obtain ⟨r₀, hr₀⟩ := bfSysCtx_eval sub
      obtain ⟨hw, _⟩ := bf_op_eq_union f (by simp)
      cases w₁ with
      | nil =>
          simp only [List.nil_append, List.cons.injEq, true_and] at hw
          subst hw; cases left; cases right with
          | cons mr rr =>
              cases rr; cases f
              refine ⟨r₀ + mr.1, fun m ↦ ?_⟩
              have hstep : (SysAlgContext.step BetaFailOp.union .nil sub
                  (.cons mr .nil)).eval m =
                  ⟨(sub.eval m).1 + mr.1, bfAdd_ne_zero (sub.eval m).2⟩ := rfl
              rw [hstep]; dsimp only; rw [hr₀ m, add_assoc]
      | cons u₁ w₁' =>
          cases w₁' with
          | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw
              rcases hw with ⟨rfl, _, rfl⟩
              cases left with | cons ml ll => cases ll; cases right with
              | nil =>
                  cases f
                  refine ⟨r₀ + ml.1, fun m ↦ ?_⟩
                  have hstep : (SysAlgContext.step BetaFailOp.union (.cons ml .nil) sub .nil).eval
                      m = ⟨ml.1 + (sub.eval m).1, bfAdd_ne_zero ml.2⟩ := rfl
                  rw [hstep]; dsimp only; rw [hr₀ m, add_comm ml.1, add_assoc]
          | cons _ _ => simp at hw

private lemma bfRewStep_count_c_eq {m₁ m₂ : BetaACCarrier (.inr ())}
    (h : rewStep betaFailGamma betaFailACMS () m₁ m₂) (b : TwoB) :
    Multiset.count (.c, b) m₂.1 = Multiset.count (.c, b) m₁.1 := by
  rcases h with ⟨_, γ, hγ, θ, c, _, _, rfl, rfl⟩
  obtain ⟨r, hr⟩ := bfSysCtx_eval c
  have hlhs := hr ((betaFailACMS.expandConstants θ).eval γ.lhs)
  have hrhs := hr ((betaFailACMS.expandConstants θ).eval γ.rhs)
  rcases hγ with rfl | rfl | rfl | rfl <;>
    (change Multiset.count (.c, b) (c.eval _).1 = Multiset.count (.c, b) (c.eval _).1
     rw [hlhs, hrhs]; cases b <;>
       simp [bfPairTerm, bfUnionTerm, bfOpenPair, eval_closeCompTerm])

private lemma bfEqStep_count_c_le {m₁ m₂ : BetaACCarrier (.inr ())}
    (h : eqStep betaFailE1 betaFailACMS (.inr ()) m₁ m₂) (b : TwoB) :
    Multiset.count (.c, b) m₂.1 ≤ Multiset.count (.c, b) m₁.1 := by
  obtain ⟨_, ⟨r, hx, hy⟩ | ⟨r, hx, hy⟩⟩ := bfEqStep_iff.mp h
  · have hx' : m₁.1 = bfPat1 + {(.c, .b0)} + r := hx; have hy' : m₂.1 = bfPat1 + r := hy
    rw [hx', hy']; cases b <;> simp [bfPat1]
  · have hx' : m₁.1 = bfPat2 + {(.c, .b1)} + r := hx; have hy' : m₂.1 = bfPat2 + r := hy
    rw [hx', hy']; cases b <;> simp [bfPat2]

private lemma bfEqRewRel_count_c_le {m₁ m₂ : BetaACCarrier (.inr ())}
    (h : eqRewRel betaFailE1 betaFailACMS (.inr ()) m₁ m₂) (b : TwoB) :
    Multiset.count (.c, b) m₂.1 ≤ Multiset.count (.c, b) m₁.1 := by
  induction h with
  | refl => exact le_rfl | tail _ hs ih => exact (bfEqStep_count_c_le hs b).trans ih

private lemma bfNfRewRel_count_c_le
    {n₁ n₂ : (eqNFAlgebra betaFailE1 bfAC_isTerminating).toMS.carrier (.inr ())}
    (h : nfRewRel betaFailGamma (eqNFHom bfAC_isConfluent bfAC_isTerminating) () n₁ n₂)
    (b : TwoB) :
    Multiset.count (.c, b) n₂.1.1 ≤ Multiset.count (.c, b) n₁.1.1 := by
  induction h with
  | refl => exact le_rfl
  | @tail x m _ hs ih =>
      rcases hs with ⟨b₂, hb₂, rfl⟩
      have hc1 : Multiset.count (.c, b)
          (eqNFHom bfAC_isConfluent bfAC_isTerminating (.inr ()) b₂).1.1 ≤
          Multiset.count (.c, b) b₂.1 :=
        bfEqRewRel_count_c_le (normalFormOf_spec bfAC_isTerminating (.inr ()) b₂) b
      rw [bfRewStep_count_c_eq hb₂ b] at hc1; exact hc1.trans ih

private lemma bfIsNF_of_check {m : BetaACCarrier (.inr ())}
    (h1 : ¬ (Multiset.count (.a, .b0) m.1 > 0 ∧ Multiset.count (.b, .b1) m.1 > 0 ∧
      Multiset.count (.c, .b0) m.1 > 0))
    (h2 : ¬ (Multiset.count (.a, .b1) m.1 > 0 ∧ Multiset.count (.b, .b0) m.1 > 0 ∧
      Multiset.count (.c, .b1) m.1 > 0)) :
    IsNormalForm betaFailE1 betaFailACMS (.inr ()) m := by
  intro y hy
  obtain ⟨_, ⟨r, hx, _⟩ | ⟨r, hx, _⟩⟩ := bfEqStep_iff.mp hy
  · have hx' : m.1 = bfPat1 + {(.c, .b0)} + r := hx
    exact h1 ⟨by rw [hx']; simp [bfPat1], by rw [hx']; simp [bfPat1], by rw [hx']; simp [bfPat1]⟩
  · have hx' : m.1 = bfPat2 + {(.c, .b1)} + r := hx
    exact h2 ⟨by rw [hx']; simp [bfPat2], by rw [hx']; simp [bfPat2], by rw [hx']; simp [bfPat2]⟩

private lemma bfPairStep {lhs rhs : MSTerm betaFailSig.toMS (BetaSysVars 0) (.inr ())}
    (hγ : ⟨BetaSysVars 0, [], (), closeCompTerm lhs, closeCompTerm rhs⟩ ∈ betaFailGamma)
    (rem : BetaACCarrier (.inr ())) {m₁ m₂ : BetaACCarrier (.inr ())}
    (h1 : m₁.1 = (betaFailACMS.evalTerm (fun | .inl _, e => e.elim | .inr (), i => Fin.elim0 i)
      lhs).1 + rem.1)
    (h2 : m₂.1 = (betaFailACMS.evalTerm (fun | .inl _, e => e.elim | .inr (), i => Fin.elim0 i)
      rhs).1 + rem.1) :
    rewStep betaFailGamma betaFailACMS () m₁ m₂ := by
  let θ : ∀ u, BetaSysVars 0 u → BetaACCarrier u | .inl _, e => e.elim | .inr (), i => Fin.elim0 i
  let ctx : SysAlgContext betaFailSig betaFailACMS () () :=
    @SysAlgContext.step betaFailSig betaFailACMS () [] [Sum.inr ()] () ()
      BetaFailOp.union .nil .hole (.cons rem .nil)
  refine ⟨0, _, hγ, θ, ctx,
    (fun a ha ↦ by change a ∈ POAAtom.eqSet [] at ha; rw [POAAtom.mem_eqSet_iff] at ha; cases ha),
    (fun a ha ↦ by
      change a ∈ POAAtom.transSet [] at ha; rw [POAAtom.mem_transSet_iff] at ha; cases ha),
    Subtype.ext ?_, Subtype.ext ?_⟩
  · exact h1.trans (congrArg (fun z ↦ z.1 + rem.1)
      (betaFailACMS.expandConstants_eval_equivGroundAddConstants θ lhs).symm)
  · exact h2.trans (congrArg (fun z ↦ z.1 + rem.1)
      (betaFailACMS.expandConstants_eval_equivGroundAddConstants θ rhs).symm)

private lemma bfInitial_rewStep_of_ac {m₁ m₂ : BetaACCarrier (.inr ())}
    (h : rewStep betaFailGamma betaFailACMS () m₁ m₂) :
    rewStep betaFailGamma (initialAlgebra betaFailE0) ()
      (betaFailInitialIso.inv (.inr ()) m₁) (betaFailInitialIso.inv (.inr ()) m₂) := by
  rw [msIso_rewStep_iff betaFailInitialIso]
  rw [betaFailInitialIso.inv_hom_apply, betaFailInitialIso.inv_hom_apply]; exact h

private noncomputable def bfLiftNF (m : BetaACCarrier (.inr ()))
    (hnf : IsNormalForm betaFailE1 betaFailACMS (.inr ()) m) :
    (eqNFAlgebra betaFailE1 betaFail_isTerminating).toMS.carrier (.inr ()) :=
  ⟨betaFailInitialIso.inv (.inr ()) m, (msIso_isNormalForm_iff betaFailInitialIso.symm).mp hnf⟩

private lemma bfInit_beta_eq {m₁ m₂ : BetaACCarrier (.inr ())}
    (h₂ : IsNormalForm betaFailE1 betaFailACMS (.inr ()) m₂)
    (heq : eqNFHom bfAC_isConfluent bfAC_isTerminating (.inr ()) m₁ = ⟨m₂, h₂⟩) :
    betaFailInitialIso.hom (.inr ())
      (eqNFHom betaFail_isConfluent betaFail_isTerminating (.inr ())
        (betaFailInitialIso.inv (.inr ()) m₁)).1 = m₂ := by
  rw [← msIso_eqNFHom_apply_eq betaFailInitialIso betaFail_isConfluent betaFail_isTerminating
    bfAC_isConfluent bfAC_isTerminating, betaFailInitialIso.inv_hom_apply, heq]

/-- Explicit counterexample to `β`-coherence in `BETA-FAIL`: `t = [a 0][b 1][c 0]` steps to
`t' = [a 0][b 0][c 0]`, `⟦t⟧ = [a 0][b 1]`, `⟦t'⟧ = [a 0][b 0][c 0]`, and `⟦t⟧` cannot reach `⟦t'⟧`
under `nfRewRel` (nor can any `rewRel`-successor of `⟦t⟧` normalize to `⟦t'⟧`). -/
theorem betaFail_coherence_counterexample :
    ∃ t t' : (initialAlgebra betaFailE0).carrier (.inr ()),
      rewStep betaFailGamma (initialAlgebra betaFailE0) () t t' ∧
      ¬ nfRewRel betaFailGamma (eqNFHom betaFail_isConfluent betaFail_isTerminating) ()
        (eqNFHom betaFail_isConfluent betaFail_isTerminating (.inr ()) t)
        (eqNFHom betaFail_isConfluent betaFail_isTerminating (.inr ()) t') := by
  let mT : BetaACCarrier (.inr ()) := ⟨{(ThreeU.a, TwoB.b0), (.b, .b1), (.c, .b0)}, by simp⟩
  let mT' : BetaACCarrier (.inr ()) := ⟨{(ThreeU.a, TwoB.b0), (.b, .b0), (.c, .b0)}, by simp⟩
  let mN : BetaACCarrier (.inr ()) := ⟨{(ThreeU.a, TwoB.b0), (.b, .b1)}, by simp⟩
  let rem : BetaACCarrier (.inr ()) := ⟨{(ThreeU.a, TwoB.b0), (.c, .b0)}, by simp⟩
  have hnfN : IsNormalForm betaFailE1 betaFailACMS (.inr ()) mN :=
    bfIsNF_of_check (by decide) (by decide)
  have hnfT' : IsNormalForm betaFailE1 betaFailACMS (.inr ()) mT' :=
    bfIsNF_of_check (by decide) (by decide)
  have heqT : eqNFHom bfAC_isConfluent bfAC_isTerminating (.inr ()) mT = ⟨mN, hnfN⟩ :=
    normalFormOf_unique bfAC_isConfluent bfAC_isTerminating
      (.single (bfEqStep_iff.mpr ⟨rfl, Or.inl ⟨0, by simp [mT, bfPat1], by simp [mN, bfPat1]⟩⟩))
      hnfN
  have heqT' : eqNFHom bfAC_isConfluent bfAC_isTerminating (.inr ()) mT' = ⟨mT', hnfT'⟩ :=
    normalFormOf_eq_self bfAC_isTerminating hnfT'
  refine ⟨betaFailInitialIso.inv (.inr ()) mT, betaFailInitialIso.inv (.inr ()) mT',
    bfInitial_rewStep_of_ac (bfPairStep (Or.inr (Or.inl rfl)) rem (by decide) (by decide)), ?_⟩
  intro hrel
  have hrelAC := (msIso_nfRewRel_eqNFHom_iff betaFailInitialIso
    betaFail_isConfluent betaFail_isTerminating bfAC_isConfluent bfAC_isTerminating).mp hrel
  have h1 : (⟨betaFailInitialIso.hom (.inr ())
      (eqNFHom betaFail_isConfluent betaFail_isTerminating (.inr ())
        (betaFailInitialIso.inv (.inr ()) mT)).1,
      (msIso_isNormalForm_iff betaFailInitialIso).mp
        (eqNFHom betaFail_isConfluent betaFail_isTerminating (.inr ())
          (betaFailInitialIso.inv (.inr ()) mT)).2⟩ :
      (eqNFAlgebra betaFailE1 bfAC_isTerminating).toMS.carrier (.inr ())) = ⟨mN, hnfN⟩ :=
    Subtype.ext (bfInit_beta_eq hnfN heqT)
  have h2 : (⟨betaFailInitialIso.hom (.inr ())
      (eqNFHom betaFail_isConfluent betaFail_isTerminating (.inr ())
        (betaFailInitialIso.inv (.inr ()) mT')).1,
      (msIso_isNormalForm_iff betaFailInitialIso).mp
        (eqNFHom betaFail_isConfluent betaFail_isTerminating (.inr ())
          (betaFailInitialIso.inv (.inr ()) mT')).2⟩ :
      (eqNFAlgebra betaFailE1 bfAC_isTerminating).toMS.carrier (.inr ())) = ⟨mT', hnfT'⟩ :=
    Subtype.ext (bfInit_beta_eq hnfT' heqT')
  change nfRewRel betaFailGamma (eqNFHom bfAC_isConfluent bfAC_isTerminating) () _ _ at hrelAC
  rw [h1, h2] at hrelAC
  have hcnt : Multiset.count (.c, .b0) mT'.1 ≤ Multiset.count (.c, .b0) mN.1 :=
    bfNfRewRel_count_c_le hrelAC .b0
  have hm : Multiset.count (.c, .b0) mT'.1 = 1 := by decide
  have hn : Multiset.count (.c, .b0) mN.1 = 0 := by decide
  omega

/-- `betaFailGamma` is not coherent with respect to `eqNFHom` on `initialAlgebra betaFailE0`. -/
theorem betaFail_not_isCoherent :
    ¬ IsCoherent betaFailGamma (eqNFHom betaFail_isConfluent betaFail_isTerminating) := by
  intro hCoh; obtain ⟨t, t', hstep, hnot⟩ := betaFail_coherence_counterexample
  exact hnot (hCoh () t t' hstep)

/-- In `BETA-FAIL`, multiset union in `(eqNFAlgebra betaFailE1 betaFail_isTerminating).toMS` is
not monotone with respect to `nfRewRel`: `[a 0][b 0][c 0] ⇒_{Γ/⟦_⟧} [a 0][b 1]`, yet taking the
normal-form union with `[a 1][c 1]` yields `[a 0][a 1][b 0][c 0]` and `[a 0][a 1][b 1][c 1]`,
which are unrelated under `nfRewRel`. -/
theorem betaFail_not_monotone_union :
    let N := eqNFAlgebra betaFailE1 betaFail_isTerminating
    let β := eqNFHom betaFail_isConfluent betaFail_isTerminating
    ∃ n₁ n₂ w : N.toMS.carrier (.inr ()),
      nfStep betaFailGamma β () n₁ n₂ ∧
      ¬ nfRewRel betaFailGamma β ()
        (N.toMS.op .union (.cons n₁ (.cons w .nil)))
        (N.toMS.op .union (.cons n₂ (.cons w .nil))) := by
  intro N β
  let m1 : BetaACCarrier (.inr ()) := ⟨{(ThreeU.a, TwoB.b0), (.b, .b0), (.c, .b0)}, by simp⟩
  let mMid : BetaACCarrier (.inr ()) := ⟨{(ThreeU.a, TwoB.b0), (.b, .b1), (.c, .b0)}, by simp⟩
  let m2 : BetaACCarrier (.inr ()) := ⟨{(ThreeU.a, TwoB.b0), (.b, .b1)}, by simp⟩
  let mw : BetaACCarrier (.inr ()) := ⟨{(ThreeU.a, TwoB.b1), (.c, .b1)}, by simp⟩
  let mL : BetaACCarrier (.inr ()) :=
    ⟨{(ThreeU.a, TwoB.b0), (.a, .b1), (.b, .b0), (.c, .b0)}, by simp⟩
  let mR : BetaACCarrier (.inr ()) :=
    ⟨{(ThreeU.a, TwoB.b0), (.a, .b1), (.b, .b1), (.c, .b1)}, by simp⟩
  let rem : BetaACCarrier (.inr ()) := ⟨{(ThreeU.a, TwoB.b0), (.c, .b0)}, by simp⟩
  have hnf1 : IsNormalForm betaFailE1 betaFailACMS (.inr ()) m1 :=
    bfIsNF_of_check (by decide) (by decide)
  have hnf2 : IsNormalForm betaFailE1 betaFailACMS (.inr ()) m2 :=
    bfIsNF_of_check (by decide) (by decide)
  have hnfw : IsNormalForm betaFailE1 betaFailACMS (.inr ()) mw :=
    bfIsNF_of_check (by decide) (by decide)
  have hnfL : IsNormalForm betaFailE1 betaFailACMS (.inr ()) mL :=
    bfIsNF_of_check (by decide) (by decide)
  have hnfR : IsNormalForm betaFailE1 betaFailACMS (.inr ()) mR :=
    bfIsNF_of_check (by decide) (by decide)
  have hβMid : eqNFHom bfAC_isConfluent bfAC_isTerminating (.inr ()) mMid = ⟨m2, hnf2⟩ :=
    normalFormOf_unique bfAC_isConfluent bfAC_isTerminating
      (.single (bfEqStep_iff.mpr ⟨rfl, Or.inl ⟨0, by simp [mMid, bfPat1], by simp [m2, bfPat1]⟩⟩))
      hnf2
  refine ⟨bfLiftNF m1 hnf1, bfLiftNF m2 hnf2, bfLiftNF mw hnfw,
    ⟨betaFailInitialIso.inv (.inr ()) mMid,
      bfInitial_rewStep_of_ac (bfPairStep (Or.inl rfl) rem (by decide) (by decide)),
      Subtype.ext ((betaFailInitialIso.bijective (.inr ())).1
        ((bfInit_beta_eq hnf2 hβMid).trans (betaFailInitialIso.inv_hom_apply (.inr ()) m2).symm))⟩,
    ?_⟩
  intro hrel
  have hrelAC := (msIso_nfRewRel_eqNFHom_iff betaFailInitialIso
    betaFail_isConfluent betaFail_isTerminating bfAC_isConfluent bfAC_isTerminating).mp hrel
  have hβL : eqNFHom bfAC_isConfluent bfAC_isTerminating (.inr ())
      (betaFailACMS.op BetaFailOp.union (.cons m1 (.cons mw .nil))) = ⟨mL, hnfL⟩ :=
    normalFormOf_unique bfAC_isConfluent bfAC_isTerminating
      (.single (bfEqStep_iff.mpr ⟨rfl, Or.inr ⟨{(ThreeU.a, TwoB.b0), (.c, .b0)},
        by change m1.1 + mw.1 = _; decide, by change mL.1 = _; decide⟩⟩)) hnfL
  have hβR : eqNFHom bfAC_isConfluent bfAC_isTerminating (.inr ())
      (betaFailACMS.op BetaFailOp.union (.cons m2 (.cons mw .nil))) = ⟨mR, hnfR⟩ := by
    have heqR : betaFailACMS.op BetaFailOp.union (.cons m2 (.cons mw .nil)) = mR :=
      Subtype.ext (by change m2.1 + mw.1 = mR.1; decide)
    rw [heqR]; exact normalFormOf_eq_self bfAC_isTerminating hnfR
  have hU : ∀ (mx : BetaACCarrier (.inr ()))
      (hnfx : IsNormalForm betaFailE1 betaFailACMS (.inr ()) mx) (mRes : BetaACCarrier (.inr ()))
      (hnfRes : IsNormalForm betaFailE1 betaFailACMS (.inr ()) mRes),
      eqNFHom bfAC_isConfluent bfAC_isTerminating (.inr ())
        (betaFailACMS.op BetaFailOp.union (.cons mx (.cons mw .nil))) = ⟨mRes, hnfRes⟩ →
      betaFailInitialIso.hom (.inr ())
        (N.toMS.op .union (.cons (bfLiftNF mx hnfx) (.cons (bfLiftNF mw hnfw) .nil))).1 = mRes := by
    intro mx hnfx mRes hnfRes hβRes
    change betaFailInitialIso.hom (.inr ())
      (β (.inr ()) ((initialAlgebra betaFailE0).op BetaFailOp.union
        (.cons (betaFailInitialIso.inv (.inr ()) mx)
          (.cons (betaFailInitialIso.inv (.inr ()) mw) .nil)))).1 = mRes
    rw [← msIso_eqNFHom_apply_eq betaFailInitialIso betaFail_isConfluent betaFail_isTerminating
      bfAC_isConfluent bfAC_isTerminating, betaFailInitialIso.hom.map_op]
    change (eqNFHom bfAC_isConfluent bfAC_isTerminating (.inr ())
      (betaFailACMS.op BetaFailOp.union
        (.cons (betaFailInitialIso.hom (.inr ()) (betaFailInitialIso.inv (.inr ()) mx))
          (.cons (betaFailInitialIso.hom (.inr ()) (betaFailInitialIso.inv (.inr ()) mw))
            .nil)))).1 = mRes
    rw [betaFailInitialIso.inv_hom_apply, betaFailInitialIso.inv_hom_apply, hβRes]
  have hsubL : (⟨betaFailInitialIso.hom (.inr ())
      (N.toMS.op .union (.cons (bfLiftNF m1 hnf1) (.cons (bfLiftNF mw hnfw) .nil))).1,
      (msIso_isNormalForm_iff betaFailInitialIso).mp
        (N.toMS.op .union (.cons (bfLiftNF m1 hnf1) (.cons (bfLiftNF mw hnfw) .nil))).2⟩ :
      (eqNFAlgebra betaFailE1 bfAC_isTerminating).toMS.carrier (.inr ())) = ⟨mL, hnfL⟩ :=
    Subtype.ext (hU m1 hnf1 mL hnfL hβL)
  have hsubR : (⟨betaFailInitialIso.hom (.inr ())
      (N.toMS.op .union (.cons (bfLiftNF m2 hnf2) (.cons (bfLiftNF mw hnfw) .nil))).1,
      (msIso_isNormalForm_iff betaFailInitialIso).mp
        (N.toMS.op .union (.cons (bfLiftNF m2 hnf2) (.cons (bfLiftNF mw hnfw) .nil))).2⟩ :
      (eqNFAlgebra betaFailE1 bfAC_isTerminating).toMS.carrier (.inr ())) = ⟨mR, hnfR⟩ :=
    Subtype.ext (hU m2 hnf2 mR hnfR hβR)
  change nfRewRel betaFailGamma (eqNFHom bfAC_isConfluent bfAC_isTerminating) () _ _ at hrelAC
  rw [hsubL, hsubR] at hrelAC
  have hcnt : Multiset.count (.c, .b1) mR.1 ≤ Multiset.count (.c, .b1) mL.1 :=
    bfNfRewRel_count_c_le hrelAC .b1
  have hr : Multiset.count (.c, .b1) mR.1 = 1 := by decide
  have hl : Multiset.count (.c, .b1) mL.1 = 0 := by decide
  omega

end Papers.arxiv_2204_12133
