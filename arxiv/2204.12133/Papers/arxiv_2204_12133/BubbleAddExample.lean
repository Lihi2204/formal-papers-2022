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

public import Papers.arxiv_2204_12133.CompBubbleExample

/-!
# Addition-Extended `BUBBLE-SORT`: Non-Trivial `β`-Coherence and Section 5 Errata

Formalization of the addition-extended `BUBBLE-SORT` example ( Part 2)
from Section 5.2 of Răzvan Diaconescu, *Non-deterministic Algebraic Rewriting as Adjunction*
(`arXiv:2204.12133v1`), under standard Lean axioms:
- Disproofs showing that moving the erasing `NAT` inequalities into `E₀` yields `eqStep`
  self-loops on `true` and `false` (`bubbleAdd_eqStep_true_self`, `bubbleAdd_eqStep_false_self`),
  so `¬ IsTerminating bubbleAddE1 (initialAlgebra bubbleAddE0)` (`not_bubbleAdd_isTerminating`),
  `true`/`false` are not normal forms (`not_bubbleAdd_isNormalForm_true`,
  `not_bubbleAdd_isNormalForm_false`), `eqNFAlgebra`/`eqNFHom` cannot be constructed, and
  `HasNoJunk` fails on `0_{E₀}` (`not_bubbleAdd_hasNoJunk_E0`);
- The intended abstract `NFHom` repair: addition-normal-form algebra `bubbleAddNF`, homomorphism
  `bubbleAddBeta` (`bubbleAddBeta_eqRewRel`, `bubbleAdd_subset_isNormalForm_nat_list`), strict
  non-identity (`bubbleAddBeta_ne_id`), non-emptiness of `rewStep` (`bubbleAdd_rewStep_nonempty`),
  and non-trivial `β`-coherence (`bubbleAdd_isCoherent`).

## Main declarations

- `Papers.arxiv_2204_12133.bubbleAddSig`, `Papers.arxiv_2204_12133.bubbleAddE0`,
  `Papers.arxiv_2204_12133.bubbleAddE1`, `Papers.arxiv_2204_12133.bubbleAddGamma`,
  `Papers.arxiv_2204_12133.bubbleAddNF`, `Papers.arxiv_2204_12133.bubbleAddBeta`,
  `Papers.arxiv_2204_12133.bubbleAddBeta_eqRewRel`,
  `Papers.arxiv_2204_12133.bubbleAdd_subset_isNormalForm_nat_list`,
  `Papers.arxiv_2204_12133.bubbleAddBeta_ne_id`,
  `Papers.arxiv_2204_12133.bubbleAdd_rewStep_nonempty`,
  `Papers.arxiv_2204_12133.bubbleAdd_isCoherent`,
  `Papers.arxiv_2204_12133.bubbleAdd_eqStep_true_self`,
  `Papers.arxiv_2204_12133.bubbleAdd_eqStep_false_self`,
  `Papers.arxiv_2204_12133.not_bubbleAdd_isTerminating`,
  `Papers.arxiv_2204_12133.not_bubbleAdd_isNormalForm_true`,
  `Papers.arxiv_2204_12133.not_bubbleAdd_isNormalForm_false`,
  `Papers.arxiv_2204_12133.not_bubbleAdd_hasNoJunk_E0`

## Source correspondence

- `RewAdj.tex` (`arXiv:2204.12133v1`), Section 5.2 & 5.4:
  - Example (, lines 2063–2112) & Boolean protection
    (lines 2458–2465): `bubbleAdd*`.

## Formalization Notes

See `README.md#formalization-notes` items 8–9: because `0 < s n = true` and `n < 0 = false` in
`bubbleAddE0` erase variables, `eqStep bubbleAddE1 (initialAlgebra bubbleAddE0)` has self-loops on
`true` and `false` (`not_bubbleAdd_isTerminating`), so `eqNFHom` fails to exist and `bubbleAddNF` /
`bubbleAddBeta` supplies the abstract `NFHom` repair; moreover `not_bubbleAdd_hasNoJunk_E0`
disproves `HasNoJunk` on `initialAlgebra bubbleAddE0`.
-/

@[expose] public section

namespace Papers.arxiv_2204_12133

open ManySortedAlgebra

universe u v

/-! ### 3. Addition-Extended `BUBBLE-SORT`: Non-Trivial `β`-Coherence -/

/-- Operations of addition-extended `BUBBLE-SORT`, extending `CompBubbleOp` with `_+_`. -/
inductive BubbleAddOp :
    List (CompBubbleDataSort ⊕ Unit) → CompBubbleDataSort ⊕ Unit → Type where
  /-- Base operations from `CompBubbleOp`. -/ | base {w u} : CompBubbleOp w u → BubbleAddOp w u
  /-- Binary addition `add : nat × nat → nat`. -/
  | add : BubbleAddOp [.inl .nat, .inl .nat] (.inl .nat)

/-- Preordered signature of addition-extended `BUBBLE-SORT`. -/
@[reducible] def bubbleAddSig : POASignature.{0} := ⟨CompBubbleDataSort, Unit, BubbleAddOp⟩
/-- List associativity equation over `bubbleAddSig`. -/
@[reducible] def baAssocEq : CondEq bubbleAddSig.toMS := mkAssocEq (BubbleAddOp.base .append)
/-- Equation `(0 < s n) = true` over `bubbleAddSig`. -/
@[reducible] def baLt0sEq : CondEq bubbleAddSig.toMS :=
  mkLt0sEq (BubbleAddOp.base .zero) (BubbleAddOp.base .succ)
    (BubbleAddOp.base .btrue) (BubbleAddOp.base .lt)
/-- Equation `(n < 0) = false` over `bubbleAddSig`. -/
@[reducible] def baLt0Eq : CondEq bubbleAddSig.toMS :=
  mkLt0Eq (BubbleAddOp.base .zero) (BubbleAddOp.base .bfalse) (BubbleAddOp.base .lt)
/-- Equation `(s m < s n) = (m < n)` over `bubbleAddSig`. -/
@[reducible] def baLtssEq : CondEq bubbleAddSig.toMS :=
  mkLtssEq (BubbleAddOp.base .succ) (BubbleAddOp.base .lt)
/-- Structural equations `E₀` of addition-extended `BUBBLE-SORT`. -/
def bubbleAddE0 : Set (CondEq bubbleAddSig.toMS) := {baAssocEq, baLt0sEq, baLt0Eq, baLtssEq}

/-- Equation `m + 0 = m` in `bubbleAddSig`. -/
@[reducible] def bubbleAddZeroRightEq : CondEq bubbleAddSig.toMS where
  vars := CompOneNatVars; premises := []; sort := .inl .nat
  lhs := closeCompTerm (msig := bubbleAddSig.toMS) (X := CompOneNatVars)
    (.app BubbleAddOp.add (.cons (.var ()) (.cons (.app (BubbleAddOp.base .zero) .nil) .nil)))
  rhs := closeCompTerm (msig := bubbleAddSig.toMS) (X := CompOneNatVars) (.var ())

/-- Equation `m + s n = s (m + n)` in `bubbleAddSig`. -/
@[reducible] def bubbleAddSuccRightEq : CondEq bubbleAddSig.toMS where
  vars := CompTwoNatVars; premises := []; sort := .inl .nat
  lhs := closeCompTerm (msig := bubbleAddSig.toMS) (X := CompTwoNatVars)
    (.app BubbleAddOp.add (.cons (.var false)
      (.cons (.app (BubbleAddOp.base .succ) (.cons (.var true) .nil)) .nil)))
  rhs := closeCompTerm (msig := bubbleAddSig.toMS) (X := CompTwoNatVars)
    (.app (BubbleAddOp.base .succ)
      (.cons (.app BubbleAddOp.add (.cons (.var false) (.cons (.var true) .nil))) .nil))

/-- Executable addition equations `E₁ = {m + 0 = m, m + s n = s (m + n)}`. -/
def bubbleAddE1 : Set (CondEq bubbleAddSig.toMS) := {bubbleAddZeroRightEq, bubbleAddSuccRightEq}

/-- Conditional swap rule of addition-extended `BUBBLE-SORT`. -/
@[reducible] def bubbleAddSwapRule : CondTrans bubbleAddSig :=
  mkSwapRule (BubbleAddOp.base .btrue) (BubbleAddOp.base .lt)
    (BubbleAddOp.base .elem) (BubbleAddOp.base .append)

/-- Transition set `Γ` of addition-extended `BUBBLE-SORT`. -/
def bubbleAddGamma : Set (CondTrans bubbleAddSig) := {bubbleAddSwapRule}

/-- Evaluation model for addition-extended `BUBBLE-SORT` interpreting `nat ↦ ℕ` with `+`,
`bool ↦ Bool` with `<`, and `list ↦ { l : List (Option ℕ) // l ≠ [] }` with `++`. -/
@[reducible] def bubbleAddNFModel : MSAlgebra.{0, 0} bubbleAddSig.toMS where
  carrier
    | .inl .nat => ℕ | .inl .bool => Bool | .inr () => { l : List (Option ℕ) // l ≠ [] }
  op {w s} fn args := match w, s, fn, args with
    | _, _, .base .zero, .nil => 0 | _, _, .base .succ, .cons n .nil => n + 1
    | _, _, .base .btrue, .nil => true | _, _, .base .bfalse, .nil => false
    | _, _, .base .lt, .cons m (.cons n .nil) => decide (m < n)
    | _, _, .base .elem, .cons n .nil => ⟨[some n], by simp⟩
    | _, _, .base .nil, .nil => ⟨[none], by simp⟩
    | _, _, .base .append, .cons l₁ (.cons l₂ .nil) => ⟨l₁.1 ++ l₂.1, by simp [l₁.2]⟩
    | _, _, .add, .cons m (.cons n .nil) => m + n

lemma bubbleAddE0_holdsIn_nfModel : ∀ e ∈ bubbleAddE0, e.HoldsIn bubbleAddNFModel := by
  rintro e (rfl | rfl | rfl | rfl) θ _ <;>
    (dsimp only [baAssocEq, baLt0sEq, baLt0Eq, baLtssEq]
     rw [eval_closeCompTerm, eval_closeCompTerm])
  · exact Subtype.ext (List.append_assoc _ _ _)
  · simp
  · simp
  · simp

/-- Canonical numeral ground terms over `bubbleAddSig`. -/
def baReifyNat : ℕ → GroundTerm bubbleAddSig.toMS (.inl .nat)
  | 0 => .app (BubbleAddOp.base .zero) .nil
  | n + 1 => .app (BubbleAddOp.base .succ) (.cons (baReifyNat n) .nil)

/-- Canonical Boolean ground terms over `bubbleAddSig`. -/
def baReifyBool : Bool → GroundTerm bubbleAddSig.toMS (.inl .bool)
  | true => .app (BubbleAddOp.base .btrue) .nil | false => .app (BubbleAddOp.base .bfalse) .nil

/-- Canonical singleton/nil list ground terms over `bubbleAddSig`. -/
def baReifyItem : Option ℕ → GroundTerm bubbleAddSig.toMS (.inr ())
  | none => .app (BubbleAddOp.base .nil) .nil
  | some n => .app (BubbleAddOp.base .elem) (.cons (baReifyNat n) .nil)

/-- Canonical non-empty list ground terms over `bubbleAddSig`. -/
def baReifyListAux : (l : List (Option ℕ)) → l ≠ [] → GroundTerm bubbleAddSig.toMS (.inr ())
  | [], h => False.elim (h rfl) | [x], _ => baReifyItem x
  | x :: y :: xs, _ => .app (BubbleAddOp.base .append)
      (.cons (baReifyItem x) (.cons (baReifyListAux (y :: xs) (by simp)) .nil))

/-- Canonical ground term representative for each element of `bubbleAddNFModel`. -/
def baReify : ∀ u, bubbleAddNFModel.carrier u → GroundTerm bubbleAddSig.toMS u
  | .inl .nat, n => baReifyNat n | .inl .bool, b => baReifyBool b
  | .inr (), l => baReifyListAux l.1 l.2

private lemma baEval_reifyNat (n : ℕ) : bubbleAddNFModel.eval (baReifyNat n) = n := by
  induction n with | zero => rfl | succ n ih => exact congrArg Nat.succ ih

private lemma baEval_reifyItem : ∀ x, bubbleAddNFModel.eval (baReifyItem x) = ⟨[x], by simp⟩
  | none => rfl | some n => Subtype.ext (congrArg (fun k ↦ [some k]) (baEval_reifyNat n))

private lemma baEval_reifyListAux : ∀ (l : List (Option ℕ)) (hl : l ≠ []),
    bubbleAddNFModel.eval (baReifyListAux l hl) = ⟨l, hl⟩
  | [], hl => False.elim (hl rfl) | [x], _ => baEval_reifyItem x
  | x :: y :: xs, _ => Subtype.ext <| by
      change (bubbleAddNFModel.eval (baReifyItem x)).1 ++
          (bubbleAddNFModel.eval (baReifyListAux (y :: xs) (by simp))).1 = x :: y :: xs
      rw [baEval_reifyItem, baEval_reifyListAux (y :: xs) (by simp)]; rfl

private lemma baEval_reify (u : CompBubbleDataSort ⊕ Unit) (y : bubbleAddNFModel.carrier u) :
    bubbleAddNFModel.eval (baReify u y) = y := by
  rcases u with (_ | _) | ⟨⟩
  · exact baEval_reifyNat y
  · cases y <;> rfl
  · exact baEval_reifyListAux y.1 y.2

/-- Addition-evaluating homomorphism `initialAlgebra bubbleAddE0 → bubbleAddNFModel`. -/
def baEvalHom : MSHom (initialAlgebra bubbleAddE0) bubbleAddNFModel :=
  initialAlgebra.lift bubbleAddE0 bubbleAddE0_holdsIn_nfModel

/-- Embedding of canonical normal-form values back into `initialAlgebra bubbleAddE0`. -/
def baEmbed (u : CompBubbleDataSort ⊕ Unit) (y : bubbleAddNFModel.carrier u) :
    (initialAlgebra bubbleAddE0).carrier u :=
  Quot.mk (EqCon bubbleAddE0 u) (baReify u y)

private lemma baEvalHom_mk (u : CompBubbleDataSort ⊕ Unit) (t : GroundTerm bubbleAddSig.toMS u) :
    baEvalHom u (Quot.mk (EqCon bubbleAddE0 u) t) = bubbleAddNFModel.eval t :=
  initialAlgebra.lift_mk bubbleAddE0 bubbleAddE0_holdsIn_nfModel t

private lemma baEvalHom_embed (u : CompBubbleDataSort ⊕ Unit) (y : bubbleAddNFModel.carrier u) :
    baEvalHom u (baEmbed u y) = y := by
  rw [baEmbed, baEvalHom_mk]; exact baEval_reify u y

/-- Normal-form algebra inside `initialAlgebra bubbleAddE0` consisting of addition-free canonical
terms (`ℕ`, `Bool`, and lists of canonical natural numbers). -/
def bubbleAddNF : NFAlgebra (initialAlgebra bubbleAddE0) where
  subset u := Set.range (baEmbed u)
  op {_ u} f args :=
    ⟨baEmbed u (bubbleAddNFModel.op f (args.map fun t n ↦ baEvalHom t n.1)),
      ⟨bubbleAddNFModel.op f (args.map fun t n ↦ baEvalHom t n.1), rfl⟩⟩

private lemma baArgList_map_embed_eval {w : List (CompBubbleDataSort ⊕ Unit)}
    (xs : ArgList (initialAlgebra bubbleAddE0).carrier w) :
    (xs.map (fun t x ↦ (⟨baEmbed t (baEvalHom t x), ⟨baEvalHom t x, rfl⟩⟩ :
        bubbleAddNF.toMS.carrier t))).map (fun t (n : bubbleAddNF.toMS.carrier t) ↦ baEvalHom t n.1)
      = xs.map baEvalHom := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change ArgList.cons (baEvalHom _ (baEmbed _ (baEvalHom _ x))) _ = _
      rw [baEvalHom_embed]; exact congrArg (ArgList.cons _) ih

/-- Normal-form homomorphism `β : initialAlgebra bubbleAddE0 → bubbleAddNF` that evaluates all
additions inside natural-number subterms and lists. -/
def bubbleAddBeta : NFHom (initialAlgebra bubbleAddE0) bubbleAddNF where
  hom :=
    { toFun := fun u x ↦ ⟨baEmbed u (baEvalHom u x), ⟨baEvalHom u x, rfl⟩⟩
      map_op' := fun f args ↦ Subtype.ext <| by
        change baEmbed _ (baEvalHom _ ((initialAlgebra bubbleAddE0).op f args)) =
          baEmbed _ (bubbleAddNFModel.op f _)
        rw [baEvalHom.map_op f args]
        exact congrArg (fun ys ↦ baEmbed _ (bubbleAddNFModel.op f ys))
          (baArgList_map_embed_eval args).symm }
  invariant u := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
    change baEmbed u (baEvalHom u x) = x
    rcases hx with ⟨y, rfl⟩; rw [baEvalHom_embed]

@[reducible] private def baHasAddAlg : MSAlgebra.{0, 0} bubbleAddSig.toMS where
  carrier _ := Bool
  op {w s} fn args := match w, s, fn, args with
    | _, _, .base .zero, .nil => false | _, _, .base .succ, .cons b .nil => b
    | _, _, .base .btrue, .nil => false | _, _, .base .bfalse, .nil => false
    | _, _, .base .lt, .cons _ (.cons _ .nil) => false
    | _, _, .base .elem, .cons b .nil => b | _, _, .base .nil, .nil => false
    | _, _, .base .append, .cons b₁ (.cons b₂ .nil) => b₁ || b₂
    | _, _, .add, .cons _ (.cons _ .nil) => true

private lemma bubbleAddE0_holdsIn_hasAdd : ∀ e ∈ bubbleAddE0, e.HoldsIn baHasAddAlg := by
  rintro e (rfl | rfl | rfl | rfl) θ _ <;>
    (dsimp only [baAssocEq, baLt0sEq, baLt0Eq, baLtssEq]
     rw [eval_closeCompTerm, eval_closeCompTerm])
  · exact Bool.or_assoc _ _ _
  · rfl
  · rfl
  · rfl

private def baHasAddHom : MSHom (initialAlgebra bubbleAddE0) baHasAddAlg :=
  initialAlgebra.lift bubbleAddE0 bubbleAddE0_holdsIn_hasAdd

private lemma baHasAdd_reifyNat (n : ℕ) : baHasAddAlg.eval (baReifyNat n) = false := by
  induction n with | zero => rfl | succ _ ih => exact ih

private lemma baHasAdd_reifyListAux : ∀ (l : List (Option ℕ)) (hl : l ≠ []),
    baHasAddAlg.eval (baReifyListAux l hl) = false
  | [], hl => False.elim (hl rfl) | [none], _ => rfl | [some n], _ => baHasAdd_reifyNat n
  | none :: y :: xs, _ => baHasAdd_reifyListAux (y :: xs) (by simp)
  | some n :: y :: xs, _ => by
      change (baHasAddAlg.eval (baReifyNat n) || baHasAddAlg.eval (baReifyListAux (y :: xs) _)) =
        false
      rw [baHasAdd_reifyNat n, baHasAdd_reifyListAux (y :: xs) (by simp)]; rfl

private lemma baHasAdd_embed (u : CompBubbleDataSort ⊕ Unit) (y : bubbleAddNFModel.carrier u) :
    baHasAddHom u (baEmbed u y) = false := by
  change (initialAlgebra.lift bubbleAddE0 bubbleAddE0_holdsIn_hasAdd) u (Quot.mk _ (baReify u y))
    = false
  rw [initialAlgebra.lift_mk]
  rcases u with (_ | _) | ⟨⟩
  · exact baHasAdd_reifyNat y
  · cases y <;> rfl
  · exact baHasAdd_reifyListAux y.1 y.2

private lemma baOp_len_le_two : ∀ {w u}, BubbleAddOp w u → w.length ≤ 2
  | _, _, .add | _, _, .base .zero | _, _, .base .btrue | _, _, .base .bfalse
  | _, _, .base .nil | _, _, .base .succ | _, _, .base .elem
  | _, _, .base .lt | _, _, .base .append => by decide

private lemma baHasAdd_ctx_true : ∀ {hole out : CompBubbleDataSort ⊕ Unit}
    (c : AlgContext bubbleAddSig.toMS (initialAlgebra bubbleAddE0) hole out),
    hole = .inl .nat →
    ∀ {x : (initialAlgebra bubbleAddE0).carrier hole}, baHasAddHom hole x = true →
    out = .inl .bool ∨ baHasAddHom out (c.eval x) = true
  | _, _, .hole, _, _, hx => Or.inr hx
  | _, _, @AlgContext.step _ _ _ _ _ _ _ f left sub right, hh, x, hx => by
      have hlen := baOp_len_le_two f
      rcases baHasAdd_ctx_true sub hh hx with hbool | hsub
      · subst hbool
        cases left with
        | nil =>
            cases right with
            | nil => cases f with | base f₀ => cases f₀
            | cons _ rr =>
                cases rr with
                | cons _ _ => simp at hlen
                | nil => cases f with | base f₀ => cases f₀
        | cons _ ll =>
            cases ll with
            | cons _ _ => simp at hlen
            | nil =>
                cases right with
                | cons _ _ => simp at hlen
                | nil => cases f with | base f₀ => cases f₀
      · cases left with
        | nil =>
            cases right with
            | nil =>
                cases f with | base f₀ => cases f₀ with
                | succ =>
                    exact Or.inr (by
                      simp only [AlgContext.eval_step, ArgList.nil_append]
                      rw [baHasAddHom.map_op]; exact hsub)
                | elem =>
                    exact Or.inr (by
                      simp only [AlgContext.eval_step, ArgList.nil_append]
                      rw [baHasAddHom.map_op]; exact hsub)
            | cons _ rr =>
                cases rr with
                | cons _ _ => simp at hlen
                | nil =>
                    cases f with
                    | add =>
                        exact Or.inr (by
                          simp only [AlgContext.eval_step, ArgList.nil_append]
                          rw [baHasAddHom.map_op]; rfl)
                    | base f₀ => cases f₀ with
                      | lt => exact Or.inl rfl
                      | append =>
                          exact Or.inr (by
                            simp only [AlgContext.eval_step, ArgList.nil_append]
                            rw [baHasAddHom.map_op]
                            change (baHasAddHom _ (sub.eval x) || _) = true
                            rw [hsub]; rfl)
        | cons _ ll =>
            cases ll with
            | cons _ _ => simp at hlen
            | nil =>
                cases right with
                | cons _ _ => simp at hlen
                | nil =>
                    cases f with
                    | add =>
                        exact Or.inr (by
                          simp only [AlgContext.eval_step, ArgList.cons_append,
                            ArgList.nil_append]
                          rw [baHasAddHom.map_op]; rfl)
                    | base f₀ => cases f₀ with
                      | lt => exact Or.inl rfl
                      | append =>
                          exact Or.inr (by
                            simp only [AlgContext.eval_step, ArgList.cons_append,
                              ArgList.nil_append]
                            rw [baHasAddHom.map_op]
                            change (_ || baHasAddHom _ (sub.eval x)) = true
                            rw [hsub, Bool.or_true])

/-- Every canonical numeral or list in `bubbleAddNF.subset u` (`u ≠ .inl .bool`) is an
`eqStep bubbleAddE1`-normal form on `initialAlgebra bubbleAddE0`. -/
theorem bubbleAdd_subset_isNormalForm_nat_list {u : CompBubbleDataSort ⊕ Unit}
    (hu : u ≠ .inl .bool) {b : (initialAlgebra bubbleAddE0).carrier u}
    (hb : b ∈ bubbleAddNF.subset u) :
    IsNormalForm bubbleAddE1 (initialAlgebra bubbleAddE0) u b := by
  rcases hb with ⟨y, rfl⟩
  rintro b' ⟨e, he, θ, c, _, hbeq, _⟩
  have hsort : e.sort = .inl .nat := by rcases he with rfl | rfl <;> rfl
  have hlhs : baHasAddHom e.sort (((initialAlgebra bubbleAddE0).expandConstants θ).eval e.lhs) =
      true := by
    have hpres := (baHasAddHom.expandConstants θ).term_pres e.lhs
    rcases he with rfl | rfl <;>
      (change baHasAddHom (.inl .nat) _ = true at hpres ⊢; rw [hpres])
  have hctx := baHasAdd_ctx_true c hsort hlhs
  rw [← hbeq] at hctx
  rcases hctx with hbool | htrue
  · exact hu hbool
  · rw [baHasAdd_embed] at htrue; cases htrue

private lemma baEqRew_unary {m n : (initialAlgebra bubbleAddE0).carrier (.inl .nat)}
    {out : CompBubbleDataSort ⊕ Unit} (f : BubbleAddOp [.inl .nat] out)
    (h : eqRewRel bubbleAddE1 (initialAlgebra bubbleAddE0) (.inl .nat) m n) :
    eqRewRel bubbleAddE1 (initialAlgebra bubbleAddE0) out
      ((initialAlgebra bubbleAddE0).op f (.cons m .nil))
      ((initialAlgebra bubbleAddE0).op f (.cons n .nil)) :=
  (AlgContext.step (w₁ := []) (w₂ := []) f .nil .hole .nil).eqRewRel_congr h

private lemma baEqRew_bin {u₁ u₂ out : CompBubbleDataSort ⊕ Unit}
    (f : BubbleAddOp [u₁, u₂] out) {x₁ x₂ : (initialAlgebra bubbleAddE0).carrier u₁}
    {y₁ y₂ : (initialAlgebra bubbleAddE0).carrier u₂}
    (hx : eqRewRel bubbleAddE1 (initialAlgebra bubbleAddE0) u₁ x₁ x₂)
    (hy : eqRewRel bubbleAddE1 (initialAlgebra bubbleAddE0) u₂ y₁ y₂) :
    eqRewRel bubbleAddE1 (initialAlgebra bubbleAddE0) out
      ((initialAlgebra bubbleAddE0).op f (.cons x₁ (.cons y₁ .nil)))
      ((initialAlgebra bubbleAddE0).op f (.cons x₂ (.cons y₂ .nil))) :=
  (@AlgContext.step bubbleAddSig.toMS (initialAlgebra bubbleAddE0) u₁ [] [u₂] u₁ out
      f .nil .hole (.cons y₁ .nil)).eqRewRel_congr hx |>.trans
    ((@AlgContext.step bubbleAddSig.toMS (initialAlgebra bubbleAddE0) u₂ [u₁] [] u₂ out
      f (.cons x₂ .nil) .hole .nil).eqRewRel_congr hy)

private lemma baEqRew_add_embed (m : ℕ) : ∀ n : ℕ,
    eqRewRel bubbleAddE1 (initialAlgebra bubbleAddE0) (.inl .nat)
      ((initialAlgebra bubbleAddE0).op BubbleAddOp.add
        (.cons (baEmbed (.inl .nat) m) (.cons (baEmbed (.inl .nat) n) .nil)))
      (baEmbed (.inl .nat) (m + n))
  | 0 => .single <| eqStep_closeRule (E₁ := bubbleAddE1) (B := initialAlgebra bubbleAddE0)
      (Or.inl rfl)
      (fun | .inl .nat, () => baEmbed (.inl .nat) m
           | .inl .bool, e => e.elim | .inr (), e => e.elim) .hole
  | n + 1 =>
      (Relation.ReflTransGen.single (eqStep_closeRule (E₁ := bubbleAddE1)
        (B := initialAlgebra bubbleAddE0) (Or.inr rfl)
        (fun | .inl .nat, false => baEmbed (.inl .nat) m
             | .inl .nat, true => baEmbed (.inl .nat) n
             | .inl .bool, e => e.elim | .inr (), e => e.elim) .hole)).trans
        (baEqRew_unary (BubbleAddOp.base .succ) (baEqRew_add_embed m n))

private lemma baEmbed_lt_eq : ∀ m n : ℕ,
    (initialAlgebra bubbleAddE0).op (BubbleAddOp.base .lt)
      (.cons (baEmbed (.inl .nat) m) (.cons (baEmbed (.inl .nat) n) .nil)) =
    baEmbed (.inl .bool) (decide (m < n))
  | 0, 0 => (initialAlgebra_mk_eq_iff bubbleAddE0).mpr (eqCon_mk (E := bubbleAddE0)
      (Or.inr (Or.inr (Or.inl rfl))) rfl
      (fun | .inl .nat, () => baReifyNat 0 | .inl .bool, e => e.elim | .inr (), e => e.elim))
  | 0, n + 1 => (initialAlgebra_mk_eq_iff bubbleAddE0).mpr (eqCon_mk (E := bubbleAddE0)
      (Or.inr (Or.inl rfl)) rfl
      (fun | .inl .nat, () => baReifyNat n | .inl .bool, e => e.elim | .inr (), e => e.elim))
  | m + 1, 0 => (initialAlgebra_mk_eq_iff bubbleAddE0).mpr (eqCon_mk (E := bubbleAddE0)
      (Or.inr (Or.inr (Or.inl rfl))) rfl
      (fun | .inl .nat, () => baReifyNat (m + 1)
           | .inl .bool, e => e.elim | .inr (), e => e.elim))
  | m + 1, n + 1 => by
      have hstep : (initialAlgebra bubbleAddE0).op (BubbleAddOp.base .lt)
          (.cons (baEmbed (.inl .nat) (m + 1)) (.cons (baEmbed (.inl .nat) (n + 1)) .nil)) =
          (initialAlgebra bubbleAddE0).op (BubbleAddOp.base .lt)
            (.cons (baEmbed (.inl .nat) m) (.cons (baEmbed (.inl .nat) n) .nil)) :=
        (initialAlgebra_mk_eq_iff bubbleAddE0).mpr (eqCon_mk (E := bubbleAddE0)
          (Or.inr (Or.inr (Or.inr rfl))) rfl
          (fun | .inl .nat, false => baReifyNat m | .inl .nat, true => baReifyNat n
               | .inl .bool, e => e.elim | .inr (), e => e.elim))
      rw [hstep, baEmbed_lt_eq m n]; exact congrArg (baEmbed (.inl .bool)) (by simp)

private lemma baEqCon_assoc (t₁ t₂ t₃ : GroundTerm bubbleAddSig.toMS (.inr ())) :
    EqCon bubbleAddE0 (.inr ())
      (.app (BubbleAddOp.base .append) (.cons (.app (BubbleAddOp.base .append)
        (.cons t₁ (.cons t₂ .nil))) (.cons t₃ .nil)))
      (.app (BubbleAddOp.base .append) (.cons t₁ (.cons (.app (BubbleAddOp.base .append)
        (.cons t₂ (.cons t₃ .nil))) .nil))) :=
  eqCon_mk (E := bubbleAddE0) (Or.inl rfl) rfl
    (fun | .inl _, e => e.elim | .inr (), 0 => t₁ | .inr (), 1 => t₂ | .inr (), 2 => t₃)

private lemma baEqCon_append_reify : ∀ (l₁ l₂ : List (Option ℕ)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
    EqCon bubbleAddE0 (.inr ())
      (.app (BubbleAddOp.base .append) (.cons (baReifyListAux l₁ h₁)
        (.cons (baReifyListAux l₂ h₂) .nil)))
      (baReifyListAux (l₁ ++ l₂) (by simp [h₁]))
  | [], _, h₁, _ => False.elim (h₁ rfl) | [_], _ :: _, _, _ => .refl _
  | x :: y :: xs, l₂, _, h₂ =>
      (baEqCon_assoc (baReifyItem x) (baReifyListAux (y :: xs) (by simp))
        (baReifyListAux l₂ h₂)).trans
        (.cong (BubbleAddOp.base .append) (.cons (.refl _)
          (.cons (baEqCon_append_reify (y :: xs) l₂ (by simp) h₂) .nil)))

private lemma baEmbed_append_eq (l₁ l₂ : bubbleAddNFModel.carrier (.inr ())) :
    (initialAlgebra bubbleAddE0).op (BubbleAddOp.base .append)
      (.cons (baEmbed (.inr ()) l₁) (.cons (baEmbed (.inr ()) l₂) .nil)) =
    baEmbed (.inr ()) ⟨l₁.1 ++ l₂.1, by simp [l₁.2]⟩ :=
  (initialAlgebra_mk_eq_iff bubbleAddE0).mpr (baEqCon_append_reify l₁.1 l₂.1 l₁.2 l₂.2)

/-- Every element `b` of `initialAlgebra bubbleAddE0` reduces via `eqRewRel bubbleAddE1` to
`(bubbleAddBeta u b).1`. -/
theorem bubbleAddBeta_eqRewRel (u : CompBubbleDataSort ⊕ Unit)
    (b : (initialAlgebra bubbleAddE0).carrier u) :
    eqRewRel bubbleAddE1 (initialAlgebra bubbleAddE0) u b (bubbleAddBeta u b).1 := by
  obtain ⟨t, rfl⟩ := Quot.exists_rep b
  change eqRewRel bubbleAddE1 (initialAlgebra bubbleAddE0) u
    (Quot.mk (EqCon bubbleAddE0 u) t) (baEmbed u (baEvalHom u (Quot.mk _ t)))
  rw [baEvalHom_mk, ← initialAlgebra_eval_eq bubbleAddE0 t]
  refine MSTerm.recOn_term (P := fun u t ↦ eqRewRel bubbleAddE1 (initialAlgebra bubbleAddE0) u
    ((initialAlgebra bubbleAddE0).eval t) (baEmbed u (bubbleAddNFModel.eval t)))
    (fun e ↦ e.elim) (fun fn args ih ↦ ?_) t
  match fn, args, ih with
  | .base .zero, .nil, .nil | .base .btrue, .nil, .nil | .base .bfalse, .nil, .nil
  | .base .nil, .nil, .nil => exact .refl
  | .base .succ, .cons _ .nil, .cons h .nil => exact baEqRew_unary (BubbleAddOp.base .succ) h
  | .base .elem, .cons _ .nil, .cons h .nil => exact baEqRew_unary (BubbleAddOp.base .elem) h
  | .base .lt, .cons _ (.cons _ .nil), .cons h₁ (.cons h₂ .nil) =>
      exact (baEqRew_bin (BubbleAddOp.base .lt) h₁ h₂).trans (by rw [baEmbed_lt_eq]; exact .refl)
  | .base .append, .cons _ (.cons _ .nil), .cons h₁ (.cons h₂ .nil) =>
      exact (baEqRew_bin (BubbleAddOp.base .append) h₁ h₂).trans
        (by rw [baEmbed_append_eq]; exact .refl)
  | .add, .cons _ (.cons _ .nil), .cons h₁ (.cons h₂ .nil) =>
      exact (baEqRew_bin BubbleAddOp.add h₁ h₂).trans (baEqRew_add_embed _ _)

/-- `bubbleAddBeta` is strictly non-identity on `initialAlgebra bubbleAddE0`: `0 + 0` normalizes
to `0`, whereas `0 + 0 ≠ 0` modulo `bubbleAddE0`. -/
theorem bubbleAddBeta_ne_id :
    ∃ x : (initialAlgebra bubbleAddE0).carrier (.inl .nat),
      (bubbleAddBeta (.inl .nat) x).1 ≠ x := by
  let z0 : GroundTerm bubbleAddSig.toMS (.inl .nat) := .app (BubbleAddOp.base .zero) .nil
  let x : (initialAlgebra bubbleAddE0).carrier (.inl .nat) :=
    Quot.mk _ (.app BubbleAddOp.add (.cons z0 (.cons z0 .nil)))
  refine ⟨x, fun h ↦ ?_⟩
  have h1 : baHasAddHom (.inl .nat) (bubbleAddBeta (.inl .nat) x).1 = false :=
    baHasAdd_embed (.inl .nat) (baEvalHom (.inl .nat) x)
  have h2 : baHasAddHom (.inl .nat) x = true := rfl
  rw [h, h2] at h1; cases h1

private def baNormSysCtx : SysAlgContext bubbleAddSig (initialAlgebra bubbleAddE0) () () →
    SysAlgContext bubbleAddSig (initialAlgebra bubbleAddE0) () ()
  | .hole => .hole
  | .step f left sub right =>
      .step f (left.map fun t z ↦ (bubbleAddBeta t z).1) (baNormSysCtx sub)
        (right.map fun t z ↦ (bubbleAddBeta t z).1)

private lemma baNormSysCtx_eval :
    ∀ (c : SysAlgContext bubbleAddSig (initialAlgebra bubbleAddE0) () ())
      (x : (initialAlgebra bubbleAddE0).carrier (.inr ())),
      (bubbleAddBeta (.inr ()) (c.eval x)).1 =
        (baNormSysCtx c).eval (bubbleAddBeta (.inr ()) x).1
  | .hole, _ => by simp only [baNormSysCtx, SysAlgContext.eval_hole]
  | @SysAlgContext.step _ _ _ _ _ _ _ f left sub right, x => by
      have ih := baNormSysCtx_eval sub x
      have hlen := baOp_len_le_two f
      cases left with
      | nil =>
          cases right with
          | nil => cases f with | base f₀ => cases f₀
          | cons r rr =>
              cases rr with
              | cons _ _ => simp at hlen
              | nil =>
                  cases f with | base f₀ => cases f₀ with | append =>
                  simp only [baNormSysCtx, SysAlgContext.eval_step, ArgList.nil_append,
                    ArgList.map_cons, ArgList.map_nil]
                  rw [← ih]
                  change baEmbed (.inr ()) (baEvalHom (.inr ())
                    ((initialAlgebra bubbleAddE0).op (BubbleAddOp.base .append)
                      (.cons (sub.eval x) (.cons r .nil)))) =
                    (initialAlgebra bubbleAddE0).op (BubbleAddOp.base .append)
                      (.cons (baEmbed (.inr ()) (baEvalHom (.inr ()) (sub.eval x)))
                        (.cons (baEmbed (.inr ()) (baEvalHom (.inr ()) r)) .nil))
                  rw [baEmbed_append_eq, baEvalHom.map_op]; rfl
      | cons l ll =>
          cases ll with
          | cons _ _ => simp at hlen
          | nil =>
              cases right with
              | cons _ _ => simp at hlen
              | nil =>
                  cases f with | base f₀ => cases f₀ with | append =>
                  simp only [baNormSysCtx, SysAlgContext.eval_step, ArgList.cons_append,
                    ArgList.nil_append, ArgList.map_cons, ArgList.map_nil]
                  rw [← ih]
                  change baEmbed (.inr ()) (baEvalHom (.inr ())
                    ((initialAlgebra bubbleAddE0).op (BubbleAddOp.base .append)
                      (.cons l (.cons (sub.eval x) .nil)))) =
                    (initialAlgebra bubbleAddE0).op (BubbleAddOp.base .append)
                      (.cons (baEmbed (.inr ()) (baEvalHom (.inr ()) l))
                        (.cons (baEmbed (.inr ()) (baEvalHom (.inr ()) (sub.eval x))) .nil))
                  rw [baEmbed_append_eq, baEvalHom.map_op]; rfl

private lemma baSwapRule_lt_eval
    (θ : ∀ u, CompTwoNatVars u → (initialAlgebra bubbleAddE0).carrier u)
    (a : EqAtom (bubbleAddSig.addConstants CompTwoNatVars).toMS)
    (ha : Sum.inl a ∈ bubbleAddSwapRule.premises)
    (hlt : (initialAlgebra bubbleAddE0).op (BubbleAddOp.base .lt)
      (.cons (θ (.inl .nat) true) (.cons (θ (.inl .nat) false) .nil)) =
      baEmbed (.inl .bool) true) :
    diagRel ((initialAlgebra bubbleAddE0).carrier a.sort)
      (((initialAlgebra bubbleAddE0).expandConstants θ).eval a.lhs)
      (((initialAlgebra bubbleAddE0).expandConstants θ).eval a.rhs) := by
  rcases Sum.inl.inj (List.mem_singleton.mp ha) with rfl
  change ((initialAlgebra bubbleAddE0).expandConstants θ).eval
    (closeCompTerm (msig := bubbleAddSig.toMS) (X := CompTwoNatVars)
      (.app (BubbleAddOp.base .lt) (.cons (.var true) (.cons (.var false) .nil)))) =
    ((initialAlgebra bubbleAddE0).expandConstants θ).eval
      (closeCompTerm (msig := bubbleAddSig.toMS) (X := CompTwoNatVars)
        (.app (BubbleAddOp.base .btrue) .nil))
  rw [eval_closeCompTerm, eval_closeCompTerm]; exact hlt

private def baSwapOpen (b₁ b₂ : Bool) :
    MSTerm bubbleAddSig.toMS CompTwoNatVars (.inr ()) :=
  .app (BubbleAddOp.base .append)
    (.cons (.app (BubbleAddOp.base .elem) (.cons (.var b₁) .nil))
      (.cons (.app (BubbleAddOp.base .elem) (.cons (.var b₂) .nil)) .nil))

/-- In addition-extended `BUBBLE-SORT`, `rewStep bubbleAddGamma` is non-empty on `initialAlgebra
bubbleAddE0`, including on lists whose off-redex elements contain unevaluated additions. -/
theorem bubbleAdd_rewStep_nonempty :
    ∃ l₁ l₂ : (initialAlgebra bubbleAddE0).carrier (.inr ()),
      rewStep bubbleAddGamma (initialAlgebra bubbleAddE0) () l₁ l₂ ∧
      (bubbleAddBeta (.inr ()) l₁).1 ≠ l₁ := by
  let z0 : (initialAlgebra bubbleAddE0).carrier (.inl .nat) := baEmbed (.inl .nat) (0 : ℕ)
  let s0 : (initialAlgebra bubbleAddE0).carrier (.inl .nat) := baEmbed (.inl .nat) (1 : ℕ)
  let add00 : (initialAlgebra bubbleAddE0).carrier (.inl .nat) :=
    (initialAlgebra bubbleAddE0).op BubbleAddOp.add (.cons z0 (.cons z0 .nil))
  let elemF := fun y ↦ (initialAlgebra bubbleAddE0).op (BubbleAddOp.base .elem) (.cons y .nil)
  let appF := fun a b ↦
    (initialAlgebra bubbleAddE0).op (BubbleAddOp.base .append) (.cons a (.cons b .nil))
  let θ : ∀ u, CompTwoNatVars u → (initialAlgebra bubbleAddE0).carrier u
    | .inl .nat, false => s0 | .inl .nat, true => z0
    | .inl .bool, e => e.elim | .inr (), e => e.elim
  let ctx : SysAlgContext bubbleAddSig (initialAlgebra bubbleAddE0) () () :=
    @SysAlgContext.step bubbleAddSig (initialAlgebra bubbleAddE0) () [] [Sum.inr ()] () ()
      (BubbleAddOp.base CompBubbleOp.append) .nil .hole (.cons (elemF add00) .nil)
  refine ⟨appF (appF (elemF s0) (elemF z0)) (elemF add00),
    appF (appF (elemF z0) (elemF s0)) (elemF add00), ?_, ?_⟩
  · refine ⟨0, bubbleAddSwapRule, rfl, θ, ctx, fun a ha ↦ ?_, fun a ha ↦ ?_, ?_, ?_⟩
    · change a ∈ POAAtom.eqSet bubbleAddSwapRule.premises at ha
      rw [POAAtom.mem_eqSet_iff] at ha
      exact baSwapRule_lt_eval θ a ha (baEmbed_lt_eq 0 1)
    · change a ∈ POAAtom.transSet bubbleAddSwapRule.premises at ha
      rw [POAAtom.mem_transSet_iff] at ha; cases List.mem_singleton.mp ha
    · change ctx.eval ((initialAlgebra bubbleAddE0).evalTerm θ (baSwapOpen false true)) =
        ctx.eval (((initialAlgebra bubbleAddE0).expandConstants θ).eval
          (closeCompTerm (msig := bubbleAddSig.toMS) (baSwapOpen false true)))
      rw [eval_closeCompTerm]
    · change ctx.eval ((initialAlgebra bubbleAddE0).evalTerm θ (baSwapOpen true false)) =
        ctx.eval (((initialAlgebra bubbleAddE0).expandConstants θ).eval
          (closeCompTerm (msig := bubbleAddSig.toMS) (baSwapOpen true false)))
      rw [eval_closeCompTerm]
  · intro h
    have h1 : baHasAddHom (.inr ())
        (bubbleAddBeta (.inr ()) (appF (appF (elemF s0) (elemF z0)) (elemF add00))).1 = false :=
      baHasAdd_embed (.inr ()) (baEvalHom (.inr ()) _)
    have h2 : baHasAddHom (.inr ())
        (appF (appF (elemF s0) (elemF z0)) (elemF add00)) = true := by
      simp [appF, elemF, add00, z0, s0, baHasAddHom.map_op, baHasAddAlg]
    rw [h, h2] at h1; cases h1

private lemma baBetaSwap_eval_norm
    (θ : ∀ u, CompTwoNatVars u → (initialAlgebra bubbleAddE0).carrier u) (b₁ b₂ : Bool) :
    let θ' : ∀ u, CompTwoNatVars u → (initialAlgebra bubbleAddE0).carrier u
      | .inl .nat, b => (bubbleAddBeta (.inl .nat) (θ (.inl .nat) b)).1
      | .inl .bool, e => e.elim | .inr (), e => e.elim
    (bubbleAddBeta (.inr ()) ((initialAlgebra bubbleAddE0).evalTerm θ (baSwapOpen b₁ b₂))).1 =
    (initialAlgebra bubbleAddE0).evalTerm θ' (baSwapOpen b₁ b₂) := by
  intro θ'
  change baEmbed (.inr ()) (baEvalHom (.inr ())
    ((initialAlgebra bubbleAddE0).op (BubbleAddOp.base .append)
      (.cons ((initialAlgebra bubbleAddE0).op (BubbleAddOp.base .elem)
        (.cons (θ (.inl .nat) b₁) .nil))
        (.cons ((initialAlgebra bubbleAddE0).op (BubbleAddOp.base .elem)
          (.cons (θ (.inl .nat) b₂) .nil)) .nil)))) =
    (initialAlgebra bubbleAddE0).op (BubbleAddOp.base .append)
      (.cons ((initialAlgebra bubbleAddE0).op (BubbleAddOp.base .elem)
        (.cons (θ' (.inl .nat) b₁) .nil))
        (.cons ((initialAlgebra bubbleAddE0).op (BubbleAddOp.base .elem)
          (.cons (θ' (.inl .nat) b₂) .nil)) .nil))
  rw [baEvalHom.map_op, ArgList.map_cons, ArgList.map_cons, ArgList.map_nil,
    baEvalHom.map_op, ArgList.map_cons, ArgList.map_nil,
    baEvalHom.map_op, ArgList.map_cons, ArgList.map_nil]
  exact (baEmbed_append_eq ⟨[some _], by simp⟩ ⟨[some _], by simp⟩).symm

/-- Non-trivial `β`-coherence of `bubbleAddGamma` with respect to `bubbleAddBeta` on
`initialAlgebra bubbleAddE0`. -/
theorem bubbleAdd_isCoherent : IsCoherent bubbleAddGamma bubbleAddBeta := by
  refine isCoherent_of_exists_rewStep bubbleAddBeta fun () b₁ b₂ hstep ↦ Or.inr ?_
  rcases hstep with ⟨_, γ, hγ, θ, c, heq, _, rfl, rfl⟩
  rw [bubbleAddGamma, Set.mem_singleton_iff] at hγ; subst hγ
  have hlt_eq : (initialAlgebra bubbleAddE0).op (BubbleAddOp.base .lt)
      (.cons (θ (.inl .nat) true) (.cons (θ (.inl .nat) false) .nil)) =
      baEmbed (.inl .bool) true := by
    have h0 := (diagRel_iff _ _).mp (heq ⟨.inl .bool,
      closeCompTerm (msig := bubbleAddSig.toMS) (X := CompTwoNatVars)
        (.app (BubbleAddOp.base .lt) (.cons (.var true) (.cons (.var false) .nil))),
      closeCompTerm (msig := bubbleAddSig.toMS) (X := CompTwoNatVars)
        (.app (BubbleAddOp.base .btrue) .nil)⟩
      ((POAAtom.mem_eqSet_iff _ _).mpr (List.mem_singleton.mpr rfl)))
    rw [eval_closeCompTerm, eval_closeCompTerm] at h0; exact h0
  have hdec : decide (baEvalHom (.inl .nat) (θ (.inl .nat) true) <
      baEvalHom (.inl .nat) (θ (.inl .nat) false)) = true := by
    have hm := congrArg (baEvalHom (.inl .bool)) hlt_eq
    rw [baEvalHom.map_op, baEvalHom_embed] at hm; exact hm
  let θ' : ∀ u, CompTwoNatVars u → (initialAlgebra bubbleAddE0).carrier u
    | .inl .nat, b => (bubbleAddBeta (.inl .nat) (θ (.inl .nat) b)).1
    | .inl .bool, e => e.elim | .inr (), e => e.elim
  have hlhs_norm : (bubbleAddBeta (.inr ())
      (((initialAlgebra bubbleAddE0).expandConstants θ).eval bubbleAddSwapRule.lhs)).1 =
      ((initialAlgebra bubbleAddE0).expandConstants θ').eval bubbleAddSwapRule.lhs := by
    change (bubbleAddBeta (.inr ())
      (((initialAlgebra bubbleAddE0).expandConstants θ).eval
        (closeCompTerm (msig := bubbleAddSig.toMS) (baSwapOpen false true)))).1 =
      ((initialAlgebra bubbleAddE0).expandConstants θ').eval
        (closeCompTerm (msig := bubbleAddSig.toMS) (baSwapOpen false true))
    rw [eval_closeCompTerm, eval_closeCompTerm]; exact baBetaSwap_eval_norm θ false true
  have hrhs_norm : (bubbleAddBeta (.inr ())
      (((initialAlgebra bubbleAddE0).expandConstants θ).eval bubbleAddSwapRule.rhs)).1 =
      ((initialAlgebra bubbleAddE0).expandConstants θ').eval bubbleAddSwapRule.rhs := by
    change (bubbleAddBeta (.inr ())
      (((initialAlgebra bubbleAddE0).expandConstants θ).eval
        (closeCompTerm (msig := bubbleAddSig.toMS) (baSwapOpen true false)))).1 =
      ((initialAlgebra bubbleAddE0).expandConstants θ').eval
        (closeCompTerm (msig := bubbleAddSig.toMS) (baSwapOpen true false))
    rw [eval_closeCompTerm, eval_closeCompTerm]; exact baBetaSwap_eval_norm θ true false
  let u := (baNormSysCtx c).eval
    (((initialAlgebra bubbleAddE0).expandConstants θ').eval bubbleAddSwapRule.rhs)
  refine ⟨u, ?_, ?_⟩
  · refine ⟨0, bubbleAddSwapRule, rfl, θ', baNormSysCtx c, fun a ha ↦ ?_, fun a ha ↦ ?_, ?_, rfl⟩
    · change a ∈ POAAtom.eqSet bubbleAddSwapRule.premises at ha
      rw [POAAtom.mem_eqSet_iff] at ha
      exact baSwapRule_lt_eval θ' a ha
        ((baEmbed_lt_eq _ _).trans (congrArg (baEmbed (.inl .bool)) hdec))
    · change a ∈ POAAtom.transSet bubbleAddSwapRule.premises at ha
      rw [POAAtom.mem_transSet_iff] at ha; cases List.mem_singleton.mp ha
    · have h1 := baNormSysCtx_eval c
        (((initialAlgebra bubbleAddE0).expandConstants θ).eval bubbleAddSwapRule.lhs)
      rw [hlhs_norm] at h1; exact h1
  · have h2 := (baNormSysCtx_eval c
      (((initialAlgebra bubbleAddE0).expandConstants θ).eval bubbleAddSwapRule.rhs)).symm
    rw [hrhs_norm] at h2
    exact (congrArg (bubbleAddBeta (.inr ())) h2).trans (bubbleAddBeta.idempotent (.inr ()) _)

/-! ### 4. Section 5 Errata Counterexamples for Addition-Extended `BUBBLE-SORT` -/

/-- Because `0 < s n = true` in `bubbleAddE0` erases `n`, reducing `0 + 0` inside `0 < s (0 + 0)`
produces an `eqStep` self-loop on `baEmbed (.inl .bool) true`. -/
theorem bubbleAdd_eqStep_true_self :
    eqStep bubbleAddE1 (initialAlgebra bubbleAddE0) (.inl .bool)
      (baEmbed (.inl .bool) true) (baEmbed (.inl .bool) true) := by
  let B := initialAlgebra bubbleAddE0
  let z0 : B.carrier (.inl .nat) := B.op (BubbleAddOp.base .zero) .nil
  let θ : ∀ t, CompOneNatVars t → B.carrier t
    | .inl .nat, () => z0 | .inl .bool, e => e.elim | .inr (), e => e.elim
  let succCtx : AlgContext bubbleAddSig.toMS B (.inl .nat) (.inl .nat) :=
    @AlgContext.step bubbleAddSig.toMS B (.inl .nat) [] [] (.inl .nat) (.inl .nat)
      (BubbleAddOp.base .succ) .nil .hole .nil
  let ltCtx : AlgContext bubbleAddSig.toMS B (.inl .nat) (.inl .bool) :=
    @AlgContext.step bubbleAddSig.toMS B (.inl .nat) [.inl .nat] [] (.inl .nat) (.inl .bool)
      (BubbleAddOp.base .lt) (.cons z0 .nil) succCtx .nil
  have hstep := eqStep_mk (E₁ := bubbleAddE1) (B := B) (e := bubbleAddZeroRightEq)
    (Or.inl rfl) rfl θ ltCtx
  have hlhs : ltCtx.eval (B.evalTerm θ (.app BubbleAddOp.add
      (.cons (.var ()) (.cons (.app (BubbleAddOp.base .zero) .nil) .nil)))) =
      baEmbed (.inl .bool) true := by
    refine (initialAlgebra_mk_eq_iff bubbleAddE0).mpr ?_
    exact eqCon_mk (E := bubbleAddE0) (Or.inr (Or.inl rfl)) rfl
      (fun | .inl .nat, () => .app BubbleAddOp.add
              (.cons (baReifyNat 0) (.cons (baReifyNat 0) .nil))
           | .inl .bool, e => e.elim | .inr (), e => e.elim)
  have hrhs : ltCtx.eval (B.evalTerm θ (.var ())) = baEmbed (.inl .bool) true := by
    refine (initialAlgebra_mk_eq_iff bubbleAddE0).mpr ?_
    exact eqCon_mk (E := bubbleAddE0) (Or.inr (Or.inl rfl)) rfl
      (fun | .inl .nat, () => baReifyNat 0
           | .inl .bool, e => e.elim | .inr (), e => e.elim)
  rw [hlhs, hrhs] at hstep
  exact hstep

/-- Because `n < 0 = false` in `bubbleAddE0` erases `n`, reducing `0 + 0` inside `(0 + 0) < 0`
produces an `eqStep` self-loop on `baEmbed (.inl .bool) false`. -/
theorem bubbleAdd_eqStep_false_self :
    eqStep bubbleAddE1 (initialAlgebra bubbleAddE0) (.inl .bool)
      (baEmbed (.inl .bool) false) (baEmbed (.inl .bool) false) := by
  let B := initialAlgebra bubbleAddE0
  let z0 : B.carrier (.inl .nat) := B.op (BubbleAddOp.base .zero) .nil
  let θ : ∀ t, CompOneNatVars t → B.carrier t
    | .inl .nat, () => z0 | .inl .bool, e => e.elim | .inr (), e => e.elim
  let ltCtx : AlgContext bubbleAddSig.toMS B (.inl .nat) (.inl .bool) :=
    @AlgContext.step bubbleAddSig.toMS B (.inl .nat) [] [.inl .nat] (.inl .nat) (.inl .bool)
      (BubbleAddOp.base .lt) .nil .hole (.cons z0 .nil)
  have hstep := eqStep_mk (E₁ := bubbleAddE1) (B := B) (e := bubbleAddZeroRightEq)
    (Or.inl rfl) rfl θ ltCtx
  have hlhs : ltCtx.eval (B.evalTerm θ (.app BubbleAddOp.add
      (.cons (.var ()) (.cons (.app (BubbleAddOp.base .zero) .nil) .nil)))) =
      baEmbed (.inl .bool) false := by
    refine (initialAlgebra_mk_eq_iff bubbleAddE0).mpr ?_
    exact eqCon_mk (E := bubbleAddE0) (Or.inr (Or.inr (Or.inl rfl))) rfl
      (fun | .inl .nat, () => .app BubbleAddOp.add
              (.cons (baReifyNat 0) (.cons (baReifyNat 0) .nil))
           | .inl .bool, e => e.elim | .inr (), e => e.elim)
  have hrhs : ltCtx.eval (B.evalTerm θ (.var ())) = baEmbed (.inl .bool) false := by
    refine (initialAlgebra_mk_eq_iff bubbleAddE0).mpr ?_
    exact eqCon_mk (E := bubbleAddE0) (Or.inr (Or.inr (Or.inl rfl))) rfl
      (fun | .inl .nat, () => baReifyNat 0
           | .inl .bool, e => e.elim | .inr (), e => e.elim)
  rw [hlhs, hrhs] at hstep
  exact hstep

/-- `true` is **not** an `eqStep bubbleAddE1`-normal form in `initialAlgebra bubbleAddE0`. -/
theorem not_bubbleAdd_isNormalForm_true :
    ¬ IsNormalForm bubbleAddE1 (initialAlgebra bubbleAddE0) (.inl .bool)
      (baEmbed (.inl .bool) true) :=
  fun h ↦ h _ bubbleAdd_eqStep_true_self

/-- `false` is **not** an `eqStep bubbleAddE1`-normal form in `initialAlgebra bubbleAddE0`. -/
theorem not_bubbleAdd_isNormalForm_false :
    ¬ IsNormalForm bubbleAddE1 (initialAlgebra bubbleAddE0) (.inl .bool)
      (baEmbed (.inl .bool) false) :=
  fun h ↦ h _ bubbleAdd_eqStep_false_self

/-- `eqStep bubbleAddE1` is **not** terminating on `initialAlgebra bubbleAddE0` (`RewAdj.tex:
2084–2112`), so `eqNFAlgebra`/`eqNFHom` cannot be built for `(bubbleAddE0, bubbleAddE1)`. -/
theorem not_bubbleAdd_isTerminating :
    ¬ IsTerminating bubbleAddE1 (initialAlgebra bubbleAddE0) := by
  intro hTerm
  have hrec : ∀ x : (initialAlgebra bubbleAddE0).carrier (.inl .bool),
      x = baEmbed (.inl .bool) true → False := by
    intro x hx
    refine Acc.rec (fun z _ ih hz ↦ ih z (hz ▸ bubbleAdd_eqStep_true_self) hz)
      ((hTerm (.inl .bool)).apply x) hx
  exact hrec (baEmbed (.inl .bool) true) rfl

private def baOptLt (m : ℕ) (bm : Bool) (n : ℕ) (bn : Bool) : Option Bool :=
  if !bn && n ≤ m then some false
  else if !bm && m < n then some true
  else none

@[reducible] private def baBoolJunkAlg : MSAlgebra.{0, 0} bubbleAddSig.toMS where
  carrier | .inl .nat => ℕ × Bool | .inl .bool => Option Bool | .inr () => Unit
  op {w s} fn args := match w, s, fn, args with
    | _, _, .base .zero, .nil => (0, false)
    | _, _, .base .succ, .cons (k, b) .nil => (k + 1, b)
    | _, _, .base .btrue, .nil => some true
    | _, _, .base .bfalse, .nil => some false
    | _, _, .base .lt, .cons (m, bm) (.cons (n, bn) .nil) => baOptLt m bm n bn
    | _, _, .base .elem, _ | _, _, .base .nil, _ | _, _, .base .append, _ => ()
    | _, _, .add, .cons _ (.cons _ .nil) => (0, true)

private lemma bubbleAddE0_holdsIn_boolJunk : ∀ e ∈ bubbleAddE0, e.HoldsIn baBoolJunkAlg := by
  rintro e (rfl | rfl | rfl | rfl) θ _ <;>
    (dsimp only [baAssocEq, baLt0sEq, baLt0Eq, baLtssEq]
     rw [eval_closeCompTerm, eval_closeCompTerm])
  · change baOptLt 0 false ((θ (.inl .nat) ()).1 + 1) (θ (.inl .nat) ()).2 = some true
    simp [baOptLt]
  · change baOptLt (θ (.inl .nat) ()).1 (θ (.inl .nat) ()).2 0 false = some false
    simp [baOptLt]
  · change baOptLt ((θ (.inl .nat) false).1 + 1) (θ (.inl .nat) false).2
        ((θ (.inl .nat) true).1 + 1) (θ (.inl .nat) true).2 =
      baOptLt (θ (.inl .nat) false).1 (θ (.inl .nat) false).2
        (θ (.inl .nat) true).1 (θ (.inl .nat) true).2
    simp only [baOptLt, Nat.succ_le_succ_iff, Nat.succ_lt_succ_iff]

/-- `HasNoJunk` **fails** on `0_{E₀} = initialAlgebra bubbleAddE0` (`RewAdj.tex:2458–2465`): the
unevaluated comparison `(0 + 0) < (0 + 0)` in `initialAlgebra bubbleAddE0` is distinct from both
`true` and `false`. -/
theorem not_bubbleAdd_hasNoJunk_E0 :
    ¬ HasNoJunk (initialAlgebra bubbleAddE0) bubbleAddNF bubbleAddGamma := by
  intro hNoJunk
  let z0 : GroundTerm bubbleAddSig.toMS (.inl .nat) := baReifyNat 0
  let add00 : GroundTerm bubbleAddSig.toMS (.inl .nat) :=
    .app BubbleAddOp.add (.cons z0 (.cons z0 .nil))
  let q : (initialAlgebra bubbleAddE0).carrier (.inl .bool) :=
    Quot.mk (EqCon bubbleAddE0 (.inl .bool))
      (.app (BubbleAddOp.base .lt) (.cons add00 (.cons add00 .nil)))
  have hprem : IsPremiseSort bubbleAddGamma (.inl .bool) :=
    ⟨bubbleAddSwapRule, rfl, ⟨.inl .bool,
      closeCompTerm (msig := bubbleAddSig.toMS) (X := CompTwoNatVars)
        (.app (BubbleAddOp.base .lt) (.cons (.var true) (.cons (.var false) .nil))),
      closeCompTerm (msig := bubbleAddSig.toMS) (X := CompTwoNatVars)
        (.app (BubbleAddOp.base .btrue) .nil)⟩,
      (POAAtom.mem_eqSet_iff _ _).mpr (List.mem_singleton.mpr rfl), rfl⟩
  obtain ⟨c, _, hqc⟩ := hNoJunk (.inl .bool) hprem q
  have hsound := eqCon_sound bubbleAddE0_holdsIn_boolJunk
    ((initialAlgebra_mk_eq_iff bubbleAddE0).mp hqc)
  cases c with | base f₀ => cases f₀ with
  | btrue => cases hsound
  | bfalse => cases hsound


end Papers.arxiv_2204_12133
