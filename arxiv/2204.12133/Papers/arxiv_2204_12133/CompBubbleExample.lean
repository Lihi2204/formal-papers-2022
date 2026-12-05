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

public import Papers.arxiv_2204_12133.Completeness

/-!
# Computational User-Defined `BUBBLE-SORT`: Convergence, Coherence, and Protection

Formalization of the Section 5 computational user-defined `BUBBLE-SORT` example
( and Boolean protection) from Răzvan Diaconescu, *Non-deterministic
Algebraic Rewriting as Adjunction* (`arXiv:2204.12133v1`), under standard Lean axioms: explicit
isomorphism `compBubbleE0Iso`, termination and confluence of `<`-reduction modulo associativity
(`compBubbleE1_isTerminating`, `compBubbleE1_isConfluent`), vacuous coherence
(`compBubble_rewStep_empty`, `compBubble_isCoherent`), Boolean protection on `0_E` (`E'₀ = E`,
`E'₁ = ∅` via `compBubble_hasConstPremises`, `compBubble_hasNoJunk`, `compBubble_hasNoConfusion`),
and compiling counterexamples refuting `HasNoJunk` on `0_{E₀}` (`not_compBubble_hasNoJunk_E0`) and
concrete completeness for `(compBubbleE0, compBubbleE1, compBubbleGamma)`
(`compBubble_completeness_counterexample`, `compBubble_isEmpty_poaHom_operational`).

## Main declarations

- `Papers.arxiv_2204_12133.compBubbleSig`, `Papers.arxiv_2204_12133.compBubbleE0`,
  `Papers.arxiv_2204_12133.compBubbleE1`, `Papers.arxiv_2204_12133.compBubbleGamma`,
  `Papers.arxiv_2204_12133.compBubbleE0Iso`,
  `Papers.arxiv_2204_12133.compBubbleE1_isTerminating`,
  `Papers.arxiv_2204_12133.compBubbleE1_isConfluent`,
  `Papers.arxiv_2204_12133.compBubble_rewStep_empty`,
  `Papers.arxiv_2204_12133.compBubble_isCoherent`,
  `Papers.arxiv_2204_12133.compBubble_hasConstPremises`,
  `Papers.arxiv_2204_12133.compBubble_hasNoJunk`,
  `Papers.arxiv_2204_12133.compBubble_hasNoConfusion`,
  `Papers.arxiv_2204_12133.not_compBubble_hasNoJunk_E0`,
  `Papers.arxiv_2204_12133.compBubble_completeness_counterexample`,
  `Papers.arxiv_2204_12133.compBubble_isEmpty_poaHom_operational`

## Source correspondence

- `RewAdj.tex` (`arXiv:2204.12133v1`), Section 5:
  - Example (, lines 1865–1887) & Section 5.4 Boolean protection
    (lines 2407–2414, 2446–2465): `compBubble*`.

## Formalization Notes

See `README.md#formalization-notes` item 9: Corollary  (`:2407`)
requires `HasNoJunk` on `0_{E₀}`, whereas `:2446-2448` shifts to `0_E` and `:2458-2465` asserts
Boolean protection for all `BUBBLE-SORT` variants. On `initialAlgebra compBubbleE0`,
`not_compBubble_hasNoJunk_E0` disproves `HasNoJunk` (via `0 < 0`) and
`compBubble_completeness_counterexample` / `compBubble_isEmpty_poaHom_operational` disprove
concrete completeness; `compBubble_hasConstPremises`, `compBubble_hasNoJunk`, and
`compBubble_hasNoConfusion` formalize the repaired `0_E` (`E'₀ = E`, `E'₁ = ∅`) reading.
-/

@[expose] public section

namespace Papers.arxiv_2204_12133

open ManySortedAlgebra

universe u v

/-! ### 2. User-Defined `BUBBLE-SORT`: Convergence Modulo `E₀`, Coherence, and Protection -/

/-- Data sorts `{nat, bool}` for computational `BUBBLE-SORT` examples. -/
inductive CompBubbleDataSort : Type where
  /-- Natural number sort. -/ | nat : CompBubbleDataSort
  /-- Boolean sort. -/ | bool : CompBubbleDataSort
  deriving DecidableEq

/-- Operations of user-defined `BUBBLE-SORT` (`0, s, true, false, <, elem, nil, append`). -/
inductive CompBubbleOp :
    List (CompBubbleDataSort ⊕ Unit) → CompBubbleDataSort ⊕ Unit → Type where
  /-- Zero `0 : → nat`. -/ | zero : CompBubbleOp [] (.inl .nat)
  /-- Successor `s : nat → nat`. -/ | succ : CompBubbleOp [.inl .nat] (.inl .nat)
  /-- Boolean `true : → bool`. -/ | btrue : CompBubbleOp [] (.inl .bool)
  /-- Boolean `false : → bool`. -/ | bfalse : CompBubbleOp [] (.inl .bool)
  /-- Strict inequality `lt : nat × nat → bool`. -/
  | lt : CompBubbleOp [.inl .nat, .inl .nat] (.inl .bool)
  /-- Singleton list `elem : nat → list`. -/ | elem : CompBubbleOp [.inl .nat] (.inr ())
  /-- Empty list `nil : → list`. -/ | nil : CompBubbleOp [] (.inr ())
  /-- Concatenation `append : list × list → list`. -/
  | append : CompBubbleOp [.inr (), .inr ()] (.inr ())

/-- Preordered signature of user-defined `BUBBLE-SORT`. -/
@[reducible] def compBubbleSig : POASignature.{0} := ⟨CompBubbleDataSort, Unit, CompBubbleOp⟩

/-- Single-`nat` variable family for `BUBBLE-SORT` equations. -/
abbrev CompOneNatVars : CompBubbleDataSort ⊕ Unit → Type | .inl .nat => Unit | _ => PEmpty

/-- Two-`nat` variable family for `BUBBLE-SORT` equations and rules. -/
abbrev CompTwoNatVars : CompBubbleDataSort ⊕ Unit → Type | .inl .nat => Bool | _ => PEmpty

/-- Three-`list` variable family for list associativity. -/
abbrev CompThreeListVars : CompBubbleDataSort ⊕ Unit → Type | .inr () => Fin 3 | _ => PEmpty

lemma eqCon_mk {msig : MSASignature.{0}} {E : Set (CondEq msig)} {e : CondEq msig}
    (he : e ∈ E) {X : msig.Sorts → Type} {s : msig.Sorts} {lhs rhs : MSTerm msig X s}
    (h : e = ⟨X, [], s, closeCompTerm lhs, closeCompTerm rhs⟩)
    (σ : ∀ t, X t → GroundTerm msig t) : EqCon E s (lhs.subst σ) (rhs.subst σ) :=
  eqCon_closeRule (h ▸ he) σ

lemma eqStep_mk {msig : MSASignature.{0}} {E₁ : Set (CondEq msig)}
    {B : MSAlgebra.{0, 0} msig} {e : CondEq msig} (he : e ∈ E₁)
    {X : msig.Sorts → Type} {s : msig.Sorts} {lhs rhs : MSTerm msig X s}
    (h : e = ⟨X, [], s, closeCompTerm lhs, closeCompTerm rhs⟩)
    (θ : ∀ t, X t → B.carrier t) {u : msig.Sorts} (c : AlgContext msig B s u) :
    eqStep E₁ B u (c.eval (B.evalTerm θ lhs)) (c.eval (B.evalTerm θ rhs)) :=
  eqStep_closeRule (h ▸ he) θ c

/-- Generic list associativity equation builder. -/
@[reducible] def mkAssocEq
    {op : List (CompBubbleDataSort ⊕ Unit) → CompBubbleDataSort ⊕ Unit → Type}
    (appOp : op [.inr (), .inr ()] (.inr ())) :
    CondEq (POASignature.mk CompBubbleDataSort Unit op).toMS :=
  let ms := (POASignature.mk CompBubbleDataSort Unit op).toMS
  ⟨CompThreeListVars, [], .inr (),
   closeCompTerm (msig := ms) (.app appOp
     (.cons (.app appOp (.cons (.var 0) (.cons (.var 1) .nil))) (.cons (.var 2) .nil))),
   closeCompTerm (msig := ms) (.app appOp
     (.cons (.var 0) (.cons (.app appOp (.cons (.var 1) (.cons (.var 2) .nil))) .nil)))⟩

/-- Generic `(0 < s n) = true` equation builder. -/
@[reducible] def mkLt0sEq
    {op : List (CompBubbleDataSort ⊕ Unit) → CompBubbleDataSort ⊕ Unit → Type}
    (z : op [] (.inl .nat)) (sc : op [.inl .nat] (.inl .nat))
    (bt : op [] (.inl .bool)) (lt : op [.inl .nat, .inl .nat] (.inl .bool)) :
    CondEq (POASignature.mk CompBubbleDataSort Unit op).toMS :=
  let ms := (POASignature.mk CompBubbleDataSort Unit op).toMS
  ⟨CompOneNatVars, [], .inl .bool,
   closeCompTerm (msig := ms)
     (.app lt (.cons (.app z .nil) (.cons (.app sc (.cons (.var ()) .nil)) .nil))),
   closeCompTerm (msig := ms) (.app bt .nil)⟩

/-- Generic `(n < 0) = false` equation builder. -/
@[reducible] def mkLt0Eq
    {op : List (CompBubbleDataSort ⊕ Unit) → CompBubbleDataSort ⊕ Unit → Type}
    (z : op [] (.inl .nat)) (bf : op [] (.inl .bool))
    (lt : op [.inl .nat, .inl .nat] (.inl .bool)) :
    CondEq (POASignature.mk CompBubbleDataSort Unit op).toMS :=
  let ms := (POASignature.mk CompBubbleDataSort Unit op).toMS
  ⟨CompOneNatVars, [], .inl .bool,
   closeCompTerm (msig := ms) (.app lt (.cons (.var ()) (.cons (.app z .nil) .nil))),
   closeCompTerm (msig := ms) (.app bf .nil)⟩

/-- Generic `(s m < s n) = (m < n)` equation builder. -/
@[reducible] def mkLtssEq
    {op : List (CompBubbleDataSort ⊕ Unit) → CompBubbleDataSort ⊕ Unit → Type}
    (sc : op [.inl .nat] (.inl .nat)) (lt : op [.inl .nat, .inl .nat] (.inl .bool)) :
    CondEq (POASignature.mk CompBubbleDataSort Unit op).toMS :=
  let ms := (POASignature.mk CompBubbleDataSort Unit op).toMS
  ⟨CompTwoNatVars, [], .inl .bool,
   closeCompTerm (msig := ms) (.app lt
     (.cons (.app sc (.cons (.var false) .nil)) (.cons (.app sc (.cons (.var true) .nil)) .nil))),
   closeCompTerm (msig := ms) (.app lt (.cons (.var false) (.cons (.var true) .nil)))⟩

/-- Generic bubble-sort swap rule builder. -/
@[reducible] def mkSwapRule
    {op : List (CompBubbleDataSort ⊕ Unit) → CompBubbleDataSort ⊕ Unit → Type}
    (bt : op [] (.inl .bool)) (lt : op [.inl .nat, .inl .nat] (.inl .bool))
    (el : op [.inl .nat] (.inr ())) (ap : op [.inr (), .inr ()] (.inr ())) :
    CondTrans ⟨CompBubbleDataSort, Unit, op⟩ :=
  let sig : POASignature.{0} := ⟨CompBubbleDataSort, Unit, op⟩
  ⟨CompTwoNatVars,
   [.inl ⟨.inl .bool,
     closeCompTerm (msig := sig.toMS) (.app lt (.cons (.var true) (.cons (.var false) .nil))),
     closeCompTerm (msig := sig.toMS) (.app bt .nil)⟩],
   (),
   closeCompTerm (msig := sig.toMS)
     (.app ap (.cons (.app el (.cons (.var false) .nil))
       (.cons (.app el (.cons (.var true) .nil)) .nil))),
   closeCompTerm (msig := sig.toMS)
     (.app ap (.cons (.app el (.cons (.var true) .nil))
       (.cons (.app el (.cons (.var false) .nil)) .nil)))⟩

/-- Associativity of list concatenation in `compBubbleSig`. -/
@[reducible] def compBubbleAssocEq : CondEq compBubbleSig.toMS := mkAssocEq CompBubbleOp.append
/-- Equation `(0 < s n) = true` in `compBubbleSig`. -/
@[reducible] def compBubbleLtZeroSuccEq : CondEq compBubbleSig.toMS :=
  mkLt0sEq .zero .succ .btrue .lt
/-- Equation `(n < 0) = false` in `compBubbleSig`. -/
@[reducible] def compBubbleLtZeroEq : CondEq compBubbleSig.toMS := mkLt0Eq .zero .bfalse .lt
/-- Equation `(s m < s n) = (m < n)` in `compBubbleSig`. -/
@[reducible] def compBubbleLtSuccSuccEq : CondEq compBubbleSig.toMS := mkLtssEq .succ .lt
/-- Structural axiom set `E₀ = {assoc}` for user-defined `BUBBLE-SORT`. -/
def compBubbleE0 : Set (CondEq compBubbleSig.toMS) := {compBubbleAssocEq}
/-- Executable equation set `E₁` consisting of the three defining equations of `<`. -/
def compBubbleE1 : Set (CondEq compBubbleSig.toMS) :=
  {compBubbleLtZeroSuccEq, compBubbleLtZeroEq, compBubbleLtSuccSuccEq}
/-- Conditional adjacent-swap transition `crl m n => n m if n < m = true`. -/
@[reducible] def compBubbleSwapRule : CondTrans compBubbleSig :=
  mkSwapRule CompBubbleOp.btrue .lt .elem .append
/-- Transition set `Γ` containing the single bubble-sort adjacent swap rule. -/
def compBubbleGamma : Set (CondTrans compBubbleSig) := {compBubbleSwapRule}

/-- Boolean expressions in `0_{E₀}`: Boolean constants plus unevaluated inequalities `lt m n`. -/
inductive CompBubbleBoolExpr : Type where
  /-- Constant `true`. -/ | btrue : CompBubbleBoolExpr
  /-- Constant `false`. -/ | bfalse : CompBubbleBoolExpr
  /-- Unevaluated inequality `m < n`. -/ | lt : ℕ → ℕ → CompBubbleBoolExpr
  deriving DecidableEq

/-- Carrier family for the concrete model isomorphic to `initialAlgebra compBubbleE0`. -/
abbrev CompBubbleE0Carrier : CompBubbleDataSort ⊕ Unit → Type
  | .inl .nat => ℕ | .inl .bool => CompBubbleBoolExpr
  | .inr () => { l : List (Option ℕ) // l ≠ [] }

/-- Concrete algebra isomorphic to `initialAlgebra compBubbleE0`. -/
@[reducible] def compBubbleE0Alg : MSAlgebra.{0, 0} compBubbleSig.toMS where
  carrier := CompBubbleE0Carrier
  op {w s} fn args := match w, s, fn, args with
    | _, _, .zero, .nil => 0 | _, _, .succ, .cons n .nil => n + 1
    | _, _, .btrue, .nil => .btrue | _, _, .bfalse, .nil => .bfalse
    | _, _, .lt, .cons m (.cons n .nil) => .lt m n
    | _, _, .elem, .cons n .nil => ⟨[some n], by simp⟩
    | _, _, .nil, .nil => ⟨[none], by simp⟩
    | _, _, .append, .cons l₁ (.cons l₂ .nil) => ⟨l₁.1 ++ l₂.1, by simp [l₁.2]⟩

lemma compBubbleE0_holdsIn_alg : ∀ e ∈ compBubbleE0, e.HoldsIn compBubbleE0Alg := by
  rintro e rfl _ _; dsimp only [compBubbleAssocEq, mkAssocEq]
  rw [eval_closeCompTerm, eval_closeCompTerm]; exact Subtype.ext (List.append_assoc _ _ _)

/-- Canonical numeral ground terms over `compBubbleSig`. -/
def cbReifyNat : ℕ → GroundTerm compBubbleSig.toMS (.inl .nat)
  | 0 => .app CompBubbleOp.zero .nil
  | n + 1 => .app CompBubbleOp.succ (.cons (cbReifyNat n) .nil)

/-- Canonical Boolean expression ground terms over `compBubbleSig`. -/
def cbReifyBool : CompBubbleBoolExpr → GroundTerm compBubbleSig.toMS (.inl .bool)
  | .btrue => .app CompBubbleOp.btrue .nil | .bfalse => .app CompBubbleOp.bfalse .nil
  | .lt m n => .app CompBubbleOp.lt (.cons (cbReifyNat m) (.cons (cbReifyNat n) .nil))

/-- Canonical singleton/nil list ground terms over `compBubbleSig`. -/
def cbReifyItem : Option ℕ → GroundTerm compBubbleSig.toMS (.inr ())
  | none => .app CompBubbleOp.nil .nil
  | some n => .app CompBubbleOp.elem (.cons (cbReifyNat n) .nil)

/-- Canonical non-empty list ground terms over `compBubbleSig`. -/
def cbReifyListAux : (l : List (Option ℕ)) → l ≠ [] → GroundTerm compBubbleSig.toMS (.inr ())
  | [], h => False.elim (h rfl) | [x], _ => cbReifyItem x
  | x :: y :: xs, _ => .app CompBubbleOp.append
      (.cons (cbReifyItem x) (.cons (cbReifyListAux (y :: xs) (by simp)) .nil))

/-- Canonical ground term representative for each element of `CompBubbleE0Carrier`. -/
def cbReify : ∀ u, CompBubbleE0Carrier u → GroundTerm compBubbleSig.toMS u
  | .inl .nat, n => cbReifyNat n | .inl .bool, b => cbReifyBool b
  | .inr (), l => cbReifyListAux l.1 l.2

private lemma cbEval_reifyNat (n : ℕ) : compBubbleE0Alg.eval (cbReifyNat n) = n := by
  induction n with | zero => rfl | succ n ih => exact congrArg Nat.succ ih

private lemma cbEval_reifyBool : ∀ b, compBubbleE0Alg.eval (cbReifyBool b) = b
  | .btrue => rfl | .bfalse => rfl
  | .lt m n => congrArg₂ CompBubbleBoolExpr.lt (cbEval_reifyNat m) (cbEval_reifyNat n)

private lemma cbEval_reifyItem : ∀ x, compBubbleE0Alg.eval (cbReifyItem x) = ⟨[x], by simp⟩
  | none => rfl | some n => Subtype.ext (congrArg (fun k ↦ [some k]) (cbEval_reifyNat n))

private lemma cbEval_reifyListAux : ∀ (l : List (Option ℕ)) (hl : l ≠ []),
    compBubbleE0Alg.eval (cbReifyListAux l hl) = ⟨l, hl⟩
  | [], hl => False.elim (hl rfl) | [x], _ => cbEval_reifyItem x
  | x :: y :: xs, _ => Subtype.ext <| by
      change (compBubbleE0Alg.eval (cbReifyItem x)).1 ++
          (compBubbleE0Alg.eval (cbReifyListAux (y :: xs) (by simp))).1 = x :: y :: xs
      rw [cbEval_reifyItem, cbEval_reifyListAux (y :: xs) (by simp)]; rfl

private lemma cbEqCon_assoc (t₁ t₂ t₃ : GroundTerm compBubbleSig.toMS (.inr ())) :
    EqCon compBubbleE0 (.inr ())
      (.app CompBubbleOp.append (.cons (.app CompBubbleOp.append (.cons t₁ (.cons t₂ .nil)))
        (.cons t₃ .nil)))
      (.app CompBubbleOp.append (.cons t₁ (.cons (.app CompBubbleOp.append
        (.cons t₂ (.cons t₃ .nil))) .nil))) :=
  eqCon_mk (E := compBubbleE0) (Set.mem_singleton compBubbleAssocEq) rfl
    (fun | .inl _, e => e.elim | .inr (), 0 => t₁ | .inr (), 1 => t₂ | .inr (), 2 => t₃)

private lemma cbEqCon_append_reify :
    ∀ (l₁ l₂ : List (Option ℕ)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      EqCon compBubbleE0 (.inr ())
        (.app CompBubbleOp.append
          (.cons (cbReifyListAux l₁ h₁) (.cons (cbReifyListAux l₂ h₂) .nil)))
        (cbReifyListAux (l₁ ++ l₂) (by simp [h₁]))
  | [], _, h₁, _ => False.elim (h₁ rfl) | [_], _ :: _, _, _ => .refl _
  | x :: y :: xs, l₂, _, h₂ =>
      (cbEqCon_assoc (cbReifyItem x) (cbReifyListAux (y :: xs) (by simp))
        (cbReifyListAux l₂ h₂)).trans
        (.cong CompBubbleOp.append (.cons (.refl _)
          (.cons (cbEqCon_append_reify (y :: xs) l₂ (by simp) h₂) .nil)))

private lemma cbEqCon_reify :
    ∀ {u : CompBubbleDataSort ⊕ Unit} (t : GroundTerm compBubbleSig.toMS u),
      EqCon compBubbleE0 u t (cbReify u (compBubbleE0Alg.eval t)) := by
  refine MSTerm.recOn_term
    (P := fun u t ↦ EqCon compBubbleE0 u t (cbReify u (compBubbleE0Alg.eval t)))
    (fun e ↦ PEmpty.elim e) (fun fn args ih ↦ ?_)
  match fn, args, ih with
  | .zero, .nil, .nil | .btrue, .nil, .nil | .bfalse, .nil, .nil | .nil, .nil, .nil => exact .refl _
  | .succ, .cons _ .nil, .cons h .nil => exact .cong CompBubbleOp.succ (.cons h .nil)
  | .lt, .cons _ (.cons _ .nil), .cons h₁ (.cons h₂ .nil) =>
      exact .cong CompBubbleOp.lt (.cons h₁ (.cons h₂ .nil))
  | .elem, .cons _ .nil, .cons h .nil => exact .cong CompBubbleOp.elem (.cons h .nil)
  | .append, .cons t₁ (.cons t₂ .nil), .cons h₁ (.cons h₂ .nil) =>
      exact (EqCon.cong CompBubbleOp.append (.cons h₁ (.cons h₂ .nil))).trans
        (cbEqCon_append_reify (compBubbleE0Alg.eval t₁).1 (compBubbleE0Alg.eval t₂).1
          (compBubbleE0Alg.eval t₁).2 (compBubbleE0Alg.eval t₂).2)

/-- Explicit isomorphism `initialAlgebra compBubbleE0 ≅ compBubbleE0Alg`. -/
noncomputable def compBubbleE0Iso : MSIso (initialAlgebra compBubbleE0) compBubbleE0Alg :=
  msIsoOfBijective (initialAlgebra.lift compBubbleE0 compBubbleE0_holdsIn_alg) (fun u ↦ ⟨by
    intro q₁ q₂ hq
    obtain ⟨t₁, rfl⟩ := Quot.exists_rep q₁; obtain ⟨t₂, rfl⟩ := Quot.exists_rep q₂
    rw [initialAlgebra.lift_mk, initialAlgebra.lift_mk] at hq
    refine Quot.sound ((cbEqCon_reify t₁).trans ?_); rw [hq]; exact (cbEqCon_reify t₂).symm,
    fun y ↦ ⟨Quot.mk _ (cbReify u y), by
      rw [initialAlgebra.lift_mk]
      rcases u with (_ | _) | ⟨⟩
      · exact cbEval_reifyNat y
      · exact cbEval_reifyBool y
      · exact cbEval_reifyListAux y.1 y.2⟩⟩)

private lemma cbOp_arity : ∀ {w s}, CompBubbleOp w s → ∀ {u}, u ∈ w →
    (u = .inl .nat ∧ (s = .inl .nat ∨ s = .inl .bool ∨ s = .inr ())) ∨
    (u = .inr () ∧ s = .inr ())
  | _, _, .zero, _, h | _, _, .btrue, _, h | _, _, .bfalse, _, h | _, _, .nil, _, h => by cases h
  | _, _, .succ, _, h => by simp only [List.mem_singleton] at h; exact Or.inl ⟨h, Or.inl rfl⟩
  | _, _, .lt, _, h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
  | _, _, .elem, _, h => by
      simp only [List.mem_singleton] at h; exact Or.inl ⟨h, Or.inr (Or.inr rfl)⟩
  | _, _, .append, _, h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact Or.inr ⟨rfl, rfl⟩

private lemma cbAlgContext_eval_bool_eq : ∀ {hole out : CompBubbleDataSort ⊕ Unit}
    (c : AlgContext compBubbleSig.toMS compBubbleE0Alg hole out), hole = .inl .bool →
    out = .inl .bool ∧ ∀ b, HEq (c.eval b) b
  | _, _, .hole, hhole => ⟨hhole, fun _ ↦ HEq.rfl⟩
  | _, _, @AlgContext.step _ _ _ w₁ w₂ _ _ f _ sub _, hhole => by
      obtain ⟨hmid, _⟩ := cbAlgContext_eval_bool_eq sub hhole; subst hmid
      rcases cbOp_arity f (by simp : Sum.inl .bool ∈ w₁ ++ Sum.inl .bool :: w₂) with
        ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

private lemma cbEqStep_alg_iff {u : CompBubbleDataSort ⊕ Unit} {x y : CompBubbleE0Carrier u} :
    eqStep compBubbleE1 compBubbleE0Alg u x y ↔
      ∃ h : u = .inl .bool,
        let xb := cast (congrArg CompBubbleE0Carrier h) x
        let yb := cast (congrArg CompBubbleE0Carrier h) y
        (∃ n, xb = .lt 0 (n + 1) ∧ yb = .btrue) ∨ (∃ n, xb = .lt n 0 ∧ yb = .bfalse) ∨
        (∃ m n, xb = .lt (m + 1) (n + 1) ∧ yb = .lt m n) := by
  constructor
  · rintro ⟨e, he, θ, c, _, hx, hy⟩
    have hsort : e.sort = .inl .bool := by rcases he with rfl | rfl | rfl <;> rfl
    obtain ⟨rfl, hc⟩ := cbAlgContext_eval_bool_eq c hsort; refine ⟨rfl, ?_⟩
    rcases he with rfl | rfl | rfl
    · exact Or.inl ⟨θ (.inl .nat) (), eq_of_heq ((heq_of_eq hx).trans (hc _)),
        eq_of_heq ((heq_of_eq hy).trans (hc _))⟩
    · exact Or.inr (Or.inl ⟨θ (.inl .nat) (), eq_of_heq ((heq_of_eq hx).trans (hc _)),
        eq_of_heq ((heq_of_eq hy).trans (hc _))⟩)
    · exact Or.inr (Or.inr ⟨θ (.inl .nat) false, θ (.inl .nat) true,
        eq_of_heq ((heq_of_eq hx).trans (hc _)), eq_of_heq ((heq_of_eq hy).trans (hc _))⟩)
  · rintro ⟨rfl, ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨m, n, rfl, rfl⟩⟩
    · exact eqStep_mk (E₁ := compBubbleE1) (B := compBubbleE0Alg) (Or.inl rfl) rfl
        (fun | .inl .nat, () => n | .inl .bool, e => e.elim | .inr (), e => e.elim) .hole
    · exact eqStep_mk (E₁ := compBubbleE1) (B := compBubbleE0Alg) (Or.inr (Or.inl rfl)) rfl
        (fun | .inl .nat, () => n | .inl .bool, e => e.elim | .inr (), e => e.elim) .hole
    · exact eqStep_mk (E₁ := compBubbleE1) (B := compBubbleE0Alg) (Or.inr (Or.inr rfl)) rfl
        (fun | .inl .nat, false => m | .inl .nat, true => n
             | .inl .bool, e => e.elim | .inr (), e => e.elim) .hole

private def cbBoolMeasure : CompBubbleBoolExpr → ℕ
  | .btrue | .bfalse => 0 | .lt m n => m + n + 1

private lemma cbEqStep_alg_terminating : IsTerminating compBubbleE1 compBubbleE0Alg := by
  intro u; rcases u with (_ | _) | ⟨⟩
  · exact wf_of_empty fun _ _ h ↦ by obtain ⟨h', _⟩ := cbEqStep_alg_iff.mp h; cases h'
  · exact Subrelation.wf (fun {y x} h ↦ by
      obtain ⟨_, ⟨n, hx, hy⟩ | ⟨n, hx, hy⟩ | ⟨m, n, hx, hy⟩⟩ := cbEqStep_alg_iff.mp h <;>
        (change cbBoolMeasure y < cbBoolMeasure x
         have hx' : x = _ := hx; have hy' : y = _ := hy
         rw [hx', hy']; dsimp [cbBoolMeasure]; omega))
      (InvImage.wf cbBoolMeasure Nat.lt_wfRel.wf)
  · exact wf_of_empty fun _ _ h ↦ by obtain ⟨h', _⟩ := cbEqStep_alg_iff.mp h; cases h'

private lemma cbEqStep_alg_det {u : CompBubbleDataSort ⊕ Unit} {x y z : CompBubbleE0Carrier u}
    (hxy : eqStep compBubbleE1 compBubbleE0Alg u x y)
    (hxz : eqStep compBubbleE1 compBubbleE0Alg u x z) : y = z := by
  obtain ⟨h, h1⟩ := cbEqStep_alg_iff.mp hxy; subst h; obtain ⟨_, h2⟩ := cbEqStep_alg_iff.mp hxz
  rcases h1 with ⟨n₁, hx₁, hy⟩ | ⟨n₁, hx₁, hy⟩ | ⟨m₁, n₁, hx₁, hy⟩ <;>
    rcases h2 with ⟨n₂, hx₂, hz⟩ | ⟨n₂, hx₂, hz⟩ | ⟨m₂, n₂, hx₂, hz⟩ <;>
    rw [hx₁] at hx₂ <;> cases hx₂
  · exact hy.trans hz.symm
  · exact hy.trans hz.symm
  · exact hy.trans hz.symm

/-- `compBubbleE1` is strongly normalizing on `initialAlgebra compBubbleE0`. -/
theorem compBubbleE1_isTerminating : IsTerminating compBubbleE1 (initialAlgebra compBubbleE0) :=
  (msIso_isTerminating_iff compBubbleE0Iso).mpr cbEqStep_alg_terminating

/-- `compBubbleE1` is confluent on `initialAlgebra compBubbleE0`. -/
theorem compBubbleE1_isConfluent : IsConfluent compBubbleE1 (initialAlgebra compBubbleE0) :=
  (msIso_isConfluent_iff compBubbleE0Iso).mpr
    (cbEqStep_alg_terminating.isConfluent_of_isLocallyConfluent fun _ _ _ c hab hac ↦ by
      rw [cbEqStep_alg_det hab hac]; exact ⟨c, .refl, .refl⟩)

private lemma cbSwapRule_eq_mem {a : EqAtom (compBubbleSig.addConstants CompTwoNatVars).toMS}
    (ha : a ∈ compBubbleSwapRule.eqSet) :
    a = ⟨.inl .bool,
      closeCompTerm (msig := compBubbleSig.toMS) (X := CompTwoNatVars)
        (.app CompBubbleOp.lt (.cons (.var true) (.cons (.var false) .nil))),
      closeCompTerm (msig := compBubbleSig.toMS) (X := CompTwoNatVars)
        (.app CompBubbleOp.btrue .nil)⟩ := by
  change a ∈ POAAtom.eqSet compBubbleSwapRule.premises at ha
  rw [POAAtom.mem_eqSet_iff] at ha; exact Sum.inl.inj (List.mem_singleton.mp ha)

/-- In `initialAlgebra compBubbleE0`, the transition relation `rewStep compBubbleGamma` is empty
because `<` is never equal to `true` modulo associativity alone. -/
theorem compBubble_rewStep_empty :
    ∀ (l₁ l₂ : (initialAlgebra compBubbleE0).carrier (.inr ())),
      ¬ rewStep compBubbleGamma (initialAlgebra compBubbleE0) () l₁ l₂ := by
  intro l₁ l₂ hstep
  rcases (msIso_rewStep_iff compBubbleE0Iso).mp hstep with ⟨_, γ, hγ, θ, _, heq, _, _, _⟩
  rw [compBubbleGamma, Set.mem_singleton_iff] at hγ; subst hγ
  have hcond := (diagRel_iff _ _).mp (heq ⟨.inl .bool,
    closeCompTerm (msig := compBubbleSig.toMS) (X := CompTwoNatVars)
      (.app CompBubbleOp.lt (.cons (.var true) (.cons (.var false) .nil))),
    closeCompTerm (msig := compBubbleSig.toMS) (X := CompTwoNatVars)
      (.app CompBubbleOp.btrue .nil)⟩
    ((POAAtom.mem_eqSet_iff _ _).mpr (List.mem_singleton.mpr rfl)))
  rw [eval_closeCompTerm, eval_closeCompTerm] at hcond; cases hcond

/-- Consequently, `compBubbleGamma` is vacuously coherent with respect to `eqNFHom` on
`initialAlgebra compBubbleE0`. -/
theorem compBubble_isCoherent :
    IsCoherent compBubbleGamma (eqNFHom compBubbleE1_isConfluent compBubbleE1_isTerminating) :=
  isCoherent_of_rewStep_empty _ fun () ↦ compBubble_rewStep_empty

@[reducible] private def cbStdBoolModel : MSAlgebra.{0, 0} compBubbleSig.toMS where
  carrier | .inl .nat => ℕ | .inl .bool => Bool | .inr () => List ℕ
  op {w s} fn args := match w, s, fn, args with
    | _, _, .zero, .nil => 0 | _, _, .succ, .cons n .nil => n + 1
    | _, _, .btrue, .nil => true | _, _, .bfalse, .nil => false
    | _, _, .lt, .cons m (.cons n .nil) => decide (m < n)
    | _, _, .elem, .cons n .nil => [n] | _, _, .nil, .nil => []
    | _, _, .append, .cons l₁ (.cons l₂ .nil) => l₁ ++ l₂

private lemma compBubble_union_holdsIn_std :
    ∀ e ∈ compBubbleE0 ∪ compBubbleE1, e.HoldsIn cbStdBoolModel := by
  rintro e (rfl | rfl | rfl | rfl) θ _ <;>
    (dsimp only [compBubbleAssocEq, compBubbleLtZeroSuccEq, compBubbleLtZeroEq,
       compBubbleLtSuccSuccEq, mkAssocEq, mkLt0sEq, mkLt0Eq, mkLtssEq]
     rw [eval_closeCompTerm, eval_closeCompTerm])
  · exact List.append_assoc _ _ _
  · simp
  · simp
  · simp

private lemma cbEqCon_union_bool : ∀ (b : CompBubbleBoolExpr),
    ∃ c : compBubbleSig.Constants (.inl .bool),
      EqCon (compBubbleE0 ∪ compBubbleE1) (.inl .bool) (cbReifyBool b) (.app c .nil)
  | .btrue => ⟨.btrue, .refl _⟩ | .bfalse => ⟨.bfalse, .refl _⟩
  | .lt 0 0 => ⟨.bfalse, eqCon_mk (E := compBubbleE0 ∪ compBubbleE1)
      (Or.inr (Or.inr (Or.inl rfl))) rfl
      (fun | .inl .nat, () => cbReifyNat 0 | .inl .bool, e => e.elim | .inr (), e => e.elim)⟩
  | .lt 0 (n + 1) => ⟨.btrue, eqCon_mk (E := compBubbleE0 ∪ compBubbleE1)
      (Or.inr (Or.inl rfl)) rfl
      (fun | .inl .nat, () => cbReifyNat n | .inl .bool, e => e.elim | .inr (), e => e.elim)⟩
  | .lt (m + 1) 0 => ⟨.bfalse, eqCon_mk (E := compBubbleE0 ∪ compBubbleE1)
      (Or.inr (Or.inr (Or.inl rfl))) rfl
      (fun | .inl .nat, () => cbReifyNat (m + 1)
           | .inl .bool, e => e.elim | .inr (), e => e.elim)⟩
  | .lt (m + 1) (n + 1) =>
      let ⟨c, hrec⟩ := cbEqCon_union_bool (.lt m n)
      ⟨c, (eqCon_mk (E := compBubbleE0 ∪ compBubbleE1) (Or.inr (Or.inr (Or.inr rfl))) rfl
        (fun | .inl .nat, false => cbReifyNat m | .inl .nat, true => cbReifyNat n
             | .inl .bool, e => e.elim | .inr (), e => e.elim)).trans hrec⟩

private lemma cbEqCon_mono {u : CompBubbleDataSort ⊕ Unit}
    {t₁ t₂ : GroundTerm compBubbleSig.toMS u}
    (h : EqCon compBubbleE0 u t₁ t₂) : EqCon (compBubbleE0 ∪ compBubbleE1) u t₁ t₂ := by
  induction h using EqCon.rec
    (motive_2 := fun {w} xs ys _ ↦ ArgList.All₂ (EqCon (compBubbleE0 ∪ compBubbleE1)) xs ys) with
  | refl t => exact .refl t | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂ | cong f _ ih => exact .cong f ih
  | rule hc σ _ ih => exact .rule (Or.inl hc) σ ih
  | nil => exact .nil | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂

/-- `compBubbleGamma` has constant-valued equational premises (`(n < m) = true`) on the full
combined initial algebra `0_E = initialAlgebra (compBubbleE0 ∪ compBubbleE1)` (matching the `0_E`
reading `E'₀ = E, E'₁ = ∅` of `RewAdj.tex:2446–2465`). -/
theorem compBubble_hasConstPremises :
    HasConstPremises compBubbleGamma
      (NFAlgebra.id (initialAlgebra (compBubbleE0 ∪ compBubbleE1))) := by
  rintro γ rfl
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · change a ∈ POAAtom.transSet compBubbleSwapRule.premises at ha
    rw [POAAtom.mem_transSet_iff] at ha; cases List.mem_singleton.mp ha
  · rw [cbSwapRule_eq_mem ha]; exact ⟨.btrue, trivial, rfl⟩

/-- Boolean protection (no junk) holds on `0_E = initialAlgebra (compBubbleE0 ∪ compBubbleE1)`
(the `E'₀ = E, E'₁ = ∅` reading of `RewAdj.tex:2446–2465`): every element of the premise sort
`bool` equals the interpretation of `true` or `false`. -/
theorem compBubble_hasNoJunk :
    HasNoJunk (initialAlgebra (compBubbleE0 ∪ compBubbleE1))
      (NFAlgebra.id (initialAlgebra (compBubbleE0 ∪ compBubbleE1))) compBubbleGamma := by
  intro u ⟨γ, hγ, a, ha, hua⟩ q
  rw [compBubbleGamma, Set.mem_singleton_iff] at hγ; subst hγ
  rw [cbSwapRule_eq_mem ha] at hua; cases hua
  obtain ⟨t, rfl⟩ := Quot.exists_rep q
  obtain ⟨c, hc⟩ := cbEqCon_union_bool (compBubbleE0Alg.eval t)
  exact ⟨c, trivial, (initialAlgebra_mk_eq_iff (compBubbleE0 ∪ compBubbleE1)).mpr
    ((cbEqCon_mono (cbEqCon_reify t)).trans hc)⟩

/-- Boolean protection (no confusion) holds on
`0_E = initialAlgebra (compBubbleE0 ∪ compBubbleE1)`: distinct Boolean constants `true` and
`false` have distinct interpretations. -/
theorem compBubble_hasNoConfusion :
    HasNoConfusion (initialAlgebra (compBubbleE0 ∪ compBubbleE1))
      (NFAlgebra.id (initialAlgebra (compBubbleE0 ∪ compBubbleE1))) compBubbleGamma := by
  intro u ⟨γ, hγ, a, ha, hua⟩ c₁ c₂ _ _ hne heq
  rw [compBubbleGamma, Set.mem_singleton_iff] at hγ; subst hγ
  rw [cbSwapRule_eq_mem ha] at hua; cases hua
  have hsound := eqCon_sound compBubble_union_holdsIn_std
    ((initialAlgebra_mk_eq_iff (compBubbleE0 ∪ compBubbleE1)).mp heq)
  cases c₁ <;> cases c₂ <;> first | exact hne rfl | cases hsound

/-- `HasNoJunk` **fails** on `0_{E₀} = initialAlgebra compBubbleE0` (`RewAdj.tex:2407, 2458–2465`):
the unevaluated inequality `0 < 0` in `initialAlgebra compBubbleE0` is distinct from both `true`
and `false`. -/
theorem not_compBubble_hasNoJunk_E0 :
    ¬ HasNoJunk (initialAlgebra compBubbleE0)
      (eqNFAlgebra compBubbleE1 compBubbleE1_isTerminating) compBubbleGamma := by
  intro hNoJunk
  let z0 : GroundTerm compBubbleSig.toMS (.inl .nat) := cbReifyNat 0
  let q : (initialAlgebra compBubbleE0).carrier (.inl .bool) :=
    Quot.mk (EqCon compBubbleE0 (.inl .bool)) (.app CompBubbleOp.lt (.cons z0 (.cons z0 .nil)))
  have hprem : IsPremiseSort compBubbleGamma (.inl .bool) :=
    ⟨compBubbleSwapRule, rfl, ⟨.inl .bool,
      closeCompTerm (msig := compBubbleSig.toMS) (X := CompTwoNatVars)
        (.app CompBubbleOp.lt (.cons (.var true) (.cons (.var false) .nil))),
      closeCompTerm (msig := compBubbleSig.toMS) (X := CompTwoNatVars)
        (.app CompBubbleOp.btrue .nil)⟩,
      (POAAtom.mem_eqSet_iff _ _).mpr (List.mem_singleton.mpr rfl), rfl⟩
  obtain ⟨c, _, hqc⟩ := hNoJunk (.inl .bool) hprem q
  have hiso := congrArg (compBubbleE0Iso.hom (.inl .bool)) hqc
  have hqIso : compBubbleE0Iso.hom (.inl .bool) q = .lt 0 0 := by
    change initialAlgebra.lift compBubbleE0 compBubbleE0_holdsIn_alg (.inl .bool) _ = _
    rw [initialAlgebra.lift_mk]; rfl
  rw [hqIso, compBubbleE0Iso.hom.map_op] at hiso
  cases c with
  | btrue => cases hiso
  | bfalse => cases hiso

private def cbListPairTerm (m n : ℕ) : GroundTerm compBubbleSig.toMS (.inr ()) :=
  .app CompBubbleOp.append
    (.cons (.app CompBubbleOp.elem (.cons (cbReifyNat m) .nil))
      (.cons (.app CompBubbleOp.elem (.cons (cbReifyNat n) .nil)) .nil))

private lemma cbE0_isUnconditional : ∀ e ∈ compBubbleE0, e.IsUnconditional := by
  rintro e rfl; rfl

private lemma cbE1_isUnconditional : ∀ e ∈ compBubbleE1, e.IsUnconditional := by
  rintro e (rfl | rfl | rfl) <;> rfl

private lemma compBubble_denotational_swap :
    let x := Quot.mk (EqCon (compBubbleE0 ∪ compBubbleE1) (.inr ())) (cbListPairTerm 1 0)
    let y := Quot.mk (EqCon (compBubbleE0 ∪ compBubbleE1) (.inr ())) (cbListPairTerm 0 1)
    x ≠ y ∧
      rewRel compBubbleGamma (initialAlgebra (compBubbleE0 ∪ compBubbleE1)) () x y := by
  let U := initialAlgebra (compBubbleE0 ∪ compBubbleE1)
  let x : U.carrier (.inr ()) := Quot.mk _ (cbListPairTerm 1 0)
  let y : U.carrier (.inr ()) := Quot.mk _ (cbListPairTerm 0 1)
  refine ⟨fun hxy ↦ ?_, Relation.ReflTransGen.single ?_⟩
  · have hsound := eqCon_sound compBubble_union_holdsIn_std
      ((initialAlgebra_mk_eq_iff (compBubbleE0 ∪ compBubbleE1)).mp hxy)
    cases hsound
  · let θ : ∀ u, CompTwoNatVars u → U.carrier u
      | .inl .nat, false => U.eval (cbReifyNat 1)
      | .inl .nat, true => U.eval (cbReifyNat 0)
      | .inl .bool, e => e.elim | .inr (), e => e.elim
    refine ⟨0, compBubbleSwapRule, rfl, θ, .hole, fun a ha ↦ ?_, fun a ha ↦ ?_, ?_, ?_⟩
    · rw [cbSwapRule_eq_mem ha]
      change diagRel (U.carrier (.inl .bool))
        ((U.expandConstants θ).eval (closeCompTerm (msig := compBubbleSig.toMS)
          (.app CompBubbleOp.lt (.cons (.var true) (.cons (.var false) .nil)))))
        ((U.expandConstants θ).eval (closeCompTerm (msig := compBubbleSig.toMS)
          (.app CompBubbleOp.btrue .nil)))
      rw [eval_closeCompTerm, eval_closeCompTerm]
      refine (diagRel_iff _ _).mpr ?_
      change U.op CompBubbleOp.lt
          (.cons (U.eval (cbReifyNat 0)) (.cons (U.eval (cbReifyNat 1)) .nil)) =
        U.op CompBubbleOp.btrue .nil
      rw [initialAlgebra_eval_eq, initialAlgebra_eval_eq]
      exact (initialAlgebra_mk_eq_iff (compBubbleE0 ∪ compBubbleE1)).mpr
        (eqCon_mk (E := compBubbleE0 ∪ compBubbleE1) (Or.inr (Or.inl rfl)) rfl
          (fun | .inl .nat, () => cbReifyNat 0 | .inl .bool, e => e.elim | .inr (), e => e.elim))
    · change a ∈ POAAtom.transSet compBubbleSwapRule.premises at ha
      rw [POAAtom.mem_transSet_iff] at ha; cases List.mem_singleton.mp ha
    · change x = ((U.expandConstants θ).eval (closeCompTerm (msig := compBubbleSig.toMS)
        (.app CompBubbleOp.append
          (.cons (.app CompBubbleOp.elem (.cons (.var false) .nil))
            (.cons (.app CompBubbleOp.elem (.cons (.var true) .nil)) .nil)))))
      rw [eval_closeCompTerm]
      change Quot.mk _ (cbListPairTerm 1 0) =
        U.op CompBubbleOp.append
          (.cons (U.op CompBubbleOp.elem (.cons (U.eval (cbReifyNat 1)) .nil))
            (.cons (U.op CompBubbleOp.elem (.cons (U.eval (cbReifyNat 0)) .nil)) .nil))
      rw [initialAlgebra_eval_eq, initialAlgebra_eval_eq]; rfl
    · change y = ((U.expandConstants θ).eval (closeCompTerm (msig := compBubbleSig.toMS)
        (.app CompBubbleOp.append
          (.cons (.app CompBubbleOp.elem (.cons (.var true) .nil))
            (.cons (.app CompBubbleOp.elem (.cons (.var false) .nil)) .nil)))))
      rw [eval_closeCompTerm]
      change Quot.mk _ (cbListPairTerm 0 1) =
        U.op CompBubbleOp.append
          (.cons (U.op CompBubbleOp.elem (.cons (U.eval (cbReifyNat 0)) .nil))
            (.cons (U.op CompBubbleOp.elem (.cons (U.eval (cbReifyNat 1)) .nil)) .nil))
      rw [initialAlgebra_eval_eq, initialAlgebra_eval_eq]; rfl

private lemma compBubble_nfRewRel_eq {n₁ n₂ :
    (eqNFAlgebra compBubbleE1 compBubbleE1_isTerminating).toMS.carrier (.inr ())}
    (h : nfRewRel compBubbleGamma
      (eqNFHom compBubbleE1_isConfluent compBubbleE1_isTerminating) () n₁ n₂) :
    n₁ = n₂ := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
      rcases hs with ⟨b₂, hstep, _⟩
      exact absurd hstep (compBubble_rewStep_empty _ _)

/-- Concrete completeness (`\eqref{poa-comp}` / Corollary ) **fails**
for `(compBubbleE0, compBubbleE1, compBubbleGamma)`: `[1, 0] ⇒* [0, 1]` holds in
`initialAlgebra (compBubbleE0 ∪ compBubbleE1)`, whereas `nfRewRel` on
`eqNFAlgebra compBubbleE1 compBubbleE1_isTerminating` is discrete. -/
theorem compBubble_completeness_counterexample :
    ∃ (hE₀ : ∀ e ∈ compBubbleE0, e.IsUnconditional)
      (hE₁ : ∀ e ∈ compBubbleE1, e.IsUnconditional)
      (x y : (initialAlgebra (compBubbleE0 ∪ compBubbleE1)).carrier (.inr ())),
      rewRel compBubbleGamma (initialAlgebra (compBubbleE0 ∪ compBubbleE1)) () x y ∧
      ¬ nfRewRel compBubbleGamma (eqNFHom compBubbleE1_isConfluent compBubbleE1_isTerminating) ()
        ((eqNFIsoInitial hE₀ hE₁ compBubbleE1_isConfluent compBubbleE1_isTerminating).hom
          (.inr ()) x)
        ((eqNFIsoInitial hE₀ hE₁ compBubbleE1_isConfluent compBubbleE1_isTerminating).hom
          (.inr ()) y) := by
  obtain ⟨hne, hrew⟩ := compBubble_denotational_swap
  refine ⟨cbE0_isUnconditional, cbE1_isUnconditional, _, _, hrew, fun hnf ↦ hne ?_⟩
  let iso := eqNFIsoInitial cbE0_isUnconditional cbE1_isUnconditional
    compBubbleE1_isConfluent compBubbleE1_isTerminating
  have heq : iso.hom (.inr ()) _ = iso.hom (.inr ()) _ := compBubble_nfRewRel_eq hnf
  exact (iso.hom_inv_apply (.inr ()) _).symm.trans
    ((congrArg (iso.inv (.inr ())) heq).trans (iso.hom_inv_apply (.inr ()) _))

/-- There is no `POA` homomorphism from `rewPOA compBubbleGamma (initialAlgebra (compBubbleE0 ∪
compBubbleE1))` to `compRewPOA compBubbleGamma compBubbleE1_isConfluent compBubbleE1_isTerminating
compBubble_isCoherent` (and hence no `POA` isomorphism `\eqref{poa-comp}`). -/
theorem compBubble_isEmpty_poaHom_operational :
    IsEmpty (POAHom
      (rewPOA compBubbleGamma (initialAlgebra (compBubbleE0 ∪ compBubbleE1)))
      (compRewPOA compBubbleGamma compBubbleE1_isConfluent compBubbleE1_isTerminating
        compBubble_isCoherent)) := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨hne, hrew⟩ := compBubble_denotational_swap
  let iso := eqNFIsoInitial cbE0_isUnconditional cbE1_isUnconditional
    compBubbleE1_isConfluent compBubbleE1_isTerminating
  have heq := compBubble_nfRewRel_eq (h.monotone () hrew)
  have hMod := eqNFAlgebra_models_union cbE0_isUnconditional cbE1_isUnconditional
    compBubbleE1_isConfluent compBubbleE1_isTerminating
  obtain ⟨uI⟩ := initialAlgebra.uniqueHom (compBubbleE0 ∪ compBubbleE1) hMod
  have hh : h.toMS = iso.hom := (uI.uniq h.toMS).trans (uI.uniq iso.hom).symm
  rw [hh] at heq
  exact hne ((iso.hom_inv_apply (.inr ()) _).symm.trans
    ((congrArg (iso.inv (.inr ())) heq).trans (iso.hom_inv_apply (.inr ()) _)))

end Papers.arxiv_2204_12133
