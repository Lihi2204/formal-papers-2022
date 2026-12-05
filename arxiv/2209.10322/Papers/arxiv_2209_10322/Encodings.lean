module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Brihaye, Sophie Pinchinat, Alexandre
   Terefenko, "Adversarial Formal Semantics of Attack Trees and Related Problems",
   arXiv:2209.10322, https://arxiv.org/abs/2209.10322, DOI:
   https://doi.org/10.4204/EPTCS.370.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10322.BoundedGames
public import CslibFrontier.Computability.Complexity.Problems.TQBF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Computability.Complexity.Problems.TQBF.QuantifierFree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Concrete Binary Encodings for Attack Trees, Transition Systems, and Game Arenas

Standard binary encodings and polynomial-time primitive accessors shared across the complexity
results of Sections 5–7 of `arXiv:2209.10322`:

## Main definitions

* `Papers.arxiv_2209_10322.encAttackOp`, `Papers.arxiv_2209_10322.ATToken`,
  `Papers.arxiv_2209_10322.encATToken`, `Papers.arxiv_2209_10322.encAttackTree`: prefix-token
  serialization and binary encoding of `AttackTree ℕ`.
* `Papers.arxiv_2209_10322.ConcreteTS`, `Papers.arxiv_2209_10322.encConcreteTS`: concrete
  finite transition system and its binary encoding.
* `Papers.arxiv_2209_10322.ConcreteGameArena`, `Papers.arxiv_2209_10322.encConcreteGameArena`:
  concrete finite concurrent game arena (unary action counts, explicit transition table) and its
  binary encoding.
* `Papers.arxiv_2209_10322.liftPath`, `Papers.arxiv_2209_10322.evalQBFAtList`: lifting bounded
  integer vertex lists to `Fin n` paths and evaluating leaf propositional formulas.

## Main results

* `Papers.arxiv_2209_10322.AttackTree.tokens_injective`,
  `Papers.arxiv_2209_10322.AttackTree.numLeaves_le_length_enc`.
* `Papers.arxiv_2209_10322.evalQBFAtList_toQBF_iff`.
* Polynomial-time certificates for projections, `AttackTree.numLeaves`, `evalQBFAtList`, and
  `ConcreteGameArena.stepPos`.
-/

public section

namespace Papers.arxiv_2209_10322

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity

/-! ### Encoding of attack trees (`AttackTree ℕ`) via prefix tokens -/

section AttackTreeEncodings

instance : Fintype AttackOp where
  elems := {.or, .and, .sand}
  complete := fun op => by cases op <;> simp

/-- Injectively encode an `AttackOp` as a pair of Booleans. -/
@[expose]
def AttackOp.toBoolPair : AttackOp → Bool × Bool
  | .or => (false, false)
  | .and => (false, true)
  | .sand => (true, false)

/-- `AttackOp.toBoolPair` is injective. -/
theorem AttackOp.toBoolPair_injective : Function.Injective AttackOp.toBoolPair := by
  intro a b h
  cases a <;> cases b <;> simp [AttackOp.toBoolPair] at h <;> rfl

/-- Standard binary encoding of `AttackOp`. -/
def encAttackOp : AttackOp ↪ List Bool :=
  (⟨AttackOp.toBoolPair, AttackOp.toBoolPair_injective⟩ : AttackOp ↪ Bool × Bool).trans
    (encPair encBool encBool)

/-- Explicit formula for `encAttackOp`. -/
theorem encAttackOp_apply (op : AttackOp) :
    encAttackOp op = encPair encBool encBool op.toBoolPair := by rfl

/-- Prefix serialization tokens for `AttackTree ℕ`: either a leaf formula `φ` or an internal
operator node carrying `op` and the number of tail children `tailLen` (encoded in unary). -/
inductive ATToken : Type
  | leaf (φ : BoolFormula ℕ)
  | node (op : AttackOp) (tailLen : ℕ)
  deriving DecidableEq

/-- Faithful representation of `ATToken` as `Option (AttackOp × ℕ) × QBF ℕ`. -/
@[expose]
def ATToken.toRep : ATToken → Option (AttackOp × ℕ) × QBF ℕ
  | .leaf φ => (none, φ.toQBF)
  | .node op k => (some (op, k), .top)

/-- Representation of a leaf token. -/
theorem ATToken.toRep_leaf (φ : BoolFormula ℕ) : (ATToken.leaf φ).toRep = (none, φ.toQBF) := rfl

/-- Representation of an internal node token. -/
theorem ATToken.toRep_node (op : AttackOp) (k : ℕ) :
    (ATToken.node op k).toRep = (some (op, k), .top) := rfl

/-- `ATToken.toRep` is injective. -/
theorem ATToken.toRep_injective : Function.Injective ATToken.toRep := by
  intro a b h
  cases a <;> cases b <;> simp only [ATToken.toRep, Prod.mk.injEq] at h
  · exact congrArg ATToken.leaf (BoolFormula.toQBF_injective h.2)
  · cases h.1
  · cases h.1
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h.1)
    rfl

/-- Standard binary encoding of `ATToken` (with `tailLen` in unary and leaf formulas via
`encQBF`). -/
def encATToken : ATToken ↪ List Bool :=
  (⟨ATToken.toRep, ATToken.toRep_injective⟩ :
      ATToken ↪ Option (AttackOp × ℕ) × QBF ℕ).trans
    (encPair (encOption (encPair encAttackOp encUnary)) encQBF)

/-- Explicit formula for `encATToken`. -/
theorem encATToken_apply (t : ATToken) :
    encATToken t = encPair (encOption (encPair encAttackOp encUnary)) encQBF t.toRep := by rfl

/-- Prefix-order token serialization of an attack tree `τ : AttackTree ℕ`. -/
@[expose]
def AttackTree.tokens : AttackTree ℕ → List ATToken
  | .leaf φ => [.leaf φ]
  | .node op head tail =>
      .node op tail.length :: (head.tokens ++ (tail.map AttackTree.tokens).flatten)

/-- Token serialization of a leaf attack tree. -/
theorem AttackTree.tokens_leaf (φ : BoolFormula ℕ) :
    (AttackTree.leaf φ).tokens = [.leaf φ] := by
  rw [AttackTree.tokens]

/-- Token serialization of an internal node attack tree. -/
theorem AttackTree.tokens_node (op : AttackOp) (head : AttackTree ℕ)
    (tail : List (AttackTree ℕ)) :
    (AttackTree.node op head tail).tokens =
      .node op tail.length :: (head.tokens ++ (tail.map AttackTree.tokens).flatten) := by
  rw [AttackTree.tokens]

private theorem AttackTree.tokens_append_inj (t₁ : AttackTree ℕ) :
    ∀ (t₂ : AttackTree ℕ) (r₁ r₂ : List ATToken),
      t₁.tokens ++ r₁ = t₂.tokens ++ r₂ → t₁ = t₂ ∧ r₁ = r₂ := by
  induction t₁ using AttackTree.induction with
  | leaf φ₁ =>
    intro t₂ r₁ r₂ h
    cases t₂ with
    | leaf φ₂ =>
      simp only [AttackTree.tokens, List.singleton_append, List.cons.injEq,
        ATToken.leaf.injEq] at h
      exact ⟨congrArg AttackTree.leaf h.1, h.2⟩
    | node _ _ _ => simp [AttackTree.tokens] at h
  | node op₁ h₁ tl₁ ihh iht =>
    intro t₂ r₁ r₂ h
    cases t₂ with
    | leaf _ => simp [AttackTree.tokens] at h
    | node op₂ h₂ tl₂ =>
      simp only [AttackTree.tokens, List.cons_append, List.cons.injEq,
        ATToken.node.injEq] at h
      obtain ⟨⟨rfl, hlen⟩, hrest⟩ := h
      rw [List.append_assoc, List.append_assoc] at hrest
      obtain ⟨rfl, hrest'⟩ := ihh h₂ _ _ hrest
      have hlist : ∀ (l₁ l₂ : List (AttackTree ℕ)),
          (∀ t ∈ l₁, ∀ t₂ r₁ r₂, t.tokens ++ r₁ = t₂.tokens ++ r₂ → t = t₂ ∧ r₁ = r₂) →
          l₁.length = l₂.length →
          ∀ s₁ s₂, (l₁.map AttackTree.tokens).flatten ++ s₁ =
            (l₂.map AttackTree.tokens).flatten ++ s₂ → l₁ = l₂ ∧ s₁ = s₂ := by
        intro l₁
        induction l₁ with
        | nil =>
          intro l₂ _ hlen' s₁ s₂ hs
          cases l₂ with
          | nil => exact ⟨rfl, by simpa using hs⟩
          | cons _ _ => simp at hlen'
        | cons a as iha =>
          intro l₂ hrec hlen' s₁ s₂ hs
          cases l₂ with
          | nil => simp at hlen'
          | cons b bs =>
            simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hs
            obtain ⟨rfl, hs'⟩ := hrec a (List.mem_cons_self ..) b _ _ hs
            obtain ⟨rfl, hs''⟩ := iha bs (fun u hu => hrec u (List.mem_cons_of_mem _ hu))
              (by simpa using hlen') s₁ s₂ hs'
            exact ⟨rfl, hs''⟩
      obtain ⟨rfl, hr⟩ := hlist tl₁ tl₂ iht hlen r₁ r₂ hrest'
      exact ⟨rfl, hr⟩

/-- `AttackTree.tokens` is injective. -/
theorem AttackTree.tokens_injective : Function.Injective AttackTree.tokens := by
  intro t₁ t₂ h
  have := AttackTree.tokens_append_inj t₁ t₂ [] [] (by simpa using h)
  exact this.1

/-- Standard binary encoding of `AttackTree ℕ` via framed prefix tokens. -/
def encAttackTree : AttackTree ℕ ↪ List Bool :=
  (⟨AttackTree.tokens, AttackTree.tokens_injective⟩ : AttackTree ℕ ↪ List ATToken).trans
    (encList encATToken)

/-- Explicit formula for `encAttackTree`. -/
theorem encAttackTree_apply (τ : AttackTree ℕ) :
    encAttackTree τ = encList encATToken τ.tokens := by rfl

/-- `τ.numLeaves` equals the number of leaf tokens in `τ.tokens`. -/
theorem AttackTree.numLeaves_eq_countP_tokens (τ : AttackTree ℕ) :
    τ.numLeaves = τ.tokens.countP (fun t => !t.toRep.1.isSome) := by
  induction τ using AttackTree.induction with
  | leaf φ =>
    simp [AttackTree.numLeaves_leaf, AttackTree.tokens, ATToken.toRep]
  | node op head tail ihh iht =>
    have hhead : (!(ATToken.node op tail.length).toRep.1.isSome) = false := rfl
    rw [AttackTree.numLeaves_node, AttackTree.tokens, List.countP_cons, hhead]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.countP_append, ← ihh]
    congr 1
    clear hhead
    induction tail with
    | nil => simp
    | cons t tl ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.countP_append,
        iht t (List.mem_cons_self ..), ih (fun u hu => iht u (List.mem_cons_of_mem _ hu))]

/-- `τ.numLeaves` is bounded by `(encAttackTree τ).length`. -/
theorem AttackTree.numLeaves_le_length_enc (τ : AttackTree ℕ) :
    τ.numLeaves ≤ (encAttackTree τ).length := by
  rw [AttackTree.numLeaves_eq_countP_tokens]
  exact (List.countP_le_length).trans (length_le_length_encList encATToken τ.tokens)

end AttackTreeEncodings

/-! ### Concrete transition systems and concurrent game arenas -/

section ConcreteSystems

/-- A concrete finite transition system with states `Fin val.length`, propositional valuation
given as a list of true proposition indices per state, and an explicit list of directed edges. -/
@[ext]
structure ConcreteTS : Type where
  /-- For each state `s < val.length`, the list of atomic propositions true at `s`. -/
  val : List (List ℕ)
  /-- Directed edges `(s, t)` of the transition system. -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq

/-- Convert a `ConcreteTS` into a semantic `TransitionSystem (Fin ts.val.length) ℕ`. -/
@[expose]
def ConcreteTS.toTS (ts : ConcreteTS) : TransitionSystem (Fin ts.val.length) ℕ where
  trans s t := (s.val, t.val) ∈ ts.edges
  val s := {p | p ∈ ts.val[s.val]}

/-- Transition relation of `ts.toTS`. -/
theorem ConcreteTS.toTS_trans (ts : ConcreteTS) (s t : Fin ts.val.length) :
    ts.toTS.trans s t ↔ (s.val, t.val) ∈ ts.edges := Iff.rfl

/-- Propositional valuation of `ts.toTS`. -/
theorem ConcreteTS.mem_toTS_val (ts : ConcreteTS) (s : Fin ts.val.length) (p : ℕ) :
    p ∈ ts.toTS.val s ↔ p ∈ ts.val[s.val] := Iff.rfl

/-- Standard binary encoding of `ConcreteTS`. -/
def encConcreteTS : ConcreteTS ↪ List Bool :=
  (⟨fun ts => (ts.val, ts.edges), fun a b h => by
    cases a; cases b
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]⟩ : ConcreteTS ↪ List (List ℕ) × List (ℕ × ℕ)).trans
    (encPair (encList (encList encNat)) (encList (encPair encNat encNat)))

/-- Explicit formula for `encConcreteTS`. -/
theorem encConcreteTS_apply (ts : ConcreteTS) :
    encConcreteTS ts =
      encPair (encList (encList encNat)) (encList (encPair encNat encNat)) (ts.val, ts.edges) := by
  rfl

/-- A concrete finite concurrent game arena with positions `Fin val.length`, Attacker actions
`Fin (numAct₁ + 1)`, Defender actions `Fin (numAct₂ + 1)`, and explicit transition table
`trans[v][a₁][a₂]`. -/
@[ext]
structure ConcreteGameArena : Type where
  /-- For each position `v < val.length`, the list of atomic propositions true at `v`. -/
  val : List (List ℕ)
  /-- Number of Attacker actions minus one (encoded in unary, ensuring `Act₁` is non-empty). -/
  numAct₁ : ℕ
  /-- Number of Defender actions minus one (encoded in unary, ensuring `Act₂` is non-empty). -/
  numAct₂ : ℕ
  /-- Explicit transition table `trans[v][a₁][a₂]` (out-of-range entries default to `0`). -/
  trans : List (List (List ℕ))
  deriving DecidableEq

/-- Raw transition lookup `trans[v][a₁][a₂]` with default `0`. -/
@[expose]
def ConcreteGameArena.rawTrans (G : ConcreteGameArena) (v a₁ a₂ : ℕ) : ℕ :=
  ((G.trans.getD v []).getD a₁ []).getD a₂ 0

/-- Evaluation equation for `ConcreteGameArena.rawTrans`. -/
theorem ConcreteGameArena.rawTrans_eq (G : ConcreteGameArena) (v a₁ a₂ : ℕ) :
    G.rawTrans v a₁ a₂ = ((G.trans.getD v []).getD a₁ []).getD a₂ 0 := rfl

/-- Position transition clamped into `0 .. G.val.length - 1` whenever `G.val` is non-empty. -/
@[expose]
def ConcreteGameArena.stepPos (G : ConcreteGameArena) (v a₁ a₂ : ℕ) : ℕ :=
  let u := G.rawTrans v a₁ a₂
  if decide (u < G.val.length) then u else 0

/-- Evaluation equation for `ConcreteGameArena.stepPos`. -/
theorem ConcreteGameArena.stepPos_eq (G : ConcreteGameArena) (v a₁ a₂ : ℕ) :
    G.stepPos v a₁ a₂ =
      if decide (G.rawTrans v a₁ a₂ < G.val.length) then G.rawTrans v a₁ a₂ else 0 := rfl

/-- `G.stepPos v a₁ a₂ < G.val.length` whenever `0 < G.val.length`. -/
theorem ConcreteGameArena.stepPos_lt (G : ConcreteGameArena) (hpos : 0 < G.val.length)
    (v a₁ a₂ : ℕ) : G.stepPos v a₁ a₂ < G.val.length := by
  simp only [ConcreteGameArena.stepPos]
  split_ifs with h
  · exact of_decide_eq_true h
  · exact hpos

/-- Convert a `ConcreteGameArena` into a semantic `GameArena`. -/
@[expose]
def ConcreteGameArena.toGameArena (G : ConcreteGameArena) :
    GameArena (Fin G.val.length) (Fin (G.numAct₁ + 1)) (Fin (G.numAct₂ + 1)) ℕ where
  trans v a₁ a₂ :=
    ⟨G.stepPos v.val a₁.val a₂.val,
      G.stepPos_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt) _ _ _⟩
  val v := {p | p ∈ G.val[v.val]}

/-- Transition value of `G.toGameArena`. -/
theorem ConcreteGameArena.toGameArena_trans_val (G : ConcreteGameArena) (v : Fin G.val.length)
    (a₁ : Fin (G.numAct₁ + 1)) (a₂ : Fin (G.numAct₂ + 1)) :
    (G.toGameArena.trans v a₁ a₂).val = G.stepPos v.val a₁.val a₂.val := rfl

/-- Propositional valuation of `G.toGameArena`. -/
theorem ConcreteGameArena.mem_toGameArena_val (G : ConcreteGameArena) (v : Fin G.val.length)
    (p : ℕ) : p ∈ G.toGameArena.val v ↔ p ∈ G.val[v.val] := Iff.rfl

/-- Standard binary encoding of `ConcreteGameArena` (`numAct₁` and `numAct₂` in unary). -/
def encConcreteGameArena : ConcreteGameArena ↪ List Bool :=
  (⟨fun G => (G.val, G.numAct₁, G.numAct₂, G.trans), fun a b h => by
    cases a; cases b
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl⟩ : ConcreteGameArena ↪ List (List ℕ) × ℕ × ℕ × List (List (List ℕ))).trans
    (encPair (encList (encList encNat))
      (encPair encUnary (encPair encUnary (encList (encList (encList encNat))))))

/-- Explicit formula for `encConcreteGameArena`. -/
theorem encConcreteGameArena_apply (G : ConcreteGameArena) :
    encConcreteGameArena G =
      encPair (encList (encList encNat))
        (encPair encUnary (encPair encUnary (encList (encList (encList encNat)))))
        (G.val, G.numAct₁, G.numAct₂, G.trans) := by
  rfl

/-- Lift a list of natural numbers `π` whose entries are all `< n` to `List (Fin n)`. -/
@[expose]
def liftPath (n : ℕ) (π : List ℕ) (h : ∀ s ∈ π, s < n) : List (Fin n) :=
  π.attach.map fun ⟨s, hs⟩ => ⟨s, h s hs⟩

/-- `liftPath` preserves list length. -/
@[simp]
theorem length_liftPath (n : ℕ) (π : List ℕ) (h : ∀ s ∈ π, s < n) :
    (liftPath n π h).length = π.length := by
  simp [liftPath]

/-- `liftPath` is empty iff the underlying list is empty. -/
@[simp]
theorem liftPath_eq_nil_iff (n : ℕ) (π : List ℕ) (h : ∀ s ∈ π, s < n) :
    liftPath n π h = [] ↔ π = [] := by
  simp [liftPath]

/-- Element values of `liftPath` coincide with the original list entries. -/
@[simp]
theorem getElem_liftPath (n : ℕ) (π : List ℕ) (h : ∀ s ∈ π, s < n) (i : ℕ)
    (hi : i < (liftPath n π h).length) :
    ((liftPath n π h)[i]'hi).val = π[i]'(by simpa using hi) := by
  simp [liftPath]

/-- `liftPath` on a singleton list. -/
theorem liftPath_singleton (n s : ℕ) (h : ∀ x ∈ [s], x < n) :
    liftPath n [s] h = [⟨s, h s (List.mem_singleton_self s)⟩] := rfl

/-- `liftPath` commutes with `drop` and `take`. -/
theorem liftPath_take_drop (n : ℕ) (π : List ℕ) (h : ∀ s ∈ π, s < n) (i k : ℕ) :
    ((liftPath n π h).drop i).take k =
      liftPath n ((π.drop i).take k)
        (fun s hs => h s (List.mem_of_mem_drop (List.mem_of_mem_take hs))) := by
  apply List.ext_getElem
  · simp
  · intro t ht₁ ht₂
    apply Fin.ext
    simp [liftPath]

/-- Evaluate a quantifier-free `QBF ℕ` under the valuation list `props : List ℕ`. -/
@[expose]
def evalQBFAtList (props : List ℕ) (φ : QBF ℕ) : Bool :=
  (φ.tokens.reverse.foldl (QBF.evalStep fun v => props.contains v) []).headD false

/-- `evalQBFAtList props φ.toQBF = true ↔ BoolFormula.Satisfies {p | p ∈ props} φ`. -/
theorem evalQBFAtList_toQBF_iff (props : List ℕ) (φ : BoolFormula ℕ) :
    evalQBFAtList props φ.toQBF = true ↔ BoolFormula.Satisfies {p | p ∈ props} φ := by
  rw [evalQBFAtList, QBF.foldl_evalStep (BoolFormula.quantifierFree_toQBF φ)]
  simp only [List.headD_cons, BoolFormula.eval_toQBF, List.contains_eq_mem]
  induction φ with
  | var p => simp [BoolFormula.satisfies_var, BoolFormula.eval_var]
  | top => simp [BoolFormula.satisfies_top, BoolFormula.eval_top]
  | bot => simp [BoolFormula.satisfies_bot, BoolFormula.eval_bot]
  | not ψ ih =>
    simp only [BoolFormula.satisfies_not, BoolFormula.eval_not, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [BoolFormula.satisfies_and, BoolFormula.eval_and, ih₁, ih₂]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [BoolFormula.satisfies_or, BoolFormula.eval_or, ih₁, ih₂]

end ConcreteSystems

/-! ### Polynomial-time primitive accessors -/

section PolyTimeAccessors

open ComputableInPolyTime

/-- Projecting an `ATToken` to its representation is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_atToken_toRep :
    ComputableInPolyTime ATToken.toRep encATToken
      (encPair (encOption (encPair encAttackOp encUnary)) encQBF) :=
  of_eq fun _ => rfl

/-- Projecting an `AttackTree ℕ` to its prefix token list is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_attackTree_tokens :
    ComputableInPolyTime AttackTree.tokens encAttackTree (encList encATToken) :=
  of_eq fun _ => rfl

/-- Computing `τ.numLeaves` in unary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_numLeaves :
    ComputableInPolyTime (fun τ : AttackTree ℕ => τ.numLeaves) encAttackTree encUnary := by
  have h : (fun τ : AttackTree ℕ => τ.numLeaves) =
      fun τ => τ.tokens.countP (fun t => !t.toRep.1.isSome) := by
    funext τ
    exact AttackTree.numLeaves_eq_countP_tokens τ
  rw [h]
  fun_prop

/-- Evaluating a quantifier-free `QBF ℕ` at a valuation list is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_evalQBFAtList :
    ComputableInPolyTime (fun p : List ℕ × QBF ℕ => evalQBFAtList p.1 p.2)
      (encPair (encList encNat) encQBF) encBool := by
  have h := computableInPolyTime_evalTokens.comp
    ((snd (encList encNat) encQBF).prod (fst (encList encNat) encQBF))
  simpa [Function.comp_def, evalQBFAtList] using h

/-- Unpacking `ConcreteTS` to its fields is polynomial-time. -/
private theorem computableInPolyTime_concreteTS_rep :
    ComputableInPolyTime (fun ts : ConcreteTS => (ts.val, ts.edges)) encConcreteTS
      (encPair (encList (encList encNat)) (encList (encPair encNat encNat))) :=
  of_eq fun _ => rfl

/-- Projecting `ConcreteTS.val` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_concreteTS_val :
    ComputableInPolyTime ConcreteTS.val encConcreteTS (encList (encList encNat)) :=
  (fst _ _).comp computableInPolyTime_concreteTS_rep

/-- Projecting `ConcreteTS.edges` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_concreteTS_edges :
    ComputableInPolyTime ConcreteTS.edges encConcreteTS (encList (encPair encNat encNat)) :=
  (snd _ _).comp computableInPolyTime_concreteTS_rep

/-- Unpacking `ConcreteGameArena` to its fields is polynomial-time. -/
private theorem computableInPolyTime_arena_rep :
    ComputableInPolyTime
      (fun G : ConcreteGameArena => (G.val, G.numAct₁, G.numAct₂, G.trans))
      encConcreteGameArena
      (encPair (encList (encList encNat))
        (encPair encUnary (encPair encUnary (encList (encList (encList encNat)))))) :=
  of_eq fun _ => rfl

/-- Projecting `ConcreteGameArena.val` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_arena_val :
    ComputableInPolyTime ConcreteGameArena.val encConcreteGameArena (encList (encList encNat)) :=
  (fst _ _).comp computableInPolyTime_arena_rep

/-- Projecting `ConcreteGameArena.numAct₁` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_arena_numAct₁ :
    ComputableInPolyTime ConcreteGameArena.numAct₁ encConcreteGameArena encUnary :=
  (fst _ _).comp ((snd _ _).comp computableInPolyTime_arena_rep)

/-- Projecting `ConcreteGameArena.numAct₂` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_arena_numAct₂ :
    ComputableInPolyTime ConcreteGameArena.numAct₂ encConcreteGameArena encUnary :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp computableInPolyTime_arena_rep))

/-- Projecting `ConcreteGameArena.trans` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_arena_trans :
    ComputableInPolyTime ConcreteGameArena.trans encConcreteGameArena
      (encList (encList (encList encNat))) :=
  (snd _ _).comp ((snd _ _).comp ((snd _ _).comp computableInPolyTime_arena_rep))

/-- `ConcreteGameArena.stepPos` is computable in polynomial time (binary position, unary
actions). -/
@[fun_prop]
theorem computableInPolyTime_stepPos :
    ComputableInPolyTime
      (fun p : ConcreteGameArena × ℕ × ℕ × ℕ => p.1.stepPos p.2.1 p.2.2.1 p.2.2.2)
      (encPair encConcreteGameArena (encPair encNat (encPair encUnary encUnary))) encNat := by
  set encQ := encPair encConcreteGameArena (encPair encNat (encPair encUnary encUnary))
  have hG : ComputableInPolyTime (fun p : ConcreteGameArena × ℕ × ℕ × ℕ => p.1)
      encQ encConcreteGameArena := fst _ _
  have hv : ComputableInPolyTime (fun p : ConcreteGameArena × ℕ × ℕ × ℕ => p.2.1)
      encQ encNat := (fst _ _).comp (snd _ _)
  have ha₁ : ComputableInPolyTime (fun p : ConcreteGameArena × ℕ × ℕ × ℕ => p.2.2.1)
      encQ encUnary := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have ha₂ : ComputableInPolyTime (fun p : ConcreteGameArena × ℕ × ℕ × ℕ => p.2.2.2)
      encQ encUnary := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hrow : ComputableInPolyTime
      (fun p : ConcreteGameArena × ℕ × ℕ × ℕ => p.1.trans.getD p.2.1 [])
      encQ (encList (encList encNat)) :=
    listGetD_binary [] (computableInPolyTime_arena_trans.comp hG) hv
  have hraw : ComputableInPolyTime
      (fun p : ConcreteGameArena × ℕ × ℕ × ℕ => p.1.rawTrans p.2.1 p.2.2.1 p.2.2.2)
      encQ encNat := by
    unfold ConcreteGameArena.rawTrans
    exact listGetDWithInput (listGetDWithInput hrow ha₁ []) ha₂ 0
  have hlenBin : ComputableInPolyTime
      (fun p : ConcreteGameArena × ℕ × ℕ × ℕ => p.1.val.length) encQ encNat :=
    unary_to_binary.comp ((length_list _).comp (computableInPolyTime_arena_val.comp hG))
  have hchk : ComputableInPolyTime
      (fun p : ConcreteGameArena × ℕ × ℕ × ℕ =>
        decide (p.1.rawTrans p.2.1 p.2.2.1 p.2.2.2 < p.1.val.length)) encQ encBool :=
    binary_lt' hraw hlenBin
  unfold ConcreteGameArena.stepPos
  exact ite' hchk hraw (const 0)

/-- Constructing a `ConcreteTS` from its fields is polynomial-time. -/
theorem computableInPolyTime_concreteTS_mk :
    ComputableInPolyTime
      (fun p : List (List ℕ) × List (ℕ × ℕ) => ConcreteTS.mk p.1 p.2)
      (encPair (encList (encList encNat)) (encList (encPair encNat encNat))) encConcreteTS :=
  of_eq fun _ => rfl

/-- Constructing a `ConcreteGameArena` from its fields is polynomial-time. -/
theorem computableInPolyTime_arena_mk :
    ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ × ℕ × List (List (List ℕ)) =>
        ConcreteGameArena.mk p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encList (encList encNat))
        (encPair encUnary (encPair encUnary (encList (encList (encList encNat))))))
      encConcreteGameArena :=
  of_eq fun _ => rfl

/-- Constructing an `AttackTree ℕ` from a polynomial-time token stream is polynomial-time. -/
theorem computableInPolyTime_attackTree_of_tokens {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → AttackTree ℕ}
    (hf : ComputableInPolyTime (fun x => (f x).tokens) encIn (encList encATToken)) :
    ComputableInPolyTime f encIn encAttackTree :=
  hf.of_enc_eq fun _ => rfl

/-- Constructing a leaf token `.leaf (.var p)` from a proposition index `p` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_atToken_leafVar :
    ComputableInPolyTime (fun p : ℕ => ATToken.leaf (.var p)) encNat encATToken := by
  have hrep : ComputableInPolyTime
      (fun p : ℕ => ((none : Option (AttackOp × ℕ)), QBF.var p))
      encNat (encPair (encOption (encPair encAttackOp encUnary)) encQBF) :=
    (const none).prod (TQBF.computableInPolyTime_var id')
  exact hrep.of_enc_eq fun _ => rfl

/-- Constructing a node token `.node op k` from unary `k` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_atToken_node (op : AttackOp) :
    ComputableInPolyTime (fun k : ℕ => ATToken.node op k) encUnary encATToken := by
  have hrep : ComputableInPolyTime
      (fun k : ℕ => (some (op, k), (QBF.top : QBF ℕ)))
      encUnary (encPair (encOption (encPair encAttackOp encUnary)) encQBF) :=
    ((optionSome (encPair encAttackOp encUnary)).comp ((const op).prod id')).prod (const QBF.top)
  exact hrep.of_enc_eq fun _ => rfl

end PolyTimeAccessors

/-! ### Shared `SAND(start, AND(p₁, …, pₖ))` attack-tree gadget -/

section SandAndGadget

/-- The attack tree `SAND(start, AND(p₁, …, pₖ))` (`k ≥ 1`) with proposition `0` encoding `start`
and propositions `1, …, k` encoding the `k` clauses (`main.tex:1076`). -/
@[expose]
def sandAndTree (k : ℕ) : AttackTree ℕ :=
  .node .sand (.leaf (.var 0))
    [.node .and (.leaf (.var 1))
      ((List.range (k - 1)).map fun j => .leaf (.var (j + 2)))]

/-- Prefix token stream of `sandAndTree k`. -/
theorem tokens_sandAndTree (k : ℕ) :
    (sandAndTree k).tokens =
      [.node .sand 1, .leaf (.var 0), .node .and (k - 1), .leaf (.var 1)] ++
        ((List.range (k - 1)).map fun j => ATToken.leaf (.var (j + 2))) := by
  have hflat : ∀ l : List ℕ,
      ((l.map fun j => AttackTree.leaf (.var (j + 2))).map AttackTree.tokens).flatten =
        l.map fun j => ATToken.leaf (.var (j + 2)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, AttackTree.tokens, List.flatten_cons, List.singleton_append, ih]
  simp only [sandAndTree, AttackTree.tokens, List.length_singleton, List.length_map,
    List.length_range, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.cons_append, List.nil_append, hflat]

/-- Constructing `sandAndTree k` from unary `k` is polynomial-time. -/
theorem computableInPolyTime_sandAndTree :
    ComputableInPolyTime sandAndTree encUnary encAttackTree := by
  open ComputableInPolyTime in
  refine computableInPolyTime_attackTree_of_tokens ?_
  have hpref : ComputableInPolyTime
      (fun k : ℕ => ([ATToken.node .sand 1, ATToken.leaf (.var 0),
        ATToken.node .and (k - 1), ATToken.leaf (.var 1)] : List ATToken))
      encUnary (encList encATToken) := by
    have hnd : ComputableInPolyTime (fun k : ℕ => ATToken.node .and (k - 1))
        encUnary encATToken :=
      (computableInPolyTime_atToken_node .and).comp (unary_sub' id' (const 1))
    exact cons' (const (ATToken.node .sand 1))
      (cons' (const (ATToken.leaf (.var 0)))
        (cons' hnd (cons' (const (ATToken.leaf (.var 1))) (const []))))
  have htail : ComputableInPolyTime
      (fun k : ℕ => (List.range (k - 1)).map fun j => ATToken.leaf (.var (j + 2)))
      encUnary (encList encATToken) := by
    refine mapWithInput (range.comp (unary_sub' id' (const 1))) ?_
    exact computableInPolyTime_atToken_leafVar.comp
      (unary_to_binary.comp (unary_add' (snd _ _) (const 2)))
  have happ := (listAppend encATToken).comp (hpref.prod htail)
  convert happ using 1
  funext k
  exact tokens_sandAndTree k

/-- Exact path-semantics characterization of `sandAndTree k` (`k > 0`) on any transition system
where proposition `0` holds exclusively at a source state `s₀` with no incoming transitions. -/
theorem mem_pathSemantics_sandAndTree_iff {S : Type*} (ts : TransitionSystem S ℕ) (k : ℕ)
    (hk : 0 < k) (s₀ : S) (hstart : ∀ s, 0 ∈ ts.val s ↔ s = s₀)
    (hno_in : ∀ s, ¬ts.trans s s₀) (π : List S) :
    π ∈ pathSemantics ts (sandAndTree k) ↔
      ∃ hpath : ts.IsPath π, π.head? = some s₀ ∧
        (∃ j < k, (j + 1) ∈ ts.val (π.getLast hpath.ne_nil)) ∧
        ∀ j < k, ∃ s ∈ π, (j + 1) ∈ ts.val s := by
  let andTree : AttackTree ℕ :=
    .node .and (.leaf (.var 1)) ((List.range (k - 1)).map fun j => .leaf (.var (j + 2)))
  have hmem_ch : ∀ t : AttackTree ℕ,
      t ∈ AttackTree.leaf (.var 1) :: ((List.range (k - 1)).map fun j => .leaf (.var (j + 2))) ↔
        ∃ j < k, t = .leaf (.var (j + 1)) := by
    intro t
    simp only [List.mem_cons, List.mem_map, List.mem_range]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, hk, rfl⟩
      · exact ⟨j + 1, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => exact Or.inl rfl
      | succ r => exact Or.inr ⟨r, by omega, rfl⟩
  have hsand : π ∈ pathSemantics ts (sandAndTree k) ↔
      π.head? = some s₀ ∧ π ∈ pathSemantics ts andTree := by
    rw [sandAndTree, pathSemantics_sand_cons, pathSemantics_sand_nil]
    constructor
    · rintro ⟨u, s, v, hu, hv, rfl⟩
      rw [mem_pathSemantics_leaf] at hu
      obtain ⟨hupath, husat⟩ := hu
      have hlast : (u ++ [s]).getLast hupath.ne_nil = s := List.getLast_append_singleton ..
      rw [TransitionSystem.satisfies_iff, BoolFormula.satisfies_var, hlast, hstart] at husat
      subst s
      cases u with
      | nil => exact ⟨rfl, hv⟩
      | cons a as =>
        have hstep := (IsStepChain.iff_forall_getElem.mp hupath).2 as.length (by simp)
        have hget : ((a :: as) ++ [s₀])[as.length + 1]'(by simp) = s₀ := by simp
        rw [hget] at hstep
        exact (hno_in _ hstep).elim
    · rintro ⟨hhead, hand⟩
      cases π with
      | nil => simp at hhead
      | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst x
        refine ⟨[], s₀, xs, ?_, hand, rfl⟩
        rw [mem_pathSemantics_leaf]
        exact ⟨IsStepChain.singleton s₀, by
          simp [TransitionSystem.satisfies_iff, BoolFormula.satisfies_var, hstart]⟩
  rw [hsand, mem_pathSemantics_and]
  constructor
  · rintro ⟨hhead, ⟨t₀, ht₀, ht₀sem⟩, hall⟩
    obtain ⟨j₀, hj₀, rfl⟩ := (hmem_ch t₀).mp ht₀
    rw [mem_pathSemantics_leaf] at ht₀sem
    refine ⟨ht₀sem.1, hhead, ⟨j₀, hj₀, ht₀sem.2⟩, fun j hj => ?_⟩
    obtain ⟨π', hπ'sem, hπ'pr⟩ := hall (.leaf (.var (j + 1))) ((hmem_ch _).mpr ⟨j, hj, rfl⟩)
    rw [mem_pathSemantics_leaf] at hπ'sem
    exact ⟨π'.getLast hπ'sem.1.ne_nil,
      hπ'pr.subset (List.getLast_mem hπ'sem.1.ne_nil), hπ'sem.2⟩
  · rintro ⟨hpath, hhead, ⟨j₀, hj₀, hlast⟩, hall⟩
    refine ⟨hhead, ⟨.leaf (.var (j₀ + 1)), (hmem_ch _).mpr ⟨j₀, hj₀, rfl⟩,
      (mem_pathSemantics_leaf ts _).mpr ⟨hpath, hlast⟩⟩, fun t ht => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (hmem_ch t).mp ht
    obtain ⟨s, hs, hsat⟩ := hall j hj
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
    refine ⟨π.take (idx + 1), ?_, List.take_prefix _ _⟩
    rw [mem_pathSemantics_leaf]
    have hne : π.take (idx + 1) ≠ [] := by
      intro he
      have hlen0 := congrArg List.length he
      simp only [List.length_take, List.length_nil] at hlen0
      omega
    refine ⟨hpath.of_prefix (List.take_prefix _ _) hne, ?_⟩
    have hgl : (π.take (idx + 1)).getLast hne = π[idx] := by
      rw [List.getLast_eq_getElem]
      have hlen : (π.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
      simp only [List.getElem_take, hlen, Nat.add_sub_cancel]
    simpa only [TransitionSystem.satisfies_iff, BoolFormula.satisfies_var, hgl] using hsat

end SandAndGadget

end Papers.arxiv_2209_10322
