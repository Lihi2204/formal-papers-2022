module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.XSLPMachineProg
public import Papers.arxiv_2208_12543.XSLPLogicSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelNormalForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Typed AROSM Compilation (`exists_compiled_AROSM_typed`) and `ComputableInSpace` Command Builders

Provides:
* `AROSMCmd.map`, `TypedProgTree`, and `exists_compiled_AROSM_typed`: compile any
  `ComputableInTimeAndSpace` step function `step : ρ × α → AROSMCmd ρ` (for arbitrary input
  carrier `α` with `encIn : α ↪ List Bool` and initial register `r₀ : ρ` with `encR r₀ = []`) into
  a concrete finite-state `AROSM` with exact forward and backward `TypedProgTree` correspondence.
* `eOpt0`: option encoding mapping `none ↦ []` and `some r ↦ true :: enc r`.
* Reusable `ComputableInSpace` combinators: `budget_bitsAppend`, `budget_cmdHalt`, `budget_cmdDet`,
  `budget_cmdExist`, `budget_cmdUniv`, `computableInSpace_of_eventually_const_unary`, and
  `listGetD_inSpace`.
-/

namespace Papers.arxiv_2208_12543

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

public section

/-! ### Typed register compiler (`TypedProgTree` & `exists_compiled_AROSM_typed`) -/

/-- Functorial map on `AROSMCmd`. -/
@[expose] def AROSMCmd.map {ρ σ : Type} (f : ρ → σ) : AROSMCmd ρ → AROSMCmd σ
  | .halt idx => .halt idx
  | .det p next => .det p (f next)
  | .exist p0 r0 p1 r1 => .exist p0 (f r0) p1 (f r1)
  | .univ p0 r0 p1 r1 => .univ p0 (f r0) p1 (f r1)

theorem encCmdBits_map {ρ : Type} (encR : ρ ↪ List Bool) (cmd : AROSMCmd ρ) :
    encCmdBits encBits (cmd.map encR) = encCmdBits encR cmd := by
  cases cmd <;> rfl

/-- High-level `∀` computation tree for a typed register-step function `step : ρ → AROSMCmd ρ`
starting from register `r : ρ` and stack `stk`. -/
inductive TypedProgTree {ρ : Type} (step : ρ → AROSMCmd ρ) : ρ → List Bool → Type where
  | halt {r : ρ} {stk : List Bool} {idx : ℕ} (h : step r = .halt idx) :
      TypedProgTree step r stk
  | det {r : ρ} {stk : List Bool} {p : Option Bool} {next : ρ}
      (h : step r = .det p next)
      (child : TypedProgTree step next (stk ++ p.toList)) :
      TypedProgTree step r stk
  | exist {r : ρ} {stk : List Bool} {p0 p1 : Option Bool} {r0 r1 : ρ}
      (h : step r = .exist p0 r0 p1 r1) (b : Bool)
      (child : TypedProgTree step (if b then r1 else r0)
        (stk ++ (if b then p1 else p0).toList)) :
      TypedProgTree step r stk
  | univ {r : ρ} {stk : List Bool} {p0 p1 : Option Bool} {r0 r1 : ρ}
      (h : step r = .univ p0 r0 p1 r1)
      (left : TypedProgTree step r0 (stk ++ p0.toList))
      (right : TypedProgTree step r1 (stk ++ p1.toList)) :
      TypedProgTree step r stk

namespace TypedProgTree

variable {ρ : Type} {step : ρ → AROSMCmd ρ}

/-- Acceptance predicate for a `TypedProgTree`: halting leaves check the queried stack bit. -/
@[expose] def Accepting : ∀ {r stk}, TypedProgTree step r stk → Prop
  | _, stk, .halt (idx := idx) _ => stk.getD idx false = true
  | _, _, .det _ ch => ch.Accepting
  | _, _, .exist _ _ ch => ch.Accepting
  | _, _, .univ _ l r => l.Accepting ∧ r.Accepting

/-- Universal register-invariant predicate holding at every node of a `TypedProgTree`. -/
@[expose] def AllRegs (P : ρ → Prop) : ∀ {r stk}, TypedProgTree step r stk → Prop
  | r, _, .halt _ => P r
  | r, _, .det _ ch => P r ∧ ch.AllRegs P
  | r, _, .exist _ _ ch => P r ∧ ch.AllRegs P
  | r, _, .univ _ l r' => P r ∧ l.AllRegs P ∧ r'.AllRegs P

/-- Maximum stack length reached along any root-to-leaf path of a `TypedProgTree`. -/
@[expose] def stackSize : ∀ {r stk}, TypedProgTree step r stk → ℕ
  | _, stk, .halt _ => stk.length
  | _, stk, .det _ ch => max stk.length ch.stackSize
  | _, stk, .exist _ _ ch => max stk.length ch.stackSize
  | _, stk, .univ _ l r => max stk.length (max l.stackSize r.stackSize)

/-- Maximum number of existential branches along any root-to-leaf path of a `TypedProgTree`. -/
@[expose] def nondeterminism : ∀ {r stk}, TypedProgTree step r stk → ℕ
  | _, _, .halt _ => 0
  | _, _, .det _ ch => ch.nondeterminism
  | _, _, .exist _ _ ch => 1 + ch.nondeterminism
  | _, _, .univ _ l r => max l.nondeterminism r.nondeterminism

/-- Maximum number of universal branches along any root-to-leaf path of a `TypedProgTree`. -/
@[expose] def conondeterminism : ∀ {r stk}, TypedProgTree step r stk → ℕ
  | _, _, .halt _ => 0
  | _, _, .det _ ch => ch.conondeterminism
  | _, _, .exist _ _ ch => ch.conondeterminism
  | _, _, .univ _ l r => 1 + max l.conondeterminism r.conondeterminism

/-- Auxiliary alternation counter given the current active branch polarity `Option Bool`. -/
@[expose] def alternationAux :
    Option Bool → ∀ {r stk}, TypedProgTree step r stk → ℕ
  | _, _, _, .halt _ => 0
  | cur, _, _, .det _ ch => alternationAux cur ch
  | cur, _, _, .exist _ _ ch =>
      (if cur = some false then 0 else 1) + alternationAux (some false) ch
  | cur, _, _, .univ _ l r =>
      (if cur = some true then 0 else 1) +
        max (alternationAux (some true) l) (alternationAux (some true) r)

/-- Maximum number of quantifier alternations along any root-to-leaf path of a `TypedProgTree`. -/
@[expose] def alternation {r stk} (T : TypedProgTree step r stk) : ℕ :=
  alternationAux none T

theorem alternation_unfold_eq {r stk} (T : TypedProgTree step r stk) :
    alternation T = (alternationAux none T) := rfl

mutual
/-- Collect contracted subtrees across a maximal universal block in a `TypedProgTree`. -/
@[expose] def collectFromUnivBlock :
    ∀ {r stk}, TypedProgTree step r stk → List OrderedTree
  | _, _, .halt _ => [OrderedTree.node []]
  | _, _, .det _ ch => collectFromUnivBlock ch
  | _, _, .exist _ _ ch => [collectFromExistBlock ch]
  | _, _, .univ _ l r => collectFromUnivBlock l ++ collectFromUnivBlock r

/-- Contract an existential block in a `TypedProgTree` into a single `OrderedTree`. -/
@[expose] def collectFromExistBlock :
    ∀ {r stk}, TypedProgTree step r stk → OrderedTree
  | _, _, .halt _ => OrderedTree.node []
  | _, _, .det _ ch => collectFromExistBlock ch
  | _, _, .exist _ _ ch => collectFromExistBlock ch
  | _, _, .univ _ l r => OrderedTree.node (collectFromUnivBlock l ++ collectFromUnivBlock r)
end

/-- Contracted `∀` computation tree of a `TypedProgTree`. -/
@[expose] def contraction {r stk} (T : TypedProgTree step r stk) : OrderedTree :=
  OrderedTree.node (collectFromUnivBlock T)

theorem Accepting_halt {r stk idx} (h : step r = .halt idx) :
    (TypedProgTree.halt (stk := stk) h).Accepting = (stk.getD idx false = true) := rfl
theorem Accepting_det {r stk p next} (h : step r = .det p next)
    (ch : TypedProgTree step next (stk ++ p.toList)) :
    (TypedProgTree.det h ch).Accepting = ch.Accepting := rfl
theorem Accepting_exist {r stk p0 p1 r0 r1} (h : step r = .exist p0 r0 p1 r1) (b : Bool)
    (ch : TypedProgTree step (if b then r1 else r0) (stk ++ (if b then p1 else p0).toList)) :
    (TypedProgTree.exist h b ch).Accepting = ch.Accepting := rfl
theorem Accepting_univ {r stk p0 p1 r0 r1} (h : step r = .univ p0 r0 p1 r1)
    (l : TypedProgTree step r0 (stk ++ p0.toList))
    (r' : TypedProgTree step r1 (stk ++ p1.toList)) :
    (TypedProgTree.univ h l r').Accepting = (l.Accepting ∧ r'.Accepting) := rfl

theorem stackSize_halt {r stk idx} (h : step r = .halt idx) :
    (TypedProgTree.halt (stk := stk) h).stackSize = stk.length := rfl
theorem stackSize_det {r stk p next} (h : step r = .det p next)
    (ch : TypedProgTree step next (stk ++ p.toList)) :
    (TypedProgTree.det h ch).stackSize = max stk.length ch.stackSize := rfl
theorem stackSize_exist {r stk p0 p1 r0 r1} (h : step r = .exist p0 r0 p1 r1) (b : Bool)
    (ch : TypedProgTree step (if b then r1 else r0) (stk ++ (if b then p1 else p0).toList)) :
    (TypedProgTree.exist h b ch).stackSize = max stk.length ch.stackSize := rfl
theorem stackSize_univ {r stk p0 p1 r0 r1} (h : step r = .univ p0 r0 p1 r1)
    (l : TypedProgTree step r0 (stk ++ p0.toList))
    (r' : TypedProgTree step r1 (stk ++ p1.toList)) :
    (TypedProgTree.univ h l r').stackSize = max stk.length (max l.stackSize r'.stackSize) := rfl

theorem nondeterminism_halt {r stk idx} (h : step r = .halt idx) :
    (TypedProgTree.halt (stk := stk) h).nondeterminism = 0 := rfl
theorem nondeterminism_det {r stk p next} (h : step r = .det p next)
    (ch : TypedProgTree step next (stk ++ p.toList)) :
    (TypedProgTree.det h ch).nondeterminism = ch.nondeterminism := rfl
theorem nondeterminism_exist {r stk p0 p1 r0 r1} (h : step r = .exist p0 r0 p1 r1) (b : Bool)
    (ch : TypedProgTree step (if b then r1 else r0) (stk ++ (if b then p1 else p0).toList)) :
    (TypedProgTree.exist h b ch).nondeterminism = 1 + ch.nondeterminism := rfl
theorem nondeterminism_univ {r stk p0 p1 r0 r1} (h : step r = .univ p0 r0 p1 r1)
    (l : TypedProgTree step r0 (stk ++ p0.toList))
    (r' : TypedProgTree step r1 (stk ++ p1.toList)) :
    (TypedProgTree.univ h l r').nondeterminism = max l.nondeterminism r'.nondeterminism := rfl

theorem conondeterminism_halt {r stk idx} (h : step r = .halt idx) :
    (TypedProgTree.halt (stk := stk) h).conondeterminism = 0 := rfl
theorem conondeterminism_det {r stk p next} (h : step r = .det p next)
    (ch : TypedProgTree step next (stk ++ p.toList)) :
    (TypedProgTree.det h ch).conondeterminism = ch.conondeterminism := rfl
theorem conondeterminism_exist {r stk p0 p1 r0 r1} (h : step r = .exist p0 r0 p1 r1) (b : Bool)
    (ch : TypedProgTree step (if b then r1 else r0) (stk ++ (if b then p1 else p0).toList)) :
    (TypedProgTree.exist h b ch).conondeterminism = ch.conondeterminism := rfl
theorem conondeterminism_univ {r stk p0 p1 r0 r1} (h : step r = .univ p0 r0 p1 r1)
    (l : TypedProgTree step r0 (stk ++ p0.toList))
    (r' : TypedProgTree step r1 (stk ++ p1.toList)) :
    (TypedProgTree.univ h l r').conondeterminism =
      1 + max l.conondeterminism r'.conondeterminism := rfl

theorem alternationAux_halt (cur : Option Bool) {r stk idx} (h : step r = .halt idx) :
    (TypedProgTree.halt (stk := stk) h).alternationAux cur = 0 := rfl
theorem alternationAux_det (cur : Option Bool) {r stk p next} (h : step r = .det p next)
    (ch : TypedProgTree step next (stk ++ p.toList)) :
    (TypedProgTree.det h ch).alternationAux cur = ch.alternationAux cur := rfl
theorem alternationAux_exist (cur : Option Bool) {r stk p0 p1 r0 r1}
    (h : step r = .exist p0 r0 p1 r1) (b : Bool)
    (ch : TypedProgTree step (if b then r1 else r0) (stk ++ (if b then p1 else p0).toList)) :
    (TypedProgTree.exist h b ch).alternationAux cur =
      (if cur = some false then 0 else 1) + ch.alternationAux (some false) := rfl
theorem alternationAux_univ (cur : Option Bool) {r stk p0 p1 r0 r1}
    (h : step r = .univ p0 r0 p1 r1)
    (l : TypedProgTree step r0 (stk ++ p0.toList))
    (r' : TypedProgTree step r1 (stk ++ p1.toList)) :
    (TypedProgTree.univ h l r').alternationAux cur =
      (if cur = some true then 0 else 1) +
        max (l.alternationAux (some true)) (r'.alternationAux (some true)) := rfl

theorem collectFromUnivBlock_halt {r stk idx} (h : step r = .halt idx) :
    (TypedProgTree.halt (stk := stk) h).collectFromUnivBlock = [OrderedTree.node []] := rfl
theorem collectFromUnivBlock_det {r stk p next} (h : step r = .det p next)
    (ch : TypedProgTree step next (stk ++ p.toList)) :
    (TypedProgTree.det h ch).collectFromUnivBlock = ch.collectFromUnivBlock := rfl
theorem collectFromUnivBlock_exist {r stk p0 p1 r0 r1} (h : step r = .exist p0 r0 p1 r1) (b : Bool)
    (ch : TypedProgTree step (if b then r1 else r0) (stk ++ (if b then p1 else p0).toList)) :
    (TypedProgTree.exist h b ch).collectFromUnivBlock = [ch.collectFromExistBlock] := rfl
theorem collectFromUnivBlock_univ {r stk p0 p1 r0 r1} (h : step r = .univ p0 r0 p1 r1)
    (l : TypedProgTree step r0 (stk ++ p0.toList))
    (r' : TypedProgTree step r1 (stk ++ p1.toList)) :
    (TypedProgTree.univ h l r').collectFromUnivBlock =
      l.collectFromUnivBlock ++ r'.collectFromUnivBlock := rfl

theorem collectFromExistBlock_halt {r stk idx} (h : step r = .halt idx) :
    (TypedProgTree.halt (stk := stk) h).collectFromExistBlock = OrderedTree.node [] := rfl
theorem collectFromExistBlock_det {r stk p next} (h : step r = .det p next)
    (ch : TypedProgTree step next (stk ++ p.toList)) :
    (TypedProgTree.det h ch).collectFromExistBlock = ch.collectFromExistBlock := rfl
theorem collectFromExistBlock_exist {r stk p0 p1 r0 r1} (h : step r = .exist p0 r0 p1 r1)
    (b : Bool)
    (ch : TypedProgTree step (if b then r1 else r0) (stk ++ (if b then p1 else p0).toList)) :
    (TypedProgTree.exist h b ch).collectFromExistBlock = ch.collectFromExistBlock := rfl
theorem collectFromExistBlock_univ {r stk p0 p1 r0 r1} (h : step r = .univ p0 r0 p1 r1)
    (l : TypedProgTree step r0 (stk ++ p0.toList))
    (r' : TypedProgTree step r1 (stk ++ p1.toList)) :
    (TypedProgTree.univ h l r').collectFromExistBlock =
      OrderedTree.node (l.collectFromUnivBlock ++ r'.collectFromUnivBlock) := rfl

end TypedProgTree

private noncomputable def liftTypedStep {ρ : Type} (encR : ρ ↪ List Bool)
    (step : ρ → AROSMCmd ρ) : List Bool × List Bool → AROSMCmd (List Bool) :=
  fun p =>
    @dite _ (∃ r : ρ, encR r = p.1) (Classical.propDecidable _)
      (fun h => (step (Classical.choose h)).map encR) (fun _ => .halt 0)

private theorem liftTypedStep_enc {ρ : Type} (encR : ρ ↪ List Bool)
    (step : ρ → AROSMCmd ρ) (r : ρ) (input : List Bool) :
    liftTypedStep encR step (encR r, input) = (step r).map encR := by
  classical
  unfold liftTypedStep
  have hex : ∃ r' : ρ, encR r' = encR r := ⟨r, rfl⟩
  simp only [hex, ↓reduceDIte]
  rw [encR.injective (Classical.choose_spec hex)]

private def typedToProgTree {ρ : Type} (encR : ρ ↪ List Bool)
    (step : ρ → AROSMCmd ρ) (input : List Bool) :
    ∀ {r stk}, TypedProgTree step r stk →
      ProgTree (liftTypedStep encR step) input (encR r) stk
  | _, _, .halt h => .halt (by rw [liftTypedStep_enc, h]; rfl)
  | _, _, .det h ch => .det (by rw [liftTypedStep_enc, h]; rfl) (typedToProgTree encR step input ch)
  | _, _, .exist h b ch =>
      .exist (by rw [liftTypedStep_enc, h]; rfl) b
        (by
          have hch := typedToProgTree encR step input ch
          cases b <;> simpa using hch)
  | _, _, .univ h l r' =>
      .univ (by rw [liftTypedStep_enc, h]; rfl)
        (typedToProgTree encR step input l) (typedToProgTree encR step input r')

private theorem typedToProgTree_props {ρ : Type} (encR : ρ ↪ List Bool)
    (step : ρ → AROSMCmd ρ) (input : List Bool) {r stk}
    (T : TypedProgTree step r stk) :
    ((typedToProgTree encR step input T).Accepting ↔ T.Accepting) ∧
    (typedToProgTree encR step input T).stackSize = T.stackSize ∧
    (typedToProgTree encR step input T).nondeterminism = T.nondeterminism ∧
    (typedToProgTree encR step input T).conondeterminism = T.conondeterminism ∧
    (∀ cur, ProgTree.alternationAux cur (typedToProgTree encR step input T) =
      TypedProgTree.alternationAux cur T) ∧
    (typedToProgTree encR step input T).collectFromUnivBlock = T.collectFromUnivBlock ∧
    (typedToProgTree encR step input T).collectFromExistBlock = T.collectFromExistBlock := by
  induction T with
  | halt _ => exact ⟨Iff.rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
  | det _ ch ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
    exact ⟨h1, by simp [typedToProgTree, ProgTree.stackSize_det, TypedProgTree.stackSize, h2],
      h3, h4, h5, h6, h7⟩
  | exist _ b ch ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
    cases b <;> refine ⟨h1, ?_, ?_, h4, fun cur => ?_, ?_, h7⟩ <;>
      simp [typedToProgTree, ProgTree.stackSize_exist, TypedProgTree.stackSize,
        ProgTree.nondeterminism_exist, TypedProgTree.nondeterminism, ProgTree.alternationAux_exist,
        TypedProgTree.alternationAux, ProgTree.collectFromUnivBlock_exist,
        TypedProgTree.collectFromUnivBlock, h2, h3, h5, h7]
  | univ _ l r' ihl ihr =>
    obtain ⟨l1, l2, l3, l4, l5, l6, _⟩ := ihl
    obtain ⟨r1, r2, r3, r4, r5, r6, _⟩ := ihr
    refine ⟨and_congr l1 r1, ?_, ?_, ?_, fun cur => ?_, ?_, ?_⟩ <;>
      simp [typedToProgTree, ProgTree.stackSize_univ, TypedProgTree.stackSize,
          ProgTree.nondeterminism_univ, TypedProgTree.nondeterminism,
          ProgTree.conondeterminism_univ, TypedProgTree.conondeterminism,
          ProgTree.alternationAux_univ, TypedProgTree.alternationAux,
          ProgTree.collectFromUnivBlock_univ, TypedProgTree.collectFromUnivBlock,
          ProgTree.collectFromExistBlock_univ, TypedProgTree.collectFromExistBlock,
        l2, r2, l3, r3, l4, r4, l5, r5, l6, r6]

private theorem typedToProgTree_allRegs {ρ : Type} (encR : ρ ↪ List Bool)
    (step : ρ → AROSMCmd ρ) (input : List Bool) {P : List Bool → Prop}
    {r stk} (T : TypedProgTree step r stk) (h : T.AllRegs fun x => P (encR x)) :
    (typedToProgTree encR step input T).AllRegs P := by
  induction T with
  | halt _ => exact h
  | det _ ch ih => exact ⟨h.1, ih h.2⟩
  | exist _ b ch ih => cases b <;> exact ⟨h.1, ih h.2⟩
  | univ _ l r' ihl ihr => exact ⟨h.1, ihl h.2.1, ihr h.2.2⟩

private theorem progToTypedTree {ρ : Type} (encR : ρ ↪ List Bool)
    (step : ρ → AROSMCmd ρ) (input : List Bool) {reg stk}
    (T : ProgTree (liftTypedStep encR step) input reg stk) :
    ∀ (r : ρ), encR r = reg →
      ∃ T' : TypedProgTree step r stk, (T'.Accepting ↔ T.Accepting) ∧
        T'.stackSize = T.stackSize ∧
        T'.nondeterminism = T.nondeterminism ∧
        T'.conondeterminism = T.conondeterminism ∧
        (∀ cur, TypedProgTree.alternationAux cur T' = ProgTree.alternationAux cur T) ∧
        T'.collectFromUnivBlock = T.collectFromUnivBlock ∧
        T'.collectFromExistBlock = T.collectFromExistBlock := by
  induction T with
  | @halt reg stk idx h =>
    intro r hr; subst hr
    rw [liftTypedStep_enc] at h
    cases hs : step r with
    | halt idx' =>
      rw [hs] at h; injection h with hidx; subst hidx
      exact ⟨.halt hs, Iff.rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
    | det _ _ | exist _ _ _ _ | univ _ _ _ _ => simp [hs, AROSMCmd.map] at h
  | @det reg stk p next h ch ih =>
    intro r hr; subst hr
    rw [liftTypedStep_enc] at h
    cases hs : step r with
    | det p' next' =>
      rw [hs] at h; injection h with hp hnx; subst hp
      obtain ⟨Tch, h1, h2, h3, h4, h5, h6, h7⟩ := ih next' hnx
      exact ⟨.det hs Tch, h1, by simp [TypedProgTree.stackSize, ProgTree.stackSize_det, h2],
        h3, h4, h5, h6, h7⟩
    | halt _ | exist _ _ _ _ | univ _ _ _ _ => simp [hs, AROSMCmd.map] at h
  | @exist reg stk p0 p1 r0 r1 h b ch ih =>
    intro r hr; subst hr
    rw [liftTypedStep_enc] at h
    cases hs : step r with
    | exist p0' r0' p1' r1' =>
      rw [hs] at h; injection h with hp0 hr0 hp1 hr1; subst hp0 hp1
      cases b
      · obtain ⟨Tch, h1, h2, h3, h4, h5, h6, h7⟩ := ih r0' hr0
        refine ⟨.exist hs false Tch, h1, ?_, ?_, h4, fun cur => ?_, ?_, h7⟩ <;>
          simp [TypedProgTree.stackSize, ProgTree.stackSize_exist, TypedProgTree.nondeterminism,
              ProgTree.nondeterminism_exist, TypedProgTree.alternationAux,
              ProgTree.alternationAux_exist, TypedProgTree.collectFromUnivBlock,
              ProgTree.collectFromUnivBlock_exist, h2, h3, h5, h7]
      · obtain ⟨Tch, h1, h2, h3, h4, h5, h6, h7⟩ := ih r1' hr1
        refine ⟨.exist hs true Tch, h1, ?_, ?_, h4, fun cur => ?_, ?_, h7⟩ <;>
          simp [TypedProgTree.stackSize, ProgTree.stackSize_exist, TypedProgTree.nondeterminism,
              ProgTree.nondeterminism_exist, TypedProgTree.alternationAux,
              ProgTree.alternationAux_exist, TypedProgTree.collectFromUnivBlock,
              ProgTree.collectFromUnivBlock_exist, h2, h3, h5, h7]
    | halt _ | det _ _ | univ _ _ _ _ => simp [hs, AROSMCmd.map] at h
  | @univ reg stk p0 p1 r0 r1 h l r' ihl ihr =>
    intro r hr; subst hr
    rw [liftTypedStep_enc] at h
    cases hs : step r with
    | univ p0' r0' p1' r1' =>
      rw [hs] at h; injection h with hp0 hr0 hp1 hr1; subst hp0 hp1
      obtain ⟨Tl, l1, l2, l3, l4, l5, l6, _⟩ := ihl r0' hr0
      obtain ⟨Tr, r1', r2', r3', r4', r5', r6', _⟩ := ihr r1' hr1
      refine ⟨.univ hs Tl Tr, and_congr l1 r1', ?_, ?_, ?_, fun cur => ?_, ?_, ?_⟩ <;>
        simp [TypedProgTree.stackSize, ProgTree.stackSize_univ, TypedProgTree.nondeterminism,
            ProgTree.nondeterminism_univ, TypedProgTree.conondeterminism,
            ProgTree.conondeterminism_univ, TypedProgTree.alternationAux,
            ProgTree.alternationAux_univ, TypedProgTree.collectFromUnivBlock,
            ProgTree.collectFromUnivBlock_univ, TypedProgTree.collectFromExistBlock,
            ProgTree.collectFromExistBlock_univ, l2, r2', l3, r3', l4, r4', l5, r5', l6, r6']
    | halt _ | det _ _ | exist _ _ _ _ => simp [hs, AROSMCmd.map] at h

/-- **Typed AROSM Program Compiler**: compile any `ComputableInTimeAndSpace` step function
`step : ρ × α → AROSMCmd ρ` (for arbitrary input carrier `α` with `encIn : α ↪ List Bool` and
initial register `r₀ : ρ` with `encR r₀ = []`) into a concrete finite-state `AROSM` with exact
forward and backward `TypedProgTree` correspondence on every encoded input `encIn a`. -/
theorem exists_compiled_AROSM_typed {ρ α : Type} {encR : ρ ↪ List Bool} {encIn : α ↪ List Bool}
    {r₀ : ρ} (hr₀ : encR r₀ = [])
    {step : ρ × α → AROSMCmd ρ} {t s : ρ × α → ℕ}
    (hcomp : ComputableInTimeAndSpace step (encPair encR encIn) (encAROSMCmd encR) t s) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : AROSM k State) (c : ℕ), M.kind M.q₀ ≠ .exist ∧
      (∀ (a : α) (S : ℕ) (T : TypedProgTree (fun r => step (r, a)) r₀ []), (T.AllRegs fun r =>
          c * (s (r, a) + 1) ≤ S ∧
          2 * (encR r).length + 2 ≤ S ∧
          (encCmdBits encR (step (r, a))).length + 2 ≤ S) →
        2 ≤ S →
        ∃ U : ForallCompTree M (encIn a) (M.initCfg (encIn a)), (U.Accepting ↔ T.Accepting) ∧
          U.workingSpace ≤ S ∧
          U.stackSize = T.stackSize ∧
          U.nondeterminism = T.nondeterminism ∧
          U.conondeterminism = T.conondeterminism ∧
          U.alternation = T.alternation ∧
          U.contraction = T.contraction) ∧
      (∀ (a : α) (U : ForallCompTree M (encIn a) (M.initCfg (encIn a))),
        ∃ T : TypedProgTree (fun r => step (r, a)) r₀ [], (T.Accepting ↔ U.Accepting) ∧
          T.stackSize = U.stackSize ∧
          T.nondeterminism = U.nondeterminism ∧
          T.conondeterminism = U.conondeterminism ∧
          T.alternation = U.alternation ∧
          T.contraction = U.contraction) := by
  obtain ⟨k, Q, hfin, tm, htm⟩ := hcomp
  let := hfin
  let tm' := tidy false true tm
  have htidy : ∀ p : ρ × α, tm'.ComputesTidilyInTimeAndSpace (frame (encR p.1) ++ encIn p.2)
        (encCmdBits encR (step p))
        (2 * t p + 3 * s p + 2 * k + 4) (2 * s p + 2 * k * (3 * s p + 2 * k + 3)) := by
    intro p
    exact (htm p).computesTidily_tidy Bool.false_ne_true
  let c : ℕ := (2 + 6 * k) + 2 * k * (2 * k + 3)
  have hbound (x : ℕ) : 2 * x + 2 * k * (3 * x + 2 * k + 3) ≤ c * (x + 1) := by
    have h : c * (x + 1) =
        2 * x + 2 * k * (3 * x + 2 * k + 3) + (2 + 6 * k + 2 * k * (2 * k + 3) * x) := by
      dsimp only [c]; ring
    omega
  refine ⟨(k + k) + 3, ProgState _, inferInstance, compileAROSM tm', c,
    compileAROSM_q₀_ne_exist tm', ?_, ?_⟩
  · intro a S T hregs hS2
    let stepA : ρ → AROSMCmd ρ := fun r => step (r, a)
    have htrans : ∀ (reg₀ : List Bool) (hreg : reg₀ = [])
        (T0 : ProgTree (liftTypedStep encR stepA) (encIn a) reg₀ []), (T0.AllRegs fun reg =>
          ∃ t' s', tm'.ComputesTidilyInTimeAndSpace (frame reg ++ encIn a)
            (encCmdBits encBits (liftTypedStep encR stepA (reg, encIn a))) t' s' ∧
            s' ≤ S ∧ (frame reg).length + 1 ≤ S ∧
            (encCmdBits encBits (liftTypedStep encR stepA (reg, encIn a))).length + 2 ≤ S) →
        ∃ U : ForallCompTree (compileAROSM tm') (encIn a) ((compileAROSM tm').initCfg (encIn a)),
          (U.Accepting ↔ T0.Accepting) ∧
          U.workingSpace ≤ S ∧
          U.stackSize = T0.stackSize ∧
          U.nondeterminism = T0.nondeterminism ∧
          U.conondeterminism = T0.conondeterminism ∧
          U.alternation = T0.alternation ∧
          U.contraction = T0.contraction := by
      intro reg₀ hreg T0 hregs0
      subst hreg
      exact compileAROSM_of_progTree tm' (liftTypedStep encR stepA) (encIn a) S hS2 T0 hregs0
    have hall : (typedToProgTree encR stepA (encIn a) T).AllRegs fun reg =>
        ∃ t' s', tm'.ComputesTidilyInTimeAndSpace (frame reg ++ encIn a)
          (encCmdBits encBits (liftTypedStep encR stepA (reg, encIn a))) t' s' ∧
          s' ≤ S ∧ (frame reg).length + 1 ≤ S ∧
          (encCmdBits encBits (liftTypedStep encR stepA (reg, encIn a))).length + 2 ≤ S := by
      refine typedToProgTree_allRegs encR stepA (encIn a) T ?_
      have hmono : ∀ {r sk} (V : TypedProgTree stepA r sk), (V.AllRegs fun x =>
            c * (s (x, a) + 1) ≤ S ∧ 2 * (encR x).length + 2 ≤ S ∧
            (encCmdBits encR (stepA x)).length + 2 ≤ S) →
          V.AllRegs fun x =>
            ∃ t' s', tm'.ComputesTidilyInTimeAndSpace (frame (encR x) ++ encIn a)
              (encCmdBits encBits (liftTypedStep encR stepA (encR x, encIn a))) t' s' ∧
              s' ≤ S ∧ (frame (encR x)).length + 1 ≤ S ∧
              (encCmdBits encBits (liftTypedStep encR stepA (encR x, encIn a))).length + 2 ≤ S := by
        intro r sk V
        induction V with
        | @halt x _ _ _ =>
          rintro ⟨h1, h2, h3⟩
          simp only [TypedProgTree.AllRegs]
          rw [liftTypedStep_enc, encCmdBits_map]
          exact ⟨_, _, htidy (x, a), (hbound _).trans h1, by rw [length_frame]; omega, h3⟩
        | @det x _ _ _ _ ch ih =>
          rintro ⟨⟨h1, h2, h3⟩, hch⟩
          refine ⟨?_, ih hch⟩
          dsimp only; rw [liftTypedStep_enc, encCmdBits_map]
          exact ⟨_, _, htidy (x, a), (hbound _).trans h1, by rw [length_frame]; omega, h3⟩
        | @exist x _ _ _ _ _ _ _ ch ih =>
          rintro ⟨⟨h1, h2, h3⟩, hch⟩
          refine ⟨?_, ih hch⟩
          dsimp only; rw [liftTypedStep_enc, encCmdBits_map]
          exact ⟨_, _, htidy (x, a), (hbound _).trans h1, by rw [length_frame]; omega, h3⟩
        | @univ x _ _ _ _ _ _ l r' ihl ihr =>
          rintro ⟨⟨h1, h2, h3⟩, hl, hr⟩
          refine ⟨?_, ihl hl, ihr hr⟩
          dsimp only; rw [liftTypedStep_enc, encCmdBits_map]
          exact ⟨_, _, htidy (x, a), (hbound _).trans h1, by rw [length_frame]; omega, h3⟩
      exact hmono T hregs
    obtain ⟨U, u1, u2, u3, u4, u5, u6, u7⟩ := htrans (encR r₀) hr₀
      (typedToProgTree encR stepA (encIn a) T) hall
    obtain ⟨tp1, tp2, tp3, tp4, tp5, tp6, _⟩ := typedToProgTree_props encR stepA (encIn a) T
    exact ⟨U, u1.trans tp1, u2, u3.trans tp2, u4.trans tp3, u5.trans tp4,
      u6.trans (tp5 none), u7.trans (congrArg OrderedTree.node tp6)⟩
  · intro a U
    let stepA : ρ → AROSMCmd ρ := fun r => step (r, a)
    obtain ⟨T', t1, t2, t3, t4, t5, t6⟩ := progTree_of_compileAROSM_valid tm'
      (liftTypedStep encR stepA) (encIn a) (fun reg => ∃ r : ρ, encR r = reg) ⟨r₀, hr₀⟩
      (fun reg ⟨r, hr⟩ => by
        subst hr; rw [liftTypedStep_enc]
        cases stepA r with
        | halt _ => trivial
        | det _ nx => exact ⟨nx, rfl⟩
        | exist _ r0 _ r1 => exact ⟨⟨r0, rfl⟩, ⟨r1, rfl⟩⟩
        | univ _ r0 _ r1 => exact ⟨⟨r0, rfl⟩, ⟨r1, rfl⟩⟩)
      (fun reg ⟨r, hr⟩ => by
        subst hr; rw [liftTypedStep_enc, encCmdBits_map]
        exact ⟨_, _, htidy (r, a)⟩) U
    obtain ⟨T, s1, s2, s3, s4, s5, s6, _⟩ := progToTypedTree encR stepA (encIn a) T' r₀ hr₀
    exact ⟨T, s1.trans t1, s2.trans t2, s3.trans t3, s4.trans t4,
      (s5 none).trans t5, (congrArg OrderedTree.node s6).trans t6⟩

/-! ### `ComputableInSpace` builders for `AROSMCmd` and list lookup -/

/-- `ComputableInSpace` concatenation of two bitstrings. -/
theorem budget_bitsAppend {α : Type} {encIn : α ↪ List Bool} {B : α → ℕ}
    {f g : α → List Bool} (hf : ComputableInSpace f encIn encBits B)
    (hg : ComputableInSpace g encIn encBits B) :
    ComputableInSpace (fun a => f a ++ g a) encIn encBits B := by
  have happ : ComputableInSpace (fun p : List Bool × List Bool => p.1 ++ p.2)
      (encPair encBits encBits) encBits (fun p => (encPair encBits encBits p).length) :=
    (of_inO ((ComputableInO.fst encBits encBits).append
      (ComputableInO.snd encBits encBits) (fun _ => rfl))).weaken
      (.of_le_linear 2 0 fun _ => by omega)
  exact budget_comp_linear happ (budget_prod hf hg)

/-- `ComputableInSpace` constructor for `AROSMCmd.halt`. -/
theorem budget_cmdHalt {α ρ : Type} {encIn : α ↪ List Bool} {encR : ρ ↪ List Bool} {B : α → ℕ}
    {f : α → ℕ} (hf : ComputableInSpace f encIn encNat B) :
    ComputableInSpace (fun a => (AROSMCmd.halt (f a) : AROSMCmd ρ)) encIn (encAROSMCmd encR) B := by
  have hf' : ComputableInSpace (fun a => encNat (f a)) encIn encBits B := hf.of_enc_eq fun _ => rfl
  exact (budget_bitsAppend (budget_const [false, false]) hf').of_enc_eq fun _ => rfl

/-- `ComputableInSpace` helper for `encPush`. -/
theorem budget_encPush {α : Type} {encIn : α ↪ List Bool} {B : α → ℕ}
    {fp : α → Option Bool} (hp : ComputableInSpace fp encIn (encOption encBool) B) :
    ComputableInSpace (fun a => encPush (fp a)) encIn encBits B :=
  budget_finite (encC := encBits) encPush hp

/-- `ComputableInSpace` constructor for `AROSMCmd.det`. -/
theorem budget_cmdDet {α ρ : Type} {encIn : α ↪ List Bool} {encR : ρ ↪ List Bool} {B : α → ℕ}
    {fp : α → Option Bool} {fr : α → ρ}
    (hp : ComputableInSpace fp encIn (encOption encBool) B)
    (hr : ComputableInSpace fr encIn encR B) :
    ComputableInSpace (fun a => AROSMCmd.det (fp a) (fr a)) encIn (encAROSMCmd encR) B := by
  have hfr : ComputableInSpace (fun a => frame (encR (fr a))) encIn encBits B :=
    budget_comp_linear (ComputableInSpace.frame encBits) (hr.of_enc_eq fun _ => rfl)
  exact (budget_bitsAppend (budget_bitsAppend (budget_const [false, true]) (budget_encPush hp))
    hfr).of_enc_eq fun _ => rfl

/-- `ComputableInSpace` constructor for `AROSMCmd.exist`. -/
theorem budget_cmdExist {α ρ : Type} {encIn : α ↪ List Bool} {encR : ρ ↪ List Bool} {B : α → ℕ}
    {fp0 fp1 : α → Option Bool} {fr0 fr1 : α → ρ}
    (hp0 : ComputableInSpace fp0 encIn (encOption encBool) B)
    (hr0 : ComputableInSpace fr0 encIn encR B)
    (hp1 : ComputableInSpace fp1 encIn (encOption encBool) B)
    (hr1 : ComputableInSpace fr1 encIn encR B) :
    ComputableInSpace (fun a => AROSMCmd.exist (fp0 a) (fr0 a) (fp1 a) (fr1 a))
      encIn (encAROSMCmd encR) B := by
  have hfr0 : ComputableInSpace (fun a => frame (encR (fr0 a))) encIn encBits B :=
    budget_comp_linear (ComputableInSpace.frame encBits) (hr0.of_enc_eq fun _ => rfl)
  have hfr1 : ComputableInSpace (fun a => frame (encR (fr1 a))) encIn encBits B :=
    budget_comp_linear (ComputableInSpace.frame encBits) (hr1.of_enc_eq fun _ => rfl)
  exact (budget_bitsAppend
    (budget_bitsAppend
      (budget_bitsAppend (budget_bitsAppend (budget_const [true, false]) (budget_encPush hp0)) hfr0)
      (budget_encPush hp1)) hfr1).of_enc_eq fun _ => rfl

/-- `ComputableInSpace` constructor for `AROSMCmd.univ`. -/
theorem budget_cmdUniv {α ρ : Type} {encIn : α ↪ List Bool} {encR : ρ ↪ List Bool} {B : α → ℕ}
    {fp0 fp1 : α → Option Bool} {fr0 fr1 : α → ρ}
    (hp0 : ComputableInSpace fp0 encIn (encOption encBool) B)
    (hr0 : ComputableInSpace fr0 encIn encR B)
    (hp1 : ComputableInSpace fp1 encIn (encOption encBool) B)
    (hr1 : ComputableInSpace fr1 encIn encR B) :
    ComputableInSpace (fun a => AROSMCmd.univ (fp0 a) (fr0 a) (fp1 a) (fr1 a))
      encIn (encAROSMCmd encR) B := by
  have hfr0 : ComputableInSpace (fun a => frame (encR (fr0 a))) encIn encBits B :=
    budget_comp_linear (ComputableInSpace.frame encBits) (hr0.of_enc_eq fun _ => rfl)
  have hfr1 : ComputableInSpace (fun a => frame (encR (fr1 a))) encIn encBits B :=
    budget_comp_linear (ComputableInSpace.frame encBits) (hr1.of_enc_eq fun _ => rfl)
  exact (budget_bitsAppend
    (budget_bitsAppend
      (budget_bitsAppend (budget_bitsAppend (budget_const [true, true]) (budget_encPush hp0)) hfr0)
      (budget_encPush hp1)) hfr1).of_enc_eq fun _ => rfl

/-- Any function `ℕ → β` that is constant for `n ≥ N` is `ComputableInSpace` on `encUnary`. -/
theorem computableInSpace_of_eventually_const_unary {β : Type} {encB : β ↪ List Bool}
    (f : ℕ → β) (N : ℕ) (d : β) (hd : ∀ n ≥ N, f n = d) :
    ComputableInSpace f encUnary encB (fun n => (encUnary n).length) := by
  induction N generalizing f with
  | zero =>
    exact (budget_const d).of_enc_eq fun n => by rw [hd n (Nat.zero_le n)]
  | succ N ih =>
    let f' : ℕ → β := fun n => if n = N then d else f n
    have hf' : ComputableInSpace f' encUnary encB (fun n => (encUnary n).length) :=
      ih f' fun n hn => by
        dsimp only [f']
        by_cases h : n = N
        · simp [h]
        · simp only [h, ↓reduceIte]; exact hd n (by omega)
    have hlen : ComputableInSpace (fun n : ℕ => n) encUnary encNat
        (fun n => (encUnary n).length) := by
      have h1 : ComputableInSpace (fun l : List Bool => l.length) encBits encNat
          (fun l => l.length) := of_inO ComputableInO.lengthNat
      obtain ⟨t, c, ⟨k, Q, hfin, tm, htm⟩, hout⟩ := h1
      refine ⟨fun n => t (encUnary n), c, ⟨k, Q, hfin, tm, fun n => ?_⟩, fun n => ?_⟩
      · have := htm (encUnary n); simpa [encUnary_apply] using this
      · have := hout (encUnary n); simpa [encUnary_apply] using this
    have heq : ComputableInSpace (fun n : ℕ => decide (n = N)) encUnary encBool
        (fun n => (encUnary n).length) :=
      budget_natEq hlen (budget_const N)
    exact (budget_ite heq (budget_const (f N)) hf').of_enc_eq fun n => by
      dsimp only [f']
      by_cases h : n = N <;> simp [h]

/-- `ComputableInSpace` list lookup by a binary index `encNat`. -/
theorem listGetD_inSpace {α : Type} (enc : α ↪ List Bool) (fallback : α) :
    ComputableInSpace (fun q : List α × ℕ => q.1.getD q.2 fallback)
      (encPair (encList enc) encNat) enc
      (fun q => (encPair (encList enc) encNat q).length) := by
  have hhead : ComputableInSpace (fun l : List α => l.headD fallback) (encList enc) enc
      (fun l => (encList enc l).length) :=
    of_inO (.of_linear (ListEncoding.headD fallback))
  have hl := fst (encList enc) encNat
  have hi := snd (encList enc) encNat
  have hlt := budget_natLt hi (budget_length hl)
  have hread := budget_comp_linear hhead (listDrop enc)
  refine (budget_ite hlt hread (budget_const fallback)).of_enc_eq fun q => ?_
  simp only [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop,
    decide_eq_true_eq]
  split_ifs with h
  · rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]; rfl

end

end Papers.arxiv_2208_12543
