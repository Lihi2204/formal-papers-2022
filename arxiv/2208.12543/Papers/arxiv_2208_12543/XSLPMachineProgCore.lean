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

public import Papers.arxiv_2208_12543.XSLPMachineCore
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High-Level AROSM Program Compiler (`AROSM.ofProgram`)

This module compiles any high-level alternating register program whose deterministic single-step
transition function is computed by a tidy Cslib `MultiTapeTM k Bool Q` into a concrete finite-state
`AROSM (k + 3) (ProgState Q)`.

Key exports:
* `AROSMCmd`, `encAROSMCmd`: command language (`halt`, `det`, `exist`, `univ`) with a compact
  prefix-free binary encoding.
* `ProgTree`: high-level alternating computation trees with exact `Accepting`, `stackSize`,
  `nondeterminism`, `conondeterminism`, `alternation`, and `contraction`.
* `compileAROSM`: concrete finite-state `AROSM (k + 3) (ProgState Q)` executing a tidy step TM on
  virtual input `frame reg ++ input`, storing `frame reg` on tape `1`, collecting step output on
  tape `2`, and writing the final stack index to tape `0`.
* `compileAROSM_of_progTree` and `progTree_of_compileAROSM`: exact forward and backward
  correspondence preserving acceptance, stack size, nondeterminism, conondeterminism, alternation,
  and contracted `∀` computation trees verbatim, while bounding working space linearly in the step
  TM's space, register length, and command length.
-/

namespace Papers.arxiv_2208_12543

open Turing Turing.MultiTapeTM

public section

/-! ### High-level AROSM command language and encoding -/

/-- One high-level macro-step command of an alternating register program. -/
inductive AROSMCmd (ρ : Type) where
  | halt (idx : ℕ)
  | det (push : Option Bool) (next : ρ)
  | exist (push0 : Option Bool) (next0 : ρ) (push1 : Option Bool) (next1 : ρ)
  | univ (push0 : Option Bool) (next0 : ρ) (push1 : Option Bool) (next1 : ρ)
  deriving DecidableEq, Repr

/-- Fixed 2-bit encoding of an optional stack push bit. -/
@[expose] def encPush : Option Bool → List Bool
  | none => [false, false]
  | some false => [true, false]
  | some true => [true, true]

theorem encPush_none : encPush none = [false, false] := rfl
theorem encPush_false : encPush (some false) = [true, false] := rfl
theorem encPush_true : encPush (some true) = [true, true] := rfl

theorem encPush_inj {p₁ p₂ : Option Bool} {s₁ s₂ : List Bool}
    (h : encPush p₁ ++ s₁ = encPush p₂ ++ s₂) : p₁ = p₂ ∧ s₁ = s₂ := by
  match p₁, p₂ with
  | none, none => simpa [encPush] using h
  | none, some false | none, some true | some false, none | some true, none
  | some false, some true | some true, some false => simp [encPush] at h
  | some false, some false | some true, some true => simpa [encPush] using h

private theorem frame_prefix_inj {u v s₁ s₂ : List Bool}
    (h : frame u ++ s₁ = frame v ++ s₂) : u = v ∧ s₁ = s₂ := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simpa [frame] using h
    | cons b bs => simp [frame] at h
  | cons a as ih =>
    cases v with
    | nil => simp [frame] at h
    | cons b bs =>
      simp only [frame, List.flatMap_cons, List.append_assoc, List.cons_append,
        List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h.2
      obtain ⟨rfl, hs⟩ := ih (by simpa [frame] using hrest)
      exact ⟨rfl, hs⟩

/-- Binary encoding of `AROSMCmd ρ` designed for direct single-pass TM parsing:
* `halt idx`  ↦ `[false, false] ++ encNat idx`
* `det p r`   ↦ `[false, true] ++ encPush p ++ frame (encR r)`
* `exist ...` ↦ `[true, false] ++ encPush p0 ++ frame (encR r0) ++ encPush p1 ++ frame (encR r1)`
* `univ ...`  ↦ `[true, true] ++ encPush p0 ++ frame (encR r0) ++ encPush p1 ++ frame (encR r1)` -/
@[expose] def encCmdBits {ρ : Type} (encR : ρ ↪ List Bool) : AROSMCmd ρ → List Bool
  | .halt idx => [false, false] ++ encNat idx
  | .det p r => [false, true] ++ encPush p ++ frame (encR r)
  | .exist p0 r0 p1 r1 =>
      [true, false] ++ encPush p0 ++ frame (encR r0) ++ encPush p1 ++ frame (encR r1)
  | .univ p0 r0 p1 r1 =>
      [true, true] ++ encPush p0 ++ frame (encR r0) ++ encPush p1 ++ frame (encR r1)

theorem encCmdBits_halt {ρ : Type} (encR : ρ ↪ List Bool) (idx : ℕ) :
    encCmdBits encR (.halt idx) = [false, false] ++ encNat idx := rfl
theorem encCmdBits_det {ρ : Type} (encR : ρ ↪ List Bool) (p : Option Bool) (r : ρ) :
    encCmdBits encR (.det p r) = [false, true] ++ encPush p ++ frame (encR r) := rfl
theorem encCmdBits_exist {ρ : Type} (encR : ρ ↪ List Bool)
    (p0 : Option Bool) (r0 : ρ) (p1 : Option Bool) (r1 : ρ) :
    encCmdBits encR (.exist p0 r0 p1 r1) =
      [true, false] ++ encPush p0 ++ frame (encR r0) ++ encPush p1 ++ frame (encR r1) := rfl
theorem encCmdBits_univ {ρ : Type} (encR : ρ ↪ List Bool)
    (p0 : Option Bool) (r0 : ρ) (p1 : Option Bool) (r1 : ρ) :
    encCmdBits encR (.univ p0 r0 p1 r1) =
      [true, true] ++ encPush p0 ++ frame (encR r0) ++ encPush p1 ++ frame (encR r1) := rfl

theorem encCmdBits_length_ge_two {ρ : Type} (encR : ρ ↪ List Bool) (c : AROSMCmd ρ) :
    2 ≤ (encCmdBits encR c).length := by
  cases c <;> simp [encCmdBits]

/-- Injective encoding of `AROSMCmd ρ`. -/
@[expose] def encAROSMCmd {ρ : Type} (encR : ρ ↪ List Bool) : AROSMCmd ρ ↪ List Bool where
  toFun := encCmdBits encR
  inj' c₁ c₂ h := by
    cases c₁ <;> cases c₂ <;> simp only [encCmdBits, List.cons_append, List.nil_append,
      List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false,
      true_and] at h
    · exact congrArg AROSMCmd.halt (encNat.injective h)
    · obtain ⟨rfl, h1⟩ := encPush_inj h
      obtain ⟨hr, _⟩ := frame_prefix_inj (s₁ := []) (s₂ := []) (by simpa using h1)
      exact congrArg _ (encR.injective hr)
    · simp only [List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := encPush_inj h
      obtain ⟨hr0, h2⟩ := frame_prefix_inj h1
      obtain ⟨rfl, h3⟩ := encPush_inj h2
      obtain ⟨hr1, _⟩ := frame_prefix_inj (s₁ := []) (s₂ := []) (by simpa using h3)
      rw [encR.injective hr0, encR.injective hr1]
    · simp only [List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := encPush_inj h
      obtain ⟨hr0, h2⟩ := frame_prefix_inj h1
      obtain ⟨rfl, h3⟩ := encPush_inj h2
      obtain ⟨hr1, _⟩ := frame_prefix_inj (s₁ := []) (s₂ := []) (by simpa using h3)
      rw [encR.injective hr0, encR.injective hr1]

/-! ### High-level alternating program trees -/

/-- A high-level `∀` computation tree for a register-step function
`step : List Bool × List Bool → AROSMCmd (List Bool)` on `input`, starting from register `reg`
and stack `stk`. -/
inductive ProgTree (step : List Bool × List Bool → AROSMCmd (List Bool)) (input : List Bool) :
    List Bool → List Bool → Type where
  | halt {reg stk : List Bool} {idx : ℕ} (h : step (reg, input) = .halt idx) :
      ProgTree step input reg stk
  | det {reg stk : List Bool} {p : Option Bool} {next : List Bool}
      (h : step (reg, input) = .det p next)
      (child : ProgTree step input next (stk ++ p.toList)) :
      ProgTree step input reg stk
  | exist {reg stk : List Bool} {p0 p1 : Option Bool} {r0 r1 : List Bool}
      (h : step (reg, input) = .exist p0 r0 p1 r1) (b : Bool)
      (child : ProgTree step input (if b then r1 else r0)
        (stk ++ (if b then p1 else p0).toList)) :
      ProgTree step input reg stk
  | univ {reg stk : List Bool} {p0 p1 : Option Bool} {r0 r1 : List Bool}
      (h : step (reg, input) = .univ p0 r0 p1 r1)
      (left : ProgTree step input r0 (stk ++ p0.toList))
      (right : ProgTree step input r1 (stk ++ p1.toList)) :
      ProgTree step input reg stk

namespace ProgTree

variable {step : List Bool × List Bool → AROSMCmd (List Bool)} {input : List Bool}

/-- Acceptance of a `ProgTree`: every `halt idx` leaf reads `true` at index `idx` of its stack. -/
@[expose] def Accepting : ∀ {reg stk}, ProgTree step input reg stk → Prop
  | _, stk, .halt (idx := idx) _ => stk.getD idx false = true
  | _, _, .det _ ch => ch.Accepting
  | _, _, .exist _ _ ch => ch.Accepting
  | _, _, .univ _ l r => l.Accepting ∧ r.Accepting

/-- Predicate holding of every register visited in `T`. -/
@[expose] def AllRegs (P : List Bool → Prop) : ∀ {reg stk}, ProgTree step input reg stk → Prop
  | reg, _, .halt _ => P reg
  | reg, _, .det _ ch => P reg ∧ ch.AllRegs P
  | reg, _, .exist _ _ ch => P reg ∧ ch.AllRegs P
  | reg, _, .univ _ l r => P reg ∧ l.AllRegs P ∧ r.AllRegs P

/-- Maximum stack size along `T`. -/
@[expose] def stackSize : ∀ {reg stk}, ProgTree step input reg stk → ℕ
  | _, stk, .halt _ => stk.length
  | _, stk, .det _ ch => max stk.length ch.stackSize
  | _, stk, .exist _ _ ch => max stk.length ch.stackSize
  | _, stk, .univ _ l r => max stk.length (max l.stackSize r.stackSize)

theorem stackSize_halt {reg stk : List Bool} {idx : ℕ} (h : step (reg, input) = .halt idx) :
    (ProgTree.halt (stk := stk) h).stackSize = stk.length := rfl
theorem stackSize_det {reg stk : List Bool} {p : Option Bool} {next : List Bool}
    (h : step (reg, input) = .det p next) (ch : ProgTree step input next (stk ++ p.toList)) :
    (ProgTree.det h ch).stackSize = max stk.length ch.stackSize := rfl
theorem stackSize_exist {reg stk : List Bool} {p0 p1 : Option Bool} {r0 r1 : List Bool}
    (h : step (reg, input) = .exist p0 r0 p1 r1) (b : Bool)
    (ch : ProgTree step input (if b then r1 else r0) (stk ++ (if b then p1 else p0).toList)) :
    (ProgTree.exist h b ch).stackSize = max stk.length ch.stackSize := rfl
theorem stackSize_univ {reg stk : List Bool} {p0 p1 : Option Bool} {r0 r1 : List Bool}
    (h : step (reg, input) = .univ p0 r0 p1 r1)
    (l : ProgTree step input r0 (stk ++ p0.toList))
    (r : ProgTree step input r1 (stk ++ p1.toList)) :
    (ProgTree.univ h l r).stackSize = max stk.length (max l.stackSize r.stackSize) := rfl

/-- Nondeterminism (max existential steps on any branch) of `T`. -/
@[expose] def nondeterminism : ∀ {reg stk}, ProgTree step input reg stk → ℕ
  | _, _, .halt _ => 0
  | _, _, .det _ ch => ch.nondeterminism
  | _, _, .exist _ _ ch => 1 + ch.nondeterminism
  | _, _, .univ _ l r => max l.nondeterminism r.nondeterminism

theorem nondeterminism_halt {reg stk : List Bool} {idx : ℕ} (h : step (reg, input) = .halt idx) :
    (ProgTree.halt (stk := stk) h).nondeterminism = 0 := rfl
theorem nondeterminism_det {reg stk : List Bool} {p : Option Bool} {next : List Bool}
    (h : step (reg, input) = .det p next) (ch : ProgTree step input next (stk ++ p.toList)) :
    (ProgTree.det h ch).nondeterminism = ch.nondeterminism := rfl
theorem nondeterminism_exist {reg stk : List Bool} {p0 p1 : Option Bool} {r0 r1 : List Bool}
    (h : step (reg, input) = .exist p0 r0 p1 r1) (b : Bool)
    (ch : ProgTree step input (if b then r1 else r0) (stk ++ (if b then p1 else p0).toList)) :
    (ProgTree.exist h b ch).nondeterminism = 1 + ch.nondeterminism := rfl
theorem nondeterminism_univ {reg stk : List Bool} {p0 p1 : Option Bool} {r0 r1 : List Bool}
    (h : step (reg, input) = .univ p0 r0 p1 r1)
    (l : ProgTree step input r0 (stk ++ p0.toList))
    (r : ProgTree step input r1 (stk ++ p1.toList)) :
    (ProgTree.univ h l r).nondeterminism = max l.nondeterminism r.nondeterminism := rfl

/-- Conondeterminism (max universal steps on any branch) of `T`. -/
@[expose] def conondeterminism : ∀ {reg stk}, ProgTree step input reg stk → ℕ
  | _, _, .halt _ => 0
  | _, _, .det _ ch => ch.conondeterminism
  | _, _, .exist _ _ ch => ch.conondeterminism
  | _, _, .univ _ l r => 1 + max l.conondeterminism r.conondeterminism

theorem conondeterminism_halt {reg stk : List Bool} {idx : ℕ} (h : step (reg, input) = .halt idx) :
    (ProgTree.halt (stk := stk) h).conondeterminism = 0 := rfl
theorem conondeterminism_det {reg stk : List Bool} {p : Option Bool} {next : List Bool}
    (h : step (reg, input) = .det p next) (ch : ProgTree step input next (stk ++ p.toList)) :
    (ProgTree.det h ch).conondeterminism = ch.conondeterminism := rfl
theorem conondeterminism_exist {reg stk : List Bool} {p0 p1 : Option Bool} {r0 r1 : List Bool}
    (h : step (reg, input) = .exist p0 r0 p1 r1) (b : Bool)
    (ch : ProgTree step input (if b then r1 else r0) (stk ++ (if b then p1 else p0).toList)) :
    (ProgTree.exist h b ch).conondeterminism = ch.conondeterminism := rfl
theorem conondeterminism_univ {reg stk : List Bool} {p0 p1 : Option Bool} {r0 r1 : List Bool}
    (h : step (reg, input) = .univ p0 r0 p1 r1)
    (l : ProgTree step input r0 (stk ++ p0.toList))
    (r : ProgTree step input r1 (stk ++ p1.toList)) :
    (ProgTree.univ h l r).conondeterminism =
      1 + max l.conondeterminism r.conondeterminism := rfl

/-- Auxiliary alternation counter on `ProgTree`. -/
@[expose] def alternationAux :
    Option Bool → ∀ {reg stk}, ProgTree step input reg stk → ℕ
  | _, _, _, .halt _ => 0
  | cur, _, _, .det _ ch => alternationAux cur ch
  | cur, _, _, .exist _ _ ch =>
      (if cur = some false then 0 else 1) + alternationAux (some false) ch
  | cur, _, _, .univ _ l r =>
      (if cur = some true then 0 else 1) +
        max (alternationAux (some true) l) (alternationAux (some true) r)

theorem alternationAux_halt (cur : Option Bool) {reg stk : List Bool} {idx : ℕ}
    (h : step (reg, input) = .halt idx) :
    alternationAux cur (ProgTree.halt (stk := stk) h) = 0 := rfl
theorem alternationAux_det (cur : Option Bool) {reg stk : List Bool} {p : Option Bool}
    {next : List Bool} (h : step (reg, input) = .det p next)
    (ch : ProgTree step input next (stk ++ p.toList)) :
    alternationAux cur (ProgTree.det h ch) = alternationAux cur ch := rfl
theorem alternationAux_exist (cur : Option Bool) {reg stk : List Bool} {p0 p1 : Option Bool}
    {r0 r1 : List Bool} (h : step (reg, input) = .exist p0 r0 p1 r1) (b : Bool)
    (ch : ProgTree step input (if b then r1 else r0) (stk ++ (if b then p1 else p0).toList)) :
    alternationAux cur (ProgTree.exist h b ch) =
      (if cur = some false then 0 else 1) + alternationAux (some false) ch := rfl
theorem alternationAux_univ (cur : Option Bool) {reg stk : List Bool} {p0 p1 : Option Bool}
    {r0 r1 : List Bool} (h : step (reg, input) = .univ p0 r0 p1 r1)
    (l : ProgTree step input r0 (stk ++ p0.toList))
    (r : ProgTree step input r1 (stk ++ p1.toList)) :
    alternationAux cur (ProgTree.univ h l r) =
      (if cur = some true then 0 else 1) +
        max (alternationAux (some true) l) (alternationAux (some true) r) := rfl

/-- Alternation of `T`. -/
@[expose] def alternation {reg stk} (T : ProgTree step input reg stk) : ℕ :=
  alternationAux none T

mutual
/-- Collect contracted subtrees across a maximal universal block in a `ProgTree`. -/
@[expose] def collectFromUnivBlock : ∀ {reg stk}, ProgTree step input reg stk → List OrderedTree
  | _, _, .halt _ => [OrderedTree.node []]
  | _, _, .det _ ch => collectFromUnivBlock ch
  | _, _, .exist _ _ ch => [collectFromExistBlock ch]
  | _, _, .univ _ l r => collectFromUnivBlock l ++ collectFromUnivBlock r

/-- Contract an existential block in a `ProgTree` into a single `OrderedTree`. -/
@[expose] def collectFromExistBlock : ∀ {reg stk}, ProgTree step input reg stk → OrderedTree
  | _, _, .halt _ => OrderedTree.node []
  | _, _, .det _ ch => collectFromExistBlock ch
  | _, _, .exist _ _ ch => collectFromExistBlock ch
  | _, _, .univ _ l r => OrderedTree.node (collectFromUnivBlock l ++ collectFromUnivBlock r)
end

theorem collectFromUnivBlock_halt {reg stk : List Bool} {idx : ℕ}
    (h : step (reg, input) = .halt idx) :
    (ProgTree.halt (stk := stk) h).collectFromUnivBlock = [OrderedTree.node []] := rfl
theorem collectFromUnivBlock_det {reg stk : List Bool} {p : Option Bool} {next : List Bool}
    (h : step (reg, input) = .det p next) (ch : ProgTree step input next (stk ++ p.toList)) :
    (ProgTree.det h ch).collectFromUnivBlock = ch.collectFromUnivBlock := rfl
theorem collectFromUnivBlock_exist {reg stk : List Bool} {p0 p1 : Option Bool}
    {r0 r1 : List Bool} (h : step (reg, input) = .exist p0 r0 p1 r1) (b : Bool)
    (ch : ProgTree step input (if b then r1 else r0) (stk ++ (if b then p1 else p0).toList)) :
    (ProgTree.exist h b ch).collectFromUnivBlock = [ch.collectFromExistBlock] := rfl
theorem collectFromUnivBlock_univ {reg stk : List Bool} {p0 p1 : Option Bool}
    {r0 r1 : List Bool} (h : step (reg, input) = .univ p0 r0 p1 r1)
    (l : ProgTree step input r0 (stk ++ p0.toList))
    (r : ProgTree step input r1 (stk ++ p1.toList)) :
    (ProgTree.univ h l r).collectFromUnivBlock =
      l.collectFromUnivBlock ++ r.collectFromUnivBlock := rfl

theorem collectFromExistBlock_halt {reg stk : List Bool} {idx : ℕ}
    (h : step (reg, input) = .halt idx) :
    (ProgTree.halt (stk := stk) h).collectFromExistBlock = OrderedTree.node [] := rfl
theorem collectFromExistBlock_det {reg stk : List Bool} {p : Option Bool} {next : List Bool}
    (h : step (reg, input) = .det p next) (ch : ProgTree step input next (stk ++ p.toList)) :
    (ProgTree.det h ch).collectFromExistBlock = ch.collectFromExistBlock := rfl
theorem collectFromExistBlock_exist {reg stk : List Bool} {p0 p1 : Option Bool}
    {r0 r1 : List Bool} (h : step (reg, input) = .exist p0 r0 p1 r1) (b : Bool)
    (ch : ProgTree step input (if b then r1 else r0) (stk ++ (if b then p1 else p0).toList)) :
    (ProgTree.exist h b ch).collectFromExistBlock = ch.collectFromExistBlock := rfl
theorem collectFromExistBlock_univ {reg stk : List Bool} {p0 p1 : Option Bool}
    {r0 r1 : List Bool} (h : step (reg, input) = .univ p0 r0 p1 r1)
    (l : ProgTree step input r0 (stk ++ p0.toList))
    (r : ProgTree step input r1 (stk ++ p1.toList)) :
    (ProgTree.univ h l r).collectFromExistBlock =
      OrderedTree.node (l.collectFromUnivBlock ++ r.collectFromUnivBlock) := rfl

/-- Contracted `∀` computation tree of `T`. -/
@[expose] def contraction {reg stk} (T : ProgTree step input reg stk) : OrderedTree :=
  OrderedTree.node (collectFromUnivBlock T)

end ProgTree

/-! ### Deterministic zero-push step chains (`DetSteps`) -/

/-- A finite sequence of deterministic, stack-preserving transitions in an AROSM `M` whose head
excursions stay within `S`. -/
inductive DetSteps {k : ℕ} {State : Type} (M : AROSM k State) (input : List Bool) (S : ℕ) :
    M.Config input → M.Config input → Type where
  | refl {c : M.Config input} (hsp : AROSM.cfgSpace c ≤ S) : DetSteps M input S c c
  | step {c c' : M.Config input} {q : State}
      (hq : c.state = some q) (hk : M.kind q = .det)
      (hsp : AROSM.cfgSpace c ≤ S)
      (hpush : (M.trDet q c.inputSymbol c.workTapeSymbols).output = none)
      (rest : DetSteps M input S (M.stepDet q c) c') :
      DetSteps M input S c c'

namespace DetSteps

variable {k : ℕ} {State : Type} {M : AROSM k State} {input : List Bool}

/-- Concatenate two deterministic zero-push step chains. -/
@[expose] def trans {S : ℕ} {c₁ c₂ c₃ : M.Config input}
    (d₁ : DetSteps M input S c₁ c₂) (d₂ : DetSteps M input S c₂ c₃) :
    DetSteps M input S c₁ c₃ :=
  match d₁ with
  | .refl _ => d₂
  | .step hq hk hsp hpush rest => .step hq hk hsp hpush (rest.trans d₂)

/-- Monotonicity of `DetSteps` with respect to the workspace bound `S`. -/
@[expose] def mono {S S' : ℕ} (hS : S ≤ S') {c₁ c₂ : M.Config input}
    (d : DetSteps M input S c₁ c₂) : DetSteps M input S' c₁ c₂ :=
  match d with
  | .refl hsp => .refl (hsp.trans hS)
  | .step hq hk hsp hpush rest => .step hq hk (hsp.trans hS) hpush (rest.mono hS)

theorem output_eq {S : ℕ} {c₁ c₂ : M.Config input} (d : DetSteps M input S c₁ c₂) :
    c₂.output = c₁.output := by
  induction d with
  | refl _ => rfl
  | step _ _ _ hpush _ ih =>
    rw [ih]
    simp [AROSM.stepDet_eq,
      Action.apply_output, hpush]

/-- Prepend a deterministic zero-push chain to a `ForallCompTree`. -/
@[expose] def prependTree {S : ℕ} {c₁ c₂ : M.Config input}
    (d : DetSteps M input S c₁ c₂) (T : ForallCompTree M input c₂) :
    ForallCompTree M input c₁ :=
  match d with
  | .refl _ => T
  | .step hq hk _ _ rest => .det hq hk (rest.prependTree T)

theorem prependTree_props {S : ℕ} {c₁ c₂ : M.Config input}
    (d : DetSteps M input S c₁ c₂) (T : ForallCompTree M input c₂) :
    ((d.prependTree T).Accepting ↔ T.Accepting) ∧
    (d.prependTree T).workingSpace ≤ max S T.workingSpace ∧
    (d.prependTree T).stackSize = T.stackSize ∧
    (d.prependTree T).nondeterminism = T.nondeterminism ∧
    (d.prependTree T).conondeterminism = T.conondeterminism ∧
    (∀ cur, ForallCompTree.alternationAux cur (d.prependTree T) =
      ForallCompTree.alternationAux cur T) ∧
    (d.prependTree T).collectFromUnivBlock = T.collectFromUnivBlock ∧
    (d.prependTree T).collectFromExistBlock = T.collectFromExistBlock := by
  induction d with
  | refl _ =>
    exact ⟨Iff.rfl, le_max_right _ _, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
  | @step c c' q hq hk hsp hpush rest ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih T
    have hout : (M.stepDet q c).output = c.output := by
      simp [AROSM.stepDet_eq,
        Action.apply_output, hpush]
    have hstk : c.output.length ≤ T.stackSize := by
      have heq := rest.output_eq
      rw [hout] at heq
      have hge : ∀ {x : M.Config input} (U : ForallCompTree M input x),
          x.output.length ≤ U.stackSize := by
        intro x U; cases U <;> simp [ForallCompTree.stackSize_leaf, ForallCompTree.stackSize_det,
          ForallCompTree.stackSize_exist, ForallCompTree.stackSize_univ]
      rw [← heq]; exact hge T
    refine ⟨h1, ?_, ?_, h4, h5, h6, h7, h8⟩
    · simp only [prependTree, ForallCompTree.workingSpace_det]
      exact max_le (hsp.trans (le_max_left _ _)) h2
    · simp only [prependTree, ForallCompTree.stackSize_det,
      h3]
      exact Nat.max_eq_right hstk

/-- Peel a deterministic zero-push chain off the top of any `ForallCompTree`. -/
@[expose] def peelTree {S : ℕ} {c₁ c₂ : M.Config input}
    (d : DetSteps M input S c₁ c₂) (T : ForallCompTree M input c₁) :
    ForallCompTree M input c₂ :=
  match d with
  | .refl _ => T
  | .step hq hk _ _ rest =>
    match T with
    | .leaf hfinal => absurd (hq.symm.trans hfinal) (Option.some_ne_none _)
    | .det hq' _ ch =>
      have heq : _ = _ := Option.some.inj (hq'.symm.trans hq)
      rest.peelTree (heq ▸ ch)
    | .exist hq' hk' _ _ =>
      have heq : _ = _ := Option.some.inj (hq'.symm.trans hq)
      absurd ((heq ▸ hk').symm.trans hk) (by decide)
    | .univ hq' hk' _ _ =>
      have heq : _ = _ := Option.some.inj (hq'.symm.trans hq)
      absurd ((heq ▸ hk').symm.trans hk) (by decide)

theorem peelTree_props {S : ℕ} {c₁ c₂ : M.Config input}
    (d : DetSteps M input S c₁ c₂) (T : ForallCompTree M input c₁) :
    ((d.peelTree T).Accepting ↔ T.Accepting) ∧
    (d.peelTree T).stackSize = T.stackSize ∧
    (d.peelTree T).nondeterminism = T.nondeterminism ∧
    (d.peelTree T).conondeterminism = T.conondeterminism ∧
    (∀ cur, ForallCompTree.alternationAux cur (d.peelTree T) =
      ForallCompTree.alternationAux cur T) ∧
    (d.peelTree T).collectFromUnivBlock = T.collectFromUnivBlock ∧
    (d.peelTree T).collectFromExistBlock = T.collectFromExistBlock := by
  induction d with
  | refl _ =>
    exact ⟨Iff.rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
  | @step c c' q hq hk hsp hpush rest ih =>
    cases T with
    | leaf hfinal => exact absurd (hq.symm.trans hfinal) (Option.some_ne_none _)
    | @det _ q' hq' _ ch =>
      have hqq : q' = q := Option.some.inj (hq'.symm.trans hq)
      subst hqq
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih ch
      have hout : (M.stepDet q' c).output = c.output := by
        simp [AROSM.stepDet_eq,
          Action.apply_output, hpush]
      have hge : ∀ {x : M.Config input} (U : ForallCompTree M input x),
          x.output.length ≤ U.stackSize := by
        intro x U; cases U <;> simp [ForallCompTree.stackSize_leaf, ForallCompTree.stackSize_det,
          ForallCompTree.stackSize_exist, ForallCompTree.stackSize_univ]
      have hstk : c.output.length ≤ ch.stackSize := by rw [← hout]; exact hge ch
      refine ⟨h1, ?_, h3, h4, h5, h6, h7⟩
      simp only [peelTree, ForallCompTree.stackSize_det,
        h2]
      exact (Nat.max_eq_right hstk).symm
    | @exist _ q' hq' hk' _ _ =>
      have hqq : q' = q := Option.some.inj (hq'.symm.trans hq)
      subst hqq; exact absurd (hk'.symm.trans hk) (by decide)
    | @univ _ q' hq' hk' _ _ =>
      have hqq : q' = q := Option.some.inj (hq'.symm.trans hq)
      subst hqq; exact absurd (hk'.symm.trans hk) (by decide)

end DetSteps

/-! ### Shifted word tapes (`tapeAt`) -/

/-- A tape containing `w` at cells `off, off + 1, ..., off + w.length - 1` and `none` elsewhere. -/
@[expose] def tapeAt (off : ℤ) (w : List Bool) (z : ℤ) : Option Bool :=
  if h : off ≤ z ∧ z < off + (w.length : ℤ) then
    some (w[(z - off).toNat]'(by omega))
  else none

theorem tapeAt_nil (off : ℤ) : tapeAt off [] = fun _ => none := by
  funext z; simp [tapeAt]

theorem tapeAt_zero (w : List Bool) : tapeAt 0 w = Turing.tapeOfList w := by
  funext z
  unfold tapeAt Turing.tapeOfList
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast]
    by_cases h : n < w.length
    · have hc : (0 : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) < (0 : ℤ) + (w.length : ℤ) := by omega
      simp only [hc, and_self, ↓reduceDIte, sub_zero, List.getElem?_eq_getElem h]
      rfl
    · have hc : ¬ ((0 : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) < (0 : ℤ) + (w.length : ℤ)) := by omega
      simp only [hc, ↓reduceDIte, List.getElem?_eq_none (Nat.le_of_not_lt h)]
  | negSucc a =>
    have hc : ¬ ((0 : ℤ) ≤ Int.negSucc a ∧ Int.negSucc a < (0 : ℤ) + (w.length : ℤ)) := by omega
    simp only [hc, ↓reduceDIte]

theorem tapeAt_get (off : ℤ) (w : List Bool) {i : ℕ} (hi : i < w.length) :
    tapeAt off w (off + i) = some w[i] := by
  unfold tapeAt
  have hcond : off ≤ off + (i : ℤ) ∧ off + (i : ℤ) < off + (w.length : ℤ) := by omega
  simp only [hcond, and_self, ↓reduceDIte]
  congr 2; omega

theorem tapeAt_before (off : ℤ) (w : List Bool) :
    tapeAt off w (off - 1) = none := by
  unfold tapeAt
  simp

theorem tapeAt_after (off : ℤ) (w : List Bool) :
    tapeAt off w (off + w.length) = none := by
  unfold tapeAt
  simp

theorem tapeAt_update_append (off : ℤ) (w : List Bool) (b : Bool) :
    Function.update (tapeAt off w) (off + w.length) (some b) = tapeAt off (w ++ [b]) := by
  funext z
  by_cases hz : z = off + w.length
  · subst hz
    rw [Function.update_self]
    unfold tapeAt
    have hcond : off ≤ off + (w.length : ℤ) ∧
        off + (w.length : ℤ) < off + ((w ++ [b]).length : ℤ) := by
      simp only [List.length_append, List.length_singleton]; omega
    simp only [hcond, and_self, ↓reduceDIte]
    simp
  · rw [Function.update_of_ne hz]
    unfold tapeAt
    by_cases h1 : off ≤ z ∧ z < off + (w.length : ℤ)
    · have h2 : off ≤ z ∧ z < off + ((w ++ [b]).length : ℤ) := by
        simp only [List.length_append, List.length_singleton]; omega
      simp only [h1, h2, and_self, ↓reduceDIte]
      have hlt : (z - off).toNat < w.length := by omega
      rw [List.getElem_append_left hlt]
    · have h2 : ¬ (off ≤ z ∧ z < off + ((w ++ [b]).length : ℤ)) := by
        simp only [List.length_append, List.length_singleton]; omega
      simp only [h1, h2, ↓reduceDIte]

theorem tapeAt_update_dropLast (off : ℤ) (w : List Bool) (b : Bool) :
    Function.update (tapeAt off (w ++ [b])) (off + w.length) none = tapeAt off w := by
  rw [← tapeAt_update_append off w b, Function.update_idem]
  funext z
  by_cases hz : z = off + w.length
  · subst hz; rw [Function.update_self, tapeAt_after]
  · rw [Function.update_of_ne hz]

/-! ### Compiled AROSM machine (`compileAROSM`) -/

/-- Control states of `compileAROSM tm`. -/
inductive ProgState (Q : Type) where
  | boot
  | bootWrite
  | simLeft (q : Q)
  | simPre (q : Q)
  | simChkL (oq : Option Q)
  | simChkR (oq : Option Q)
  | simReal (q : Q)
  | simChkRL (oq : Option Q)
  | rewOutStart
  | rewOut
  | clrRegGoR
  | clrRegGoL
  | readTag0
  | readTag1 (b0 : Bool)
  | copyIdx
  | branchExist
  | branchUniv
  | skipPush0
  | skipPush1
  | skipFrameTag
  | skipFrameBit
  | readPush0
  | readPush1 (b0 : Bool)
  | copyFrameTag
  | copyFrameBit
  | clrOutGoR
  | clrOutGoL
  | rewRegStart
  | rewReg
  deriving DecidableEq

instance instFiniteProgState (Q : Type) [Finite Q] : Finite (ProgState Q) := by
  let f : Option Q × Fin 26 → ProgState Q := fun ⟨oq, i⟩ =>
    match oq, i.1 with
    | some q, 0 => .simLeft q
    | some q, 1 => .simPre q
    | some q, 2 => .simReal q
    | _, 3 => .simChkL oq
    | _, 4 => .simChkR oq
    | _, 5 => .simChkRL oq
    | _, 6 => .boot
    | _, 7 => .bootWrite
    | _, 8 => .rewOutStart
    | _, 9 => .rewOut
    | _, 10 => .clrRegGoR
    | _, 11 => .clrRegGoL
    | _, 12 => .readTag0
    | _, 13 => .readTag1 false
    | _, 14 => .readTag1 true
    | _, 15 => .copyIdx
    | _, 16 => .branchExist
    | _, 17 => .branchUniv
    | _, 18 => .skipPush0
    | _, 19 => .skipPush1
    | _, 20 => .skipFrameTag
    | _, 21 => .skipFrameBit
    | _, 22 => .readPush0
    | _, 23 => .readPush1 false
    | _, 24 => .readPush1 true
    | _, _ => .copyFrameTag
  let g : Fin 6 ⊕ (Option Q × Fin 26) → ProgState Q
    | .inl ⟨0, _⟩ => .copyFrameBit
    | .inl ⟨1, _⟩ => .clrOutGoR
    | .inl ⟨2, _⟩ => .clrOutGoL
    | .inl ⟨3, _⟩ => .rewRegStart
    | .inl ⟨4, _⟩ => .rewReg
    | .inl ⟨_, _⟩ => .boot
    | .inr p => f p
  refine Finite.of_surjective g fun s => ?_
  cases s with
  | boot => exact ⟨.inr (none, ⟨6, by omega⟩), rfl⟩
  | bootWrite => exact ⟨.inr (none, ⟨7, by omega⟩), rfl⟩
  | simLeft q => exact ⟨.inr (some q, ⟨0, by omega⟩), rfl⟩
  | simPre q => exact ⟨.inr (some q, ⟨1, by omega⟩), rfl⟩
  | simChkL oq =>
    cases oq with
    | none => exact ⟨.inr (none, ⟨3, by omega⟩), rfl⟩
    | some q => exact ⟨.inr (some q, ⟨3, by omega⟩), rfl⟩
  | simChkR oq =>
    cases oq with
    | none => exact ⟨.inr (none, ⟨4, by omega⟩), rfl⟩
    | some q => exact ⟨.inr (some q, ⟨4, by omega⟩), rfl⟩
  | simReal q => exact ⟨.inr (some q, ⟨2, by omega⟩), rfl⟩
  | simChkRL oq =>
    cases oq with
    | none => exact ⟨.inr (none, ⟨5, by omega⟩), rfl⟩
    | some q => exact ⟨.inr (some q, ⟨5, by omega⟩), rfl⟩
  | rewOutStart => exact ⟨.inr (none, ⟨8, by omega⟩), rfl⟩
  | rewOut => exact ⟨.inr (none, ⟨9, by omega⟩), rfl⟩
  | clrRegGoR => exact ⟨.inr (none, ⟨10, by omega⟩), rfl⟩
  | clrRegGoL => exact ⟨.inr (none, ⟨11, by omega⟩), rfl⟩
  | readTag0 => exact ⟨.inr (none, ⟨12, by omega⟩), rfl⟩
  | readTag1 b =>
    cases b
    · exact ⟨.inr (none, ⟨13, by omega⟩), rfl⟩
    · exact ⟨.inr (none, ⟨14, by omega⟩), rfl⟩
  | copyIdx => exact ⟨.inr (none, ⟨15, by omega⟩), rfl⟩
  | branchExist => exact ⟨.inr (none, ⟨16, by omega⟩), rfl⟩
  | branchUniv => exact ⟨.inr (none, ⟨17, by omega⟩), rfl⟩
  | skipPush0 => exact ⟨.inr (none, ⟨18, by omega⟩), rfl⟩
  | skipPush1 => exact ⟨.inr (none, ⟨19, by omega⟩), rfl⟩
  | skipFrameTag => exact ⟨.inr (none, ⟨20, by omega⟩), rfl⟩
  | skipFrameBit => exact ⟨.inr (none, ⟨21, by omega⟩), rfl⟩
  | readPush0 => exact ⟨.inr (none, ⟨22, by omega⟩), rfl⟩
  | readPush1 b =>
    cases b
    · exact ⟨.inr (none, ⟨23, by omega⟩), rfl⟩
    · exact ⟨.inr (none, ⟨24, by omega⟩), rfl⟩
  | copyFrameTag => exact ⟨.inr (none, ⟨25, by omega⟩), rfl⟩
  | copyFrameBit => exact ⟨.inl ⟨0, by omega⟩, rfl⟩
  | clrOutGoR => exact ⟨.inl ⟨1, by omega⟩, rfl⟩
  | clrOutGoL => exact ⟨.inl ⟨2, by omega⟩, rfl⟩
  | rewRegStart => exact ⟨.inl ⟨3, by omega⟩, rfl⟩
  | rewReg => exact ⟨.inl ⟨4, by omega⟩, rfl⟩

/-- Helper building an `Action (k + 3) Bool (ProgState Q)` with explicit tape `0, 1, 2` actions
and idle work tapes `3 .. k + 2`. -/
@[expose] def mkAct {k : ℕ} {Q : Type} (inpM : SignType)
    (a0 a1 a2 : Option (Option Bool) × SignType)
    (out : Option Bool) (st : Option (ProgState Q)) : Action (k + 3) Bool (ProgState Q) where
  inputTape := inpM
  workTapes i :=
    match i.1 with
    | 0 => a0
    | 1 => a1
    | 2 => a2
    | _ => (none, 0)
  output := out
  state := st

theorem mkAct_inputTape {k : ℕ} {Q : Type} (inpM : SignType)
    (a0 a1 a2 : Option (Option Bool) × SignType) (out : Option Bool) (st : Option (ProgState Q)) :
    (mkAct (k := k) inpM a0 a1 a2 out st).inputTape = inpM := rfl
theorem mkAct_workTapes {k : ℕ} {Q : Type} (inpM : SignType)
    (a0 a1 a2 : Option (Option Bool) × SignType) (out : Option Bool) (st : Option (ProgState Q))
    (i : Fin (k + 3)) :
    (mkAct (k := k) inpM a0 a1 a2 out st).workTapes i =
      (match i.1 with | 0 => a0 | 1 => a1 | 2 => a2 | _ => (none, 0)) := rfl
theorem mkAct_output {k : ℕ} {Q : Type} (inpM : SignType)
    (a0 a1 a2 : Option (Option Bool) × SignType) (out : Option Bool) (st : Option (ProgState Q)) :
    (mkAct (k := k) inpM a0 a1 a2 out st).output = out := rfl
theorem mkAct_state {k : ℕ} {Q : Type} (inpM : SignType)
    (a0 a1 a2 : Option (Option Bool) × SignType) (out : Option Bool) (st : Option (ProgState Q)) :
    (mkAct (k := k) inpM a0 a1 a2 out st).state = st := rfl

/-- Helper lifting an action of `tm` on work tapes `3 .. k + 2` while recording `tm`'s output onto
tape `2` and controlling `inputTape` and tape `1` (`tReg`). -/
@[expose] def liftSimAct {k : ℕ} {Q : Type} (act : Action k Bool Q)
    (inpM : SignType) (m1 : SignType) (st : Option (ProgState Q)) :
    Action (k + 3) Bool (ProgState Q) where
  inputTape := inpM
  workTapes i :=
    match h : i.1 with
    | 0 => (none, 0)
    | 1 => (none, m1)
    | 2 => match act.output with
      | none => (none, 0)
      | some b => (some (some b), 1)
    | j + 3 => act.workTapes ⟨j, by omega⟩
  output := none
  state := st

theorem liftSimAct_inputTape {k : ℕ} {Q : Type} (act : Action k Bool Q)
    (inpM m1 : SignType) (st : Option (ProgState Q)) :
    (liftSimAct act inpM m1 st).inputTape = inpM := rfl
theorem liftSimAct_workTapes {k : ℕ} {Q : Type} (act : Action k Bool Q)
    (inpM m1 : SignType) (st : Option (ProgState Q)) (i : Fin (k + 3)) :
    (liftSimAct act inpM m1 st).workTapes i =
      (match h : i.1 with
      | 0 => (none, 0)
      | 1 => (none, m1)
      | 2 => match act.output with | none => (none, 0) | some b => (some (some b), 1)
      | j + 3 => act.workTapes ⟨j, by omega⟩) := rfl
theorem liftSimAct_output {k : ℕ} {Q : Type} (act : Action k Bool Q)
    (inpM m1 : SignType) (st : Option (ProgState Q)) :
    (liftSimAct act inpM m1 st).output = none := rfl
theorem liftSimAct_state {k : ℕ} {Q : Type} (act : Action k Bool Q)
    (inpM m1 : SignType) (st : Option (ProgState Q)) :
    (liftSimAct act inpM m1 st).state = st := rfl

/-- Extract the `k` inner-machine work-tape symbols from a `(k + 3)`-tape symbol vector. -/
@[expose] def subWorkSyms {k : ℕ} (w : Fin (k + 3) → Option Bool) : Fin k → Option Bool :=
  fun i => w ⟨i.1 + 3, by omega⟩

theorem subWorkSyms_eq {k : ℕ} (w : Fin (k + 3) → Option Bool) :
    subWorkSyms w = (fun i => w ⟨i.1 + 3, by omega⟩) := rfl

/-- Compile a deterministic `MultiTapeTM k Bool Q` (computing `step`) into a concrete finite-state
`AROSM (k + 3) (ProgState Q)`. -/
@[expose] noncomputable def compileAROSM {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q) :
    AROSM (k + 3) (ProgState Q) where
  tapesPos := by omega
  q₀ := .boot
  kind s := match s with
    | .branchExist => .exist
    | .branchUniv => .univ
    | _ => .det
  trDet s inp w :=
    let w1 := w ⟨1, by omega⟩
    let w2 := w ⟨2, by omega⟩
    let sw := subWorkSyms w
    match s with
    | .boot => mkAct 0 (none, 0) (none, 1) (none, 0) none (some .bootWrite)
    | .bootWrite => mkAct 0 (none, 0) (some (some false), 0) (none, 0) none (some (.simPre tm.q₀))
    | .simLeft q =>
      let act := tm.tr q none sw
      match act.inputTape with
      | .pos => liftSimAct act 0 1 (some (act.state.elim .rewOutStart .simPre))
      | _ => liftSimAct act 0 0 (some (act.state.elim .rewOutStart .simLeft))
    | .simPre q =>
      let act := tm.tr q w1 sw
      match act.inputTape with
      | .zero => liftSimAct act 0 0 (some (act.state.elim .rewOutStart .simPre))
      | .neg => liftSimAct act 0 (-1) (some (.simChkL act.state))
      | .pos => liftSimAct act 0 1 (some (.simChkR act.state))
    | .simChkL oq =>
      match w1 with
      | none => mkAct 0 (none, 0) (none, 0) (none, 0) none (some (oq.elim .rewOutStart .simLeft))
      | some _ => mkAct 0 (none, 0) (none, 0) (none, 0) none (some (oq.elim .rewOutStart .simPre))
    | .simChkR oq =>
      match w1 with
      | none => mkAct 0 (none, 0) (none, 0) (none, 0) none (some (oq.elim .rewOutStart .simReal))
      | some _ => mkAct 0 (none, 0) (none, 0) (none, 0) none (some (oq.elim .rewOutStart .simPre))
    | .simReal q =>
      let act := tm.tr q inp sw
      match act.inputTape with
      | .neg => liftSimAct act (-1) 0 (some (.simChkRL act.state))
      | m => liftSimAct act m 0 (some (act.state.elim .rewOutStart .simReal))
    | .simChkRL oq =>
      match inp with
      | none => mkAct 1 (none, 0) (none, -1) (none, 0) none (some (oq.elim .rewOutStart .simPre))
      | some _ => mkAct 0 (none, 0) (none, 0) (none, 0) none (some (oq.elim .rewOutStart .simReal))
    | .rewOutStart => mkAct 0 (none, 0) (none, 0) (none, -1) none (some .rewOut)
    | .rewOut =>
      match w2 with
      | none => mkAct 0 (none, 0) (none, 0) (none, 1) none (some .clrRegGoR)
      | some _ => mkAct 0 (none, 0) (none, 0) (none, -1) none (some .rewOut)
    | .clrRegGoR =>
      match w1 with
      | none => mkAct 0 (none, 0) (none, -1) (none, 0) none (some .clrRegGoL)
      | some _ => mkAct 0 (none, 0) (none, 1) (none, 0) none (some .clrRegGoR)
    | .clrRegGoL =>
      match w1 with
      | none => mkAct 0 (none, 0) (none, 1) (none, 0) none (some .readTag0)
      | some _ => mkAct 0 (none, 0) (some none, -1) (none, 0) none (some .clrRegGoL)
    | .readTag0 =>
      mkAct 0 (none, 0) (none, 0) (none, 1) none (some (.readTag1 (w2.getD false)))
    | .readTag1 b0 =>
      let b1 := w2.getD false
      let nxt := match b0, b1 with
        | false, false => .copyIdx
        | false, true => .readPush0
        | true, false => .branchExist
        | true, true => .branchUniv
      mkAct 0 (none, 0) (none, 0) (none, 1) none (some nxt)
    | .copyIdx =>
      match w2 with
      | none => mkAct 0 (none, 0) (none, 0) (none, 0) none none
      | some b => mkAct 0 (some (some b), 1) (none, 0) (none, 1) none (some .copyIdx)
    | .skipPush0 => mkAct 0 (none, 0) (none, 0) (none, 1) none (some .skipPush1)
    | .skipPush1 => mkAct 0 (none, 0) (none, 0) (none, 1) none (some .skipFrameTag)
    | .skipFrameTag =>
      match w2 with
      | some true => mkAct 0 (none, 0) (none, 0) (none, 1) none (some .skipFrameBit)
      | _ => mkAct 0 (none, 0) (none, 0) (none, 1) none (some .readPush0)
    | .skipFrameBit => mkAct 0 (none, 0) (none, 0) (none, 1) none (some .skipFrameTag)
    | .readPush0 =>
      mkAct 0 (none, 0) (none, 0) (none, 1) none (some (.readPush1 (w2.getD false)))
    | .readPush1 b0 =>
      let push : Option Bool := if b0 then some (w2.getD false) else none
      mkAct 0 (none, 0) (none, 0) (none, 1) push (some .copyFrameTag)
    | .copyFrameTag =>
      match w2 with
      | some true =>
        mkAct 0 (none, 0) (some (some true), 1) (none, 1) none (some .copyFrameBit)
      | _ =>
        mkAct 0 (none, 0) (some (some false), 1) (none, 1) none (some .clrOutGoR)
    | .copyFrameBit =>
      mkAct 0 (none, 0) (some (some (w2.getD false)), 1) (none, 1) none (some .copyFrameTag)
    | .clrOutGoR =>
      match w2 with
      | none => mkAct 0 (none, 0) (none, 0) (none, -1) none (some .clrOutGoL)
      | some _ => mkAct 0 (none, 0) (none, 0) (none, 1) none (some .clrOutGoR)
    | .clrOutGoL =>
      match w2 with
      | none => mkAct 0 (none, 0) (none, 0) (none, 1) none (some .rewRegStart)
      | some _ => mkAct 0 (none, 0) (none, 0) (some none, -1) none (some .clrOutGoL)
    | .rewRegStart => mkAct 0 (none, 0) (none, -1) (none, 0) none (some .rewReg)
    | .rewReg =>
      match w1 with
      | none => mkAct 0 (none, 0) (none, 1) (none, 0) none (some (.simPre tm.q₀))
      | some _ => mkAct 0 (none, 0) (none, -1) (none, 0) none (some .rewReg)
    | .branchExist => mkAct 0 (none, 0) (none, 0) (none, 0) none none
    | .branchUniv => mkAct 0 (none, 0) (none, 0) (none, 0) none none
  trBranch _ b _ _ :=
    let nxt := if b then .skipPush0 else .readPush0
    mkAct 0 (none, 0) (none, 0) (none, 0) none (some nxt)

theorem compileAROSM_q₀ {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q) :
    (compileAROSM tm).q₀ = .boot := rfl
theorem compileAROSM_kind {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q) (s : ProgState Q) :
    (compileAROSM tm).kind s =
      (match s with | .branchExist => .exist | .branchUniv => .univ | _ => .det) := rfl
theorem compileAROSM_trBranch {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q)
    (s : ProgState Q) (b : Bool) (inp : Option Bool) (w : Fin (k + 3) → Option Bool) :
    (compileAROSM tm).trBranch s b inp w =
      mkAct 0 (none, 0) (none, 0) (none, 0) none (some (if b then .skipPush0 else .readPush0)) :=
  rfl
theorem compileAROSM_trDet {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q)
    (s : ProgState Q) (inp : Option Bool) (w : Fin (k + 3) → Option Bool) :
    (compileAROSM tm).trDet s inp w =
      (let w1 := w ⟨1, by omega⟩; let w2 := w ⟨2, by omega⟩; let sw := subWorkSyms w
       match s with
       | .boot => mkAct 0 (none, 0) (none, 1) (none, 0) none (some .bootWrite)
       | .bootWrite =>
         mkAct 0 (none, 0) (some (some false), 0) (none, 0) none (some (.simPre tm.q₀))
       | .simLeft q =>
         let act := tm.tr q none sw
         match act.inputTape with
         | .pos => liftSimAct act 0 1 (some (act.state.elim .rewOutStart .simPre))
         | _ => liftSimAct act 0 0 (some (act.state.elim .rewOutStart .simLeft))
       | .simPre q =>
         let act := tm.tr q w1 sw
         match act.inputTape with
         | .zero => liftSimAct act 0 0 (some (act.state.elim .rewOutStart .simPre))
         | .neg => liftSimAct act 0 (-1) (some (.simChkL act.state))
         | .pos => liftSimAct act 0 1 (some (.simChkR act.state))
       | .simChkL oq =>
         match w1 with
         | none => mkAct 0 (none, 0) (none, 0) (none, 0) none (some (oq.elim .rewOutStart .simLeft))
         | some _ =>
           mkAct 0 (none, 0) (none, 0) (none, 0) none (some (oq.elim .rewOutStart .simPre))
       | .simChkR oq =>
         match w1 with
         | none => mkAct 0 (none, 0) (none, 0) (none, 0) none (some (oq.elim .rewOutStart .simReal))
         | some _ =>
           mkAct 0 (none, 0) (none, 0) (none, 0) none (some (oq.elim .rewOutStart .simPre))
       | .simReal q =>
         let act := tm.tr q inp sw
         match act.inputTape with
         | .neg => liftSimAct act (-1) 0 (some (.simChkRL act.state))
         | m => liftSimAct act m 0 (some (act.state.elim .rewOutStart .simReal))
       | .simChkRL oq =>
         match inp with
         | none => mkAct 1 (none, 0) (none, -1) (none, 0) none (some (oq.elim .rewOutStart .simPre))
         | some _ =>
           mkAct 0 (none, 0) (none, 0) (none, 0) none (some (oq.elim .rewOutStart .simReal))
       | .rewOutStart => mkAct 0 (none, 0) (none, 0) (none, -1) none (some .rewOut)
       | .rewOut =>
         match w2 with
         | none => mkAct 0 (none, 0) (none, 0) (none, 1) none (some .clrRegGoR)
         | some _ => mkAct 0 (none, 0) (none, 0) (none, -1) none (some .rewOut)
       | .clrRegGoR =>
         match w1 with
         | none => mkAct 0 (none, 0) (none, -1) (none, 0) none (some .clrRegGoL)
         | some _ => mkAct 0 (none, 0) (none, 1) (none, 0) none (some .clrRegGoR)
       | .clrRegGoL =>
         match w1 with
         | none => mkAct 0 (none, 0) (none, 1) (none, 0) none (some .readTag0)
         | some _ => mkAct 0 (none, 0) (some none, -1) (none, 0) none (some .clrRegGoL)
       | .readTag0 =>
         mkAct 0 (none, 0) (none, 0) (none, 1) none (some (.readTag1 (w2.getD false)))
       | .readTag1 b0 =>
         let b1 := w2.getD false
         let nxt := match b0, b1 with
           | false, false => .copyIdx | false, true => .readPush0
           | true, false => .branchExist | true, true => .branchUniv
         mkAct 0 (none, 0) (none, 0) (none, 1) none (some nxt)
       | .copyIdx =>
         match w2 with
         | none => mkAct 0 (none, 0) (none, 0) (none, 0) none none
         | some b => mkAct 0 (some (some b), 1) (none, 0) (none, 1) none (some .copyIdx)
       | .skipPush0 => mkAct 0 (none, 0) (none, 0) (none, 1) none (some .skipPush1)
       | .skipPush1 => mkAct 0 (none, 0) (none, 0) (none, 1) none (some .skipFrameTag)
       | .skipFrameTag =>
         match w2 with
         | some true => mkAct 0 (none, 0) (none, 0) (none, 1) none (some .skipFrameBit)
         | _ => mkAct 0 (none, 0) (none, 0) (none, 1) none (some .readPush0)
       | .skipFrameBit => mkAct 0 (none, 0) (none, 0) (none, 1) none (some .skipFrameTag)
       | .readPush0 =>
         mkAct 0 (none, 0) (none, 0) (none, 1) none (some (.readPush1 (w2.getD false)))
       | .readPush1 b0 =>
         let push : Option Bool := if b0 then some (w2.getD false) else none
         mkAct 0 (none, 0) (none, 0) (none, 1) push (some .copyFrameTag)
       | .copyFrameTag =>
         match w2 with
         | some true =>
           mkAct 0 (none, 0) (some (some true), 1) (none, 1) none (some .copyFrameBit)
         | _ => mkAct 0 (none, 0) (some (some false), 1) (none, 1) none (some .clrOutGoR)
       | .copyFrameBit =>
         mkAct 0 (none, 0) (some (some (w2.getD false)), 1) (none, 1) none (some .copyFrameTag)
       | .clrOutGoR =>
         match w2 with
         | none => mkAct 0 (none, 0) (none, 0) (none, -1) none (some .clrOutGoL)
         | some _ => mkAct 0 (none, 0) (none, 0) (none, 1) none (some .clrOutGoR)
       | .clrOutGoL =>
         match w2 with
         | none => mkAct 0 (none, 0) (none, 0) (none, 1) none (some .rewRegStart)
         | some _ => mkAct 0 (none, 0) (none, 0) (some none, -1) none (some .clrOutGoL)
       | .rewRegStart => mkAct 0 (none, 0) (none, -1) (none, 0) none (some .rewReg)
       | .rewReg =>
         match w1 with
         | none => mkAct 0 (none, 0) (none, 1) (none, 0) none (some (.simPre tm.q₀))
         | some _ => mkAct 0 (none, 0) (none, -1) (none, 0) none (some .rewReg)
       | .branchExist => mkAct 0 (none, 0) (none, 0) (none, 0) none none
       | .branchUniv => mkAct 0 (none, 0) (none, 0) (none, 0) none none) := rfl

theorem compileAROSM_q₀_ne_exist {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q) :
    (compileAROSM tm).kind (compileAROSM tm).q₀ ≠ .exist := by
  simp [compileAROSM]

/-! ### Configuration constructors and simulation invariants -/

/-- Standard machine configuration of `compileAROSM tm` with blank work tapes `3 .. k + 2`
(heads at `0`), `inputPos = 1`, explicit tapes `0, 1, 2` and heads `p0, p1, p2`, and stack `stk`. -/
@[expose] def stdCfg {k : ℕ} {Q : Type} (input : List Bool)
    (st : Option (ProgState Q)) (t0 t1 t2 : ℤ → Option Bool)
    (p0 p1 p2 : ℤ) (stk : List Bool) :
    Cfg (k + 3) Bool (ProgState Q) input where
  state := st
  inputPos := 1
  workTapes i := match i.1 with
    | 0 => t0
    | 1 => t1
    | 2 => t2
    | _ => fun _ => none
  workTapePos i := match i.1 with
    | 0 => p0
    | 1 => p1
    | 2 => p2
    | _ => 0
  output := stk

theorem stdCfg_state {k : ℕ} {Q : Type} (input : List Bool) (st : Option (ProgState Q))
    (t0 t1 t2 : ℤ → Option Bool) (p0 p1 p2 : ℤ) (stk : List Bool) :
    (stdCfg (k := k) input st t0 t1 t2 p0 p1 p2 stk).state = st := rfl
theorem stdCfg_inputPos {k : ℕ} {Q : Type} (input : List Bool) (st : Option (ProgState Q))
    (t0 t1 t2 : ℤ → Option Bool) (p0 p1 p2 : ℤ) (stk : List Bool) :
    (stdCfg (k := k) input st t0 t1 t2 p0 p1 p2 stk).inputPos = 1 := rfl
theorem stdCfg_workTapes {k : ℕ} {Q : Type} (input : List Bool) (st : Option (ProgState Q))
    (t0 t1 t2 : ℤ → Option Bool) (p0 p1 p2 : ℤ) (stk : List Bool) (i : Fin (k + 3)) :
    (stdCfg (k := k) input st t0 t1 t2 p0 p1 p2 stk).workTapes i =
      (match i.1 with | 0 => t0 | 1 => t1 | 2 => t2 | _ => fun _ => none) := rfl
theorem stdCfg_workTapePos {k : ℕ} {Q : Type} (input : List Bool) (st : Option (ProgState Q))
    (t0 t1 t2 : ℤ → Option Bool) (p0 p1 p2 : ℤ) (stk : List Bool) (i : Fin (k + 3)) :
    (stdCfg (k := k) input st t0 t1 t2 p0 p1 p2 stk).workTapePos i =
      (match i.1 with | 0 => p0 | 1 => p1 | 2 => p2 | _ => 0) := rfl
theorem stdCfg_output {k : ℕ} {Q : Type} (input : List Bool) (st : Option (ProgState Q))
    (t0 t1 t2 : ℤ → Option Bool) (p0 p1 p2 : ℤ) (stk : List Bool) :
    (stdCfg (k := k) input st t0 t1 t2 p0 p1 p2 stk).output = stk := rfl

theorem stdCfg_space_le {k : ℕ} {Q : Type} {input : List Bool}
    {st : Option (ProgState Q)} {t0 t1 t2 : ℤ → Option Bool}
    {p0 p1 p2 : ℤ} {stk : List Bool} {S : ℕ}
    (h0 : p0.natAbs ≤ S) (h1 : p1.natAbs ≤ S) (h2 : p2.natAbs ≤ S) :
    AROSM.cfgSpace (stdCfg (k := k) (Q := Q) input st t0 t1 t2 p0 p1 p2 stk) ≤ S := by
  rw [AROSM.cfgSpace_le_iff]
  intro i
  match hi : i.1 with
  | 0 => simpa [stdCfg, hi] using h0
  | 1 => simpa [stdCfg, hi] using h1
  | 2 => simpa [stdCfg, hi] using h2
  | _ + 3 => simp [stdCfg, hi]

/-- Loop-entry configuration of `compileAROSM tm` for register `reg` and stack `stk`. -/
@[expose] def loopCfg {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q) (input : List Bool)
    (reg stk : List Bool) : (compileAROSM tm).Config input :=
  stdCfg input (some (.simPre tm.q₀)) (fun _ => none) (tapeAt 1 (frame reg)) (fun _ => none)
    0 1 0 stk

theorem loopCfg_eq {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q) (input : List Bool)
    (reg stk : List Bool) :
    loopCfg tm input reg stk = (
  stdCfg input (some (.simPre tm.q₀)) (fun _ => none) (tapeAt 1 (frame reg)) (fun _ => none)
    0 1 0 stk
    ) := rfl

/-- Helper for a single `stdCfg` deterministic step of `compileAROSM tm`. -/
theorem mkAct_apply_stdCfg {k : ℕ} {Q : Type} {input : List Bool}
    {st : Option (ProgState Q)} {t0 t1 t2 : ℤ → Option Bool}
    {p0 p1 p2 : ℤ} {stk : List Bool}
    {a0 a1 a2 : Option (Option Bool) × SignType} {out : Option Bool}
    {st' : Option (ProgState Q)} :
    (mkAct (k := k) 0 a0 a1 a2 out st').apply
      (stdCfg input st t0 t1 t2 p0 p1 p2 stk) =
    stdCfg input st'
      (match a0.1 with | none => t0 | some s => Function.update t0 p0 s)
      (match a1.1 with | none => t1 | some s => Function.update t1 p1 s)
      (match a2.1 with | none => t2 | some s => Function.update t2 p2 s)
      (p0 + a0.2) (p1 + a1.2) (p2 + a2.2) (stk ++ out.toList) := by
  ext i z
  · rfl
  · simp [Action.apply_inputPos,
    mkAct, stdCfg]
  · match hi : i.1 with
    | 0 => rcases a0 with ⟨w0, m0⟩; cases w0 <;> simp [
      Action.apply_workTapes, mkAct, stdCfg, hi]
    | 1 => rcases a1 with ⟨w1, m1⟩; cases w1 <;> simp [
      Action.apply_workTapes, mkAct, stdCfg, hi]
    | 2 => rcases a2 with ⟨w2, m2⟩; cases w2 <;> simp [
      Action.apply_workTapes, mkAct, stdCfg, hi]
    | _ + 3 => simp [Action.apply_workTapes,
      mkAct, stdCfg, hi]
  · match hi : i.1 with
    | 0 => simp [
      Action.apply_workTapePos, mkAct, stdCfg, hi]
    | 1 => simp [
      Action.apply_workTapePos, mkAct, stdCfg, hi]
    | 2 => simp [
      Action.apply_workTapePos, mkAct, stdCfg, hi]
    | _ + 3 => simp [
      Action.apply_workTapePos, mkAct, stdCfg, hi]
  · simp [
    Action.apply_output, mkAct, stdCfg]

/-- Boot phase: 2 deterministic steps from `initCfg` to `loopCfg tm input [] []`. -/
def detSteps_boot {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q) (input : List Bool) :
    DetSteps (compileAROSM tm) input 1 ((compileAROSM tm).initCfg input)
      (loopCfg tm input [] []) := by
  have hinit : (compileAROSM tm).initCfg input =
      stdCfg input (some .boot) (fun _ => none) (fun _ => none) (fun _ => none) 0 0 0 [] := by
    ext i z
    · rfl
    · rfl
    · simp only [AROSM.initCfg_eq, cfg_init_eq, compileAROSM, stdCfg]
      match i.1 with | 0 | 1 | 2 | _ + 3 => simp
    · simp only [AROSM.initCfg_eq, cfg_init_eq, compileAROSM, stdCfg]
      match i.1 with | 0 | 1 | 2 | _ + 3 => rfl
    · rfl
  rw [hinit]
  refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) rfl ?_
  have h1 : (compileAROSM tm).stepDet .boot
      (stdCfg input (some .boot) (fun _ => none) (fun _ => none) (fun _ => none) 0 0 0 []) =
      stdCfg input (some .bootWrite) (fun _ => none) (fun _ => none) (fun _ => none) 0 1 0 [] := by
    simpa [AROSM.stepDet_eq, compileAROSM] using
      (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
        (st := some .boot) (t0 := fun _ => none) (t1 := fun _ => none) (t2 := fun _ => none)
        (p0 := 0) (p1 := 0) (p2 := 0) (stk := [])
        (a0 := (none, 0)) (a1 := (none, 1)) (a2 := (none, 0)) (out := none)
        (st' := some .bootWrite))
  rw [h1]
  refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) rfl ?_
  have h2 : (compileAROSM tm).stepDet .bootWrite
      (stdCfg input (some .bootWrite) (fun _ => none) (fun _ => none) (fun _ => none) 0 1 0 []) =
      loopCfg tm input [] [] := by
    have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
      (st := some .bootWrite) (t0 := fun _ => none) (t1 := fun _ => none) (t2 := fun _ => none)
      (p0 := 0) (p1 := 1) (p2 := 0) (stk := [])
      (a0 := (none, 0)) (a1 := (some (some false), 0)) (a2 := (none, 0)) (out := none)
      (st' := some (.simPre tm.q₀))
    have ht1 : Function.update (fun _ : ℤ => (none : Option Bool)) 1 (some false) =
        tapeAt 1 (frame []) := by
      have hupd := tapeAt_update_append 1 [] false
      simpa [tapeAt_nil, frame] using hupd
    simpa [AROSM.stepDet_eq, compileAROSM, loopCfg, ht1] using hstep
  rw [h2]
  exact DetSteps.refl (stdCfg_space_le (by omega) (by omega) (by omega))


end

end Papers.arxiv_2208_12543
