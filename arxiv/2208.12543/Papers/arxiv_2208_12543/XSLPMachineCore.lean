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

public import Papers.arxiv_2208_12543.Defs
public import Papers.arxiv_2208_12543.UniversalTrees
public import Papers.arxiv_2208_12543.PLTools
public import Cslib.Computability.Machines.Turing.MultiTape.Configuration
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating Read-Once Stack Machines (`AROSM`) and Computation Trees (Section 4.1)

This module defines the machine model of Section 4.1 of `arXiv:2208.12543` (lines 414–530) directly
on top of Cslib's `Turing.Cfg` and `Turing.Action`:

* `AROSMStateKind`, `AROSM`: finite-state alternating read-once stack machines with a read-only
  binary input tape, `k ≥ 1` binary work tapes (linearly space-equivalent to one work tape; tape
  `0` holds the binary stack-query index at the final state), and a write-only stack (`Cfg.output`)
  that is read once at the final state (`state = none`).
* `ForallCompTree` and its five exact resource measures (`workingSpace`, `stackSize`,
  `nondeterminism`, `conondeterminism`, `alternation`), plus `ForallCompTree.Accepting`.
* `ForallCompTree.contraction`: the contracted `∀` computation tree (universal blocks as nodes,
  existential blocks as edges, line 510), together with `contraction_depth_le` and
  `contraction_numLeaves_le`.
* `encOrderedTree : OrderedTree ↪ List Bool`: compact balanced-parentheses (Dyck) binary encoding
  of ordered trees.
* `AROSMDecidesWith`, `AROSMDecidesInXSLPBounds`, `DecidedByXSLPAROSM`, and `IsRegularAROSM`.
* Helper equations `cfg_init_eq`, `cfg_inputSymbol_eq`, and `cfg_workTapeSymbols_eq` for Cslib's
  `Turing.Cfg` accessors.
-/

namespace Papers.arxiv_2208_12543

open Turing Turing.MultiTapeTM

public section

theorem cfg_init_eq {k : ℕ} {Symbol State : Type*} (q₀ : State) (input : List Symbol) :
    Cfg.init (k := k) q₀ input = ⟨some q₀, 1, fun _ _ => none, fun _ => 0, []⟩ := rfl

theorem cfg_inputSymbol_eq {k : ℕ} {Symbol State : Type*} {input : List Symbol}
    (cfg : Cfg k Symbol State input) :
    cfg.inputSymbol =
      (if h₁ : cfg.inputPos = 0 then none
       else if h₂ : cfg.inputPos = input.length + 1 then none
       else some (input[cfg.inputPos.val - 1]'(by grind))) := rfl

theorem cfg_workTapeSymbols_eq {k : ℕ} {Symbol State : Type*} {input : List Symbol}
    (cfg : Cfg k Symbol State input) (i : Fin k) :
    cfg.workTapeSymbols i = cfg.workTapes i (cfg.workTapePos i) := rfl

/-! ### Core AROSM model -/

/-- Classification of non-final control states of an AROSM (`arXiv:2208.12543` line 428). -/
inductive AROSMStateKind where
  | det
  | exist
  | univ
  deriving DecidableEq, Repr, Inhabited

/-- An **alternating read-once stack machine** (`AROSM`, `arXiv:2208.12543` Section 4.1, lines
418–430), built natively on Cslib's `Turing.Action` and `Turing.Cfg`. It has a read-only binary
input tape, `k ≥ 1` binary work tapes (work tape `0` holds the binary stack-query index upon
reaching the final state `state = none`), and a read-once stack represented by `Cfg.output`
(appended to via `Action.output` and unread during transitions). -/
structure AROSM (k : ℕ) (State : Type) where
  /-- Positivity of the number of work tapes. -/
  tapesPos : 0 < k
  /-- Initial control state. -/
  q₀ : State
  /-- Partition of control states into deterministic, existential, and universal states. -/
  kind : State → AROSMStateKind
  /-- Deterministic transition function. -/
  trDet : State → Option Bool → (Fin k → Option Bool) → Action k Bool State
  /-- Branching transition function indexed by the branch bit `false`/`true`. -/
  trBranch : State → Bool → Option Bool → (Fin k → Option Bool) → Action k Bool State

namespace AROSM

variable {k : ℕ} {State : Type}

/-- Configurations of `M` on `input`: Cslib's `Turing.Cfg k Bool State input`. -/
abbrev Config (_ : AROSM k State) (input : List Bool) : Type :=
  Cfg k Bool State input

/-- Initial configuration of `M` on `input`. -/
@[expose] def initCfg (M : AROSM k State) (input : List Bool) : M.Config input :=
  Cfg.init M.q₀ input

theorem initCfg_eq (M : AROSM k State) (input : List Bool) :
    initCfg M input = (Cfg.init M.q₀ input) := rfl

/-- Unique deterministic transition from state `q` in configuration `c`. -/
@[expose] def stepDet (M : AROSM k State) {input : List Bool} (q : State)
    (c : M.Config input) : M.Config input :=
  (M.trDet q c.inputSymbol c.workTapeSymbols).apply c

theorem stepDet_eq (M : AROSM k State) {input : List Bool} (q : State) (c : M.Config input) :
    stepDet M q c = ((M.trDet q c.inputSymbol c.workTapeSymbols).apply c) := rfl

/-- The `b`-transition (`false` = `0`-transition, `true` = `1`-transition) from state `q` in
configuration `c`. -/
@[expose] def stepBranch (M : AROSM k State) {input : List Bool} (q : State) (b : Bool)
    (c : M.Config input) : M.Config input :=
  (M.trBranch q b c.inputSymbol c.workTapeSymbols).apply c

theorem stepBranch_eq (M : AROSM k State) {input : List Bool} (q : State) (b : Bool)
    (c : M.Config input) :
    stepBranch M q b c = ((M.trBranch q b c.inputSymbol c.workTapeSymbols).apply c) := rfl

/-- The contiguous binary word on cells `0, 1, ..., m - 1` of a work tape up to the first blank
(`none`) cell at a nonnegative index `m : ℕ` (empty if no nonnegative cell is blank). -/
noncomputable def tapePrefixBits (t : ℤ → Option Bool) : List Bool :=
  @dite _ (∃ n : ℕ, t (n : ℤ) = none) (Classical.propDecidable _)
    (fun h =>
      (List.range (@Nat.find _ (Classical.decPred _) h)).map fun i : ℕ => (t (i : ℤ)).getD false)
    (fun _ => [])

/-- If cells `0, ..., bs.length - 1` hold `some bs[i]` and cell `bs.length` is blank (`none`),
then `tapePrefixBits t = bs`. -/
theorem tapePrefixBits_eq_of_cells {t : ℤ → Option Bool} {bs : List Bool}
    (hcells : ∀ i (hi : i < bs.length), t (i : ℤ) = some bs[i])
    (hblank : t (bs.length : ℤ) = none) :
    tapePrefixBits t = bs := by
  have hex : ∃ n : ℕ, t (n : ℤ) = none := ⟨bs.length, hblank⟩
  have hfind : @Nat.find _ (Classical.decPred _) hex = bs.length := by
    refine le_antisymm (@Nat.find_min' _ (Classical.decPred _) hex _ hblank) ?_
    by_contra hlt
    have hlt' : @Nat.find _ (Classical.decPred _) hex < bs.length := Nat.lt_of_not_ge hlt
    have hs := hcells (@Nat.find _ (Classical.decPred _) hex) hlt'
    have hn := @Nat.find_spec _ (Classical.decPred _) hex
    rw [hs] at hn
    cases hn
  unfold tapePrefixBits
  simp only [hex, ↓reduceDIte, hfind]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [hcells i h2]
  rfl

/-- Little-endian binary decoding of a bitstring (`bitsToNat (Nat.bits n) = n`). -/
@[expose] def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

theorem bitsToNat_nil : bitsToNat [] = 0 := rfl
theorem bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := rfl

theorem bitsToNat_bits (n : ℕ) : bitsToNat (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero => simp [bitsToNat]
  | bit b n ih =>
    by_cases h : b = false ∧ n = 0
    · rcases h with ⟨rfl, rfl⟩; simp [bitsToNat]
    · rw [Nat.bits_append_bit n b (fun hn => by cases b <;> simp_all)]
      cases b <;> simp [bitsToNat, Nat.bit, ih]; omega

/-- Stack index read at a final configuration: the natural number encoded in binary (LSB-first,
matching `encNat` / `Nat.bits`) on work tape `0`. -/
@[expose] noncomputable def finalIndex (M : AROSM k State) {input : List Bool}
    (c : M.Config input) : ℕ :=
  bitsToNat (tapePrefixBits (c.workTapes ⟨0, M.tapesPos⟩))

theorem finalIndex_unfold_eq (M : AROSM k State) {input : List Bool} (c : M.Config input) :
    finalIndex M c = (bitsToNat (tapePrefixBits (c.workTapes ⟨0, M.tapesPos⟩))) := rfl

/-- Acceptance condition at a final configuration (`arXiv:2208.12543` line 424): `c` is in the
final state (`c.state = none`) and the `(M.finalIndex c)`-th bit of the stack (`c.output`) is
`true` (`1`). -/
@[expose] def acceptsFinal (M : AROSM k State) {input : List Bool}
    (c : M.Config input) : Prop :=
  c.state = none ∧ c.output.getD (M.finalIndex c) false = true

theorem acceptsFinal_eq (M : AROSM k State) {input : List Bool} (c : M.Config input) :
    acceptsFinal M c = (c.state = none ∧ c.output.getD (M.finalIndex c) false = true) := rfl

/-- Head excursion on the working tapes in configuration `c`: maximum `|workTapePos i|`. -/
@[expose] def cfgSpace {input : List Bool} (c : Cfg k Bool State input) : ℕ :=
  Finset.univ.sup fun i : Fin k => (c.workTapePos i).natAbs

theorem cfgSpace_eq {input : List Bool} (c : Cfg k Bool State input) :
    cfgSpace c = (Finset.univ.sup fun i : Fin k => (c.workTapePos i).natAbs) := rfl

theorem cfgSpace_le_iff {input : List Bool} {c : Cfg k Bool State input} {s : ℕ} :
    cfgSpace c ≤ s ↔ ∀ i : Fin k, (c.workTapePos i).natAbs ≤ s := by
  simp [cfgSpace]

end AROSM

/-! ### `∀` computation trees, resource measures, and contraction -/

/-- A **`∀` computation tree** of an AROSM `M` starting at configuration `c` (`arXiv:2208.12543`
Section 4.1, lines 431–437): leaves are final configurations, deterministic/existential nodes have
one child, and universal nodes have both the `0`-child and `1`-child. -/
inductive ForallCompTree {k : ℕ} {State : Type} (M : AROSM k State) (input : List Bool) :
    M.Config input → Type where
  | leaf {c : M.Config input} (hfinal : c.state = none) :
      ForallCompTree M input c
  | det {c : M.Config input} {q : State} (hq : c.state = some q) (hk : M.kind q = .det)
      (child : ForallCompTree M input (M.stepDet q c)) :
      ForallCompTree M input c
  | exist {c : M.Config input} {q : State} (hq : c.state = some q) (hk : M.kind q = .exist)
      (b : Bool) (child : ForallCompTree M input (M.stepBranch q b c)) :
      ForallCompTree M input c
  | univ {c : M.Config input} {q : State} (hq : c.state = some q) (hk : M.kind q = .univ)
      (left : ForallCompTree M input (M.stepBranch q false c))
      (right : ForallCompTree M input (M.stepBranch q true c)) :
      ForallCompTree M input c

namespace ForallCompTree

variable {k : ℕ} {State : Type} {M : AROSM k State} {input : List Bool}

/-- A `∀` computation tree is **accepting** if every leaf is an accepting final configuration. -/
@[expose] def Accepting : ∀ {c : M.Config input}, ForallCompTree M input c → Prop
  | c, .leaf _ => M.acceptsFinal c
  | _, .det _ _ ch => ch.Accepting
  | _, .exist _ _ _ ch => ch.Accepting
  | _, .univ _ _ l r => l.Accepting ∧ r.Accepting

theorem Accepting_leaf {c : M.Config input} (h : c.state = none) :
    (ForallCompTree.leaf (M := M) h).Accepting = M.acceptsFinal c := rfl
theorem Accepting_det {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .det) (ch : ForallCompTree M input (M.stepDet q c)) :
    (ForallCompTree.det hq hk ch).Accepting = ch.Accepting := rfl
theorem Accepting_exist {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .exist) (b : Bool) (ch : ForallCompTree M input (M.stepBranch q b c)) :
    (ForallCompTree.exist hq hk b ch).Accepting = ch.Accepting := rfl
theorem Accepting_univ {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .univ) (l : ForallCompTree M input (M.stepBranch q false c))
    (r : ForallCompTree M input (M.stepBranch q true c)) :
    (ForallCompTree.univ hq hk l r).Accepting = (l.Accepting ∧ r.Accepting) := rfl

/-- **Working space** of `T` (`arXiv:2208.12543` line 443): maximum working-tape head excursion
over all configurations in `T`. -/
@[expose] def workingSpace : ∀ {c : M.Config input}, ForallCompTree M input c → ℕ
  | c, .leaf _ => AROSM.cfgSpace c
  | c, .det _ _ ch => max (AROSM.cfgSpace c) ch.workingSpace
  | c, .exist _ _ _ ch => max (AROSM.cfgSpace c) ch.workingSpace
  | c, .univ _ _ l r => max (AROSM.cfgSpace c) (max l.workingSpace r.workingSpace)

theorem workingSpace_leaf {c : M.Config input} (h : c.state = none) :
    (ForallCompTree.leaf (M := M) h).workingSpace = AROSM.cfgSpace c := rfl
theorem workingSpace_det {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .det) (ch : ForallCompTree M input (M.stepDet q c)) :
    (ForallCompTree.det hq hk ch).workingSpace = max (AROSM.cfgSpace c) ch.workingSpace := rfl
theorem workingSpace_exist {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .exist) (b : Bool) (ch : ForallCompTree M input (M.stepBranch q b c)) :
    (ForallCompTree.exist hq hk b ch).workingSpace = max (AROSM.cfgSpace c) ch.workingSpace := rfl
theorem workingSpace_univ {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .univ) (l : ForallCompTree M input (M.stepBranch q false c))
    (r : ForallCompTree M input (M.stepBranch q true c)) :
    (ForallCompTree.univ hq hk l r).workingSpace =
      max (AROSM.cfgSpace c) (max l.workingSpace r.workingSpace) := rfl

/-- **Stack size** of `T` (`arXiv:2208.12543` line 444): maximum stack length among all
configurations in `T`. -/
@[expose] def stackSize : ∀ {c : M.Config input}, ForallCompTree M input c → ℕ
  | c, .leaf _ => c.output.length
  | c, .det _ _ ch => max c.output.length ch.stackSize
  | c, .exist _ _ _ ch => max c.output.length ch.stackSize
  | c, .univ _ _ l r => max c.output.length (max l.stackSize r.stackSize)

theorem stackSize_leaf {c : M.Config input} (h : c.state = none) :
    (ForallCompTree.leaf (M := M) h).stackSize = c.output.length := rfl
theorem stackSize_det {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .det) (ch : ForallCompTree M input (M.stepDet q c)) :
    (ForallCompTree.det hq hk ch).stackSize = max c.output.length ch.stackSize := rfl
theorem stackSize_exist {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .exist) (b : Bool) (ch : ForallCompTree M input (M.stepBranch q b c)) :
    (ForallCompTree.exist hq hk b ch).stackSize = max c.output.length ch.stackSize := rfl
theorem stackSize_univ {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .univ) (l : ForallCompTree M input (M.stepBranch q false c))
    (r : ForallCompTree M input (M.stepBranch q true c)) :
    (ForallCompTree.univ hq hk l r).stackSize =
      max c.output.length (max l.stackSize r.stackSize) := rfl

/-- **Nondeterminism** of `T` (`arXiv:2208.12543` line 445): maximum number of existential
configurations on any root-to-leaf branch of `T`. -/
@[expose] def nondeterminism : ∀ {c : M.Config input}, ForallCompTree M input c → ℕ
  | _, .leaf _ => 0
  | _, .det _ _ ch => ch.nondeterminism
  | _, .exist _ _ _ ch => 1 + ch.nondeterminism
  | _, .univ _ _ l r => max l.nondeterminism r.nondeterminism

theorem nondeterminism_leaf {c : M.Config input} (h : c.state = none) :
    (ForallCompTree.leaf (M := M) h).nondeterminism = 0 := rfl
theorem nondeterminism_det {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .det) (ch : ForallCompTree M input (M.stepDet q c)) :
    (ForallCompTree.det hq hk ch).nondeterminism = ch.nondeterminism := rfl
theorem nondeterminism_exist {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .exist) (b : Bool) (ch : ForallCompTree M input (M.stepBranch q b c)) :
    (ForallCompTree.exist hq hk b ch).nondeterminism = 1 + ch.nondeterminism := rfl
theorem nondeterminism_univ {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .univ) (l : ForallCompTree M input (M.stepBranch q false c))
    (r : ForallCompTree M input (M.stepBranch q true c)) :
    (ForallCompTree.univ hq hk l r).nondeterminism = max l.nondeterminism r.nondeterminism := rfl

/-- **Conondeterminism** of `T` (`arXiv:2208.12543` line 446): maximum number of universal
configurations on any root-to-leaf branch of `T`. -/
@[expose] def conondeterminism : ∀ {c : M.Config input}, ForallCompTree M input c → ℕ
  | _, .leaf _ => 0
  | _, .det _ _ ch => ch.conondeterminism
  | _, .exist _ _ _ ch => ch.conondeterminism
  | _, .univ _ _ l r => 1 + max l.conondeterminism r.conondeterminism

theorem conondeterminism_leaf {c : M.Config input} (h : c.state = none) :
    (ForallCompTree.leaf (M := M) h).conondeterminism = 0 := rfl
theorem conondeterminism_det {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .det) (ch : ForallCompTree M input (M.stepDet q c)) :
    (ForallCompTree.det hq hk ch).conondeterminism = ch.conondeterminism := rfl
theorem conondeterminism_exist {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .exist) (b : Bool) (ch : ForallCompTree M input (M.stepBranch q b c)) :
    (ForallCompTree.exist hq hk b ch).conondeterminism = ch.conondeterminism := rfl
theorem conondeterminism_univ {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .univ) (l : ForallCompTree M input (M.stepBranch q false c))
    (r : ForallCompTree M input (M.stepBranch q true c)) :
    (ForallCompTree.univ hq hk l r).conondeterminism =
      1 + max l.conondeterminism r.conondeterminism := rfl

/-- Auxiliary alternation counter tracking the active quantifier block along a branch:
`none` = no existential or universal configuration yet; `some false` = inside an existential block;
`some true` = inside a universal block. Counts the exact minimum number of quantifier blocks needed
to cover the remainder of every branch. -/
@[expose] def alternationAux :
    Option Bool → ∀ {c : M.Config input}, ForallCompTree M input c → ℕ
  | _, _, .leaf _ => 0
  | cur, _, .det _ _ ch => alternationAux cur ch
  | cur, _, .exist _ _ _ ch =>
      (if cur = some false then 0 else 1) + alternationAux (some false) ch
  | cur, _, .univ _ _ l r =>
      (if cur = some true then 0 else 1) +
        max (alternationAux (some true) l) (alternationAux (some true) r)

theorem alternationAux_leaf (cur : Option Bool) {c : M.Config input} (h : c.state = none) :
    alternationAux cur (ForallCompTree.leaf (M := M) h) = 0 := rfl
theorem alternationAux_det (cur : Option Bool) {c : M.Config input} {q : State}
    (hq : c.state = some q) (hk : M.kind q = .det)
    (ch : ForallCompTree M input (M.stepDet q c)) :
    alternationAux cur (ForallCompTree.det hq hk ch) = alternationAux cur ch := rfl
theorem alternationAux_exist (cur : Option Bool) {c : M.Config input} {q : State}
    (hq : c.state = some q) (hk : M.kind q = .exist) (b : Bool)
    (ch : ForallCompTree M input (M.stepBranch q b c)) :
    alternationAux cur (ForallCompTree.exist hq hk b ch) =
      (if cur = some false then 0 else 1) + alternationAux (some false) ch := rfl
theorem alternationAux_univ (cur : Option Bool) {c : M.Config input} {q : State}
    (hq : c.state = some q) (hk : M.kind q = .univ)
    (l : ForallCompTree M input (M.stepBranch q false c))
    (r : ForallCompTree M input (M.stepBranch q true c)) :
    alternationAux cur (ForallCompTree.univ hq hk l r) =
      (if cur = some true then 0 else 1) +
        max (alternationAux (some true) l) (alternationAux (some true) r) := rfl

/-- **Alternation** of `T` (`arXiv:2208.12543` line 447): maximum number of alternating
existential/universal blocks on any branch of `T` (at least `1` when any quantifier occurs). -/
@[expose] def alternation {c : M.Config input} (T : ForallCompTree M input c) : ℕ :=
  alternationAux none T

theorem alternation_eq {c : M.Config input} (T : ForallCompTree M input c) :
    alternation T = (alternationAux none T) := rfl

theorem alternationAux_le_of_none {c : M.Config input} (cur : Option Bool)
    (T : ForallCompTree M input c) :
    alternationAux cur T ≤ alternationAux none T := by
  induction T generalizing cur with
  | leaf _ => simp [alternationAux]
  | det _ _ ch ih => exact ih cur
  | exist _ _ _ ch ih =>
    simp only [alternationAux, reduceCtorEq, ↓reduceIte]
    split_ifs <;> omega
  | univ _ _ l r ihl ihr =>
    simp only [alternationAux, reduceCtorEq, ↓reduceIte]
    split_ifs <;> omega

theorem alternationAux_switch_le {c : M.Config input} (b : Bool)
    (T : ForallCompTree M input c) :
    alternationAux none T ≤ 1 + alternationAux (some b) T := by
  induction T with
  | leaf _ => simp [alternationAux]
  | det _ _ ch ih => exact ih
  | exist _ _ _ ch _ =>
    simp only [alternationAux]
    cases b <;> simp
  | univ _ _ l r _ _ =>
    simp only [alternationAux]
    cases b <;> simp

/-! ### Contracted `∀` computation tree (`arXiv:2208.12543` lines 510, 676–677) -/

mutual
/-- Collects the child subtrees of the current universal block, in 1-to-1 correspondence with the
leaves of the universal block: a final leaf yields `[.node []]`, an existential leaf enters an
existential block yielding `[collectFromExistBlock ch]`, and a universal step concatenates left
and right children. -/
@[expose] def collectFromUnivBlock :
    ∀ {c : M.Config input}, ForallCompTree M input c → List OrderedTree
  | _, .leaf _ => [OrderedTree.node []]
  | _, .det _ _ ch => collectFromUnivBlock ch
  | _, .exist _ _ _ ch => [collectFromExistBlock ch]
  | _, .univ _ _ l r => collectFromUnivBlock l ++ collectFromUnivBlock r

/-- Collects the contracted subtree reached at the end of an existential block: a final
configuration yields a leaf `.node []`, and a universal configuration starts a child universal
block. -/
@[expose] def collectFromExistBlock :
    ∀ {c : M.Config input}, ForallCompTree M input c → OrderedTree
  | _, .leaf _ => OrderedTree.node []
  | _, .det _ _ ch => collectFromExistBlock ch
  | _, .exist _ _ _ ch => collectFromExistBlock ch
  | _, .univ _ _ l r => OrderedTree.node (collectFromUnivBlock l ++ collectFromUnivBlock r)
end

theorem collectFromUnivBlock_leaf {c : M.Config input} (h : c.state = none) :
    (ForallCompTree.leaf (M := M) h).collectFromUnivBlock = [OrderedTree.node []] := rfl
theorem collectFromUnivBlock_det {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .det) (ch : ForallCompTree M input (M.stepDet q c)) :
    (ForallCompTree.det hq hk ch).collectFromUnivBlock = ch.collectFromUnivBlock := rfl
theorem collectFromUnivBlock_exist {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .exist) (b : Bool) (ch : ForallCompTree M input (M.stepBranch q b c)) :
    (ForallCompTree.exist hq hk b ch).collectFromUnivBlock = [ch.collectFromExistBlock] := rfl
theorem collectFromUnivBlock_univ {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .univ) (l : ForallCompTree M input (M.stepBranch q false c))
    (r : ForallCompTree M input (M.stepBranch q true c)) :
    (ForallCompTree.univ hq hk l r).collectFromUnivBlock =
      l.collectFromUnivBlock ++ r.collectFromUnivBlock := rfl

theorem collectFromExistBlock_leaf {c : M.Config input} (h : c.state = none) :
    (ForallCompTree.leaf (M := M) h).collectFromExistBlock = OrderedTree.node [] := rfl
theorem collectFromExistBlock_det {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .det) (ch : ForallCompTree M input (M.stepDet q c)) :
    (ForallCompTree.det hq hk ch).collectFromExistBlock = ch.collectFromExistBlock := rfl
theorem collectFromExistBlock_exist {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .exist) (b : Bool) (ch : ForallCompTree M input (M.stepBranch q b c)) :
    (ForallCompTree.exist hq hk b ch).collectFromExistBlock = ch.collectFromExistBlock := rfl
theorem collectFromExistBlock_univ {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .univ) (l : ForallCompTree M input (M.stepBranch q false c))
    (r : ForallCompTree M input (M.stepBranch q true c)) :
    (ForallCompTree.univ hq hk l r).collectFromExistBlock =
      OrderedTree.node (l.collectFromUnivBlock ++ r.collectFromUnivBlock) := rfl

/-- The **contraction** of a `∀` computation tree `T` (`arXiv:2208.12543` lines 510, 676–677):
its root represents the initial universal block, its internal nodes represent child universal
blocks (with children in 1-to-1 correspondence with the leaves of each universal block), and its
leaves represent the final configurations. -/
@[expose] def contraction {c : M.Config input} (T : ForallCompTree M input c) : OrderedTree :=
  OrderedTree.node (collectFromUnivBlock T)

theorem contraction_eq {c : M.Config input} (T : ForallCompTree M input c) :
    contraction T = (OrderedTree.node (collectFromUnivBlock T)) := rfl

private theorem contraction_depth_aux {c : M.Config input} (T : ForallCompTree M input c) :
    (∀ t ∈ collectFromUnivBlock T, t.depth ≤ alternationAux (some true) T + 1) ∧
    (collectFromExistBlock T).depth ≤ alternationAux (some false) T + 1 := by
  induction T with
  | leaf _ =>
    simp [collectFromUnivBlock, collectFromExistBlock, OrderedTree.depth_nil, alternationAux]
  | det _ _ ch ih =>
    simpa [collectFromUnivBlock, collectFromExistBlock, alternationAux] using ih
  | exist _ _ _ ch ih =>
    constructor
    · intro t ht
      simp only [collectFromUnivBlock, List.mem_singleton] at ht
      subst ht
      have h1 := ih.2
      simp only [alternationAux]
      omega
    · have h1 := ih.2
      simpa [collectFromExistBlock, alternationAux] using h1
  | univ _ _ l r ihl ihr =>
    constructor
    · intro t ht
      simp only [collectFromUnivBlock, List.mem_append] at ht
      simp only [alternationAux, ↓reduceIte, zero_add]
      rcases ht with hl | hr
      · have := ihl.1 t hl; have := le_max_left (alternationAux (some true) l)
          (alternationAux (some true) r); omega
      · have := ihr.1 t hr; have := le_max_right (alternationAux (some true) l)
          (alternationAux (some true) r); omega
    · simp only [collectFromExistBlock, alternationAux, Option.some.injEq,
        Bool.false_eq_true, ↓reduceIte]
      rw [OrderedTree.depth_node_le_iff (by omega)]
      intro s hs
      simp only [List.mem_append] at hs
      rcases hs with hl | hr
      · have := ihl.1 s hl
        have := le_max_left (alternationAux (some true) l) (alternationAux (some true) r)
        omega
      · have := ihr.1 s hr
        have := le_max_right (alternationAux (some true) l) (alternationAux (some true) r)
        omega

/-- Depth of the contraction of `T` is at most `T.alternation + 3` (and at most `T.alternation + 2`
whenever the root of `T` is universal). -/
theorem contraction_depth_le {c : M.Config input} (T : ForallCompTree M input c) :
    T.contraction.depth ≤ T.alternation + 3 := by
  unfold contraction alternation
  rw [OrderedTree.depth_node_le_iff (by omega)]
  intro t ht
  have h1 := (contraction_depth_aux T).1 t ht
  have h2 := alternationAux_le_of_none (some true) T
  omega

/-- If `T` starts at a universal node, `T.contraction.depth ≤ T.alternation + 2`. -/
theorem contraction_depth_le_of_univ {c : M.Config input} {q : State}
    (hq : c.state = some q) (hk : M.kind q = .univ)
    (l : ForallCompTree M input (M.stepBranch q false c))
    (r : ForallCompTree M input (M.stepBranch q true c)) :
    (ForallCompTree.univ hq hk l r).contraction.depth ≤
      (ForallCompTree.univ hq hk l r).alternation + 2 := by
  unfold contraction alternation
  simp only [alternationAux, reduceCtorEq, ↓reduceIte]
  rw [OrderedTree.depth_node_le_iff (by omega)]
  intro t ht
  simp only [collectFromUnivBlock, List.mem_append] at ht
  rcases ht with hl | hr
  · have := (contraction_depth_aux l).1 t hl
    have := le_max_left (alternationAux (some true) l) (alternationAux (some true) r)
    omega
  · have := (contraction_depth_aux r).1 t hr
    have := le_max_right (alternationAux (some true) l) (alternationAux (some true) r)
    omega

private theorem contraction_numLeaves_aux {c : M.Config input} (T : ForallCompTree M input c) :
    ((collectFromUnivBlock T).map OrderedTree.numLeaves).sum ≤ 2 ^ T.conondeterminism ∧
    (collectFromExistBlock T).numLeaves ≤ 2 ^ T.conondeterminism := by
  induction T with
  | leaf _ =>
    simp [collectFromUnivBlock, collectFromExistBlock, OrderedTree.numLeaves_nil, conondeterminism]
  | det _ _ ch ih =>
    simpa [collectFromUnivBlock, collectFromExistBlock, conondeterminism] using ih
  | exist _ _ _ ch ih =>
    refine ⟨?_, by simpa [collectFromExistBlock, conondeterminism] using ih.2⟩
    simpa [collectFromUnivBlock, conondeterminism] using ih.2
  | univ _ _ l r ihl ihr =>
    have hml : 2 ^ l.conondeterminism ≤ 2 ^ max l.conondeterminism r.conondeterminism :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hmr : 2 ^ r.conondeterminism ≤ 2 ^ max l.conondeterminism r.conondeterminism :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    have hsum : ((collectFromUnivBlock l ++ collectFromUnivBlock r).map OrderedTree.numLeaves).sum ≤
        2 ^ (1 + max l.conondeterminism r.conondeterminism) := by
      rw [List.map_append, List.sum_append, pow_add, pow_one, two_mul]
      omega
    refine ⟨hsum, ?_⟩
    simp only [collectFromExistBlock]
    cases hcs : collectFromUnivBlock l ++ collectFromUnivBlock r with
    | nil =>
      simp only [OrderedTree.numLeaves_nil]
      exact Nat.one_le_pow _ _ (by norm_num)
    | cons a as =>
      rw [OrderedTree.numLeaves_node_of_ne_nil (List.cons_ne_nil a as), ← hcs]
      exact hsum

/-- The contracted tree `T.contraction` has at most `2 ^ T.conondeterminism` leaves. -/
theorem contraction_numLeaves_le {c : M.Config input} (T : ForallCompTree M input c) :
    T.contraction.numLeaves ≤ 2 ^ T.conondeterminism := by
  unfold contraction
  cases hcs : collectFromUnivBlock T with
  | nil =>
    simp only [OrderedTree.numLeaves_nil]
    exact Nat.one_le_pow _ _ (by norm_num)
  | cons a as =>
    rw [OrderedTree.numLeaves_node_of_ne_nil (List.cons_ne_nil a as), ← hcs]
    exact (contraction_numLeaves_aux T).1

end ForallCompTree

/-! ### Balanced-parentheses binary encoding of `OrderedTree` -/

/-- Balanced-parentheses (Dyck) encoding of an ordered tree: `true` opens a node and `false` closes
it. Its length is `2 * |V(T)|`. -/
@[expose] def encOrderedTreeAux : OrderedTree → List Bool
  | .node cs => true :: (cs.flatMap encOrderedTreeAux ++ [false])

theorem encOrderedTreeAux_node (cs : List OrderedTree) :
    encOrderedTreeAux (.node cs) = true :: (cs.flatMap encOrderedTreeAux ++ [false]) := by
  rw [encOrderedTreeAux]

private theorem encOrderedTreeAux_head (T : OrderedTree) :
    ∃ rest, encOrderedTreeAux T = true :: rest := by
  cases T with
  | node cs => exact ⟨cs.flatMap encOrderedTreeAux ++ [false], by simp [encOrderedTreeAux]⟩

/-- Signed nesting balance of a bitstring (`true` = `+1`, `false` = `-1`). -/
private def dyckBalance : List Bool → ℤ
  | [] => 0
  | true :: bs => 1 + dyckBalance bs
  | false :: bs => -1 + dyckBalance bs

private theorem dyckBalance_append (u v : List Bool) :
    dyckBalance (u ++ v) = dyckBalance u + dyckBalance v := by
  induction u with
  | nil => simp [dyckBalance]
  | cons b bs ih => cases b <;> simp [dyckBalance, ih] <;> ring

private theorem encOrderedTreeAux_dyck (T : OrderedTree) :
    dyckBalance (encOrderedTreeAux T) = 0 ∧
    ∀ p s, encOrderedTreeAux T = p ++ s → p ≠ [] → s ≠ [] → 0 < dyckBalance p := by
  match T with
  | .node cs =>
    have hcs : ∀ c ∈ cs,
        dyckBalance (encOrderedTreeAux c) = 0 ∧
        ∀ p s, encOrderedTreeAux c = p ++ s → p ≠ [] → s ≠ [] → 0 < dyckBalance p := by
      intro c hc
      have hdepth : c.depth < (OrderedTree.node cs).depth := OrderedTree.depth_lt_of_mem_children hc
      exact encOrderedTreeAux_dyck c
    have hflat : ∀ (l : List OrderedTree),
        (∀ c ∈ l, dyckBalance (encOrderedTreeAux c) = 0 ∧
          ∀ p s, encOrderedTreeAux c = p ++ s → p ≠ [] → s ≠ [] → 0 < dyckBalance p) →
        dyckBalance (l.flatMap encOrderedTreeAux) = 0 ∧
        ∀ p s, l.flatMap encOrderedTreeAux = p ++ s → 0 ≤ dyckBalance p := by
      intro l hl
      induction l with
      | nil =>
        refine ⟨rfl, fun p s hps => ?_⟩
        have hp : p = [] := (List.append_eq_nil_iff.mp hps.symm).1
        subst hp; simp [dyckBalance]
      | cons a as ih =>
        have ha := hl a List.mem_cons_self
        have has := ih fun c hc => hl c (List.mem_cons_of_mem _ hc)
        refine ⟨?_, fun p s hps => ?_⟩
        · rw [List.flatMap_cons, dyckBalance_append, ha.1, has.1]; ring
        · rw [List.flatMap_cons] at hps
          rcases List.append_eq_append_iff.mp hps with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩
          · rw [hr1, dyckBalance_append, ha.1, zero_add]
            exact has.2 r s hr2
          · by_cases hp : p = []
            · subst hp; simp [dyckBalance]
            · by_cases hr : r = []
              · subst hr; simp only [List.append_nil] at hr1; rw [← hr1, ha.1]
              · exact le_of_lt (ha.2 p r hr1 hp hr)
    have hf := hflat cs hcs
    constructor
    · simp only [encOrderedTreeAux]
      rw [show (true :: (cs.flatMap encOrderedTreeAux ++ [false])) =
          [true] ++ cs.flatMap encOrderedTreeAux ++ [false] by simp,
        dyckBalance_append, dyckBalance_append, hf.1]
      simp [dyckBalance]
    · intro p s hps hp hs
      cases p with
      | nil => exact absurd rfl hp
      | cons b p' =>
        simp only [encOrderedTreeAux, List.cons_append, List.cons.injEq] at hps
        obtain ⟨rfl, htail⟩ := hps
        have hs_ne : s ≠ [] := hs
        cases s using List.reverseRecOn with
        | nil => exact absurd rfl hs_ne
        | append_singleton s' x =>
          rw [← List.append_assoc] at htail
          have hpre := List.append_inj_left' htail rfl
          have hge := hf.2 p' s' hpre
          simp only [dyckBalance]
          omega
termination_by T.depth

theorem encOrderedTreeAux_prefix_inj {T₁ T₂ : OrderedTree} {s₁ s₂ : List Bool}
    (h : encOrderedTreeAux T₁ ++ s₁ = encOrderedTreeAux T₂ ++ s₂) :
    T₁ = T₂ ∧ s₁ = s₂ := by
  have hlen : (encOrderedTreeAux T₁).length = (encOrderedTreeAux T₂).length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htake : encOrderedTreeAux T₂ = encOrderedTreeAux T₁ ++
          (encOrderedTreeAux T₂).drop (encOrderedTreeAux T₁).length := by
        have hpre := congrArg (List.take (encOrderedTreeAux T₁).length) h
        rw [List.take_left, List.take_append_of_le_length (le_of_lt hlt)] at hpre
        conv_lhs =>
          rw [← List.take_append_drop (encOrderedTreeAux T₁).length (encOrderedTreeAux T₂)]
        rw [← hpre]
      have hne1 : encOrderedTreeAux T₁ ≠ [] := by
        obtain ⟨r, hr⟩ := encOrderedTreeAux_head T₁; rw [hr]; simp
      have hne2 : (encOrderedTreeAux T₂).drop (encOrderedTreeAux T₁).length ≠ [] := by
        simp only [ne_eq, List.drop_eq_nil_iff]; omega
      have hpos := (encOrderedTreeAux_dyck T₂).2 _ _ htake hne1 hne2
      have h0 := (encOrderedTreeAux_dyck T₁).1
      omega
    · have htake : encOrderedTreeAux T₁ = encOrderedTreeAux T₂ ++
          (encOrderedTreeAux T₁).drop (encOrderedTreeAux T₂).length := by
        have hpre := congrArg (List.take (encOrderedTreeAux T₂).length) h
        rw [List.take_append_of_le_length (le_of_lt hgt), List.take_left] at hpre
        conv_lhs =>
          rw [← List.take_append_drop (encOrderedTreeAux T₂).length (encOrderedTreeAux T₁)]
        rw [hpre]
      have hne1 : encOrderedTreeAux T₂ ≠ [] := by
        obtain ⟨r, hr⟩ := encOrderedTreeAux_head T₂; rw [hr]; simp
      have hne2 : (encOrderedTreeAux T₁).drop (encOrderedTreeAux T₂).length ≠ [] := by
        simp only [ne_eq, List.drop_eq_nil_iff]; omega
      have hpos := (encOrderedTreeAux_dyck T₁).2 _ _ htake hne1 hne2
      have h0 := (encOrderedTreeAux_dyck T₂).1
      omega
  have heq_enc : encOrderedTreeAux T₁ = encOrderedTreeAux T₂ := List.append_inj_left h hlen
  have heq_s : s₁ = s₂ := List.append_inj_right h hlen
  refine ⟨?_, heq_s⟩
  match T₁, T₂ with
  | .node cs₁, .node cs₂ =>
    simp only [encOrderedTreeAux, List.cons.injEq] at heq_enc
    have hflat : cs₁.flatMap encOrderedTreeAux = cs₂.flatMap encOrderedTreeAux :=
      List.append_inj_left' heq_enc.2 rfl
    suffices hlist : ∀ (l₁ l₂ : List OrderedTree),
        (∀ c ∈ l₁, c.depth < (OrderedTree.node cs₁).depth) →
        l₁.flatMap encOrderedTreeAux = l₂.flatMap encOrderedTreeAux → l₁ = l₂ by
      exact congrArg OrderedTree.node
        (hlist cs₁ cs₂ (fun c hc => OrderedTree.depth_lt_of_mem_children hc) hflat)
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ hl
      cases l₂ with
      | nil => rfl
      | cons b bs =>
        simp only [List.flatMap_nil, List.flatMap_cons] at hl
        obtain ⟨r, hr⟩ := encOrderedTreeAux_head b
        rw [hr] at hl
        simp at hl
    | cons a as ih =>
      intro l₂ hdep hl
      cases l₂ with
      | nil =>
        simp only [List.flatMap_nil, List.flatMap_cons] at hl
        obtain ⟨r, hr⟩ := encOrderedTreeAux_head a
        rw [hr] at hl
        simp at hl
      | cons b bs =>
        simp only [List.flatMap_cons] at hl
        have hdepth : a.depth < (OrderedTree.node cs₁).depth := hdep a List.mem_cons_self
        obtain ⟨hab, hrest⟩ := encOrderedTreeAux_prefix_inj hl
        subst hab
        exact congrArg (List.cons a)
          (ih bs (fun c hc => hdep c (List.mem_cons_of_mem _ hc)) hrest)
termination_by T₁.depth

/-- Injective balanced-parentheses binary encoding of `OrderedTree`. -/
@[expose] def encOrderedTree : OrderedTree ↪ List Bool where
  toFun := encOrderedTreeAux
  inj' T₁ T₂ h := (encOrderedTreeAux_prefix_inj (s₁ := []) (s₂ := []) (by simpa using h)).1

/-! ### Resource-bounded AROSM decision and regular AROSMs -/

/-- An AROSM `M` **decides** `A` (encoded via `enc`) within resource bounds `(S, St, N, C, Alt)`
(`arXiv:2208.12543` Section 4.1, line 449). -/
@[expose] def AROSMDecidesWith {k : ℕ} {State α : Type} (M : AROSM k State)
    (enc : α ↪ List Bool) (A : Set α) (S St N C Alt : α → ℕ) : Prop :=
  ∀ a : α, a ∈ A ↔
    ∃ T : ForallCompTree M (enc a) (M.initCfg (enc a)),
      T.Accepting ∧
      T.workingSpace ≤ S a ∧
      T.stackSize ≤ St a ∧
      T.nondeterminism ≤ N a ∧
      T.conondeterminism ≤ C a ∧
      T.alternation ≤ Alt a

/-- An AROSM `M` decides `(A, κ)` within the exact **Theorem `thm:machine-characterization`**
resource bounds (`arXiv:2208.12543` line 458): working space `f(k) + d * (log₂ n + 1)`, stack size
`f(k) * (log₂ n + 1)`, nondeterminism `f(k) * (log₂ n + 1)`, conondeterminism
`f(k) + d * (log₂ n + 1)`, and alternation `f(k)`, for some computable `f : ℕ → ℕ` and constant
`d : ℕ`. -/
@[expose] def AROSMDecidesInXSLPBounds {k : ℕ} {State α : Type} (M : AROSM k State)
    (enc : α ↪ List Bool) (κ : α → ℕ) (A : Set α) : Prop :=
  ∃ (f : ℕ → ℕ) (d : ℕ), ComputableNat f ∧
    AROSMDecidesWith M enc A
      (fun a => f (κ a) + d * (Nat.log2 (enc a).length + 1))
      (fun a => f (κ a) * (Nat.log2 (enc a).length + 1))
      (fun a => f (κ a) * (Nat.log2 (enc a).length + 1))
      (fun a => f (κ a) + d * (Nat.log2 (enc a).length + 1))
      (fun a => f (κ a))

/-- Condition `(2)` of **Theorem `thm:machine-characterization`**: `A` is decided by some
finite-state AROSM within the XSLP resource bounds. -/
@[expose] def DecidedByXSLPAROSM {α : Type} (enc : α ↪ List Bool) (κ : α → ℕ)
    (A : Set α) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : AROSM k State),
    AROSMDecidesInXSLPBounds M enc κ A

/-- A **regular AROSM** (`arXiv:2208.12543` Section 4.1, Definition at lines 512–518) deciding
`(A, κ)` within the XSLP resource bounds: its starting state is non-existential (root of the
initial universal block), it decides `A` within the XSLP bounds, and there is a `ComputableInPL`
family of ordered trees `T_{n, k}` of depth at most `f(k)` such that every yes-instance `a ∈ A`
has an accepting resource-bounded `∀` computation tree whose contraction is `T_{|enc a|, κ a}`. -/
@[expose] def IsRegularAROSM {k : ℕ} {State α : Type} (M : AROSM k State)
    (enc : α ↪ List Bool) (κ : α → ℕ) (A : Set α) : Prop :=
  M.kind M.q₀ ≠ .exist ∧
  ∃ (Tfam : ℕ × ℕ → OrderedTree) (f : ℕ → ℕ) (d : ℕ),
    ComputableNat f ∧
    ComputableInPL Tfam (encPair encUnary encNat) encOrderedTree Prod.snd ∧
    (∀ n k', (Tfam (n, k')).depth ≤ f k') ∧
    AROSMDecidesWith M enc A
      (fun a => f (κ a) + d * (Nat.log2 (enc a).length + 1))
      (fun a => f (κ a) * (Nat.log2 (enc a).length + 1))
      (fun a => f (κ a) * (Nat.log2 (enc a).length + 1))
      (fun a => f (κ a) + d * (Nat.log2 (enc a).length + 1))
      (fun a => f (κ a)) ∧
    (∀ a : α, a ∈ A →
      ∃ T : ForallCompTree M (enc a) (M.initCfg (enc a)),
        T.Accepting ∧
        T.contraction = Tfam ((enc a).length, κ a) ∧
        T.workingSpace ≤ f (κ a) + d * (Nat.log2 (enc a).length + 1) ∧
        T.stackSize ≤ f (κ a) * (Nat.log2 (enc a).length + 1) ∧
        T.nondeterminism ≤ f (κ a) * (Nat.log2 (enc a).length + 1) ∧
        T.conondeterminism ≤ f (κ a) + d * (Nat.log2 (enc a).length + 1) ∧
        T.alternation ≤ f (κ a))

/-- Every regular AROSM in XSLP bounds decides `A` in XSLP bounds. -/
theorem IsRegularAROSM.decidesInXSLPBounds {k : ℕ} {State α : Type} {M : AROSM k State}
    {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α}
    (h : IsRegularAROSM M enc κ A) :
    AROSMDecidesInXSLPBounds M enc κ A := by
  obtain ⟨_, _, f, d, hf, _, _, hdec, _⟩ := h
  exact ⟨f, d, hf, hdec⟩

end

end Papers.arxiv_2208_12543
