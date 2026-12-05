module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Moss, Brynn Harrington, Emily Hoppe,
   "Parsing Expression GLL", arXiv:2205.04600, https://arxiv.org/abs/2205.04600. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04600.BSR

/-!
# FailCRF and the PEGLL Parsing Algorithm

Formalization of Section 4 (Figures 2–8 and 11, `main.tex:114-310`, `351-386`) of Moss,
Harrington, and Hoppe, *Parsing Expression GLL* (`arXiv:2205.04600`), implementing the FailCRF
data structure (with labeled match and fail edges), descriptor queue `R`, seen-descriptor cache
`U`, popped cache, BSR set `T`, code-generation transitions for ordered choice, empty rules,
sequences, atomic expressions (`a`, `Y`, `&Y`, `!Y`), and unordered choice (`fail`/`pass`
duplication).

## Main definitions

- `Papers.arxiv_2205_04600.Descriptor`, `PopEntry`, `CRFTarget`, `PEGLLState`: runtime state
  of the PEGLL parser (Figures 2, 7, 8).
- `Papers.arxiv_2205_04600.addDesc`, `addNt`, `addMatch`, `addFail`, `call`, `rtn`:
  FailCRF and descriptor-queue management primitives (Figures 7–8).
- `Papers.arxiv_2205_04600.processDesc`, `stepDesc`, `runFuel`, `extractResult`:
  single-slot transition, main loop, fuel-bounded execution, and maximal-extent result extraction
  (Figures 2–6, 11).
- `Papers.arxiv_2205_04600.validSlots` and `validDescriptors`: explicit finite state space for
  finite grammars and finite input strings.

## Main results

- Semantic branch and field-projection API lemmas for all FailCRF and main-loop operations.
- `Papers.arxiv_2205_04600.stepDesc_le` and `runFuel_le`: monotonicity of `seen`, `bsr`,
  `crfNodes`, `matchEdges`, `failEdges`, and `popped`.
- `Papers.arxiv_2205_04600.extractResult_eq_none_iff` and `extractResult_eq_some_iff`: exact
  characterization of Figure 2's maximal-extent match extraction (`main.tex:134-138`).
-/

public section

namespace Papers.arxiv_2205_04600

universe u v

/-- A slot descriptor `(L, c_U, c_I)` queued in `R` and cached in `U` (Figure 2 `main.tex:126`,
Figure 8 `main.tex:302`). -/
@[ext]
structure Descriptor (NT : Type v) : Type v where
  /-- Grammar slot `L`. -/
  slot : Slot NT
  /-- Input index `c_U` where the current nonterminal began matching. -/
  cU : ℕ
  /-- Current input index `c_I`. -/
  cI : ℕ
  deriving Repr

/-- Computable `DecidableEq` on `Descriptor`. -/
instance {NT : Type v} [DecidableEq NT] : DecidableEq (Descriptor NT) := fun a b ↦
  match a, b with
  | ⟨s₁, u₁, i₁⟩, ⟨s₂, u₂, i₂⟩ =>
    if h : s₁ = s₂ ∧ u₁ = u₂ ∧ i₁ = i₂ then
      isTrue (by rcases h with ⟨rfl, rfl, rfl⟩; rfl)
    else isFalse (by intro he; cases he; exact h ⟨rfl, rfl, rfl⟩)

/-- An entry `(X, j, h)` in the popped cache (Figure 7 `main.tex:227`, `242`, `257`), where
`result = some h` indicates a match ending at `h` and `result = none` indicates `fail`. -/
@[ext]
structure PopEntry (NT : Type v) : Type v where
  /-- Nonterminal `X`. -/
  nt : NT
  /-- Starting input position `j`. -/
  pos : ℕ
  /-- Match right extent `some h`, or `none` for `fail`. -/
  result : Option ℕ
  deriving Repr

/-- Computable `DecidableEq` on `PopEntry`. -/
instance {NT : Type v} [DecidableEq NT] : DecidableEq (PopEntry NT) := fun a b ↦
  match a, b with
  | ⟨n₁, p₁, r₁⟩, ⟨n₂, p₂, r₂⟩ =>
    if h : n₁ = n₂ ∧ p₁ = p₂ ∧ r₁ = r₂ then
      isTrue (by rcases h with ⟨rfl, rfl, rfl⟩; rfl)
    else isFalse (by intro he; cases he; exact h ⟨rfl, rfl, rfl⟩)

/-- A FailCRF return continuation node `(L, i)` (Figure 7 `main.tex:233-234`). -/
@[ext]
structure CRFTarget (NT : Type v) : Type v where
  /-- Return grammar slot `L`. -/
  slot : Slot NT
  /-- Caller's starting index `i`. -/
  left : ℕ
  deriving Repr

/-- Computable `DecidableEq` on `CRFTarget`. -/
instance {NT : Type v} [DecidableEq NT] : DecidableEq (CRFTarget NT) := fun a b ↦
  match a, b with
  | ⟨s₁, l₁⟩, ⟨s₂, l₂⟩ =>
    if h : s₁ = s₂ ∧ l₁ = l₂ then
      isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
    else isFalse (by intro he; cases he; exact h ⟨rfl, rfl⟩)

/-- Complete mutable state of the PEGLL parser (Figures 2, 7, 8). -/
@[ext]
structure PEGLLState (NT : Type v) : Type v where
  /-- Pending descriptor queue `R`. -/
  queue : List (Descriptor NT)
  /-- Cache `U` of previously seen descriptors. -/
  seen : List (Descriptor NT)
  /-- Binary Subtree Representation set `T`. -/
  bsr : List (BSRElem NT)
  /-- Created FailCRF call nodes `(X, j)`. -/
  crfNodes : List (NT × ℕ)
  /-- Labeled match edges `(X, j) →_m (L_m, i)` in the FailCRF (`main.tex:220`). -/
  matchEdges : List ((NT × ℕ) × CRFTarget NT)
  /-- Labeled fail edges `(X, j) →_f (L_f, i)` in the FailCRF (`main.tex:220`). -/
  failEdges : List ((NT × ℕ) × CRFTarget NT)
  /-- Popped cache of returned `(X, j, h)` results (`main.tex:227`). -/
  popped : List (PopEntry NT)
  deriving DecidableEq, Repr

/-- Deduplicating insertion into a list. -/
@[expose]
def addUnique {α : Type*} [DecidableEq α] (x : α) (l : List α) : List α :=
  if x ∈ l then l else x :: l

/-- Membership characterization for `addUnique`. -/
@[simp]
theorem mem_addUnique {α : Type*} [DecidableEq α] {x y : α} {l : List α} :
    y ∈ addUnique x l ↔ y = x ∨ y ∈ l := by
  unfold addUnique
  by_cases hx : x ∈ l
  · simp only [hx, ↓reduceIte]
    exact ⟨Or.inr, fun h ↦ h.elim (fun heq ↦ heq ▸ hx) id⟩
  · simp only [hx, ↓reduceIte, List.mem_cons]

/-- `l` is a subset of `addUnique x l`. -/
theorem subset_addUnique {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    l ⊆ addUnique x l :=
  fun _ hy ↦ mem_addUnique.mpr (Or.inr hy)

/-- Initial empty state `(R = ∅, U = ∅, T = ∅, ...)` (Figure 2 `main.tex:123`). -/
@[expose]
def PEGLLState.empty {NT : Type v} : PEGLLState NT where
  queue := []
  seen := []
  bsr := []
  crfNodes := []
  matchEdges := []
  failEdges := []
  popped := []

section CoreOps

variable {T : Type u} {NT : Type v} [DecidableEq NT]

/-- Initial grammar slot of the first alternate of nonterminal `X` (Figure 3 `main.tex:150`,
Figure 8 `main.tex:298`, Figure 11 `main.tex:366`). -/
@[expose]
def firstSlot (G : PEGLLGrammar T NT) (X : NT) : Slot NT :=
  if (G.rules X).alts.isEmpty then
    .failSlot X
  else
    match (G.rules X).kind with
    | .ordered => .alt X .std 0 0
    | .unordered => .alt X .uFail 0 0

/-- Failure continuation slot `L_f` for alternate `altIdx` of `X` in mode `mode`
(Figure 3 `main.tex:151,157`; Figure 11 `main.tex:367,372,379`). Returns `none` only for the
final `uPass` alternate of an unordered choice, which terminates silently (`main.tex:359`). -/
@[expose]
def failurePath (G : PEGLLGrammar T NT) (X : NT) (mode : AltMode) (altIdx : ℕ) :
    Option (Slot NT) :=
  if altIdx + 1 < (G.rules X).alts.length then
    some (.alt X mode (altIdx + 1) 0)
  else
    match mode with
    | .std => some (.failSlot X)
    | .uFail => some (.failSlot X)
    | .uPass => none

/-- Next pass-mode alternate enqueued after a successful match of an unordered-choice alternate
(Figure 11 `main.tex:369,374`). Returns `none` for ordered choice or the final alternate. -/
@[expose]
def passNext (G : PEGLLGrammar T NT) (X : NT) (mode : AltMode) (altIdx : ℕ) :
    Option (Slot NT) :=
  match mode with
  | .std => none
  | .uFail | .uPass =>
    if altIdx + 1 < (G.rules X).alts.length then
      some (.alt X .uPass (altIdx + 1) 0)
    else
      none

/-- Whether slot `L` has a lookahead atom (`&Y` or `!Y`) immediately before the dot
(Figure 8 `main.tex:282,290`). -/
@[expose]
def isLookaheadBeforeDot (G : PEGLLGrammar T NT) : Slot NT → Bool
  | .alt X _ altIdx (d + 1) =>
    match ((G.rules X).alts[altIdx]?).bind (·[d]?) with
    | some (.andNt _) => true
    | some (.notNt _) => true
    | _ => false
  | _ => false

/-- Whether slot `L` is an alternate entry / failure-path target (dot at 0 or `· ∅`), rather than
a post-atom continuation slot (`dot > 0`). -/
@[expose]
def isFailureTarget : Slot NT → Bool
  | .alt _ _ _ 0 => true
  | .failSlot _ => true
  | _ => false

/-- `addDesc(L, i, h)` (Figure 8 `main.tex:302-307`): enqueues `d` into `R` and records it in `U`
if not already seen. -/
@[expose]
def addDesc (st : PEGLLState NT) (d : Descriptor NT) : PEGLLState NT :=
  if d ∈ st.seen then st
  else { st with queue := d :: st.queue, seen := d :: st.seen }

/-- `addNt(X, i)` (Figure 8 `main.tex:297-300`): enqueues the initial slot of the first alternate
of `X` at `(i, i)`. -/
@[expose]
def addNt (G : PEGLLGrammar T NT) (st : PEGLLState NT) (X : NT) (i : ℕ) : PEGLLState NT :=
  addDesc st ⟨firstSlot G X, i, i⟩

/-- `addMatch(L, i, j, h)` (Figure 8 `main.tex:280-287`, with clarified handling of failure-path
targets from negative lookahead `main.tex:214` and zero-consumption BSR span `(L, i, j, j)` for
lookahead). -/
@[expose]
def addMatch (G : PEGLLGrammar T NT) (st : PEGLLState NT) (L : Slot NT) (i j h : ℕ) :
    PEGLLState NT :=
  if isFailureTarget L then
    addDesc st ⟨L, i, i⟩
  else if isLookaheadBeforeDot G L then
    addDesc { st with bsr := addUnique ⟨L, i, j, j⟩ st.bsr } ⟨L, i, j⟩
  else
    addDesc { st with bsr := addUnique ⟨L, i, j, h⟩ st.bsr } ⟨L, i, h⟩

/-- `addFail(L, i, j)` (Figure 8 `main.tex:289-295`, recording the zero-consumption BSR element
`(L, i, j, j)` when `L` advances past a negative lookahead `!Y`). -/
@[expose]
def addFail (G : PEGLLGrammar T NT) (st : PEGLLState NT) (L : Slot NT) (i j : ℕ) :
    PEGLLState NT :=
  if isLookaheadBeforeDot G L then
    addDesc { st with bsr := addUnique ⟨L, i, j, j⟩ st.bsr } ⟨L, i, j⟩
  else
    addDesc st ⟨L, i, i⟩

/-- Stage 1 of `call`: ensures FailCRF node `(X, j)` exists, enqueuing `addNt(X, j)` if new
(Figure 7 `main.tex:235-238`). -/
@[expose]
def callEnsureNode (G : PEGLLGrammar T NT) (st : PEGLLState NT) (X : NT) (j : ℕ) :
    PEGLLState NT :=
  if (X, j) ∈ st.crfNodes then st
  else addNt G { st with crfNodes := (X, j) :: st.crfNodes } X j

/-- Stage 2 of `call`: installs match edge `(X, j) →_m (L_m, i)` and replays popped matches
(Figure 7 `main.tex:240-245`). -/
@[expose]
def callAddMatchEdge (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    (Lm : Slot NT) (X : NT) (i j : ℕ) : PEGLLState NT :=
  let edge : (NT × ℕ) × CRFTarget NT := ((X, j), ⟨Lm, i⟩)
  if edge ∈ st.matchEdges then st
  else
    let st' := { st with matchEdges := edge :: st.matchEdges }
    st'.popped.foldl (fun acc p ↦
      if p.nt = X ∧ p.pos = j then
        match p.result with
        | some h => addMatch G acc Lm i j h
        | none => acc
      else acc) st'

/-- Stage 3 of `call`: installs fail edge `(X, j) →_f (L_f, i)` and replays popped failures
(Figure 7 `main.tex:247-252`). -/
@[expose]
def callAddFailEdge (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    (Lf : Slot NT) (X : NT) (i j : ℕ) : PEGLLState NT :=
  let edge : (NT × ℕ) × CRFTarget NT := ((X, j), ⟨Lf, i⟩)
  if edge ∈ st.failEdges then st
  else
    let st' := { st with failEdges := edge :: st.failEdges }
    st'.popped.foldl (fun acc p ↦
      if p.nt = X ∧ p.pos = j ∧ p.result = none then
        addFail G acc Lf i j
      else acc) st'

/-- `call(L_m, L_f, X, i, j)` (Figure 7 `main.tex:232-254`). -/
@[expose]
def call (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    (mTarget fTarget : Option (Slot NT)) (X : NT) (i j : ℕ) : PEGLLState NT :=
  let st₁ := callEnsureNode G st X j
  let st₂ := match mTarget with
    | none => st₁
    | some Lm => callAddMatchEdge G st₁ Lm X i j
  match fTarget with
  | none => st₂
  | some Lf => callAddFailEdge G st₂ Lf X i j

/-- `rtn(X, j, h)` (Figure 7 `main.tex:256-267`, filtering FailCRF children by labeled match vs.
fail edge per `main.tex:220-222`). -/
@[expose]
def rtn (G : PEGLLGrammar T NT) (st : PEGLLState NT) (X : NT) (j : ℕ) (res : Option ℕ) :
    PEGLLState NT :=
  let entry : PopEntry NT := ⟨X, j, res⟩
  if entry ∈ st.popped then st
  else
    let st₁ := { st with popped := entry :: st.popped }
    match res with
    | some h =>
      st₁.matchEdges.foldl (fun acc e ↦
        if e.1 = (X, j) then addMatch G acc e.2.slot e.2.left j h else acc) st₁
    | none =>
      st₁.failEdges.foldl (fun acc e ↦
        if e.1 = (X, j) then addFail G acc e.2.slot e.2.left j else acc) st₁

/-- Initial PEGLL state after `addNt(S, 0)` (Figure 2 `main.tex:123-124`). -/
@[expose]
def initState (G : PEGLLGrammar T NT) : PEGLLState NT :=
  addNt G PEGLLState.empty G.start 0

/-- Explicit finite list of all valid grammar slots over a finite list `nts` of nonterminals. -/
@[expose]
def validSlots (G : PEGLLGrammar T NT) (nts : List NT) : List (Slot NT) :=
  nts.flatMap fun X ↦
    .failSlot X ::
    (List.range (G.rules X).alts.length).flatMap fun a ↦
      let len := ((G.rules X).alts[a]?).map List.length |>.getD 0
      [AltMode.std, AltMode.uFail, AltMode.uPass].flatMap fun m ↦
        .emptyDone X m a :: (List.range (len + 1)).map fun d ↦ .alt X m a d

/-- Explicit finite list of all reachable descriptor candidates over `nts` and input length `n`. -/
@[expose]
def validDescriptors (G : PEGLLGrammar T NT) (nts : List NT) (n : ℕ) : List (Descriptor NT) :=
  (validSlots G nts).flatMap fun L ↦
    (List.range (n + 1)).flatMap fun cU ↦
      (List.range (n + 1)).map fun cI ↦ ⟨L, cU, cI⟩

end CoreOps

section Execution

variable {T : Type u} {NT : Type v} [DecidableEq T] [DecidableEq NT]

/-- Executes a single popped descriptor `d` against input `s` (Figures 3, 4, 5, 6, and 11,
`main.tex:147-217`, `363-386`). -/
@[expose]
def processDesc (G : PEGLLGrammar T NT) (s : List T) (st : PEGLLState NT)
    (d : Descriptor NT) : PEGLLState NT :=
  match d.slot with
  | .failSlot X => rtn G st X d.cU none
  | .emptyDone _ _ _ => st
  | .alt X mode altIdx dot =>
    match (G.rules X).alts[altIdx]? with
    | none => st
    | some seq =>
      match seq[dot]? with
      | none =>
        let bsr' :=
          if seq.isEmpty then
            addUnique ⟨.emptyDone X mode altIdx, d.cU, d.cI, d.cI⟩ st.bsr
          else st.bsr
        let st₁ := { st with bsr := bsr' }
        let st₂ := rtn G st₁ X d.cU (some d.cI)
        match passNext G X mode altIdx with
        | none => st₂
        | some Lp => addDesc st₂ ⟨Lp, d.cU, d.cU⟩
      | some atom =>
        let Lnext : Slot NT := .alt X mode altIdx (dot + 1)
        let Lf : Option (Slot NT) := failurePath G X mode altIdx
        match atom with
        | .term a =>
          if s[d.cI]? = some a then
            let bsr' := addUnique ⟨Lnext, d.cU, d.cI, d.cI + 1⟩ st.bsr
            addDesc { st with bsr := bsr' } ⟨Lnext, d.cU, d.cI + 1⟩
          else
            match Lf with
            | none => st
            | some slotF => addDesc st ⟨slotF, d.cU, d.cU⟩
        | .nt Y => call G st (some Lnext) Lf Y d.cU d.cI
        | .andNt Y => call G st (some Lnext) Lf Y d.cU d.cI
        | .notNt Y => call G st Lf (some Lnext) Y d.cU d.cI

/-- One iteration of the PEGLL main `while R ≠ ∅` loop (Figure 2 `main.tex:125-133`). -/
@[expose]
def stepDesc (G : PEGLLGrammar T NT) (s : List T) (st : PEGLLState NT) : PEGLLState NT :=
  match st.queue with
  | [] => st
  | d :: rest => processDesc G s { st with queue := rest } d

/-- Iterates `stepDesc` for `fuel` steps. -/
@[expose]
def runFuel (G : PEGLLGrammar T NT) (s : List T) : ℕ → PEGLLState NT → PEGLLState NT
  | 0, st => st
  | fuel + 1, st =>
    if st.queue.isEmpty then st
    else runFuel G s fuel (stepDesc G s st)

/-- Decidable check whether a BSR element is a complete match of `G.start` starting at `0`
(Figure 2 `main.tex:134`). -/
@[expose]
def isCompleteStartBSR (G : PEGLLGrammar T NT) (e : BSRElem NT) : Bool :=
  if e.slot.head = G.start ∧ e.left = 0 then
    match e.slot with
    | .emptyDone X _ a => (G.rules X).alts[a]? == some []
    | .alt X _ a d =>
      match (G.rules X).alts[a]? with
      | some seq => decide (0 < seq.length ∧ d = seq.length)
      | none => false
    | .failSlot _ => false
  else
    false

/-- Result extraction of Figure 2 (`main.tex:134-138`): returns `some k` for the maximal right
extent `k` among complete start-rule BSR elements `(S ::= α ·, 0, j, k) ∈ T`, or `none` (`fail`)
if no such element exists. -/
@[expose]
def extractResult (G : PEGLLGrammar T NT) (st : PEGLLState NT) : Option ℕ :=
  st.bsr.foldl (fun acc e ↦
    if isCompleteStartBSR G e then
      match acc with
      | none => some e.right
      | some best => some (max best e.right)
    else acc) none

end Execution

/-! ### Semantic API Lemmas for Core Operations -/

section SemanticAPI

variable {T : Type u} {NT : Type v}

/-- `firstSlot` returns `.failSlot X` when `X` has no alternates. -/
theorem firstSlot_of_alts_empty (G : PEGLLGrammar T NT) (X : NT)
    (h : (G.rules X).alts.isEmpty = true) :
    firstSlot G X = .failSlot X := by
  unfold firstSlot; simp [h]

/-- `firstSlot` returns `.alt X .std 0 0` for a nonempty ordered-choice rule. -/
theorem firstSlot_of_ordered (G : PEGLLGrammar T NT) (X : NT)
    (hne : (G.rules X).alts.isEmpty = false) (hk : (G.rules X).kind = .ordered) :
    firstSlot G X = .alt X .std 0 0 := by
  unfold firstSlot; simp [hne, hk]

/-- `firstSlot` returns `.alt X .uFail 0 0` for a nonempty unordered-choice rule. -/
theorem firstSlot_of_unordered (G : PEGLLGrammar T NT) (X : NT)
    (hne : (G.rules X).alts.isEmpty = false) (hk : (G.rules X).kind = .unordered) :
    firstSlot G X = .alt X .uFail 0 0 := by
  unfold firstSlot; simp [hne, hk]

/-- `failurePath` steps to the next alternate in the same mode when `altIdx + 1 < alts.length`. -/
theorem failurePath_of_lt (G : PEGLLGrammar T NT) (X : NT) (mode : AltMode) (altIdx : ℕ)
    (h : altIdx + 1 < (G.rules X).alts.length) :
    failurePath G X mode altIdx = some (.alt X mode (altIdx + 1) 0) := by
  unfold failurePath; simp [h]

/-- `failurePath` on the final ordered-choice alternate goes to `.failSlot X`. -/
theorem failurePath_std_of_ge (G : PEGLLGrammar T NT) (X : NT) (altIdx : ℕ)
    (h : ¬(altIdx + 1 < (G.rules X).alts.length)) :
    failurePath G X .std altIdx = some (.failSlot X) := by
  unfold failurePath; simp [h]

/-- `failurePath` on the final fail-mode unordered alternate goes to `.failSlot X`. -/
theorem failurePath_uFail_of_ge (G : PEGLLGrammar T NT) (X : NT) (altIdx : ℕ)
    (h : ¬(altIdx + 1 < (G.rules X).alts.length)) :
    failurePath G X .uFail altIdx = some (.failSlot X) := by
  unfold failurePath; simp [h]

/-- `failurePath` on the final pass-mode unordered alternate terminates (`none`). -/
theorem failurePath_uPass_of_ge (G : PEGLLGrammar T NT) (X : NT) (altIdx : ℕ)
    (h : ¬(altIdx + 1 < (G.rules X).alts.length)) :
    failurePath G X .uPass altIdx = none := by
  unfold failurePath; simp [h]

/-- `passNext` is always `none` in ordered-choice mode `.std`. -/
@[simp]
theorem passNext_std (G : PEGLLGrammar T NT) (X : NT) (altIdx : ℕ) :
    passNext G X .std altIdx = none := rfl

/-- `passNext` advances to `.uPass (altIdx + 1) 0` from `.uFail` when another alternate exists. -/
theorem passNext_uFail_of_lt (G : PEGLLGrammar T NT) (X : NT) (altIdx : ℕ)
    (h : altIdx + 1 < (G.rules X).alts.length) :
    passNext G X .uFail altIdx = some (.alt X .uPass (altIdx + 1) 0) := by
  unfold passNext; simp [h]

/-- `passNext` is `none` on the final `.uFail` alternate. -/
theorem passNext_uFail_of_ge (G : PEGLLGrammar T NT) (X : NT) (altIdx : ℕ)
    (h : ¬(altIdx + 1 < (G.rules X).alts.length)) :
    passNext G X .uFail altIdx = none := by
  unfold passNext; simp [h]

/-- `passNext` advances to `.uPass (altIdx + 1) 0` from `.uPass` when another alternate exists. -/
theorem passNext_uPass_of_lt (G : PEGLLGrammar T NT) (X : NT) (altIdx : ℕ)
    (h : altIdx + 1 < (G.rules X).alts.length) :
    passNext G X .uPass altIdx = some (.alt X .uPass (altIdx + 1) 0) := by
  unfold passNext; simp [h]

/-- `passNext` is `none` on the final `.uPass` alternate. -/
theorem passNext_uPass_of_ge (G : PEGLLGrammar T NT) (X : NT) (altIdx : ℕ)
    (h : ¬(altIdx + 1 < (G.rules X).alts.length)) :
    passNext G X .uPass altIdx = none := by
  unfold passNext; simp [h]

/-- `isLookaheadBeforeDot` is `false` on `.failSlot`. -/
@[simp]
theorem isLookaheadBeforeDot_failSlot (G : PEGLLGrammar T NT) (X : NT) :
    isLookaheadBeforeDot G (.failSlot X) = false := rfl

/-- `isLookaheadBeforeDot` is `false` on `.emptyDone`. -/
@[simp]
theorem isLookaheadBeforeDot_emptyDone (G : PEGLLGrammar T NT) (X : NT) (m : AltMode) (a : ℕ) :
    isLookaheadBeforeDot G (.emptyDone X m a) = false := rfl

/-- `isLookaheadBeforeDot` is `false` when the dot is at position `0`. -/
@[simp]
theorem isLookaheadBeforeDot_alt_zero (G : PEGLLGrammar T NT) (X : NT) (m : AltMode) (a : ℕ) :
    isLookaheadBeforeDot G (.alt X m a 0) = false := rfl

/-- `isLookaheadBeforeDot` is `false` when the atom before the dot is a terminal. -/
theorem isLookaheadBeforeDot_alt_succ_term (G : PEGLLGrammar T NT) {X : NT} {m : AltMode}
    {a d : ℕ} {seq : List (Atom T NT)} {c : T}
    (hseq : (G.rules X).alts[a]? = some seq) (hat : seq[d]? = some (.term c)) :
    isLookaheadBeforeDot G (.alt X m a (d + 1)) = false := by
  unfold isLookaheadBeforeDot; simp [hseq, hat]

/-- `isLookaheadBeforeDot` is `false` when the atom before the dot is a plain nonterminal. -/
theorem isLookaheadBeforeDot_alt_succ_nt (G : PEGLLGrammar T NT) {X : NT} {m : AltMode}
    {a d : ℕ} {seq : List (Atom T NT)} {Y : NT}
    (hseq : (G.rules X).alts[a]? = some seq) (hat : seq[d]? = some (.nt Y)) :
    isLookaheadBeforeDot G (.alt X m a (d + 1)) = false := by
  unfold isLookaheadBeforeDot; simp [hseq, hat]

/-- `isLookaheadBeforeDot` is `true` when the atom before the dot is `&Y`. -/
theorem isLookaheadBeforeDot_alt_succ_andNt (G : PEGLLGrammar T NT) {X : NT} {m : AltMode}
    {a d : ℕ} {seq : List (Atom T NT)} {Y : NT}
    (hseq : (G.rules X).alts[a]? = some seq) (hat : seq[d]? = some (.andNt Y)) :
    isLookaheadBeforeDot G (.alt X m a (d + 1)) = true := by
  unfold isLookaheadBeforeDot; simp [hseq, hat]

/-- `isLookaheadBeforeDot` is `true` when the atom before the dot is `!Y`. -/
theorem isLookaheadBeforeDot_alt_succ_notNt (G : PEGLLGrammar T NT) {X : NT} {m : AltMode}
    {a d : ℕ} {seq : List (Atom T NT)} {Y : NT}
    (hseq : (G.rules X).alts[a]? = some seq) (hat : seq[d]? = some (.notNt Y)) :
    isLookaheadBeforeDot G (.alt X m a (d + 1)) = true := by
  unfold isLookaheadBeforeDot; simp [hseq, hat]

/-- Characterization of `isLookaheadBeforeDot G L = true`. -/
theorem isLookaheadBeforeDot_eq_true_iff (G : PEGLLGrammar T NT) (L : Slot NT) :
    isLookaheadBeforeDot G L = true ↔
      ∃ X m a d seq Y, L = .alt X m a (d + 1) ∧ (G.rules X).alts[a]? = some seq ∧
        (seq[d]? = some (.andNt Y) ∨ seq[d]? = some (.notNt Y)) := by
  cases L with
  | failSlot X => simp
  | emptyDone X m a => simp
  | alt X m a dot =>
    cases dot with
    | zero => simp
    | succ d =>
      constructor
      · intro h
        unfold isLookaheadBeforeDot at h
        dsimp only at h
        cases hseq : (G.rules X).alts[a]? with
        | none => simp [hseq] at h
        | some seq =>
          rw [hseq, Option.bind_some] at h
          cases hat : seq[d]? with
          | none => simp [hat] at h
          | some atom =>
            rw [hat] at h
            cases atom with
            | term _ => simp at h
            | nt _ => simp at h
            | andNt Y => exact ⟨X, m, a, d, seq, Y, rfl, hseq, Or.inl hat⟩
            | notNt Y => exact ⟨X, m, a, d, seq, Y, rfl, hseq, Or.inr hat⟩
      · rintro ⟨X', m', a', d', seq, Y, hEq, hseq, h | h⟩
        · cases hEq; exact isLookaheadBeforeDot_alt_succ_andNt G hseq h
        · cases hEq; exact isLookaheadBeforeDot_alt_succ_notNt G hseq h

variable [DecidableEq NT]

/-- `addDesc` is a no-op when `d` is already in `st.seen`. -/
theorem addDesc_of_mem {st : PEGLLState NT} {d : Descriptor NT} (h : d ∈ st.seen) :
    addDesc st d = st := by
  unfold addDesc; simp [h]

/-- `addDesc` prepends `d` to `queue` and `seen` when `d ∉ st.seen`. -/
theorem addDesc_of_not_mem {st : PEGLLState NT} {d : Descriptor NT} (h : d ∉ st.seen) :
    addDesc st d = { st with queue := d :: st.queue, seen := d :: st.seen } := by
  unfold addDesc; simp [h]

/-- `addNt` delegates to `addDesc` on `firstSlot G X`. -/
theorem addNt_eq_addDesc (G : PEGLLGrammar T NT) (st : PEGLLState NT) (X : NT) (i : ℕ) :
    addNt G st X i = addDesc st ⟨firstSlot G X, i, i⟩ := rfl

/-- `initState` queue contains only the start descriptor. -/
@[simp]
theorem initState_queue (G : PEGLLGrammar T NT) :
    (initState G).queue = [⟨firstSlot G G.start, 0, 0⟩] := rfl

/-- `initState` seen set contains only the start descriptor. -/
@[simp]
theorem initState_seen (G : PEGLLGrammar T NT) :
    (initState G).seen = [⟨firstSlot G G.start, 0, 0⟩] := rfl

/-- `initState` has empty BSR set. -/
@[simp]
theorem initState_bsr (G : PEGLLGrammar T NT) : (initState G).bsr = [] := rfl

/-- `initState` has no FailCRF nodes. -/
@[simp]
theorem initState_crfNodes (G : PEGLLGrammar T NT) : (initState G).crfNodes = [] := rfl

/-- `initState` has no match edges. -/
@[simp]
theorem initState_matchEdges (G : PEGLLGrammar T NT) : (initState G).matchEdges = [] := rfl

/-- `initState` has no fail edges. -/
@[simp]
theorem initState_failEdges (G : PEGLLGrammar T NT) : (initState G).failEdges = [] := rfl

/-- `initState` has empty popped cache. -/
@[simp]
theorem initState_popped (G : PEGLLGrammar T NT) : (initState G).popped = [] := rfl

/-- `addMatch` on a failure-target slot resets `c_I` to `i` without inserting a BSR element. -/
theorem addMatch_of_failureTarget (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    {L : Slot NT} (hf : isFailureTarget L = true) (i j h : ℕ) :
    addMatch G st L i j h = addDesc st ⟨L, i, i⟩ := by
  unfold addMatch; simp [hf]

/-- `addMatch` on a non-failure lookahead slot records `(L, i, j, j)` and keeps `c_I = j`. -/
theorem addMatch_of_lookahead (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    {L : Slot NT} (hf : isFailureTarget L = false) (hl : isLookaheadBeforeDot G L = true)
    (i j h : ℕ) :
    addMatch G st L i j h =
      addDesc { st with bsr := addUnique ⟨L, i, j, j⟩ st.bsr } ⟨L, i, j⟩ := by
  unfold addMatch; simp [hf, hl]

/-- `addMatch` on a normal nonterminal continuation slot records `(L, i, j, h)` and advances
`c_I` to `h`. -/
theorem addMatch_of_normal (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    {L : Slot NT} (hf : isFailureTarget L = false) (hl : isLookaheadBeforeDot G L = false)
    (i j h : ℕ) :
    addMatch G st L i j h =
      addDesc { st with bsr := addUnique ⟨L, i, j, h⟩ st.bsr } ⟨L, i, h⟩ := by
  unfold addMatch; simp [hf, hl]

/-- `addFail` on a lookahead continuation slot records `(L, i, j, j)` and keeps `c_I = j`. -/
theorem addFail_of_lookahead (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    {L : Slot NT} (hl : isLookaheadBeforeDot G L = true) (i j : ℕ) :
    addFail G st L i j =
      addDesc { st with bsr := addUnique ⟨L, i, j, j⟩ st.bsr } ⟨L, i, j⟩ := by
  unfold addFail; simp [hl]

/-- `addFail` on a non-lookahead slot resets `c_I` to `i` without modifying `bsr`. -/
theorem addFail_of_not_lookahead (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    {L : Slot NT} (hl : isLookaheadBeforeDot G L = false) (i j : ℕ) :
    addFail G st L i j = addDesc st ⟨L, i, i⟩ := by
  unfold addFail; simp [hl]

/-- `callEnsureNode` is a no-op when `(X, j)` is already in `st.crfNodes`. -/
theorem callEnsureNode_of_mem (G : PEGLLGrammar T NT) {st : PEGLLState NT} {X : NT} {j : ℕ}
    (h : (X, j) ∈ st.crfNodes) :
    callEnsureNode G st X j = st := by
  unfold callEnsureNode; simp [h]

/-- `callEnsureNode` registers `(X, j)` and calls `addNt` when `(X, j)` is new. -/
theorem callEnsureNode_of_not_mem (G : PEGLLGrammar T NT) {st : PEGLLState NT} {X : NT} {j : ℕ}
    (h : (X, j) ∉ st.crfNodes) :
    callEnsureNode G st X j = addNt G { st with crfNodes := (X, j) :: st.crfNodes } X j := by
  unfold callEnsureNode; simp [h]

/-- `callAddMatchEdge` is a no-op when the match edge already exists. -/
theorem callAddMatchEdge_of_mem (G : PEGLLGrammar T NT) {st : PEGLLState NT}
    {Lm : Slot NT} {X : NT} {i j : ℕ} (h : ((X, j), ⟨Lm, i⟩) ∈ st.matchEdges) :
    callAddMatchEdge G st Lm X i j = st := by
  unfold callAddMatchEdge; simp [h]

/-- `callAddMatchEdge` inserts a new match edge and replays popped matches for `(X, j)`. -/
theorem callAddMatchEdge_of_not_mem (G : PEGLLGrammar T NT) {st : PEGLLState NT}
    {Lm : Slot NT} {X : NT} {i j : ℕ} (h : ((X, j), ⟨Lm, i⟩) ∉ st.matchEdges) :
    callAddMatchEdge G st Lm X i j =
      st.popped.foldl (fun acc p ↦
        if p.nt = X ∧ p.pos = j then
          match p.result with
          | some h' => addMatch G acc Lm i j h'
          | none => acc
        else acc) { st with matchEdges := ((X, j), ⟨Lm, i⟩) :: st.matchEdges } := by
  unfold callAddMatchEdge; simp [h]

/-- `callAddFailEdge` is a no-op when the fail edge already exists. -/
theorem callAddFailEdge_of_mem (G : PEGLLGrammar T NT) {st : PEGLLState NT}
    {Lf : Slot NT} {X : NT} {i j : ℕ} (h : ((X, j), ⟨Lf, i⟩) ∈ st.failEdges) :
    callAddFailEdge G st Lf X i j = st := by
  unfold callAddFailEdge; simp [h]

/-- `callAddFailEdge` inserts a new fail edge and replays popped failures for `(X, j)`. -/
theorem callAddFailEdge_of_not_mem (G : PEGLLGrammar T NT) {st : PEGLLState NT}
    {Lf : Slot NT} {X : NT} {i j : ℕ} (h : ((X, j), ⟨Lf, i⟩) ∉ st.failEdges) :
    callAddFailEdge G st Lf X i j =
      st.popped.foldl (fun acc p ↦
        if p.nt = X ∧ p.pos = j ∧ p.result = none then
          addFail G acc Lf i j
        else acc) { st with failEdges := ((X, j), ⟨Lf, i⟩) :: st.failEdges } := by
  unfold callAddFailEdge; simp [h]

/-- `call` with neither match nor fail target only calls `callEnsureNode`. -/
theorem call_none_none (G : PEGLLGrammar T NT) (st : PEGLLState NT) (X : NT) (i j : ℕ) :
    call G st none none X i j = callEnsureNode G st X j := rfl

/-- `call` with match target only. -/
theorem call_some_none (G : PEGLLGrammar T NT) (st : PEGLLState NT) (Lm : Slot NT)
    (X : NT) (i j : ℕ) :
    call G st (some Lm) none X i j = callAddMatchEdge G (callEnsureNode G st X j) Lm X i j := rfl

/-- `call` with fail target only. -/
theorem call_none_some (G : PEGLLGrammar T NT) (st : PEGLLState NT) (Lf : Slot NT)
    (X : NT) (i j : ℕ) :
    call G st none (some Lf) X i j = callAddFailEdge G (callEnsureNode G st X j) Lf X i j := rfl

/-- `call` with both match and fail targets. -/
theorem call_some_some (G : PEGLLGrammar T NT) (st : PEGLLState NT) (Lm Lf : Slot NT)
    (X : NT) (i j : ℕ) :
    call G st (some Lm) (some Lf) X i j =
      callAddFailEdge G (callAddMatchEdge G (callEnsureNode G st X j) Lm X i j) Lf X i j := rfl

/-- `rtn` is a no-op when `⟨X, j, res⟩` is already in `st.popped`. -/
theorem rtn_of_mem (G : PEGLLGrammar T NT) {st : PEGLLState NT} {X : NT} {j : ℕ}
    {res : Option ℕ} (h : ⟨X, j, res⟩ ∈ st.popped) :
    rtn G st X j res = st := by
  unfold rtn; simp [h]

/-- `rtn` with a fresh match result `some h` records the pop and replays all matching
`matchEdges`. -/
theorem rtn_of_not_mem_some (G : PEGLLGrammar T NT) {st : PEGLLState NT} {X : NT} {j h : ℕ}
    (hm : ⟨X, j, some h⟩ ∉ st.popped) :
    rtn G st X j (some h) =
      st.matchEdges.foldl (fun acc e ↦
        if e.1 = (X, j) then addMatch G acc e.2.slot e.2.left j h else acc)
        { st with popped := ⟨X, j, some h⟩ :: st.popped } := by
  unfold rtn; simp [hm]

/-- `rtn` with a fresh failure result `none` records the pop and replays all matching
`failEdges`. -/
theorem rtn_of_not_mem_none (G : PEGLLGrammar T NT) {st : PEGLLState NT} {X : NT} {j : ℕ}
    (hm : ⟨X, j, none⟩ ∉ st.popped) :
    rtn G st X j none =
      st.failEdges.foldl (fun acc e ↦
        if e.1 = (X, j) then addFail G acc e.2.slot e.2.left j else acc)
        { st with popped := ⟨X, j, none⟩ :: st.popped } := by
  unfold rtn; simp [hm]

/-- `processDesc` on `.failSlot X` triggers `rtn G st X cU none`. -/
theorem processDesc_failSlot [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T)
    (st : PEGLLState NT) (X : NT) (cU cI : ℕ) :
    processDesc G s st ⟨.failSlot X, cU, cI⟩ = rtn G st X cU none := rfl

/-- `processDesc` on `.emptyDone` is a no-op. -/
theorem processDesc_emptyDone [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T)
    (st : PEGLLState NT) (X : NT) (m : AltMode) (a cU cI : ℕ) :
    processDesc G s st ⟨.emptyDone X m a, cU, cI⟩ = st := rfl

/-- `processDesc` on an out-of-bounds alternate index is a no-op. -/
theorem processDesc_alt_none [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T)
    (st : PEGLLState NT) {X : NT} {m : AltMode} {a dot cU cI : ℕ}
    (h : (G.rules X).alts[a]? = none) :
    processDesc G s st ⟨.alt X m a dot, cU, cI⟩ = st := by
  unfold processDesc; simp [h]

/-- `processDesc` at the end of an alternate (`seq[dot]? = none`) records `.emptyDone` if
`seq.isEmpty`, calls `rtn`, and enqueues `passNext` if present. -/
theorem processDesc_alt_end [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T)
    (st : PEGLLState NT) {X : NT} {m : AltMode} {a dot cU cI : ℕ} {seq : List (Atom T NT)}
    (hseq : (G.rules X).alts[a]? = some seq) (hend : seq[dot]? = none) :
    processDesc G s st ⟨.alt X m a dot, cU, cI⟩ =
      let bsr' := if seq.isEmpty then addUnique ⟨.emptyDone X m a, cU, cI, cI⟩ st.bsr else st.bsr
      let st₂ := rtn G { st with bsr := bsr' } X cU (some cI)
      match passNext G X m a with
      | none => st₂
      | some Lp => addDesc st₂ ⟨Lp, cU, cU⟩ := by
  unfold processDesc; simp [hseq, hend]

/-- `processDesc` on a matching terminal atom records the BSR element and advances `cI`. -/
theorem processDesc_alt_term_match [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T)
    (st : PEGLLState NT) {X : NT} {m : AltMode} {a dot cU cI : ℕ} {seq : List (Atom T NT)} {c : T}
    (hseq : (G.rules X).alts[a]? = some seq) (hat : seq[dot]? = some (.term c))
    (hm : s[cI]? = some c) :
    processDesc G s st ⟨.alt X m a dot, cU, cI⟩ =
      addDesc { st with bsr := addUnique ⟨.alt X m a (dot + 1), cU, cI, cI + 1⟩ st.bsr }
        ⟨.alt X m a (dot + 1), cU, cI + 1⟩ := by
  unfold processDesc; simp [hseq, hat, hm]

/-- `processDesc` on a mismatching terminal with no failure path is a no-op. -/
theorem processDesc_alt_term_fail_none [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T)
    (st : PEGLLState NT) {X : NT} {m : AltMode} {a dot cU cI : ℕ} {seq : List (Atom T NT)} {c : T}
    (hseq : (G.rules X).alts[a]? = some seq) (hat : seq[dot]? = some (.term c))
    (hm : s[cI]? ≠ some c) (hfp : failurePath G X m a = none) :
    processDesc G s st ⟨.alt X m a dot, cU, cI⟩ = st := by
  unfold processDesc; simp [hseq, hat, hm, hfp]

/-- `processDesc` on a mismatching terminal with failure path `some slotF` enqueues
`⟨slotF, cU, cU⟩`. -/
theorem processDesc_alt_term_fail_some [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T)
    (st : PEGLLState NT) {X : NT} {m : AltMode} {a dot cU cI : ℕ} {seq : List (Atom T NT)}
    {c : T} {slotF : Slot NT}
    (hseq : (G.rules X).alts[a]? = some seq) (hat : seq[dot]? = some (.term c))
    (hm : s[cI]? ≠ some c) (hfp : failurePath G X m a = some slotF) :
    processDesc G s st ⟨.alt X m a dot, cU, cI⟩ = addDesc st ⟨slotF, cU, cU⟩ := by
  unfold processDesc; simp [hseq, hat, hm, hfp]

/-- `processDesc` on a nonterminal atom `Y` invokes `call`. -/
theorem processDesc_alt_nt [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T)
    (st : PEGLLState NT) {X : NT} {m : AltMode} {a dot cU cI : ℕ} {seq : List (Atom T NT)} {Y : NT}
    (hseq : (G.rules X).alts[a]? = some seq) (hat : seq[dot]? = some (.nt Y)) :
    processDesc G s st ⟨.alt X m a dot, cU, cI⟩ =
      call G st (some (.alt X m a (dot + 1))) (failurePath G X m a) Y cU cI := by
  unfold processDesc; simp [hseq, hat]

/-- `processDesc` on a positive lookahead `&Y` invokes `call` with the same targets as `Y`. -/
theorem processDesc_alt_andNt [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T)
    (st : PEGLLState NT) {X : NT} {m : AltMode} {a dot cU cI : ℕ} {seq : List (Atom T NT)} {Y : NT}
    (hseq : (G.rules X).alts[a]? = some seq) (hat : seq[dot]? = some (.andNt Y)) :
    processDesc G s st ⟨.alt X m a dot, cU, cI⟩ =
      call G st (some (.alt X m a (dot + 1))) (failurePath G X m a) Y cU cI := by
  unfold processDesc; simp [hseq, hat]

/-- `processDesc` on a negative lookahead `!Y` swaps match and fail targets in `call`. -/
theorem processDesc_alt_notNt [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T)
    (st : PEGLLState NT) {X : NT} {m : AltMode} {a dot cU cI : ℕ} {seq : List (Atom T NT)} {Y : NT}
    (hseq : (G.rules X).alts[a]? = some seq) (hat : seq[dot]? = some (.notNt Y)) :
    processDesc G s st ⟨.alt X m a dot, cU, cI⟩ =
      call G st (failurePath G X m a) (some (.alt X m a (dot + 1))) Y cU cI := by
  unfold processDesc; simp [hseq, hat]

/-- `stepDesc` is a no-op when `st.queue = []`. -/
theorem stepDesc_of_queue_nil [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T)
    {st : PEGLLState NT} (h : st.queue = []) :
    stepDesc G s st = st := by
  unfold stepDesc; simp [h]

/-- `stepDesc` pops the head descriptor and runs `processDesc`. -/
theorem stepDesc_of_queue_cons [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T)
    {st : PEGLLState NT} {d : Descriptor NT} {rest : List (Descriptor NT)}
    (h : st.queue = d :: rest) :
    stepDesc G s st = processDesc G s { st with queue := rest } d := by
  unfold stepDesc; simp [h]

/-- `runFuel` with zero fuel returns `st` unchanged. -/
@[simp]
theorem runFuel_zero [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T) (st : PEGLLState NT) :
    runFuel G s 0 st = st := rfl

/-- `runFuel` stops immediately when `st.queue = []`. -/
theorem runFuel_succ_of_empty [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T) (fuel : ℕ)
    {st : PEGLLState NT} (h : st.queue = []) :
    runFuel G s (fuel + 1) st = st := by
  unfold runFuel; simp [h]

/-- `runFuel` executes `stepDesc` and recurses when `st.queue` is nonempty. -/
theorem runFuel_succ_of_cons [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T) (fuel : ℕ)
    {st : PEGLLState NT} {d : Descriptor NT} {rest : List (Descriptor NT)}
    (h : st.queue = d :: rest) :
    runFuel G s (fuel + 1) st = runFuel G s fuel (stepDesc G s st) := by
  rw [runFuel]
  simp [h]

end SemanticAPI

/-! ### Monotonicity, Valid State Space, and Extraction Specification -/

section Monotonicity

variable {T : Type u} {NT : Type v}

/-- Monotonicity order on `PEGLLState`: all cumulative tables (`seen`, `bsr`, `crfNodes`,
`matchEdges`, `failEdges`, `popped`) only grow. -/
structure StateLe (st₁ st₂ : PEGLLState NT) : Prop where
  seen_sub : st₁.seen ⊆ st₂.seen
  bsr_sub : st₁.bsr ⊆ st₂.bsr
  crf_sub : st₁.crfNodes ⊆ st₂.crfNodes
  match_sub : st₁.matchEdges ⊆ st₂.matchEdges
  fail_sub : st₁.failEdges ⊆ st₂.failEdges
  pop_sub : st₁.popped ⊆ st₂.popped

/-- Reflexivity of `StateLe`. -/
theorem StateLe.refl (st : PEGLLState NT) : StateLe st st :=
  ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
   List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩

/-- Transitivity of `StateLe`. -/
theorem StateLe.trans {s₁ s₂ s₃ : PEGLLState NT}
    (h₁ : StateLe s₁ s₂) (h₂ : StateLe s₂ s₃) : StateLe s₁ s₃ :=
  ⟨List.Subset.trans h₁.seen_sub h₂.seen_sub, List.Subset.trans h₁.bsr_sub h₂.bsr_sub,
   List.Subset.trans h₁.crf_sub h₂.crf_sub, List.Subset.trans h₁.match_sub h₂.match_sub,
   List.Subset.trans h₁.fail_sub h₂.fail_sub, List.Subset.trans h₁.pop_sub h₂.pop_sub⟩

/-- Helper: `foldl` of monotone state updates is monotone. -/
theorem foldl_stateLe {α : Type*} (f : PEGLLState NT → α → PEGLLState NT)
    (hf : ∀ st a, StateLe st (f st a)) (l : List α) (st : PEGLLState NT) :
    StateLe st (l.foldl f st) := by
  induction l generalizing st with
  | nil => exact StateLe.refl st
  | cons a as ih => exact (hf st a).trans (ih (f st a))

variable [DecidableEq NT]

/-- `addDesc` is monotone. -/
theorem addDesc_le (st : PEGLLState NT) (d : Descriptor NT) : StateLe st (addDesc st d) := by
  unfold addDesc
  by_cases h : d ∈ st.seen
  · simp only [h, ↓reduceIte]; exact StateLe.refl st
  · simp only [h, ↓reduceIte]
    exact ⟨List.subset_cons_of_subset _ (List.Subset.refl _),
      List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
      List.Subset.refl _, List.Subset.refl _⟩

/-- `d` belongs to `(addDesc st d).seen`. -/
theorem mem_seen_addDesc (st : PEGLLState NT) (d : Descriptor NT) : d ∈ (addDesc st d).seen := by
  unfold addDesc
  by_cases h : d ∈ st.seen
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact List.mem_cons_self

/-- `addNt` is monotone. -/
theorem addNt_le (G : PEGLLGrammar T NT) (st : PEGLLState NT) (X : NT) (i : ℕ) :
    StateLe st (addNt G st X i) :=
  addDesc_le st _

/-- `addMatch` is monotone. -/
theorem addMatch_le (G : PEGLLGrammar T NT) (st : PEGLLState NT) (L : Slot NT) (i j h : ℕ) :
    StateLe st (addMatch G st L i j h) := by
  unfold addMatch
  cases hf : isFailureTarget L with
  | true => simp only [↓reduceIte]; exact addDesc_le _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hl : isLookaheadBeforeDot G L with
    | true =>
      simp only [↓reduceIte]
      have h1 : StateLe st { st with bsr := addUnique ⟨L, i, j, j⟩ st.bsr } :=
        ⟨List.Subset.refl _, subset_addUnique _ _, List.Subset.refl _,
         List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
      exact h1.trans (addDesc_le _ _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : StateLe st { st with bsr := addUnique ⟨L, i, j, h⟩ st.bsr } :=
        ⟨List.Subset.refl _, subset_addUnique _ _, List.Subset.refl _,
         List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
      exact h1.trans (addDesc_le _ _)

/-- `addFail` is monotone. -/
theorem addFail_le (G : PEGLLGrammar T NT) (st : PEGLLState NT) (L : Slot NT) (i j : ℕ) :
    StateLe st (addFail G st L i j) := by
  unfold addFail
  cases hl : isLookaheadBeforeDot G L with
  | true =>
    simp only [↓reduceIte]
    have h1 : StateLe st { st with bsr := addUnique ⟨L, i, j, j⟩ st.bsr } :=
      ⟨List.Subset.refl _, subset_addUnique _ _, List.Subset.refl _,
       List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    exact h1.trans (addDesc_le _ _)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact addDesc_le _ _

/-- `callEnsureNode` is monotone. -/
theorem callEnsureNode_le (G : PEGLLGrammar T NT) (st : PEGLLState NT) (X : NT) (j : ℕ) :
    StateLe st (callEnsureNode G st X j) := by
  unfold callEnsureNode
  by_cases hv : (X, j) ∈ st.crfNodes
  · simp only [hv, ↓reduceIte]; exact StateLe.refl st
  · simp only [hv, ↓reduceIte]
    have ha : StateLe st { st with crfNodes := (X, j) :: st.crfNodes } :=
      ⟨List.Subset.refl _, List.Subset.refl _,
       List.subset_cons_of_subset _ (List.Subset.refl _),
       List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    exact ha.trans (addNt_le G _ X j)

/-- `callAddMatchEdge` is monotone. -/
theorem callAddMatchEdge_le (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    (Lm : Slot NT) (X : NT) (i j : ℕ) :
    StateLe st (callAddMatchEdge G st Lm X i j) := by
  unfold callAddMatchEdge
  dsimp only
  by_cases he : ((X, j), ⟨Lm, i⟩) ∈ st.matchEdges
  · simp only [he, ↓reduceIte]; exact StateLe.refl st
  · simp only [he, ↓reduceIte]
    have ha : StateLe st { st with matchEdges := ((X, j), ⟨Lm, i⟩) :: st.matchEdges } :=
      ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
       List.subset_cons_of_subset _ (List.Subset.refl _),
       List.Subset.refl _, List.Subset.refl _⟩
    refine ha.trans (foldl_stateLe _ (fun acc p ↦ ?_) _ _)
    by_cases hp : p.nt = X ∧ p.pos = j
    · rw [ite_eq_left hp]
      cases p.result with
      | none => exact StateLe.refl acc
      | some h => exact addMatch_le G acc Lm i j h
    · simp only [hp, ↓reduceIte]; exact StateLe.refl acc

/-- `callAddFailEdge` is monotone. -/
theorem callAddFailEdge_le (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    (Lf : Slot NT) (X : NT) (i j : ℕ) :
    StateLe st (callAddFailEdge G st Lf X i j) := by
  unfold callAddFailEdge
  dsimp only
  by_cases he : ((X, j), ⟨Lf, i⟩) ∈ st.failEdges
  · simp only [he, ↓reduceIte]; exact StateLe.refl st
  · simp only [he, ↓reduceIte]
    have ha : StateLe st { st with failEdges := ((X, j), ⟨Lf, i⟩) :: st.failEdges } :=
      ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
       List.subset_cons_of_subset _ (List.Subset.refl _), List.Subset.refl _⟩
    refine ha.trans (foldl_stateLe _ (fun acc p ↦ ?_) _ _)
    by_cases hp : p.nt = X ∧ p.pos = j ∧ p.result = none
    · rw [ite_eq_left hp]; exact addFail_le G acc Lf i j
    · simp only [hp, ↓reduceIte]; exact StateLe.refl acc

/-- `call` is monotone. -/
theorem call_le (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    (mTarget fTarget : Option (Slot NT)) (X : NT) (i j : ℕ) :
    StateLe st (call G st mTarget fTarget X i j) := by
  unfold call
  dsimp only
  have h1 := callEnsureNode_le G st X j
  have h2 : StateLe (callEnsureNode G st X j) (match mTarget with
      | none => callEnsureNode G st X j
      | some Lm => callAddMatchEdge G (callEnsureNode G st X j) Lm X i j) := by
    cases mTarget with
    | none => exact StateLe.refl _
    | some Lm => exact callAddMatchEdge_le G _ Lm X i j
  cases fTarget with
  | none => exact h1.trans h2
  | some Lf => exact (h1.trans h2).trans (callAddFailEdge_le G _ Lf X i j)

/-- `rtn` is monotone. -/
theorem rtn_le (G : PEGLLGrammar T NT) (st : PEGLLState NT) (X : NT) (j : ℕ) (res : Option ℕ) :
    StateLe st (rtn G st X j res) := by
  unfold rtn
  dsimp only
  by_cases hp : ⟨X, j, res⟩ ∈ st.popped
  · simp only [hp, ↓reduceIte]; exact StateLe.refl st
  · simp only [hp, ↓reduceIte]
    have ha : StateLe st { st with popped := ⟨X, j, res⟩ :: st.popped } :=
      ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
       List.Subset.refl _, List.Subset.refl _,
       List.subset_cons_of_subset _ (List.Subset.refl _)⟩
    cases res with
    | some h =>
      refine ha.trans (foldl_stateLe _ (fun acc e ↦ ?_) _ _)
      by_cases he : e.1 = (X, j)
      · simp only [he, ↓reduceIte]; exact addMatch_le G acc e.2.slot e.2.left j h
      · simp only [he, ↓reduceIte]; exact StateLe.refl acc
    | none =>
      refine ha.trans (foldl_stateLe _ (fun acc e ↦ ?_) _ _)
      by_cases he : e.1 = (X, j)
      · simp only [he, ↓reduceIte]; exact addFail_le G acc e.2.slot e.2.left j
      · simp only [he, ↓reduceIte]; exact StateLe.refl acc

/-- `processDesc` is monotone. -/
theorem processDesc_le [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T) (st : PEGLLState NT)
    (d : Descriptor NT) : StateLe st (processDesc G s st d) := by
  rcases d with ⟨slot, cU, cI⟩
  unfold processDesc
  cases slot with
  | failSlot X => exact rtn_le G st X cU none
  | emptyDone _ _ _ => exact StateLe.refl st
  | alt X mode altIdx dot =>
    dsimp only
    cases hseq : (G.rules X).alts[altIdx]? with
    | none => exact StateLe.refl st
    | some seq =>
      dsimp only
      cases hat : seq[dot]? with
      | none =>
        dsimp only
        let bsr' := if seq.isEmpty then
          addUnique ⟨.emptyDone X mode altIdx, cU, cI, cI⟩ st.bsr else st.bsr
        have h1 : StateLe st { st with bsr := bsr' } := by
          cases hne : seq.isEmpty with
          | true =>
            simp only [bsr', hne, ↓reduceIte]
            exact ⟨List.Subset.refl _, subset_addUnique _ _, List.Subset.refl _,
              List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
          | false =>
            simp only [bsr', hne, Bool.false_eq_true, ↓reduceIte]
            exact StateLe.refl st
        have h2 := h1.trans (rtn_le G _ X cU (some cI))
        cases passNext G X mode altIdx with
        | none => exact h2
        | some Lp => exact h2.trans (addDesc_le _ _)
      | some atom =>
        dsimp only
        cases atom with
        | term a =>
          by_cases hm : s[cI]? = some a
          · simp only [hm, ↓reduceIte]
            let bsr' := addUnique ⟨.alt X mode altIdx (dot + 1), cU, cI, cI + 1⟩ st.bsr
            have h1 : StateLe st { st with bsr := bsr' } :=
              ⟨List.Subset.refl _, subset_addUnique _ _, List.Subset.refl _,
               List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
            exact h1.trans (addDesc_le _ _)
          · simp only [hm, ↓reduceIte]
            cases failurePath G X mode altIdx with
            | none => exact StateLe.refl st
            | some slotF => exact addDesc_le st _
        | nt Y => exact call_le G st _ _ Y cU cI
        | andNt Y => exact call_le G st _ _ Y cU cI
        | notNt Y => exact call_le G st _ _ Y cU cI

/-- `stepDesc` is monotone. -/
theorem stepDesc_le [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T) (st : PEGLLState NT) :
    StateLe st (stepDesc G s st) := by
  unfold stepDesc
  cases st.queue with
  | nil => exact StateLe.refl st
  | cons d rest =>
    have h0 : StateLe st { st with queue := rest } :=
      ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
       List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    exact h0.trans (processDesc_le G s { st with queue := rest } d)

/-- `runFuel` is monotone. -/
theorem runFuel_le [DecidableEq T] (G : PEGLLGrammar T NT) (s : List T) (fuel : ℕ)
    (st : PEGLLState NT) : StateLe st (runFuel G s fuel st) := by
  induction fuel generalizing st with
  | zero => exact StateLe.refl st
  | succ f ih =>
    unfold runFuel
    cases hq : st.queue.isEmpty with
    | true => simp only [↓reduceIte]; exact StateLe.refl st
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (stepDesc_le G s st).trans (ih (stepDesc G s st))

end Monotonicity

section ValidSpaceAndExtract

variable {T : Type u} {NT : Type v}

/-- Membership helper for `validSlots`. -/
theorem mem_validSlots_failSlot (G : PEGLLGrammar T NT) {nts : List NT} {X : NT} (hX : X ∈ nts) :
    Slot.failSlot X ∈ validSlots G nts := by
  unfold validSlots
  rw [List.mem_flatMap]
  exact ⟨X, hX, List.mem_cons_self⟩

/-- Membership helper for `Slot.alt` in `validSlots`. -/
theorem mem_validSlots_alt (G : PEGLLGrammar T NT) {nts : List NT} {X : NT} (hX : X ∈ nts)
    (mode : AltMode) {a : ℕ} {seq : List (Atom T NT)} (halt : (G.rules X).alts[a]? = some seq)
    {d : ℕ} (hd : d ≤ seq.length) :
    Slot.alt X mode a d ∈ validSlots G nts := by
  unfold validSlots
  rw [List.mem_flatMap]
  refine ⟨X, hX, List.mem_cons_of_mem _ ?_⟩
  rw [List.mem_flatMap]
  have ha : a < (G.rules X).alts.length := by
    by_contra hge
    have hnone := List.getElem?_eq_none (Nat.not_lt.mp hge)
    rw [hnone] at halt; cases halt
  refine ⟨a, List.mem_range.mpr ha, ?_⟩
  rw [List.mem_flatMap]
  have hm : mode ∈ [AltMode.std, AltMode.uFail, AltMode.uPass] := by
    cases mode <;> simp
  refine ⟨mode, hm, List.mem_cons_of_mem _ ?_⟩
  rw [List.mem_map]
  refine ⟨d, ?_, rfl⟩
  simp only [halt, Option.map_some, Option.getD_some, List.mem_range]
  omega

/-- Membership helper for `firstSlot` in `validSlots`. -/
theorem mem_validSlots_firstSlot (G : PEGLLGrammar T NT) {nts : List NT} {X : NT} (hX : X ∈ nts) :
    firstSlot G X ∈ validSlots G nts := by
  unfold firstSlot
  cases halts : (G.rules X).alts with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    exact mem_validSlots_failSlot G hX
  | cons hd tl =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have h0 : (G.rules X).alts[0]? = some hd := by simp [halts]
    cases (G.rules X).kind <;> exact mem_validSlots_alt G hX _ h0 (Nat.zero_le _)

/-- Membership helper for `failurePath` in `validSlots`. -/
theorem mem_validSlots_failurePath (G : PEGLLGrammar T NT) {nts : List NT} {X : NT} (hX : X ∈ nts)
    (mode : AltMode) (a : ℕ) {Lf : Slot NT} (hLf : failurePath G X mode a = some Lf) :
    Lf ∈ validSlots G nts := by
  unfold failurePath at hLf
  by_cases hlt : a + 1 < (G.rules X).alts.length
  · simp only [hlt, ↓reduceIte, Option.some.injEq] at hLf
    subst hLf
    exact mem_validSlots_alt G hX mode (List.getElem?_eq_getElem hlt) (Nat.zero_le _)
  · simp only [hlt, ↓reduceIte] at hLf
    cases mode <;> simp only [Option.some.injEq] at hLf
    · subst hLf; exact mem_validSlots_failSlot G hX
    · subst hLf; exact mem_validSlots_failSlot G hX
    · cases hLf

/-- Membership helper for `passNext` in `validSlots`. -/
theorem mem_validSlots_passNext (G : PEGLLGrammar T NT) {nts : List NT} {X : NT} (hX : X ∈ nts)
    (mode : AltMode) (a : ℕ) {Lp : Slot NT} (hLp : passNext G X mode a = some Lp) :
    Lp ∈ validSlots G nts := by
  unfold passNext at hLp
  cases mode with
  | std => cases hLp
  | uFail | uPass =>
    by_cases hlt : a + 1 < (G.rules X).alts.length
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hLp
      subst hLp
      exact mem_validSlots_alt G hX .uPass (List.getElem?_eq_getElem hlt) (Nat.zero_le _)
    · simp only [hlt, ↓reduceIte] at hLp; cases hLp

/-- Membership helper for `validDescriptors`. -/
theorem mem_validDescriptors {G : PEGLLGrammar T NT} {nts : List NT} {n : ℕ}
    {d : Descriptor NT} (hL : d.slot ∈ validSlots G nts) (hcU : d.cU ≤ n) (hcI : d.cI ≤ n) :
    d ∈ validDescriptors G nts n := by
  unfold validDescriptors
  rw [List.mem_flatMap]
  refine ⟨d.slot, hL, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨d.cU, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_map]
  exact ⟨d.cI, List.mem_range.mpr (by omega), rfl⟩

variable [DecidableEq NT]

/-- Specification of `isCompleteStartBSR`: it holds iff `e` is a complete BSR element for
`G.start` starting at index `0` (`main.tex:134`). -/
theorem isCompleteStartBSR_eq_true_iff [DecidableEq T] (G : PEGLLGrammar T NT) (e : BSRElem NT) :
    isCompleteStartBSR G e = true ↔ e.slot.head = G.start ∧ e.left = 0 ∧ e.IsComplete G := by
  rcases e with ⟨slot, i, j, k⟩
  unfold isCompleteStartBSR
  dsimp only
  by_cases h0 : slot.head = G.start ∧ i = 0
  · rw [ite_eq_left h0]
    simp only [h0, true_and]
    cases slot with
    | failSlot X => simp [BSRElem.isComplete_failSlot]
    | emptyDone X mode a => simp [BSRElem.isComplete_emptyDone_iff]
    | alt X mode a d =>
      rw [BSRElem.isComplete_alt_iff]
      cases hseq : (G.rules X).alts[a]? with
      | none => simp [hseq]
      | some seq =>
        simp only [hseq, decide_eq_true_eq, Option.some.injEq]
        constructor
        · rintro ⟨hpos, rfl⟩; exact ⟨seq, rfl, hpos, rfl⟩
        · rintro ⟨seq', hEq, hpos, rfl⟩; exact ⟨hEq ▸ hpos, by rw [hEq]⟩
  · simp only [h0, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨h1, h2, _⟩
    exact h0 ⟨h1, h2⟩

private theorem foldl_extract_spec [DecidableEq T] (G : PEGLLGrammar T NT) (l : List (BSRElem NT))
    (init : Option ℕ) :
    let res := l.foldl (fun acc e ↦
      if isCompleteStartBSR G e then
        match acc with
        | none => some e.right
        | some best => some (max best e.right)
      else acc) init
    (res = none ↔ init = none ∧ ∀ e ∈ l, isCompleteStartBSR G e = false) ∧
    (∀ k, res = some k →
      (∀ b, init = some b → b ≤ k) ∧
      (∀ e ∈ l, isCompleteStartBSR G e = true → e.right ≤ k) ∧
      (init = some k ∨ ∃ e ∈ l, isCompleteStartBSR G e = true ∧ e.right = k)) := by
  induction l generalizing init with
  | nil =>
    refine ⟨by simp, fun k hk ↦ ⟨fun b hb ↦ ?_, fun _ he ↦ (by cases he), Or.inl hk⟩⟩
    rw [hb] at hk; exact Nat.le_of_eq (Option.some.inj hk)
  | cons e es ih =>
    dsimp only [List.foldl_cons]
    rcases ih (if isCompleteStartBSR G e then
        match init with
        | none => some e.right
        | some best => some (max best e.right)
      else init) with ⟨hnone, hsome⟩
    constructor
    · rw [hnone]
      cases hc : isCompleteStartBSR G e with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp, hc, true_and]
      | true =>
        simp only [↓reduceIte, List.mem_cons, forall_eq_or_imp, hc, Bool.true_eq_false, false_and,
          and_false, iff_false]
        cases init <;> simp
    · intro k hk
      rcases hsome k hk with ⟨hinit, hes, hsrc⟩
      cases hc : isCompleteStartBSR G e with
      | false =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hinit hsrc
        refine ⟨hinit, ?_, ?_⟩
        · intro e' he' hc'
          rcases List.mem_cons.mp he' with rfl | he''
          · rw [hc] at hc'; cases hc'
          · exact hes e' he'' hc'
        · rcases hsrc with h0 | ⟨e', he', hc', hr'⟩
          · exact Or.inl h0
          · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hc', hr'⟩
      | true =>
        simp only [hc, ↓reduceIte] at hinit hsrc
        cases init with
        | none =>
          refine ⟨fun _ h0 ↦ (by cases h0), ?_, ?_⟩
          · intro e' he' hc'
            rcases List.mem_cons.mp he' with rfl | he''
            · exact hinit e'.right rfl
            · exact hes e' he'' hc'
          · rcases hsrc with h0 | ⟨e', he', hc', hr'⟩
            · exact Or.inr ⟨e, List.mem_cons_self, hc, Option.some.inj h0⟩
            · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hc', hr'⟩
        | some b₀ =>
          refine ⟨fun b₁ hb₁ ↦ ?_, ?_, ?_⟩
          · cases hb₁
            exact (le_max_left b₀ e.right).trans (hinit (max b₀ e.right) rfl)
          · intro e' he' hc'
            rcases List.mem_cons.mp he' with rfl | he''
            · exact (le_max_right b₀ e'.right).trans (hinit (max b₀ e'.right) rfl)
            · exact hes e' he'' hc'
          · rcases hsrc with h0 | ⟨e', he', hc', hr'⟩
            · have hmax : max b₀ e.right = k := Option.some.inj h0
              rcases le_total b₀ e.right with hle | hge
              · rw [max_eq_right hle] at hmax
                exact Or.inr ⟨e, List.mem_cons_self, hc, hmax⟩
              · rw [max_eq_left hge] at hmax
                exact Or.inl (congrArg some hmax)
            · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hc', hr'⟩

/-- Characterization of `extractResult = none` (Figure 2 `main.tex:134-137`): `extractResult`
returns `none` (`fail`) iff no complete BSR element for `G.start` starting at `0` lies in `T`. -/
theorem extractResult_eq_none_iff [DecidableEq T] (G : PEGLLGrammar T NT) (st : PEGLLState NT) :
    extractResult G st = none ↔
      ∀ e ∈ st.bsr, ¬ (e.slot.head = G.start ∧ e.left = 0 ∧ e.IsComplete G) := by
  unfold extractResult
  rw [(foldl_extract_spec G st.bsr none).1]
  simp only [true_and]
  constructor
  · intro h e he hcomp
    have htr := (isCompleteStartBSR_eq_true_iff G e).mpr hcomp
    rw [h e he] at htr; cases htr
  · intro h e he
    cases hc : isCompleteStartBSR G e with
    | false => rfl
    | true => exact absurd ((isCompleteStartBSR_eq_true_iff G e).mp hc) (h e he)

/-- Characterization of `extractResult = some k` (Figure 2 `main.tex:134-135`): `k` is the
maximal right extent among all complete start-rule BSR elements `(S ::= α ·, 0, j, k) ∈ T`. -/
theorem extractResult_eq_some_iff [DecidableEq T] (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    (k : ℕ) :
    extractResult G st = some k ↔
      (∃ e ∈ st.bsr, e.slot.head = G.start ∧ e.left = 0 ∧ e.IsComplete G ∧ e.right = k) ∧
      (∀ e ∈ st.bsr, e.slot.head = G.start → e.left = 0 → e.IsComplete G → e.right ≤ k) := by
  constructor
  · intro hk
    rcases (foldl_extract_spec G st.bsr none).2 k hk with ⟨_, hall, hsrc⟩
    rcases hsrc with h0 | ⟨e, he, hc, hr⟩
    · cases h0
    · rcases (isCompleteStartBSR_eq_true_iff G e).mp hc with ⟨h1, h2, h3⟩
      refine ⟨⟨e, he, h1, h2, h3, hr⟩, fun e' he' h1' h2' h3' ↦
        hall e' he' ((isCompleteStartBSR_eq_true_iff G e').mpr ⟨h1', h2', h3'⟩)⟩
  · rintro ⟨⟨e, he, h1, h2, h3, hr⟩, hmax⟩
    cases hval : extractResult G st with
    | none =>
      exact absurd ⟨h1, h2, h3⟩ ((extractResult_eq_none_iff G st).mp hval e he)
    | some k' =>
      rcases (foldl_extract_spec G st.bsr none).2 k' hval with ⟨_, hall, hsrc⟩
      have hle : k ≤ k' := hr ▸ hall e he ((isCompleteStartBSR_eq_true_iff G e).mpr ⟨h1, h2, h3⟩)
      rcases hsrc with h0 | ⟨e', he', hc', hr'⟩
      · cases h0
      · rcases (isCompleteStartBSR_eq_true_iff G e').mp hc' with ⟨h1', h2', h3'⟩
        have hge : k' ≤ k := hr' ▸ hmax e' he' h1' h2' h3'
        exact congrArg some (Nat.le_antisymm hge hle)

end ValidSpaceAndExtract

end Papers.arxiv_2205_04600

end
