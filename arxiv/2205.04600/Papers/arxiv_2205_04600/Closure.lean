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

public import Papers.arxiv_2205_04600.Termination

/-!
# Fixed-Point Closure Invariants for PEGLL

Proves that at termination (`queue = []`), the final `PEGLLState` produced by `run G nts s`
satisfies exact fixed-point closure over the FailCRF (`CRFClosed`) and over every processed
descriptor (`DescProcessed`). This provides the clean denotational interface used in
`PEGCorrectness` and `CFGCorrectness` to establish soundness and completeness for PEGs,
unordered choice, and context-free grammars.

## Main definitions

- `Papers.arxiv_2205_04600.AddMatchEffect` and `AddFailEffect`: observable state effects of
  `addMatch` and `addFail`.
- `Papers.arxiv_2205_04600.DescProcessed`: exact post-execution specification of a descriptor.
- `Papers.arxiv_2205_04600.CRFClosed` and `ClosedInv`: FailCRF/popped-cache closure invariants.

## Main results

- `Papers.arxiv_2205_04600.pegll_run_closed`: at termination of `run G nts s`, the start
  descriptor is seen, `CRFClosed` holds, and every seen descriptor satisfies `DescProcessed`.
-/

public section

namespace Papers.arxiv_2205_04600

universe u v

section ClosureDefs

variable {T : Type u} {NT : Type v}

/-- Effect recorded in `st` after `addMatch G _ L i j h` has run. -/
def AddMatchEffect (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    (L : Slot NT) (i j h : ℕ) : Prop :=
  if isFailureTarget L then
    ⟨L, i, i⟩ ∈ st.seen
  else if isLookaheadBeforeDot G L then
    ⟨L, i, j, j⟩ ∈ st.bsr ∧ ⟨L, i, j⟩ ∈ st.seen
  else
    ⟨L, i, j, h⟩ ∈ st.bsr ∧ ⟨L, i, h⟩ ∈ st.seen

/-- Effect recorded in `st` after `addFail G _ L i j` has run. -/
def AddFailEffect (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    (L : Slot NT) (i j : ℕ) : Prop :=
  if isLookaheadBeforeDot G L then
    ⟨L, i, j, j⟩ ∈ st.bsr ∧ ⟨L, i, j⟩ ∈ st.seen
  else
    ⟨L, i, i⟩ ∈ st.seen

/-- Monotonicity of `AddMatchEffect` under `StateLe`. -/
theorem AddMatchEffect.mono {G : PEGLLGrammar T NT} {st₁ st₂ : PEGLLState NT}
    (hle : StateLe st₁ st₂) {L : Slot NT} {i j h : ℕ}
    (heff : AddMatchEffect G st₁ L i j h) : AddMatchEffect G st₂ L i j h := by
  unfold AddMatchEffect at heff ⊢
  cases hft : isFailureTarget L with
  | true => simp only [hft, ↓reduceIte] at heff ⊢; exact hle.seen_sub heff
  | false =>
    simp only [hft, Bool.false_eq_true, ↓reduceIte] at heff ⊢
    cases hlk : isLookaheadBeforeDot G L with
    | true =>
      simp only [hlk, ↓reduceIte] at heff ⊢
      exact ⟨hle.bsr_sub heff.1, hle.seen_sub heff.2⟩
    | false =>
      simp only [hlk, Bool.false_eq_true, ↓reduceIte] at heff ⊢
      exact ⟨hle.bsr_sub heff.1, hle.seen_sub heff.2⟩

/-- Monotonicity of `AddFailEffect` under `StateLe`. -/
theorem AddFailEffect.mono {G : PEGLLGrammar T NT} {st₁ st₂ : PEGLLState NT}
    (hle : StateLe st₁ st₂) {L : Slot NT} {i j : ℕ}
    (heff : AddFailEffect G st₁ L i j) : AddFailEffect G st₂ L i j := by
  unfold AddFailEffect at heff ⊢
  cases hlk : isLookaheadBeforeDot G L with
  | true =>
    simp only [hlk, ↓reduceIte] at heff ⊢
    exact ⟨hle.bsr_sub heff.1, hle.seen_sub heff.2⟩
  | false =>
    simp only [hlk, Bool.false_eq_true, ↓reduceIte] at heff ⊢
    exact hle.seen_sub heff

/-- Unpacking `AddMatchEffect` on a failure-path target slot (`dot = 0` or `failSlot`). -/
theorem AddMatchEffect.of_failureTarget {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    {L : Slot NT} {i j h : ℕ} (heff : AddMatchEffect G st L i j h)
    (hft : isFailureTarget L = true) :
    ⟨L, i, i⟩ ∈ st.seen := by
  unfold AddMatchEffect at heff
  simp only [hft, ↓reduceIte] at heff
  exact heff

/-- Unpacking `AddMatchEffect` on a lookahead continuation slot (`&Y` before dot). -/
theorem AddMatchEffect.of_lookahead {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    {L : Slot NT} {i j h : ℕ} (heff : AddMatchEffect G st L i j h)
    (hft : isFailureTarget L = false) (hlk : isLookaheadBeforeDot G L = true) :
    ⟨L, i, j, j⟩ ∈ st.bsr ∧ ⟨L, i, j⟩ ∈ st.seen := by
  unfold AddMatchEffect at heff
  simp only [hft, hlk, Bool.false_eq_true, ↓reduceIte] at heff
  exact heff

/-- Unpacking `AddMatchEffect` on a standard nonterminal continuation slot (`Y` before dot). -/
theorem AddMatchEffect.of_regular {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    {L : Slot NT} {i j h : ℕ} (heff : AddMatchEffect G st L i j h)
    (hft : isFailureTarget L = false) (hlk : isLookaheadBeforeDot G L = false) :
    ⟨L, i, j, h⟩ ∈ st.bsr ∧ ⟨L, i, h⟩ ∈ st.seen := by
  unfold AddMatchEffect at heff
  simp only [hft, hlk, Bool.false_eq_true, ↓reduceIte] at heff
  exact heff

/-- Unpacking `AddFailEffect` on a lookahead continuation slot (`!Y` before dot). -/
theorem AddFailEffect.of_lookahead {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    {L : Slot NT} {i j : ℕ} (heff : AddFailEffect G st L i j)
    (hlk : isLookaheadBeforeDot G L = true) :
    ⟨L, i, j, j⟩ ∈ st.bsr ∧ ⟨L, i, j⟩ ∈ st.seen := by
  unfold AddFailEffect at heff
  simp only [hlk, ↓reduceIte] at heff
  exact heff

/-- Unpacking `AddFailEffect` on a non-lookahead failure continuation slot. -/
theorem AddFailEffect.of_nonLookahead {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    {L : Slot NT} {i j : ℕ} (heff : AddFailEffect G st L i j)
    (hlk : isLookaheadBeforeDot G L = false) :
    ⟨L, i, i⟩ ∈ st.seen := by
  unfold AddFailEffect at heff
  simp only [hlk, Bool.false_eq_true, ↓reduceIte] at heff
  exact heff

/-- Statement that descriptor `d` has been executed and its effects are reflected in `st`. -/
def DescProcessed (G : PEGLLGrammar T NT) (s : List T) (st : PEGLLState NT)
    (d : Descriptor NT) : Prop :=
  match d.slot with
  | .failSlot X => ⟨X, d.cU, none⟩ ∈ st.popped
  | .emptyDone _ _ _ => True
  | .alt X mode altIdx dot =>
    match (G.rules X).alts[altIdx]? with
    | none => True
    | some seq =>
      match seq[dot]? with
      | none =>
        (seq = [] → ⟨.emptyDone X mode altIdx, d.cU, d.cI, d.cI⟩ ∈ st.bsr) ∧
        ⟨X, d.cU, some d.cI⟩ ∈ st.popped ∧
        (∀ Lp, passNext G X mode altIdx = some Lp → ⟨Lp, d.cU, d.cU⟩ ∈ st.seen)
      | some atom =>
        let Lnext : Slot NT := .alt X mode altIdx (dot + 1)
        let Lf : Option (Slot NT) := failurePath G X mode altIdx
        match atom with
        | .term a =>
          (s[d.cI]? = some a →
            ⟨Lnext, d.cU, d.cI, d.cI + 1⟩ ∈ st.bsr ∧ ⟨Lnext, d.cU, d.cI + 1⟩ ∈ st.seen) ∧
          (s[d.cI]? ≠ some a → ∀ slotF, Lf = some slotF → ⟨slotF, d.cU, d.cU⟩ ∈ st.seen)
        | .nt Y =>
          (Y, d.cI) ∈ st.crfNodes ∧
          ((Y, d.cI), ⟨Lnext, d.cU⟩) ∈ st.matchEdges ∧
          (∀ slotF, Lf = some slotF → ((Y, d.cI), ⟨slotF, d.cU⟩) ∈ st.failEdges)
        | .andNt Y =>
          (Y, d.cI) ∈ st.crfNodes ∧
          ((Y, d.cI), ⟨Lnext, d.cU⟩) ∈ st.matchEdges ∧
          (∀ slotF, Lf = some slotF → ((Y, d.cI), ⟨slotF, d.cU⟩) ∈ st.failEdges)
        | .notNt Y =>
          (Y, d.cI) ∈ st.crfNodes ∧
          (∀ slotF, Lf = some slotF → ((Y, d.cI), ⟨slotF, d.cU⟩) ∈ st.matchEdges) ∧
          ((Y, d.cI), ⟨Lnext, d.cU⟩) ∈ st.failEdges

/-- Monotonicity of `DescProcessed` under `StateLe`. -/
theorem DescProcessed.mono {G : PEGLLGrammar T NT} {s : List T} {st₁ st₂ : PEGLLState NT}
    (hle : StateLe st₁ st₂) {d : Descriptor NT}
    (hp : DescProcessed G s st₁ d) : DescProcessed G s st₂ d := by
  rcases d with ⟨slot, cU, cI⟩
  unfold DescProcessed at hp ⊢
  cases slot with
  | failSlot X => exact hle.pop_sub hp
  | emptyDone _ _ _ => trivial
  | alt X mode altIdx dot =>
    dsimp only at hp ⊢
    cases hseq : (G.rules X).alts[altIdx]? with
    | none => trivial
    | some seq =>
      simp only [hseq] at hp ⊢
      cases hat : seq[dot]? with
      | none =>
        simp only [hat] at hp ⊢
        exact ⟨fun h ↦ hle.bsr_sub (hp.1 h), hle.pop_sub hp.2.1,
          fun Lp hLp ↦ hle.seen_sub (hp.2.2 Lp hLp)⟩
      | some atom =>
        simp only [hat] at hp ⊢
        cases atom with
        | term a =>
          exact ⟨fun h ↦ ⟨hle.bsr_sub (hp.1 h).1, hle.seen_sub (hp.1 h).2⟩,
            fun h slotF hLf ↦ hle.seen_sub (hp.2 h slotF hLf)⟩
        | nt Y =>
          exact ⟨hle.crf_sub hp.1, hle.match_sub hp.2.1,
            fun slotF hLf ↦ hle.fail_sub (hp.2.2 slotF hLf)⟩
        | andNt Y =>
          exact ⟨hle.crf_sub hp.1, hle.match_sub hp.2.1,
            fun slotF hLf ↦ hle.fail_sub (hp.2.2 slotF hLf)⟩
        | notNt Y =>
          exact ⟨hle.crf_sub hp.1,
            fun slotF hLf ↦ hle.match_sub (hp.2.1 slotF hLf),
            hle.fail_sub hp.2.2⟩

/-- Unpacking `DescProcessed` for a failure slot `X ::= · ∅`. -/
theorem DescProcessed.failSlot {G : PEGLLGrammar T NT} {s : List T} {st : PEGLLState NT}
    {X : NT} {cU cI : ℕ} (hp : DescProcessed G s st ⟨.failSlot X, cU, cI⟩) :
    ⟨X, cU, none⟩ ∈ st.popped :=
  hp

/-- Unpacking `DescProcessed` at the end of an alternate (`seq[dot]? = none`). -/
theorem DescProcessed.alt_end {G : PEGLLGrammar T NT} {s : List T} {st : PEGLLState NT}
    {X : NT} {mode : AltMode} {altIdx dot cU cI : ℕ} {seq : List (Atom T NT)}
    (hp : DescProcessed G s st ⟨.alt X mode altIdx dot, cU, cI⟩)
    (hseq : (G.rules X).alts[altIdx]? = some seq) (hat : seq[dot]? = none) :
    (seq = [] → ⟨.emptyDone X mode altIdx, cU, cI, cI⟩ ∈ st.bsr) ∧
    ⟨X, cU, some cI⟩ ∈ st.popped ∧
    (∀ Lp, passNext G X mode altIdx = some Lp → ⟨Lp, cU, cU⟩ ∈ st.seen) := by
  unfold DescProcessed at hp
  simp only [hseq, hat] at hp
  exact hp

/-- Unpacking `DescProcessed` at a terminal atom (`seq[dot]? = some (.term a)`). -/
theorem DescProcessed.alt_term {G : PEGLLGrammar T NT} {s : List T} {st : PEGLLState NT}
    {X : NT} {mode : AltMode} {altIdx dot cU cI : ℕ} {seq : List (Atom T NT)} {a : T}
    (hp : DescProcessed G s st ⟨.alt X mode altIdx dot, cU, cI⟩)
    (hseq : (G.rules X).alts[altIdx]? = some seq) (hat : seq[dot]? = some (.term a)) :
    (s[cI]? = some a →
      ⟨.alt X mode altIdx (dot + 1), cU, cI, cI + 1⟩ ∈ st.bsr ∧
      ⟨.alt X mode altIdx (dot + 1), cU, cI + 1⟩ ∈ st.seen) ∧
    (s[cI]? ≠ some a →
      ∀ slotF, failurePath G X mode altIdx = some slotF → ⟨slotF, cU, cU⟩ ∈ st.seen) := by
  unfold DescProcessed at hp
  simp only [hseq, hat] at hp
  exact hp

/-- Unpacking `DescProcessed` at a nonterminal atom (`seq[dot]? = some (.nt Y)`). -/
theorem DescProcessed.alt_nt {G : PEGLLGrammar T NT} {s : List T} {st : PEGLLState NT}
    {X : NT} {mode : AltMode} {altIdx dot cU cI : ℕ} {seq : List (Atom T NT)} {Y : NT}
    (hp : DescProcessed G s st ⟨.alt X mode altIdx dot, cU, cI⟩)
    (hseq : (G.rules X).alts[altIdx]? = some seq) (hat : seq[dot]? = some (.nt Y)) :
    (Y, cI) ∈ st.crfNodes ∧
    ((Y, cI), ⟨.alt X mode altIdx (dot + 1), cU⟩) ∈ st.matchEdges ∧
    (∀ slotF, failurePath G X mode altIdx = some slotF →
      ((Y, cI), ⟨slotF, cU⟩) ∈ st.failEdges) := by
  unfold DescProcessed at hp
  simp only [hseq, hat] at hp
  exact hp

/-- Unpacking `DescProcessed` at a positive lookahead atom (`seq[dot]? = some (.andNt Y)`). -/
theorem DescProcessed.alt_andNt {G : PEGLLGrammar T NT} {s : List T} {st : PEGLLState NT}
    {X : NT} {mode : AltMode} {altIdx dot cU cI : ℕ} {seq : List (Atom T NT)} {Y : NT}
    (hp : DescProcessed G s st ⟨.alt X mode altIdx dot, cU, cI⟩)
    (hseq : (G.rules X).alts[altIdx]? = some seq) (hat : seq[dot]? = some (.andNt Y)) :
    (Y, cI) ∈ st.crfNodes ∧
    ((Y, cI), ⟨.alt X mode altIdx (dot + 1), cU⟩) ∈ st.matchEdges ∧
    (∀ slotF, failurePath G X mode altIdx = some slotF →
      ((Y, cI), ⟨slotF, cU⟩) ∈ st.failEdges) := by
  unfold DescProcessed at hp
  simp only [hseq, hat] at hp
  exact hp

/-- Unpacking `DescProcessed` at a negative lookahead atom (`seq[dot]? = some (.notNt Y)`). -/
theorem DescProcessed.alt_notNt {G : PEGLLGrammar T NT} {s : List T} {st : PEGLLState NT}
    {X : NT} {mode : AltMode} {altIdx dot cU cI : ℕ} {seq : List (Atom T NT)} {Y : NT}
    (hp : DescProcessed G s st ⟨.alt X mode altIdx dot, cU, cI⟩)
    (hseq : (G.rules X).alts[altIdx]? = some seq) (hat : seq[dot]? = some (.notNt Y)) :
    (Y, cI) ∈ st.crfNodes ∧
    (∀ slotF, failurePath G X mode altIdx = some slotF →
      ((Y, cI), ⟨slotF, cU⟩) ∈ st.matchEdges) ∧
    ((Y, cI), ⟨.alt X mode altIdx (dot + 1), cU⟩) ∈ st.failEdges := by
  unfold DescProcessed at hp
  simp only [hseq, hat] at hp
  exact hp

/-- FailCRF / popped-cache closure invariant: every call node has its entry descriptor seen, and
every pair of matching edge and popped result has had `addMatch` / `addFail` applied. -/
structure CRFClosed (G : PEGLLGrammar T NT) (st : PEGLLState NT) : Prop where
  crf_demanded : ∀ v ∈ st.crfNodes, ⟨firstSlot G v.1, v.2, v.2⟩ ∈ st.seen
  match_closed : ∀ e ∈ st.matchEdges, ∀ p ∈ st.popped,
    p.nt = e.1.1 → p.pos = e.1.2 → ∀ h, p.result = some h →
      AddMatchEffect G st e.2.slot e.2.left e.1.2 h
  fail_closed : ∀ e ∈ st.failEdges, ∀ p ∈ st.popped,
    p.nt = e.1.1 → p.pos = e.1.2 → p.result = none →
      AddFailEffect G st e.2.slot e.2.left e.1.2

/-- Full closure invariant maintained throughout PEGLL execution: `CRFClosed`, initial start
descriptor seen, and every `seen` descriptor not currently pending in `queue` is `DescProcessed`. -/
structure ClosedInv (G : PEGLLGrammar T NT) (s : List T) (st : PEGLLState NT) : Prop where
  start_seen : ⟨firstSlot G G.start, 0, 0⟩ ∈ st.seen
  crf : CRFClosed G st
  processed : ∀ d ∈ st.seen, d ∉ st.queue → DescProcessed G s st d

end ClosureDefs

section ClosureProofs

variable {T : Type u} {NT : Type v} [DecidableEq NT]

/-- `addMatch` establishes `AddMatchEffect`. -/
theorem addMatch_effect (G : PEGLLGrammar T NT) (st : PEGLLState NT) (L : Slot NT) (i j h : ℕ) :
    AddMatchEffect G (addMatch G st L i j h) L i j h := by
  unfold AddMatchEffect
  cases hf : isFailureTarget L with
  | true =>
    rw [addMatch_of_failureTarget G st hf]
    simp only [↓reduceIte]
    exact mem_seen_addDesc _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hl : isLookaheadBeforeDot G L with
    | true =>
      rw [addMatch_of_lookahead G st hf hl]
      simp only [↓reduceIte]
      have hb : ⟨L, i, j, j⟩ ∈ (addDesc { st with bsr := addUnique ⟨L, i, j, j⟩ st.bsr }
          ⟨L, i, j⟩).bsr :=
        (addDesc_le _ _).bsr_sub (mem_addUnique.mpr (Or.inl rfl))
      exact ⟨hb, mem_seen_addDesc _ _⟩
    | false =>
      rw [addMatch_of_normal G st hf hl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hb : ⟨L, i, j, h⟩ ∈ (addDesc { st with bsr := addUnique ⟨L, i, j, h⟩ st.bsr }
          ⟨L, i, h⟩).bsr :=
        (addDesc_le _ _).bsr_sub (mem_addUnique.mpr (Or.inl rfl))
      exact ⟨hb, mem_seen_addDesc _ _⟩

/-- `addFail` establishes `AddFailEffect`. -/
theorem addFail_effect (G : PEGLLGrammar T NT) (st : PEGLLState NT) (L : Slot NT) (i j : ℕ) :
    AddFailEffect G (addFail G st L i j) L i j := by
  unfold AddFailEffect
  cases hl : isLookaheadBeforeDot G L with
  | true =>
    rw [addFail_of_lookahead G st hl]
    simp only [↓reduceIte]
    have hb : ⟨L, i, j, j⟩ ∈ (addDesc { st with bsr := addUnique ⟨L, i, j, j⟩ st.bsr }
        ⟨L, i, j⟩).bsr :=
      (addDesc_le _ _).bsr_sub (mem_addUnique.mpr (Or.inl rfl))
    exact ⟨hb, mem_seen_addDesc _ _⟩
  | false =>
    rw [addFail_of_not_lookahead G st hl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact mem_seen_addDesc _ _

private theorem addDesc_preserves_tables (st : PEGLLState NT) (d : Descriptor NT) :
    (addDesc st d).crfNodes = st.crfNodes ∧
    (addDesc st d).matchEdges = st.matchEdges ∧
    (addDesc st d).failEdges = st.failEdges ∧
    (addDesc st d).popped = st.popped := by
  by_cases h : d ∈ st.seen
  · rw [addDesc_of_mem h]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [addDesc_of_not_mem h]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem addDesc_preserves_crfClosed {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    (hc : CRFClosed G st) (d : Descriptor NT) : CRFClosed G (addDesc st d) := by
  have hle := addDesc_le st d
  have htab := addDesc_preserves_tables st d
  refine ⟨fun v hv ↦ hle.seen_sub (hc.crf_demanded v (htab.1 ▸ hv)),
    fun e he p hp' hnt hpos h hres ↦
      (hc.match_closed e (htab.2.1 ▸ he) p (htab.2.2.2 ▸ hp') hnt hpos h hres).mono hle,
    fun e he p hp' hnt hpos hres ↦
      (hc.fail_closed e (htab.2.2.1 ▸ he) p (htab.2.2.2 ▸ hp') hnt hpos hres).mono hle⟩

private theorem addMatch_preserves_tables (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    (L : Slot NT) (i j h : ℕ) :
    (addMatch G st L i j h).crfNodes = st.crfNodes ∧
    (addMatch G st L i j h).matchEdges = st.matchEdges ∧
    (addMatch G st L i j h).failEdges = st.failEdges ∧
    (addMatch G st L i j h).popped = st.popped := by
  cases hf : isFailureTarget L with
  | true =>
    rw [addMatch_of_failureTarget G st hf]
    exact addDesc_preserves_tables st ⟨L, i, i⟩
  | false =>
    cases hl : isLookaheadBeforeDot G L with
    | true =>
      rw [addMatch_of_lookahead G st hf hl]
      exact addDesc_preserves_tables _ _
    | false =>
      rw [addMatch_of_normal G st hf hl]
      exact addDesc_preserves_tables _ _

private theorem addFail_preserves_tables (G : PEGLLGrammar T NT) (st : PEGLLState NT)
    (L : Slot NT) (i j : ℕ) :
    (addFail G st L i j).crfNodes = st.crfNodes ∧
    (addFail G st L i j).matchEdges = st.matchEdges ∧
    (addFail G st L i j).failEdges = st.failEdges ∧
    (addFail G st L i j).popped = st.popped := by
  cases hl : isLookaheadBeforeDot G L with
  | true =>
    rw [addFail_of_lookahead G st hl]
    exact addDesc_preserves_tables _ _
  | false =>
    rw [addFail_of_not_lookahead G st hl]
    exact addDesc_preserves_tables st ⟨L, i, i⟩

omit [DecidableEq NT] in
private theorem foldl_preserves_tables {α : Type*} (f : PEGLLState NT → α → PEGLLState NT)
    (hf : ∀ st a,
      (f st a).crfNodes = st.crfNodes ∧
      (f st a).matchEdges = st.matchEdges ∧
      (f st a).failEdges = st.failEdges ∧
      (f st a).popped = st.popped)
    (l : List α) (st : PEGLLState NT) :
    (l.foldl f st).crfNodes = st.crfNodes ∧
    (l.foldl f st).matchEdges = st.matchEdges ∧
    (l.foldl f st).failEdges = st.failEdges ∧
    (l.foldl f st).popped = st.popped := by
  induction l generalizing st with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons a as ih =>
    rcases hf st a with ⟨h1, h2, h3, h4⟩
    rcases ih (f st a) with ⟨h1', h2', h3', h4'⟩
    exact ⟨h1'.trans h1, h2'.trans h2, h3'.trans h3, h4'.trans h4⟩

omit [DecidableEq NT] in
private theorem foldl_establishes {α : Type*} (f : PEGLLState NT → α → PEGLLState NT)
    (P : PEGLLState NT → α → Prop)
    (hle : ∀ st a, StateLe st (f st a))
    (hmono : ∀ {st₁ st₂ a}, StateLe st₁ st₂ → P st₁ a → P st₂ a)
    (hest : ∀ st a, P (f st a) a)
    (l : List α) (st : PEGLLState NT) :
    ∀ a ∈ l, P (l.foldl f st) a := by
  induction l generalizing st with
  | nil => intro _ ha; cases ha
  | cons a as ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hmono (foldl_stateLe f hle as (f st x)) (hest st x)
    · exact ih (f st a) x hx'

private theorem callEnsureNode_post {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    (hc : CRFClosed G st) (X : NT) (j : ℕ) :
    CRFClosed G (callEnsureNode G st X j) ∧
    (X, j) ∈ (callEnsureNode G st X j).crfNodes := by
  by_cases hv : (X, j) ∈ st.crfNodes
  · rw [callEnsureNode_of_mem G hv]; exact ⟨hc, hv⟩
  · rw [callEnsureNode_of_not_mem G hv, addNt_eq_addDesc]
    set st0 := { st with crfNodes := (X, j) :: st.crfNodes }
    have hle0 := addDesc_le st0 ⟨firstSlot G X, j, j⟩
    have htab := addDesc_preserves_tables st0 ⟨firstSlot G X, j, j⟩
    refine ⟨⟨?_, ?_, ?_⟩, htab.1 ▸ List.mem_cons_self⟩
    · intro v hv'
      rw [htab.1] at hv'
      rcases List.mem_cons.mp hv' with rfl | hv''
      · exact mem_seen_addDesc st0 _
      · exact hle0.seen_sub (hc.crf_demanded v hv'')
    · intro e he p hp hnt hpos h hres
      rw [htab.2.1] at he; rw [htab.2.2.2] at hp
      exact (hc.match_closed e he p hp hnt hpos h hres).mono hle0
    · intro e he p hp hnt hpos hres
      rw [htab.2.2.1] at he; rw [htab.2.2.2] at hp
      exact (hc.fail_closed e he p hp hnt hpos hres).mono hle0

private theorem callAddMatchEdge_post {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    (hc : CRFClosed G st) (Lm : Slot NT) (X : NT) (i j : ℕ) :
    CRFClosed G (callAddMatchEdge G st Lm X i j) ∧
    ((X, j), ⟨Lm, i⟩) ∈ (callAddMatchEdge G st Lm X i j).matchEdges := by
  by_cases he : ((X, j), ⟨Lm, i⟩) ∈ st.matchEdges
  · rw [callAddMatchEdge_of_mem G he]; exact ⟨hc, he⟩
  · rw [callAddMatchEdge_of_not_mem G he]
    set edge : (NT × ℕ) × CRFTarget NT := ((X, j), ⟨Lm, i⟩)
    set st' := { st with matchEdges := edge :: st.matchEdges }
    let stepM := fun (acc : PEGLLState NT) (p : PopEntry NT) ↦
      if p.nt = X ∧ p.pos = j then
        match p.result with
        | some h => addMatch G acc Lm i j h
        | none => acc
      else acc
    have hstep_le : ∀ acc p, StateLe acc (stepM acc p) := by
      intro acc p; dsimp only [stepM]
      by_cases hp : p.nt = X ∧ p.pos = j
      · rw [ite_eq_left hp]
        cases p.result with
        | none => exact StateLe.refl acc
        | some h => exact addMatch_le G acc Lm i j h
      · simp only [hp, ↓reduceIte]; exact StateLe.refl acc
    have hstep_tab : ∀ acc p,
        (stepM acc p).crfNodes = acc.crfNodes ∧
        (stepM acc p).matchEdges = acc.matchEdges ∧
        (stepM acc p).failEdges = acc.failEdges ∧
        (stepM acc p).popped = acc.popped := by
      intro acc p; dsimp only [stepM]
      by_cases hp : p.nt = X ∧ p.pos = j
      · rw [ite_eq_left hp]
        cases p.result with
        | none => exact ⟨rfl, rfl, rfl, rfl⟩
        | some h => exact addMatch_preserves_tables G acc Lm i j h
      · simp only [hp, ↓reduceIte, and_self]
    have hfl_le := foldl_stateLe stepM hstep_le st.popped st'
    have hfl_tab := foldl_preserves_tables stepM hstep_tab st.popped st'
    have hfl_est := foldl_establishes stepM
      (fun st₁ p ↦ p.nt = X → p.pos = j → ∀ h, p.result = some h →
        AddMatchEffect G st₁ Lm i j h)
      hstep_le
      (fun hle hP hnt hpos h hres ↦ (hP hnt hpos h hres).mono hle)
      (fun acc p hnt hpos h hres ↦ by
        dsimp only [stepM]
        rw [ite_eq_left ⟨hnt, hpos⟩, hres]
        exact addMatch_effect G acc Lm i j h)
      st.popped st'
    change CRFClosed G (st.popped.foldl stepM st') ∧
      edge ∈ (st.popped.foldl stepM st').matchEdges
    refine ⟨⟨?_, ?_, ?_⟩, hfl_tab.2.1 ▸ List.mem_cons_self⟩
    · intro v hv'; rw [hfl_tab.1] at hv'; exact hfl_le.seen_sub (hc.crf_demanded v hv')
    · intro e he' p hp hnt hpos h hres
      rw [hfl_tab.2.1] at he'; rw [hfl_tab.2.2.2] at hp
      rcases List.mem_cons.mp he' with rfl | he''
      · exact hfl_est p hp hnt hpos h hres
      · exact (hc.match_closed e he'' p hp hnt hpos h hres).mono hfl_le
    · intro e he' p hp hnt hpos hres
      rw [hfl_tab.2.2.1] at he'; rw [hfl_tab.2.2.2] at hp
      exact (hc.fail_closed e he' p hp hnt hpos hres).mono hfl_le

private theorem callAddFailEdge_post {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    (hc : CRFClosed G st) (Lf : Slot NT) (X : NT) (i j : ℕ) :
    CRFClosed G (callAddFailEdge G st Lf X i j) ∧
    ((X, j), ⟨Lf, i⟩) ∈ (callAddFailEdge G st Lf X i j).failEdges := by
  by_cases he : ((X, j), ⟨Lf, i⟩) ∈ st.failEdges
  · rw [callAddFailEdge_of_mem G he]; exact ⟨hc, he⟩
  · rw [callAddFailEdge_of_not_mem G he]
    set edge : (NT × ℕ) × CRFTarget NT := ((X, j), ⟨Lf, i⟩)
    set st' := { st with failEdges := edge :: st.failEdges }
    let stepF := fun (acc : PEGLLState NT) (p : PopEntry NT) ↦
      if p.nt = X ∧ p.pos = j ∧ p.result = none then
        addFail G acc Lf i j
      else acc
    have hstep_le : ∀ acc p, StateLe acc (stepF acc p) := by
      intro acc p; dsimp only [stepF]
      by_cases hp : p.nt = X ∧ p.pos = j ∧ p.result = none
      · rw [ite_eq_left hp]; exact addFail_le G acc Lf i j
      · simp only [hp, ↓reduceIte]; exact StateLe.refl acc
    have hstep_tab : ∀ acc p,
        (stepF acc p).crfNodes = acc.crfNodes ∧
        (stepF acc p).matchEdges = acc.matchEdges ∧
        (stepF acc p).failEdges = acc.failEdges ∧
        (stepF acc p).popped = acc.popped := by
      intro acc p; dsimp only [stepF]
      by_cases hp : p.nt = X ∧ p.pos = j ∧ p.result = none
      · rw [ite_eq_left hp]; exact addFail_preserves_tables G acc Lf i j
      · simp only [hp, ↓reduceIte, and_self]
    have hfl_le := foldl_stateLe stepF hstep_le st.popped st'
    have hfl_tab := foldl_preserves_tables stepF hstep_tab st.popped st'
    have hfl_est := foldl_establishes stepF
      (fun st₁ p ↦ p.nt = X → p.pos = j → p.result = none → AddFailEffect G st₁ Lf i j)
      hstep_le
      (fun hle hP hnt hpos hres ↦ (hP hnt hpos hres).mono hle)
      (fun acc p hnt hpos hres ↦ by
        dsimp only [stepF]
        rw [ite_eq_left ⟨hnt, hpos, hres⟩]
        exact addFail_effect G acc Lf i j)
      st.popped st'
    change CRFClosed G (st.popped.foldl stepF st') ∧
      edge ∈ (st.popped.foldl stepF st').failEdges
    refine ⟨⟨?_, ?_, ?_⟩, hfl_tab.2.2.1 ▸ List.mem_cons_self⟩
    · intro v hv'; rw [hfl_tab.1] at hv'; exact hfl_le.seen_sub (hc.crf_demanded v hv')
    · intro e he' p hp hnt hpos h hres
      rw [hfl_tab.2.1] at he'; rw [hfl_tab.2.2.2] at hp
      exact (hc.match_closed e he' p hp hnt hpos h hres).mono hfl_le
    · intro e he' p hp hnt hpos hres
      rw [hfl_tab.2.2.1] at he'; rw [hfl_tab.2.2.2] at hp
      rcases List.mem_cons.mp he' with rfl | he''
      · exact hfl_est p hp hnt hpos hres
      · exact (hc.fail_closed e he'' p hp hnt hpos hres).mono hfl_le

private theorem call_post {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    (hc : CRFClosed G st) (mTarget fTarget : Option (Slot NT)) (X : NT) (i j : ℕ) :
    CRFClosed G (call G st mTarget fTarget X i j) ∧
    (X, j) ∈ (call G st mTarget fTarget X i j).crfNodes ∧
    (∀ Lm, mTarget = some Lm →
      ((X, j), ⟨Lm, i⟩) ∈ (call G st mTarget fTarget X i j).matchEdges) ∧
    (∀ Lf, fTarget = some Lf →
      ((X, j), ⟨Lf, i⟩) ∈ (call G st mTarget fTarget X i j).failEdges) := by
  rcases callEnsureNode_post hc X j with ⟨hc₁, hv₁⟩
  set st₁ := callEnsureNode G st X j
  cases mTarget with
  | none =>
    cases fTarget with
    | none =>
      rw [call_none_none]
      exact ⟨hc₁, hv₁, fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
    | some Lf =>
      rw [call_none_some]
      rcases callAddFailEdge_post hc₁ Lf X i j with ⟨hc₃, hf₃⟩
      exact ⟨hc₃, (callAddFailEdge_le G st₁ Lf X i j).crf_sub hv₁,
        fun _ h ↦ (by cases h), fun _ hEq ↦ by cases hEq; exact hf₃⟩
  | some Lm =>
    rcases callAddMatchEdge_post hc₁ Lm X i j with ⟨hc₂, hm₂⟩
    set st₂ := callAddMatchEdge G st₁ Lm X i j
    have hv₂ := (callAddMatchEdge_le G st₁ Lm X i j).crf_sub hv₁
    cases fTarget with
    | none =>
      rw [call_some_none]
      exact ⟨hc₂, hv₂, fun _ hEq ↦ by cases hEq; exact hm₂, fun _ h ↦ (by cases h)⟩
    | some Lf =>
      rw [call_some_some]
      rcases callAddFailEdge_post hc₂ Lf X i j with ⟨hc₃, hf₃⟩
      have hle := callAddFailEdge_le G st₂ Lf X i j
      exact ⟨hc₃, hle.crf_sub hv₂, fun _ hEq ↦ by cases hEq; exact hle.match_sub hm₂,
        fun _ hEq ↦ by cases hEq; exact hf₃⟩

private theorem rtn_post {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    (hc : CRFClosed G st) (X : NT) (j : ℕ) (res : Option ℕ) :
    CRFClosed G (rtn G st X j res) ∧ ⟨X, j, res⟩ ∈ (rtn G st X j res).popped := by
  by_cases hp : ⟨X, j, res⟩ ∈ st.popped
  · rw [rtn_of_mem G hp]; exact ⟨hc, hp⟩
  · set st₁ := { st with popped := ⟨X, j, res⟩ :: st.popped }
    cases res with
    | some h =>
      rw [rtn_of_not_mem_some G hp]
      let stepM := fun (acc : PEGLLState NT) (e : (NT × ℕ) × CRFTarget NT) ↦
        if e.1 = (X, j) then addMatch G acc e.2.slot e.2.left j h else acc
      have hstep_le : ∀ acc e, StateLe acc (stepM acc e) := by
        intro acc e; dsimp only [stepM]
        by_cases he : e.1 = (X, j)
        · simp only [he, ↓reduceIte]; exact addMatch_le G acc e.2.slot e.2.left j h
        · simp only [he, ↓reduceIte]; exact StateLe.refl acc
      have hstep_tab : ∀ acc e,
          (stepM acc e).crfNodes = acc.crfNodes ∧
          (stepM acc e).matchEdges = acc.matchEdges ∧
          (stepM acc e).failEdges = acc.failEdges ∧
          (stepM acc e).popped = acc.popped := by
        intro acc e; dsimp only [stepM]
        by_cases he : e.1 = (X, j)
        · simp only [he, ↓reduceIte]; exact addMatch_preserves_tables G acc e.2.slot e.2.left j h
        · simp only [he, ↓reduceIte, and_self]
      have hfl_le := foldl_stateLe stepM hstep_le st.matchEdges st₁
      have hfl_tab := foldl_preserves_tables stepM hstep_tab st.matchEdges st₁
      have hfl_est := foldl_establishes stepM
        (fun st' e ↦ e.1 = (X, j) → AddMatchEffect G st' e.2.slot e.2.left j h)
        hstep_le
        (fun hle hP he ↦ (hP he).mono hle)
        (fun acc e he ↦ by
          dsimp only [stepM]
          simp only [he, ↓reduceIte]
          exact addMatch_effect G acc e.2.slot e.2.left j h)
        st.matchEdges st₁
      change CRFClosed G (st.matchEdges.foldl stepM st₁) ∧
        ⟨X, j, some h⟩ ∈ (st.matchEdges.foldl stepM st₁).popped
      refine ⟨⟨?_, ?_, ?_⟩, hfl_tab.2.2.2 ▸ List.mem_cons_self⟩
      · intro v hv; rw [hfl_tab.1] at hv; exact hfl_le.seen_sub (hc.crf_demanded v hv)
      · intro e he p hp' hnt hpos h' hres
        rw [hfl_tab.2.1] at he; rw [hfl_tab.2.2.2] at hp'
        rcases List.mem_cons.mp hp' with rfl | hp''
        · cases hres
          have heq : e.1 = (X, j) := Prod.ext hnt.symm hpos.symm
          have hfx := hfl_est e he heq
          rwa [← hpos]
        · exact (hc.match_closed e he p hp'' hnt hpos h' hres).mono hfl_le
      · intro e he p hp' hnt hpos hres
        rw [hfl_tab.2.2.1] at he; rw [hfl_tab.2.2.2] at hp'
        rcases List.mem_cons.mp hp' with rfl | hp''
        · cases hres
        · exact (hc.fail_closed e he p hp'' hnt hpos hres).mono hfl_le
    | none =>
      rw [rtn_of_not_mem_none G hp]
      let stepF := fun (acc : PEGLLState NT) (e : (NT × ℕ) × CRFTarget NT) ↦
        if e.1 = (X, j) then addFail G acc e.2.slot e.2.left j else acc
      have hstep_le : ∀ acc e, StateLe acc (stepF acc e) := by
        intro acc e; dsimp only [stepF]
        by_cases he : e.1 = (X, j)
        · simp only [he, ↓reduceIte]; exact addFail_le G acc e.2.slot e.2.left j
        · simp only [he, ↓reduceIte]; exact StateLe.refl acc
      have hstep_tab : ∀ acc e,
          (stepF acc e).crfNodes = acc.crfNodes ∧
          (stepF acc e).matchEdges = acc.matchEdges ∧
          (stepF acc e).failEdges = acc.failEdges ∧
          (stepF acc e).popped = acc.popped := by
        intro acc e; dsimp only [stepF]
        by_cases he : e.1 = (X, j)
        · simp only [he, ↓reduceIte]; exact addFail_preserves_tables G acc e.2.slot e.2.left j
        · simp only [he, ↓reduceIte, and_self]
      have hfl_le := foldl_stateLe stepF hstep_le st.failEdges st₁
      have hfl_tab := foldl_preserves_tables stepF hstep_tab st.failEdges st₁
      have hfl_est := foldl_establishes stepF
        (fun st' e ↦ e.1 = (X, j) → AddFailEffect G st' e.2.slot e.2.left j)
        hstep_le
        (fun hle hP he ↦ (hP he).mono hle)
        (fun acc e he ↦ by
          dsimp only [stepF]
          simp only [he, ↓reduceIte]
          exact addFail_effect G acc e.2.slot e.2.left j)
        st.failEdges st₁
      change CRFClosed G (st.failEdges.foldl stepF st₁) ∧
        ⟨X, j, none⟩ ∈ (st.failEdges.foldl stepF st₁).popped
      refine ⟨⟨?_, ?_, ?_⟩, hfl_tab.2.2.2 ▸ List.mem_cons_self⟩
      · intro v hv; rw [hfl_tab.1] at hv; exact hfl_le.seen_sub (hc.crf_demanded v hv)
      · intro e he p hp' hnt hpos h' hres
        rw [hfl_tab.2.1] at he; rw [hfl_tab.2.2.2] at hp'
        rcases List.mem_cons.mp hp' with rfl | hp''
        · cases hres
        · exact (hc.match_closed e he p hp'' hnt hpos h' hres).mono hfl_le
      · intro e he p hp' hnt hpos hres
        rw [hfl_tab.2.2.1] at he; rw [hfl_tab.2.2.2] at hp'
        rcases List.mem_cons.mp hp' with rfl | hp''
        · have heq : e.1 = (X, j) := Prod.ext hnt.symm hpos.symm
          have hfx := hfl_est e he heq
          rwa [← hpos]
        · exact (hc.fail_closed e he p hp'' hnt hpos hres).mono hfl_le

private theorem addDesc_seen_diff_queue {st : PEGLLState NT} {d x : Descriptor NT}
    (hx_seen : x ∈ (addDesc st d).seen) (hx_nq : x ∉ (addDesc st d).queue) :
    x ∈ st.seen ∧ x ∉ st.queue := by
  by_cases h : d ∈ st.seen
  · rw [addDesc_of_mem h] at hx_seen hx_nq
    exact ⟨hx_seen, hx_nq⟩
  · rw [addDesc_of_not_mem h] at hx_seen hx_nq
    simp only [List.mem_cons, not_or] at hx_seen hx_nq
    exact ⟨hx_seen.resolve_left hx_nq.1, hx_nq.2⟩

private theorem addMatch_seen_diff_queue {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    {L : Slot NT} {i j h : ℕ} {x : Descriptor NT}
    (hx_seen : x ∈ (addMatch G st L i j h).seen) (hx_nq : x ∉ (addMatch G st L i j h).queue) :
    x ∈ st.seen ∧ x ∉ st.queue := by
  cases hf : isFailureTarget L with
  | true =>
    rw [addMatch_of_failureTarget G st hf] at hx_seen hx_nq
    exact addDesc_seen_diff_queue hx_seen hx_nq
  | false =>
    cases hl : isLookaheadBeforeDot G L with
    | true =>
      rw [addMatch_of_lookahead G st hf hl] at hx_seen hx_nq
      have hres := addDesc_seen_diff_queue hx_seen hx_nq
      exact hres
    | false =>
      rw [addMatch_of_normal G st hf hl] at hx_seen hx_nq
      have hres := addDesc_seen_diff_queue hx_seen hx_nq
      exact hres

private theorem addFail_seen_diff_queue {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    {L : Slot NT} {i j : ℕ} {x : Descriptor NT}
    (hx_seen : x ∈ (addFail G st L i j).seen) (hx_nq : x ∉ (addFail G st L i j).queue) :
    x ∈ st.seen ∧ x ∉ st.queue := by
  cases hl : isLookaheadBeforeDot G L with
  | true =>
    rw [addFail_of_lookahead G st hl] at hx_seen hx_nq
    have hres := addDesc_seen_diff_queue hx_seen hx_nq
    exact hres
  | false =>
    rw [addFail_of_not_lookahead G st hl] at hx_seen hx_nq
    exact addDesc_seen_diff_queue hx_seen hx_nq

omit [DecidableEq NT] in
private theorem foldl_seen_diff_queue {α : Type*} (f : PEGLLState NT → α → PEGLLState NT)
    (hf : ∀ st a x, x ∈ (f st a).seen → x ∉ (f st a).queue → x ∈ st.seen ∧ x ∉ st.queue)
    (l : List α) (st : PEGLLState NT) (x : Descriptor NT)
    (hx_seen : x ∈ (l.foldl f st).seen) (hx_nq : x ∉ (l.foldl f st).queue) :
    x ∈ st.seen ∧ x ∉ st.queue := by
  induction l generalizing st with
  | nil => exact ⟨hx_seen, hx_nq⟩
  | cons a as ih =>
    rcases ih (f st a) hx_seen hx_nq with ⟨h1, h2⟩
    exact hf st a x h1 h2

private theorem callEnsureNode_seen_diff_queue {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    {X : NT} {j : ℕ} {x : Descriptor NT}
    (hx_seen : x ∈ (callEnsureNode G st X j).seen)
    (hx_nq : x ∉ (callEnsureNode G st X j).queue) :
    x ∈ st.seen ∧ x ∉ st.queue := by
  by_cases hv : (X, j) ∈ st.crfNodes
  · rw [callEnsureNode_of_mem G hv] at hx_seen hx_nq; exact ⟨hx_seen, hx_nq⟩
  · rw [callEnsureNode_of_not_mem G hv, addNt_eq_addDesc] at hx_seen hx_nq
    have hres := addDesc_seen_diff_queue hx_seen hx_nq
    exact hres

private theorem callAddMatchEdge_seen_diff_queue {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    {Lm : Slot NT} {X : NT} {i j : ℕ} {x : Descriptor NT}
    (hx_seen : x ∈ (callAddMatchEdge G st Lm X i j).seen)
    (hx_nq : x ∉ (callAddMatchEdge G st Lm X i j).queue) :
    x ∈ st.seen ∧ x ∉ st.queue := by
  by_cases he : ((X, j), ⟨Lm, i⟩) ∈ st.matchEdges
  · rw [callAddMatchEdge_of_mem G he] at hx_seen hx_nq; exact ⟨hx_seen, hx_nq⟩
  · rw [callAddMatchEdge_of_not_mem G he] at hx_seen hx_nq
    let stepM := fun (acc : PEGLLState NT) (p : PopEntry NT) ↦
      if p.nt = X ∧ p.pos = j then
        match p.result with
        | some h => addMatch G acc Lm i j h
        | none => acc
      else acc
    have hres := foldl_seen_diff_queue stepM (fun acc p y hys hynq ↦ by
      dsimp only [stepM] at hys hynq
      by_cases hp : p.nt = X ∧ p.pos = j
      · rw [ite_eq_left hp] at hys hynq
        cases hres : p.result with
        | none => simp only [hres] at hys hynq; exact ⟨hys, hynq⟩
        | some h => simp only [hres] at hys hynq; exact addMatch_seen_diff_queue hys hynq
      · simp only [hp, ↓reduceIte] at hys hynq; exact ⟨hys, hynq⟩)
      st.popped { st with matchEdges := ((X, j), ⟨Lm, i⟩) :: st.matchEdges } x hx_seen hx_nq
    exact hres

private theorem callAddFailEdge_seen_diff_queue {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    {Lf : Slot NT} {X : NT} {i j : ℕ} {x : Descriptor NT}
    (hx_seen : x ∈ (callAddFailEdge G st Lf X i j).seen)
    (hx_nq : x ∉ (callAddFailEdge G st Lf X i j).queue) :
    x ∈ st.seen ∧ x ∉ st.queue := by
  by_cases he : ((X, j), ⟨Lf, i⟩) ∈ st.failEdges
  · rw [callAddFailEdge_of_mem G he] at hx_seen hx_nq; exact ⟨hx_seen, hx_nq⟩
  · rw [callAddFailEdge_of_not_mem G he] at hx_seen hx_nq
    let stepF := fun (acc : PEGLLState NT) (p : PopEntry NT) ↦
      if p.nt = X ∧ p.pos = j ∧ p.result = none then
        addFail G acc Lf i j
      else acc
    have hres := foldl_seen_diff_queue stepF (fun acc p y hys hynq ↦ by
      dsimp only [stepF] at hys hynq
      by_cases hp : p.nt = X ∧ p.pos = j ∧ p.result = none
      · rw [ite_eq_left hp] at hys hynq
        exact addFail_seen_diff_queue hys hynq
      · simp only [hp, ↓reduceIte] at hys hynq; exact ⟨hys, hynq⟩)
      st.popped { st with failEdges := ((X, j), ⟨Lf, i⟩) :: st.failEdges } x hx_seen hx_nq
    exact hres

private theorem call_seen_diff_queue {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    {mTarget fTarget : Option (Slot NT)} {X : NT} {i j : ℕ} {x : Descriptor NT}
    (hx_seen : x ∈ (call G st mTarget fTarget X i j).seen)
    (hx_nq : x ∉ (call G st mTarget fTarget X i j).queue) :
    x ∈ st.seen ∧ x ∉ st.queue := by
  cases mTarget with
  | none =>
    cases fTarget with
    | none =>
      rw [call_none_none] at hx_seen hx_nq
      exact callEnsureNode_seen_diff_queue hx_seen hx_nq
    | some Lf =>
      rw [call_none_some] at hx_seen hx_nq
      rcases callAddFailEdge_seen_diff_queue hx_seen hx_nq with ⟨h1, h2⟩
      exact callEnsureNode_seen_diff_queue h1 h2
  | some Lm =>
    cases fTarget with
    | none =>
      rw [call_some_none] at hx_seen hx_nq
      rcases callAddMatchEdge_seen_diff_queue hx_seen hx_nq with ⟨h1, h2⟩
      exact callEnsureNode_seen_diff_queue h1 h2
    | some Lf =>
      rw [call_some_some] at hx_seen hx_nq
      rcases callAddFailEdge_seen_diff_queue hx_seen hx_nq with ⟨h1, h2⟩
      rcases callAddMatchEdge_seen_diff_queue h1 h2 with ⟨h3, h4⟩
      exact callEnsureNode_seen_diff_queue h3 h4

private theorem rtn_seen_diff_queue {G : PEGLLGrammar T NT} {st : PEGLLState NT}
    {X : NT} {j : ℕ} {res : Option ℕ} {x : Descriptor NT}
    (hx_seen : x ∈ (rtn G st X j res).seen) (hx_nq : x ∉ (rtn G st X j res).queue) :
    x ∈ st.seen ∧ x ∉ st.queue := by
  by_cases hp : ⟨X, j, res⟩ ∈ st.popped
  · rw [rtn_of_mem G hp] at hx_seen hx_nq; exact ⟨hx_seen, hx_nq⟩
  · cases res with
    | some h =>
      rw [rtn_of_not_mem_some G hp] at hx_seen hx_nq
      let stepM := fun (acc : PEGLLState NT) (e : (NT × ℕ) × CRFTarget NT) ↦
        if e.1 = (X, j) then addMatch G acc e.2.slot e.2.left j h else acc
      have hres := foldl_seen_diff_queue stepM (fun acc e y hys hynq ↦ by
        dsimp only [stepM] at hys hynq
        by_cases he : e.1 = (X, j)
        · simp only [he, ↓reduceIte] at hys hynq
          exact addMatch_seen_diff_queue hys hynq
        · simp only [he, ↓reduceIte] at hys hynq; exact ⟨hys, hynq⟩)
        st.matchEdges { st with popped := ⟨X, j, some h⟩ :: st.popped } x hx_seen hx_nq
      exact hres
    | none =>
      rw [rtn_of_not_mem_none G hp] at hx_seen hx_nq
      let stepF := fun (acc : PEGLLState NT) (e : (NT × ℕ) × CRFTarget NT) ↦
        if e.1 = (X, j) then addFail G acc e.2.slot e.2.left j else acc
      have hres := foldl_seen_diff_queue stepF (fun acc e y hys hynq ↦ by
        dsimp only [stepF] at hys hynq
        by_cases he : e.1 = (X, j)
        · simp only [he, ↓reduceIte] at hys hynq
          exact addFail_seen_diff_queue hys hynq
        · simp only [he, ↓reduceIte] at hys hynq; exact ⟨hys, hynq⟩)
        st.failEdges { st with popped := ⟨X, j, none⟩ :: st.popped } x hx_seen hx_nq
      exact hres

private theorem processDesc_post [DecidableEq T] {G : PEGLLGrammar T NT} {s : List T}
    {st : PEGLLState NT} (hc : CRFClosed G st) (d : Descriptor NT) :
    CRFClosed G (processDesc G s st d) ∧
    DescProcessed G s (processDesc G s st d) d ∧
    (∀ x, x ∈ (processDesc G s st d).seen → x ∉ (processDesc G s st d).queue →
      x ∈ st.seen ∧ x ∉ st.queue) := by
  rcases d with ⟨slot, cU, cI⟩
  cases slot with
  | failSlot X =>
    rw [processDesc_failSlot]
    rcases rtn_post hc X cU none with ⟨hc', hpop⟩
    refine ⟨hc', ?_, fun x hs hnq ↦ rtn_seen_diff_queue hs hnq⟩
    unfold DescProcessed; exact hpop
  | emptyDone X m a =>
    rw [processDesc_emptyDone]
    refine ⟨hc, ?_, fun x hs hnq ↦ ⟨hs, hnq⟩⟩
    unfold DescProcessed; trivial
  | alt X mode altIdx dot =>
    cases hseq : (G.rules X).alts[altIdx]? with
    | none =>
      rw [processDesc_alt_none G s st hseq]
      refine ⟨hc, ?_, fun x hs hnq ↦ ⟨hs, hnq⟩⟩
      unfold DescProcessed; simp only [hseq]
    | some seq =>
      cases hat : seq[dot]? with
      | none =>
        rw [processDesc_alt_end G s st hseq hat]
        dsimp only
        let bsr' := if seq.isEmpty then
          addUnique ⟨.emptyDone X mode altIdx, cU, cI, cI⟩ st.bsr else st.bsr
        set st₁ := { st with bsr := bsr' }
        have hc1 : CRFClosed G st₁ := by
          cases he : seq.isEmpty with
          | true =>
            have hle : StateLe st st₁ := by
              simp only [st₁, bsr', he, ↓reduceIte]
              exact ⟨List.Subset.refl _, subset_addUnique _ _, List.Subset.refl _,
                List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
            exact ⟨hc.crf_demanded, fun e hm p hp hnt hpos h hres ↦
              (hc.match_closed e hm p hp hnt hpos h hres).mono hle,
              fun e hf p hp hnt hpos hres ↦
              (hc.fail_closed e hf p hp hnt hpos hres).mono hle⟩
          | false =>
            have hEq : st₁ = st := by simp [st₁, bsr', he]
            rw [hEq]; exact hc
        have hbsr₁ : seq = [] → ⟨.emptyDone X mode altIdx, cU, cI, cI⟩ ∈ st₁.bsr := by
          rintro rfl
          simp only [st₁, bsr', List.isEmpty_nil, ↓reduceIte]
          exact mem_addUnique.mpr (Or.inl rfl)
        rcases rtn_post hc1 X cU (some cI) with ⟨hc₂, hpop₂⟩
        set st₂ := rtn G st₁ X cU (some cI)
        have hle12 : StateLe st₁ st₂ := rtn_le G st₁ X cU (some cI)
        cases hpn : passNext G X mode altIdx with
        | none =>
          refine ⟨hc₂, ?_, fun x hs hnq ↦ by
            have hres := rtn_seen_diff_queue hs hnq
            exact hres⟩
          unfold DescProcessed; simp only [hseq, hat]
          exact ⟨fun h ↦ hle12.bsr_sub (hbsr₁ h), hpop₂,
            fun _ hEq ↦ by rw [hpn] at hEq; cases hEq⟩
        | some Lp =>
          have hle23 := addDesc_le st₂ ⟨Lp, cU, cU⟩
          refine ⟨addDesc_preserves_crfClosed hc₂ _, ?_, fun x hs hnq ↦ by
            rcases addDesc_seen_diff_queue hs hnq with ⟨h1, h2⟩
            have hres := rtn_seen_diff_queue h1 h2
            exact hres⟩
          unfold DescProcessed; simp only [hseq, hat]
          refine ⟨fun h ↦ hle23.bsr_sub (hle12.bsr_sub (hbsr₁ h)), hle23.pop_sub hpop₂,
            fun Lp' hEq ↦ ?_⟩
          rw [hpn] at hEq; cases hEq
          exact mem_seen_addDesc st₂ _
      | some atom =>
        cases atom with
        | term a =>
          by_cases hm : s[cI]? = some a
          · rw [processDesc_alt_term_match G s st hseq hat hm]
            let bsr' := addUnique ⟨.alt X mode altIdx (dot + 1), cU, cI, cI + 1⟩ st.bsr
            set st₁ := { st with bsr := bsr' }
            have hle01 : StateLe st st₁ :=
              ⟨List.Subset.refl _, subset_addUnique _ _, List.Subset.refl _,
               List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
            have hc1 : CRFClosed G st₁ :=
              ⟨hc.crf_demanded,
               fun e he p hp hnt hpos h hres ↦
                 (hc.match_closed e he p hp hnt hpos h hres).mono hle01,
               fun e he p hp hnt hpos hres ↦
                 (hc.fail_closed e he p hp hnt hpos hres).mono hle01⟩
            have hle12 := addDesc_le st₁ ⟨.alt X mode altIdx (dot + 1), cU, cI + 1⟩
            refine ⟨addDesc_preserves_crfClosed hc1 _, ?_, fun x hs hnq ↦ by
              have hres := addDesc_seen_diff_queue hs hnq
              exact hres⟩
            unfold DescProcessed; simp only [hseq, hat]
            refine ⟨fun _ ↦ ⟨hle12.bsr_sub (mem_addUnique.mpr (Or.inl rfl)),
              mem_seen_addDesc st₁ _⟩, fun hne ↦ absurd hm hne⟩
          · cases hfp : failurePath G X mode altIdx with
            | none =>
              rw [processDesc_alt_term_fail_none G s st hseq hat hm hfp]
              refine ⟨hc, ?_, fun x hs hnq ↦ ⟨hs, hnq⟩⟩
              unfold DescProcessed; simp only [hseq, hat]
              exact ⟨fun h ↦ absurd h hm, fun _ _ hEq ↦ by rw [hfp] at hEq; cases hEq⟩
            | some slotF =>
              rw [processDesc_alt_term_fail_some G s st hseq hat hm hfp]
              refine ⟨addDesc_preserves_crfClosed hc _, ?_, fun x hs hnq ↦
                addDesc_seen_diff_queue hs hnq⟩
              unfold DescProcessed; simp only [hseq, hat]
              refine ⟨fun h ↦ absurd h hm, fun _ slotF' hEq ↦ ?_⟩
              rw [hfp] at hEq; cases hEq
              exact mem_seen_addDesc st _
        | nt Y =>
          rw [processDesc_alt_nt G s st hseq hat]
          rcases call_post hc (some (.alt X mode altIdx (dot + 1))) (failurePath G X mode altIdx)
            Y cU cI with ⟨hc', hv', hm', hf'⟩
          refine ⟨hc', ?_, fun x hs hnq ↦ call_seen_diff_queue hs hnq⟩
          unfold DescProcessed; simp only [hseq, hat]
          exact ⟨hv', hm' _ rfl, hf'⟩
        | andNt Y =>
          rw [processDesc_alt_andNt G s st hseq hat]
          rcases call_post hc (some (.alt X mode altIdx (dot + 1))) (failurePath G X mode altIdx)
            Y cU cI with ⟨hc', hv', hm', hf'⟩
          refine ⟨hc', ?_, fun x hs hnq ↦ call_seen_diff_queue hs hnq⟩
          unfold DescProcessed; simp only [hseq, hat]
          exact ⟨hv', hm' _ rfl, hf'⟩
        | notNt Y =>
          rw [processDesc_alt_notNt G s st hseq hat]
          rcases call_post hc (failurePath G X mode altIdx) (some (.alt X mode altIdx (dot + 1)))
            Y cU cI with ⟨hc', hv', hm', hf'⟩
          refine ⟨hc', ?_, fun x hs hnq ↦ call_seen_diff_queue hs hnq⟩
          unfold DescProcessed; simp only [hseq, hat]
          exact ⟨hv', hm', hf' _ rfl⟩

/-- `stepDesc` preserves `ClosedInv`. -/
theorem stepDesc_closedInv [DecidableEq T] {G : PEGLLGrammar T NT} {s : List T}
    {st : PEGLLState NT} (hcl : ClosedInv G s st) : ClosedInv G s (stepDesc G s st) := by
  cases hq : st.queue with
  | nil => rw [stepDesc_of_queue_nil G s hq]; exact hcl
  | cons d rest =>
    rw [stepDesc_of_queue_cons G s hq]
    set st_pop := { st with queue := rest }
    have hcrf_pop : CRFClosed G st_pop :=
      ⟨hcl.crf.crf_demanded, hcl.crf.match_closed, hcl.crf.fail_closed⟩
    rcases processDesc_post hcrf_pop d with ⟨hc', hproc_d, hsdq⟩
    have h0 : StateLe st st_pop :=
      ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _,
       List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    have hle : StateLe st (processDesc G s st_pop d) :=
      h0.trans (processDesc_le G s st_pop d)
    refine ⟨hle.seen_sub hcl.start_seen, hc', ?_⟩
    intro x hx_seen hx_nq
    rcases hsdq x hx_seen hx_nq with ⟨hx_old_seen, hx_nrest⟩
    by_cases hxd : x = d
    · subst hxd; exact hproc_d
    · have hx_nq_old : x ∉ st.queue := by
        rw [hq, List.mem_cons, not_or]
        exact ⟨hxd, hx_nrest⟩
      exact (hcl.processed x hx_old_seen hx_nq_old).mono hle

/-- `initState` satisfies `ClosedInv`. -/
theorem initState_closedInv (G : PEGLLGrammar T NT) (s : List T) :
    ClosedInv G s (initState G) := by
  refine ⟨by simp, ⟨by simp, by simp, by simp⟩, ?_⟩
  intro d hd hnq
  rw [initState_seen] at hd; rw [initState_queue] at hnq
  exact absurd hd hnq

/-- `runFuel` preserves `ClosedInv`. -/
theorem runFuel_closedInv [DecidableEq T] {G : PEGLLGrammar T NT} {s : List T} (fuel : ℕ)
    {st : PEGLLState NT} (hcl : ClosedInv G s st) : ClosedInv G s (runFuel G s fuel st) := by
  induction fuel generalizing st with
  | zero => rw [runFuel_zero]; exact hcl
  | succ f ih =>
    cases hq : st.queue with
    | nil => rw [runFuel_succ_of_empty G s f hq]; exact hcl
    | cons d rest =>
      rw [runFuel_succ_of_cons G s f hq]
      exact ih (stepDesc_closedInv hcl)

/-- Fixed-point closure at termination: at the end of `run G nts s`, the initial start descriptor
is seen, `CRFClosed` holds, and every seen descriptor satisfies `DescProcessed`. -/
theorem pegll_run_closed [DecidableEq T] {G : PEGLLGrammar T NT} {nts : List NT}
    (hnts : ∀ X : NT, X ∈ nts) (s : List T) :
    ⟨firstSlot G G.start, 0, 0⟩ ∈ (run G nts s).seen ∧
    CRFClosed G (run G nts s) ∧
    (∀ d ∈ (run G nts s).seen, DescProcessed G s (run G nts s) d) := by
  have hcl : ClosedInv G s (run G nts s) :=
    runFuel_closedInv (2 * (validDescriptors G nts s.length).length + 1) (initState_closedInv G s)
  have hq := (pegll_terminates (G := G) hnts s).1
  refine ⟨hcl.start_seen, hcl.crf, fun d hd ↦ hcl.processed d hd ?_⟩
  rw [hq]
  exact List.not_mem_nil

end ClosureProofs

end Papers.arxiv_2205_04600

end
