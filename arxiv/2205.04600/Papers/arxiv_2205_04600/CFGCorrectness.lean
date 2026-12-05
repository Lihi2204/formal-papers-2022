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

public import Papers.arxiv_2205_04600.Closure

/-!
# Soundness and Completeness of PEGLL for Unordered Choice and Context-Free Grammars

Formalizes the unordered-choice `fail`/`pass` alternate-duplication semantics of Section 4.3
(Figure 11, `main.tex:351-386`) and establishes soundness and completeness of PEGLL on Mathlib's
`ContextFreeGrammar` (`main.tex:50`, `411-413`):

1. **General CFG soundness (`pegll_cfg_sound`)**: for *every* Mathlib `ContextFreeGrammar`
   (including left-recursive and ambiguous grammars), every popped match `⟨X, j, some h⟩` and
   every complete BSR element `(slot, i, j, k)` recorded by `run (ofCFGRules cfg ruleList) nts s`
   corresponds to a genuine `cfg.Derives [.nonterminal X] ((listSlice s i k).map .terminal)`.
2. **Non-left-recursive CFG completeness and exactness (`pegll_cfg_exact`)**: whenever `cfg`
   admits a strict left-corner ranking (`CFGNoLeftRec`, ruling out direct and indirect left
   recursion, matching Section 6 `main.tex:411-413`), every demanded nonterminal returns at least
   one outcome, every alternate is explored, every `ParseTree` is materialized in `bsr` and
   `popped`, and `w ∈ cfg.language` holds if and only if `extractResult` returns `some w.length`
   (equivalently, a complete start-rule BSR element spanning `[0, w.length]` exists in `bsr`).
3. **Unordered choice single-outcome precision (`pegll_unordered_no_spurious_fail`)**: clarifies
   the exact boundary of Figure 11's `fail`/`pass` duplication — when sub-nonterminals called
   inside an unordered rule's alternates have single outcomes, a matching alternate never leaks
   into `.failSlot X` (contrast with the multi-outcome counterexample in `FormalizationNotes`).

## Main definitions

- `Papers.arxiv_2205_04600.CFGSoundInv`: step-preserved CFG derivation invariant for
  `ofCFGRules cfg ruleList`.
- `Papers.arxiv_2205_04600.CFGNoLeftRec`: acyclicity of the nullable-prefix left-corner graph
  (absence of direct and indirect left recursion).

## Main results

- `Papers.arxiv_2205_04600.pegll_cfg_sound`: unconditional CFG soundness of `run` on
  `ofCFGRules cfg ruleList`.
- `Papers.arxiv_2205_04600.pegll_cfg_complete`: completeness of `run` for every `ParseTree`
  of a non-left-recursive CFG.
- `Papers.arxiv_2205_04600.pegll_cfg_exact`: exact 1:1 equivalence between Mathlib's
  `w ∈ cfg.language`, complete start-rule BSR elements, `popped`, and
  `extractResult = some w.length`.
- `Papers.arxiv_2205_04600.pegll_unordered_choice_complete`: exact match/fail behavior of
  Figure 11's `fail`/`pass` chain on unordered choice rules.
-/

public section

namespace Papers.arxiv_2205_04600

universe u v

/-! ### Part 1: Unconditional Soundness for All Mathlib Context-Free Grammars -/

section CFGSoundness

variable {T : Type u}

/-- Helper: congruence of `ContextFreeGrammar.Derives` under list concatenation. -/
private theorem cfg_derives_append {cfg : ContextFreeGrammar T}
    {u₁ v₁ u₂ v₂ : List (Symbol T cfg.NT)}
    (h₁ : cfg.Derives u₁ v₁) (h₂ : cfg.Derives u₂ v₂) :
    cfg.Derives (u₁ ++ u₂) (v₁ ++ v₂) :=
  (h₁.append_right u₂).trans (h₂.append_left v₁)

/-- Helper: `isLookaheadBeforeDot` is always `false` for `ofCFGRules cfg ruleList`. -/
private theorem ofCFGRules_not_lookahead (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    (ruleList : List (ContextFreeRule T cfg.NT)) (L : Slot cfg.NT) :
    isLookaheadBeforeDot (ofCFGRules cfg ruleList) L = false := by
  cases h : isLookaheadBeforeDot (ofCFGRules cfg ruleList) L with
  | false => rfl
  | true =>
    rcases (isLookaheadBeforeDot_eq_true_iff _ L).mp h with ⟨X, _, a, d, seq, Y, _, hseq, hat⟩
    rcases ofCFGRules_alt_mem_rule cfg hseq with ⟨r, _, _, rfl⟩
    rcases hat with hat | hat
    · rcases List.mem_map.mp (List.mem_of_getElem? hat) with ⟨sym, _, hsym⟩
      cases sym <;> simp at hsym
    · rcases List.mem_map.mp (List.mem_of_getElem? hat) with ⟨sym, _, hsym⟩
      cases sym <;> simp at hsym

/-- Soundness invariant on a descriptor `(L, cU, cI)` for `ofCFGRules cfg ruleList`. -/
def CFGSlotSound (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    (ruleList : List (ContextFreeRule T cfg.NT)) (s : List T) :
    Slot cfg.NT → ℕ → ℕ → Prop
  | .failSlot _, _, _ => True
  | .emptyDone _ _ _, _, _ => False
  | .alt X _ a d, cU, cI =>
      cU ≤ cI ∧ cI ≤ s.length ∧
      ∃ r ∈ cfg.rules, r.input = X ∧
        ((ofCFGRules cfg ruleList).rules X).alts[a]? = some (r.output.map symbolToAtom) ∧
        d ≤ r.output.length ∧
        cfg.Derives (r.output.take d) ((listSlice s cU cI).map .terminal)

/-- Soundness invariant on a BSR element `(L, i, j, k)` for `ofCFGRules cfg ruleList`. -/
def CFGBSRSound (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    (ruleList : List (ContextFreeRule T cfg.NT)) (s : List T) (e : BSRElem cfg.NT) : Prop :=
  match e.slot with
  | .failSlot _ => False
  | .emptyDone X _ a =>
      e.left = e.pivot ∧ e.pivot = e.right ∧ e.right ≤ s.length ∧
      ∃ r ∈ cfg.rules, r.input = X ∧ r.output = [] ∧
        ((ofCFGRules cfg ruleList).rules X).alts[a]? = some []
  | .alt X _ a d =>
      e.ValidBounds ∧ e.right ≤ s.length ∧
      ∃ r ∈ cfg.rules, r.input = X ∧
        ((ofCFGRules cfg ruleList).rules X).alts[a]? = some (r.output.map symbolToAtom) ∧
        0 < d ∧ d ≤ r.output.length ∧
        cfg.Derives (r.output.take d) ((listSlice s e.left e.right).map .terminal)

/-- Soundness invariant on a popped entry `p` for `ofCFGRules cfg ruleList`. -/
def CFGPopSound (cfg : ContextFreeGrammar T) (s : List T) (p : PopEntry cfg.NT) : Prop :=
  ∀ h, p.result = some h →
    p.pos ≤ h ∧ h ≤ s.length ∧
    cfg.Derives [.nonterminal p.nt] ((listSlice s p.pos h).map .terminal)

/-- Soundness invariant on a FailCRF match edge for `ofCFGRules cfg ruleList`. -/
def CFGMatchEdgeSound (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    (ruleList : List (ContextFreeRule T cfg.NT)) (s : List T)
    (e : (cfg.NT × ℕ) × CRFTarget cfg.NT) : Prop :=
  let (Y, j) := e.1
  let ⟨Lm, i⟩ := e.2
  i ≤ j ∧ j ≤ s.length ∧ isFailureTarget Lm = false ∧
  ∀ h, j ≤ h → h ≤ s.length →
    cfg.Derives [.nonterminal Y] ((listSlice s j h).map .terminal) →
      CFGBSRSound cfg ruleList s ⟨Lm, i, j, h⟩ ∧ CFGSlotSound cfg ruleList s Lm i h

/-- Soundness invariant on a FailCRF fail edge for `ofCFGRules cfg ruleList`. -/
def CFGFailEdgeSound (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    (ruleList : List (ContextFreeRule T cfg.NT)) (s : List T)
    (e : (cfg.NT × ℕ) × CRFTarget cfg.NT) : Prop :=
  let ⟨Lf, i⟩ := e.2
  CFGSlotSound cfg ruleList s Lf i i

/-- Global step-preserved CFG soundness invariant for PEGLL on `ofCFGRules cfg ruleList`. -/
structure CFGSoundInv (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    (ruleList : List (ContextFreeRule T cfg.NT)) (s : List T) (st : PEGLLState cfg.NT) : Prop where
  seen_sound : ∀ d ∈ st.seen, CFGSlotSound cfg ruleList s d.slot d.cU d.cI
  queue_sound : ∀ d ∈ st.queue, CFGSlotSound cfg ruleList s d.slot d.cU d.cI
  bsr_sound : ∀ e ∈ st.bsr, CFGBSRSound cfg ruleList s e
  pop_sound : ∀ p ∈ st.popped, CFGPopSound cfg s p
  match_sound : ∀ e ∈ st.matchEdges, CFGMatchEdgeSound cfg ruleList s e
  fail_sound : ∀ e ∈ st.failEdges, CFGFailEdgeSound cfg ruleList s e

section CFGSoundPreservation

variable {cfg : ContextFreeGrammar T} [DecidableEq cfg.NT]
variable {ruleList : List (ContextFreeRule T cfg.NT)}

private theorem cfgSlotSound_alt_zero (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules)
    {s : List T} {X : cfg.NT} {mode : AltMode} {a j : ℕ}
    (hj : j ≤ s.length) (hlt : a < ((ofCFGRules cfg ruleList).rules X).alts.length) :
    CFGSlotSound cfg ruleList s (.alt X mode a 0) j j := by
  have hseq : ((ofCFGRules cfg ruleList).rules X).alts[a]? =
      some (((ofCFGRules cfg ruleList).rules X).alts[a]'hlt) :=
    List.getElem?_eq_getElem hlt
  rcases ofCFGRules_alt_mem_rule cfg hseq with ⟨r, hr, hx, hmap⟩
  refine ⟨Nat.le_refl j, hj, r, (hrl r).mp hr, hx, hmap ▸ hseq, Nat.zero_le _, ?_⟩
  rw [List.take_zero, listSlice_self, List.map_nil]

private theorem cfgSlotSound_firstSlot (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules)
    {s : List T} (X : cfg.NT) {j : ℕ} (hj : j ≤ s.length) :
    CFGSlotSound cfg ruleList s (firstSlot (ofCFGRules cfg ruleList) X) j j := by
  cases he : ((ofCFGRules cfg ruleList).rules X).alts.isEmpty with
  | true => rw [firstSlot_of_alts_empty _ X he]; trivial
  | false =>
    rw [firstSlot_of_unordered _ X he (ofCFGRules_rules_kind cfg ruleList X)]
    have hpos : 0 < ((ofCFGRules cfg ruleList).rules X).alts.length := by
      cases halts : ((ofCFGRules cfg ruleList).rules X).alts with
      | nil => rw [halts] at he; simp at he
      | cons _ _ => simp
    exact cfgSlotSound_alt_zero hrl hj hpos

private theorem cfgSlotSound_failurePath (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules)
    {s : List T} {X : cfg.NT} {mode : AltMode} {a cU : ℕ} {slotF : Slot cfg.NT}
    (hcU : cU ≤ s.length) (hfp : failurePath (ofCFGRules cfg ruleList) X mode a = some slotF) :
    CFGSlotSound cfg ruleList s slotF cU cU := by
  by_cases hlt : a + 1 < ((ofCFGRules cfg ruleList).rules X).alts.length
  · rw [failurePath_of_lt _ X mode a hlt, Option.some.injEq] at hfp
    subst hfp
    exact cfgSlotSound_alt_zero hrl hcU hlt
  · cases mode with
    | std => rw [failurePath_std_of_ge _ X a hlt, Option.some.injEq] at hfp; subst hfp; trivial
    | uFail => rw [failurePath_uFail_of_ge _ X a hlt, Option.some.injEq] at hfp; subst hfp; trivial
    | uPass => rw [failurePath_uPass_of_ge _ X a hlt] at hfp; cases hfp

private theorem cfgSlotSound_passNext (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules)
    {s : List T} {X : cfg.NT} {mode : AltMode} {a cU : ℕ} {Lp : Slot cfg.NT}
    (hcU : cU ≤ s.length) (hpn : passNext (ofCFGRules cfg ruleList) X mode a = some Lp) :
    CFGSlotSound cfg ruleList s Lp cU cU := by
  cases mode with
  | std => rw [passNext_std] at hpn; cases hpn
  | uFail =>
    by_cases hlt : a + 1 < ((ofCFGRules cfg ruleList).rules X).alts.length
    · rw [passNext_uFail_of_lt _ X a hlt, Option.some.injEq] at hpn
      subst hpn
      exact cfgSlotSound_alt_zero hrl hcU hlt
    · rw [passNext_uFail_of_ge _ X a hlt] at hpn; cases hpn
  | uPass =>
    by_cases hlt : a + 1 < ((ofCFGRules cfg ruleList).rules X).alts.length
    · rw [passNext_uPass_of_lt _ X a hlt, Option.some.injEq] at hpn
      subst hpn
      exact cfgSlotSound_alt_zero hrl hcU hlt
    · rw [passNext_uPass_of_ge _ X a hlt] at hpn; cases hpn

private theorem addDesc_cfgSoundInv {s : List T} {st : PEGLLState cfg.NT}
    (hinv : CFGSoundInv cfg ruleList s st) {d : Descriptor cfg.NT}
    (hd : CFGSlotSound cfg ruleList s d.slot d.cU d.cI) :
    CFGSoundInv cfg ruleList s (addDesc st d) := by
  by_cases h : d ∈ st.seen
  · rw [addDesc_of_mem h]; exact hinv
  · rw [addDesc_of_not_mem h]
    exact ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hd) (hinv.seen_sound x),
      fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hd) (hinv.queue_sound x),
      hinv.bsr_sound, hinv.pop_sound, hinv.match_sound, hinv.fail_sound⟩

private theorem addMatch_cfgSoundInv {s : List T} {st : PEGLLState cfg.NT}
    (hinv : CFGSoundInv cfg ruleList s st) {L : Slot cfg.NT} {i j h : ℕ}
    (hft : isFailureTarget L = false)
    (hb : CFGBSRSound cfg ruleList s ⟨L, i, j, h⟩)
    (hs : CFGSlotSound cfg ruleList s L i h) :
    CFGSoundInv cfg ruleList s (addMatch (ofCFGRules cfg ruleList) st L i j h) := by
  rw [addMatch_of_normal _ st hft (ofCFGRules_not_lookahead cfg ruleList L)]
  have hinv' : CFGSoundInv cfg ruleList s { st with bsr := addUnique ⟨L, i, j, h⟩ st.bsr } :=
    ⟨hinv.seen_sound, hinv.queue_sound,
     fun e he ↦ (mem_addUnique.mp he).elim (fun hEq ↦ by subst hEq; exact hb) (hinv.bsr_sound e),
     hinv.pop_sound, hinv.match_sound, hinv.fail_sound⟩
  exact addDesc_cfgSoundInv hinv' hs

private theorem addFail_cfgSoundInv {s : List T} {st : PEGLLState cfg.NT}
    (hinv : CFGSoundInv cfg ruleList s st) {L : Slot cfg.NT} {i j : ℕ}
    (hs : CFGSlotSound cfg ruleList s L i i) :
    CFGSoundInv cfg ruleList s (addFail (ofCFGRules cfg ruleList) st L i j) := by
  rw [addFail_of_not_lookahead _ st (ofCFGRules_not_lookahead cfg ruleList L)]
  exact addDesc_cfgSoundInv hinv hs

private theorem foldl_cfgSoundInv {α : Type*} {s : List T}
    (f : PEGLLState cfg.NT → α → PEGLLState cfg.NT) (l : List α)
    (hf : ∀ acc a, a ∈ l → CFGSoundInv cfg ruleList s acc →
      CFGSoundInv cfg ruleList s (f acc a))
    {st : PEGLLState cfg.NT} (hinv : CFGSoundInv cfg ruleList s st) :
    CFGSoundInv cfg ruleList s (l.foldl f st) := by
  induction l generalizing st with
  | nil => exact hinv
  | cons a as ih =>
    exact ih (fun acc x hx ↦ hf acc x (List.mem_cons_of_mem a hx))
      (hf st a List.mem_cons_self hinv)

private theorem callAddMatchEdge_cfgSoundInv {s : List T} {st : PEGLLState cfg.NT}
    (hinv : CFGSoundInv cfg ruleList s st) {Lm : Slot cfg.NT} {X : cfg.NT} {i j : ℕ}
    (hme : CFGMatchEdgeSound cfg ruleList s ((X, j), ⟨Lm, i⟩)) :
    CFGSoundInv cfg ruleList s (callAddMatchEdge (ofCFGRules cfg ruleList) st Lm X i j) := by
  by_cases he : ((X, j), ⟨Lm, i⟩) ∈ st.matchEdges
  · rw [callAddMatchEdge_of_mem _ he]; exact hinv
  · rw [callAddMatchEdge_of_not_mem _ he]
    have hinv1 : CFGSoundInv cfg ruleList s
        { st with matchEdges := ((X, j), ⟨Lm, i⟩) :: st.matchEdges } :=
      ⟨hinv.seen_sound, hinv.queue_sound, hinv.bsr_sound, hinv.pop_sound,
       fun e he' ↦ (List.mem_cons.mp he').elim (fun hEq ↦ hEq ▸ hme) (hinv.match_sound e),
       hinv.fail_sound⟩
    refine foldl_cfgSoundInv _ st.popped (fun acc p hp hacc ↦ ?_) hinv1
    by_cases hcond : p.nt = X ∧ p.pos = j
    · rw [ite_eq_left hcond]
      cases hres : p.result with
      | none => exact hacc
      | some h =>
        have hps := hinv.pop_sound p hp h hres
        rw [hcond.1, hcond.2] at hps
        rcases hme.2.2.2 h hps.1 hps.2.1 hps.2.2 with ⟨hb, hsl⟩
        exact addMatch_cfgSoundInv hacc hme.2.2.1 hb hsl
    · simp only [hcond, ↓reduceIte]; exact hacc

private theorem callAddFailEdge_cfgSoundInv {s : List T} {st : PEGLLState cfg.NT}
    (hinv : CFGSoundInv cfg ruleList s st) {Lf : Slot cfg.NT} {X : cfg.NT} {i j : ℕ}
    (hfe : CFGFailEdgeSound cfg ruleList s ((X, j), ⟨Lf, i⟩)) :
    CFGSoundInv cfg ruleList s (callAddFailEdge (ofCFGRules cfg ruleList) st Lf X i j) := by
  by_cases he : ((X, j), ⟨Lf, i⟩) ∈ st.failEdges
  · rw [callAddFailEdge_of_mem _ he]; exact hinv
  · rw [callAddFailEdge_of_not_mem _ he]
    have hinv1 : CFGSoundInv cfg ruleList s
        { st with failEdges := ((X, j), ⟨Lf, i⟩) :: st.failEdges } :=
      ⟨hinv.seen_sound, hinv.queue_sound, hinv.bsr_sound, hinv.pop_sound, hinv.match_sound,
       fun e he' ↦ (List.mem_cons.mp he').elim (fun hEq ↦ hEq ▸ hfe) (hinv.fail_sound e)⟩
    refine foldl_cfgSoundInv _ st.popped (fun acc p _ hacc ↦ ?_) hinv1
    by_cases hcond : p.nt = X ∧ p.pos = j ∧ p.result = none
    · rw [ite_eq_left hcond]; exact addFail_cfgSoundInv hacc hfe
    · simp only [hcond, ↓reduceIte]; exact hacc

private theorem call_cfgSoundInv (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules)
    {s : List T} {st : PEGLLState cfg.NT} (hinv : CFGSoundInv cfg ruleList s st)
    {mTarget fTarget : Option (Slot cfg.NT)} {X : cfg.NT} {i j : ℕ} (hj : j ≤ s.length)
    (hmT : ∀ Lm, mTarget = some Lm → CFGMatchEdgeSound cfg ruleList s ((X, j), ⟨Lm, i⟩))
    (hfT : ∀ Lf, fTarget = some Lf → CFGFailEdgeSound cfg ruleList s ((X, j), ⟨Lf, i⟩)) :
    CFGSoundInv cfg ruleList s (call (ofCFGRules cfg ruleList) st mTarget fTarget X i j) := by
  have h1 : CFGSoundInv cfg ruleList s (callEnsureNode (ofCFGRules cfg ruleList) st X j) := by
    by_cases hv : (X, j) ∈ st.crfNodes
    · rw [callEnsureNode_of_mem _ hv]; exact hinv
    · rw [callEnsureNode_of_not_mem _ hv, addNt_eq_addDesc]
      have hinv' : CFGSoundInv cfg ruleList s { st with crfNodes := (X, j) :: st.crfNodes } :=
        ⟨hinv.seen_sound, hinv.queue_sound, hinv.bsr_sound, hinv.pop_sound,
         hinv.match_sound, hinv.fail_sound⟩
      exact addDesc_cfgSoundInv hinv' (cfgSlotSound_firstSlot hrl X hj)
  cases mTarget with
  | none =>
    cases fTarget with
    | none => rw [call_none_none]; exact h1
    | some Lf => rw [call_none_some]; exact callAddFailEdge_cfgSoundInv h1 (hfT Lf rfl)
  | some Lm =>
    have h2 := callAddMatchEdge_cfgSoundInv h1 (hmT Lm rfl)
    cases fTarget with
    | none => rw [call_some_none]; exact h2
    | some Lf => rw [call_some_some]; exact callAddFailEdge_cfgSoundInv h2 (hfT Lf rfl)

private theorem rtn_cfgSoundInv {s : List T} {st : PEGLLState cfg.NT}
    (hinv : CFGSoundInv cfg ruleList s st) {X : cfg.NT} {j : ℕ} {res : Option ℕ}
    (hp : CFGPopSound cfg s ⟨X, j, res⟩) :
    CFGSoundInv cfg ruleList s (rtn (ofCFGRules cfg ruleList) st X j res) := by
  by_cases hmem : ⟨X, j, res⟩ ∈ st.popped
  · rw [rtn_of_mem _ hmem]; exact hinv
  · have hinv1 : CFGSoundInv cfg ruleList s { st with popped := ⟨X, j, res⟩ :: st.popped } :=
      ⟨hinv.seen_sound, hinv.queue_sound, hinv.bsr_sound,
       fun p hp' ↦ (List.mem_cons.mp hp').elim (fun hEq ↦ hEq ▸ hp) (hinv.pop_sound p),
       hinv.match_sound, hinv.fail_sound⟩
    cases res with
    | some h =>
      rw [rtn_of_not_mem_some _ hmem]
      rcases hp h rfl with ⟨hjh, hhs, hder⟩
      refine foldl_cfgSoundInv _ st.matchEdges (fun acc e he hacc ↦ ?_) hinv1
      by_cases hme : e.1 = (X, j)
      · simp only [hme, ↓reduceIte]
        have hes := hinv.match_sound e he
        unfold CFGMatchEdgeSound at hes
        rw [hme] at hes
        rcases hes.2.2.2 h hjh hhs hder with ⟨hb, hsl⟩
        exact addMatch_cfgSoundInv hacc hes.2.2.1 hb hsl
      · simp only [hme, ↓reduceIte]; exact hacc
    | none =>
      rw [rtn_of_not_mem_none _ hmem]
      refine foldl_cfgSoundInv _ st.failEdges (fun acc e he hacc ↦ ?_) hinv1
      by_cases hfe : e.1 = (X, j)
      · simp only [hfe, ↓reduceIte]
        exact addFail_cfgSoundInv hacc (hinv.fail_sound e he)
      · simp only [hfe, ↓reduceIte]; exact hacc

private theorem processDesc_cfgSoundInv [DecidableEq T]
    (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules)
    {s : List T} {st : PEGLLState cfg.NT} (hinv : CFGSoundInv cfg ruleList s st)
    {d : Descriptor cfg.NT} (hd : CFGSlotSound cfg ruleList s d.slot d.cU d.cI) :
    CFGSoundInv cfg ruleList s (processDesc (ofCFGRules cfg ruleList) s st d) := by
  rcases d with ⟨slot, cU, cI⟩
  cases slot with
  | failSlot X =>
    rw [processDesc_failSlot]
    exact rtn_cfgSoundInv hinv (fun _ hc ↦ by cases hc)
  | emptyDone X m a =>
    rw [processDesc_emptyDone]; exact hinv
  | alt X mode a dot =>
    rcases hd with ⟨hcUI, hcIs, r, hr, hx, hseq, hdot_le, hder⟩
    dsimp only at hcUI hcIs hder
    cases hat : (r.output.map symbolToAtom)[dot]? with
    | none =>
      rw [processDesc_alt_end _ s st hseq hat]
      dsimp only
      have hlen_le : r.output.length ≤ dot := by
        by_contra hlt
        have hlt' : dot < (r.output.map symbolToAtom).length := by
          rw [List.length_map]; exact Nat.not_le.mp hlt
        simp [List.getElem?_eq_getElem hlt'] at hat
      have hdot_eq : dot = r.output.length := Nat.le_antisymm hdot_le hlen_le
      rw [hdot_eq, List.take_length] at hder
      have hprod : cfg.Produces [.nonterminal X] r.output := by
        refine ⟨r, hr, ?_⟩
        rw [← hx]
        exact ContextFreeRule.Rewrites.input_output
      have hnt_der : cfg.Derives [.nonterminal X] ((listSlice s cU cI).map .terminal) :=
        hprod.single.trans hder
      have hinv1 : CFGSoundInv cfg ruleList s { st with bsr :=
          (if (r.output.map symbolToAtom).isEmpty then
            addUnique ⟨.emptyDone X mode a, cU, cI, cI⟩ st.bsr
          else st.bsr) } := by
        cases hem : (r.output.map symbolToAtom).isEmpty with
        | true =>
          simp only [↓reduceIte]
          have hnil : r.output = [] := List.map_eq_nil_iff.mp (List.isEmpty_iff.mp hem)
          rw [hnil] at hder
          have hslice_nil : listSlice s cU cI = [] := by
            generalize hu : ([] : List (Symbol T cfg.NT)) = u at hder
            cases hder using Relation.ReflTransGen.head_induction_on with
            | refl => exact List.map_eq_nil_iff.mp hu.symm
            | head hprod' _ =>
              subst hu
              rcases hprod' with ⟨r', _, hrew'⟩
              cases hrew'.nonterminal_input_mem
          have hcEq : cU = cI := eq_of_listSlice_eq_nil hcUI hcIs hslice_nil
          have hbs : CFGBSRSound cfg ruleList s ⟨.emptyDone X mode a, cU, cI, cI⟩ :=
            ⟨hcEq, rfl, hcIs, r, hr, hx, hnil, by simpa [hnil] using hseq⟩
          exact ⟨hinv.seen_sound, hinv.queue_sound,
            fun e he ↦ (mem_addUnique.mp he).elim (fun hEq ↦ by subst hEq; exact hbs)
              (hinv.bsr_sound e),
            hinv.pop_sound, hinv.match_sound, hinv.fail_sound⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv
      have hinv2 := rtn_cfgSoundInv (X := X) (j := cU) (res := some cI) hinv1
        (fun h hh ↦ by cases hh; exact ⟨hcUI, hcIs, hnt_der⟩)
      cases hpn : passNext (ofCFGRules cfg ruleList) X mode a with
      | none => exact hinv2
      | some Lp =>
        exact addDesc_cfgSoundInv hinv2 (cfgSlotSound_passNext hrl (hcUI.trans hcIs) hpn)
    | some atom =>
      have hlt : dot < r.output.length := by
        by_contra hge
        have hnone : (r.output.map symbolToAtom)[dot]? = none :=
          List.getElem?_eq_none (by rw [List.length_map]; exact Nat.not_lt.mp hge)
        rw [hnone] at hat; cases hat
      have htake : r.output.take (dot + 1) = r.output.take dot ++ [r.output[dot]'hlt] :=
        List.take_succ_eq_append_getElem hlt
      have hat_eq : symbolToAtom (r.output[dot]'hlt) = atom := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hlt] at hat
        exact Option.some.inj hat
      cases hsym : r.output[dot]'hlt with
      | terminal c =>
        rw [hsym, symbolToAtom_terminal] at hat_eq; subst hat_eq
        by_cases hm : s[cI]? = some c
        · rw [processDesc_alt_term_match _ s st hseq hat hm]
          have hcI1 : cI + 1 ≤ s.length := by
            by_contra hgt
            rw [List.getElem?_eq_none (by omega : s.length ≤ cI)] at hm
            cases hm
          have hslice : listSlice s cU (cI + 1) = listSlice s cU cI ++ [c] := by
            rw [listSlice_append s hcUI (Nat.le_succ cI), listSlice_step hm]
          have hder' : cfg.Derives (r.output.take (dot + 1))
              ((listSlice s cU (cI + 1)).map .terminal) := by
            rw [htake, hsym, hslice, List.map_append]
            exact hder.append_right [.terminal c]
          have hbs : CFGBSRSound cfg ruleList s ⟨.alt X mode a (dot + 1), cU, cI, cI + 1⟩ :=
            ⟨(BSRElem.validBounds_iff _).mpr ⟨hcUI, Nat.le_succ cI⟩, hcI1, r, hr, hx, hseq,
             Nat.succ_pos dot, hlt, hder'⟩
          have hsl : CFGSlotSound cfg ruleList s (.alt X mode a (dot + 1)) cU (cI + 1) :=
            ⟨hcUI.trans (Nat.le_succ cI), hcI1, r, hr, hx, hseq, hlt, hder'⟩
          have hinv' : CFGSoundInv cfg ruleList s
              { st with bsr := addUnique ⟨.alt X mode a (dot + 1), cU, cI, cI + 1⟩ st.bsr } :=
            ⟨hinv.seen_sound, hinv.queue_sound,
             fun e he ↦ (mem_addUnique.mp he).elim (fun hEq ↦ by subst hEq; exact hbs)
               (hinv.bsr_sound e),
             hinv.pop_sound, hinv.match_sound, hinv.fail_sound⟩
          exact addDesc_cfgSoundInv hinv' hsl
        · cases hfp : failurePath (ofCFGRules cfg ruleList) X mode a with
          | none =>
            rw [processDesc_alt_term_fail_none _ s st hseq hat hm hfp]; exact hinv
          | some slotF =>
            rw [processDesc_alt_term_fail_some _ s st hseq hat hm hfp]
            exact addDesc_cfgSoundInv hinv (cfgSlotSound_failurePath hrl (hcUI.trans hcIs) hfp)
      | nonterminal Y =>
        rw [hsym, symbolToAtom_nonterminal] at hat_eq; subst hat_eq
        rw [processDesc_alt_nt _ s st hseq hat]
        refine call_cfgSoundInv hrl hinv hcIs ?_ ?_
        · intro Lm hLm; cases hLm
          refine ⟨hcUI, hcIs, rfl, fun h hcIh hhs hYder ↦ ?_⟩
          have hslice : listSlice s cU h = listSlice s cU cI ++ listSlice s cI h :=
            listSlice_append s hcUI hcIh
          have hder' : cfg.Derives (r.output.take (dot + 1))
              ((listSlice s cU h).map .terminal) := by
            rw [htake, hsym, hslice, List.map_append]
            exact cfg_derives_append hder hYder
          exact ⟨⟨(BSRElem.validBounds_iff _).mpr ⟨hcUI, hcIh⟩, hhs, r, hr, hx, hseq,
            Nat.succ_pos dot, hlt, hder'⟩,
            ⟨hcUI.trans hcIh, hhs, r, hr, hx, hseq, hlt, hder'⟩⟩
        · intro Lf hLf
          exact cfgSlotSound_failurePath hrl (hcUI.trans hcIs) hLf

private theorem stepDesc_cfgSoundInv [DecidableEq T]
    (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules)
    {s : List T} {st : PEGLLState cfg.NT} (hinv : CFGSoundInv cfg ruleList s st) :
    CFGSoundInv cfg ruleList s (stepDesc (ofCFGRules cfg ruleList) s st) := by
  cases hq : st.queue with
  | nil => rw [stepDesc_of_queue_nil _ s hq]; exact hinv
  | cons d rest =>
    rw [stepDesc_of_queue_cons _ s hq]
    have hd := hinv.queue_sound d (hq ▸ List.mem_cons_self)
    have hinv' : CFGSoundInv cfg ruleList s { st with queue := rest } :=
      ⟨hinv.seen_sound, fun x hx ↦ hinv.queue_sound x (hq ▸ List.mem_cons_of_mem d hx),
       hinv.bsr_sound, hinv.pop_sound, hinv.match_sound, hinv.fail_sound⟩
    exact processDesc_cfgSoundInv hrl hinv' hd

private theorem initState_cfgSoundInv (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules) (s : List T) :
    CFGSoundInv cfg ruleList s (initState (ofCFGRules cfg ruleList)) := by
  have hs := cfgSlotSound_firstSlot hrl cfg.initial (Nat.zero_le s.length)
  exact ⟨fun d hd ↦ by rw [initState_seen, List.mem_singleton] at hd; exact hd ▸ hs,
    fun d hd ↦ by rw [initState_queue, List.mem_singleton] at hd; exact hd ▸ hs,
    by simp, by simp, by simp, by simp⟩

private theorem runFuel_cfgSoundInv [DecidableEq T]
    (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules)
    {s : List T} (fuel : ℕ) {st : PEGLLState cfg.NT}
    (hinv : CFGSoundInv cfg ruleList s st) :
    CFGSoundInv cfg ruleList s (runFuel (ofCFGRules cfg ruleList) s fuel st) := by
  induction fuel generalizing st with
  | zero => rw [runFuel_zero]; exact hinv
  | succ f ih =>
    cases hq : st.queue with
    | nil => rw [runFuel_succ_of_empty _ s f hq]; exact hinv
    | cons d rest =>
      rw [runFuel_succ_of_cons _ s f hq]
      exact ih (stepDesc_cfgSoundInv hrl hinv)

end CFGSoundPreservation

/-- Unconditional CFG soundness of PEGLL (all Mathlib `ContextFreeGrammar`s, including
left-recursive and ambiguous grammars): `CFGSoundInv` holds at termination of `run`. -/
theorem pegll_cfg_sound (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    {ruleList : List (ContextFreeRule T cfg.NT)} [DecidableEq T]
    (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules)
    (nts : List cfg.NT) (s : List T) :
    CFGSoundInv cfg ruleList s (run (ofCFGRules cfg ruleList) nts s) :=
  runFuel_cfgSoundInv hrl _ (initState_cfgSoundInv hrl s)

/-- Every complete BSR element recorded by PEGLL for `ofCFGRules cfg ruleList` corresponds to a
valid Mathlib `ContextFreeGrammar.Derives` derivation of `listSlice s e.left e.right`. -/
theorem pegll_cfg_completeBSR_sound (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    {ruleList : List (ContextFreeRule T cfg.NT)} [DecidableEq T]
    (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules)
    (nts : List cfg.NT) (s : List T) {e : BSRElem cfg.NT}
    (he : e ∈ (run (ofCFGRules cfg ruleList) nts s).bsr)
    (hcomp : e.IsComplete (ofCFGRules cfg ruleList)) :
    e.left ≤ e.right ∧ e.right ≤ s.length ∧
    cfg.Derives [.nonterminal e.slot.head] ((listSlice s e.left e.right).map .terminal) := by
  have hbs := (pegll_cfg_sound cfg hrl nts s).bsr_sound e he
  rcases e with ⟨slot, i, j, k⟩
  cases slot with
  | failSlot X => simp [BSRElem.isComplete_failSlot] at hcomp
  | emptyDone X mode a =>
    rcases hbs with ⟨hij, hjk, hks, r, hr, hx, hnil, _⟩
    refine ⟨by omega, hks, ?_⟩
    rw [Slot.head_emptyDone, hij, hjk, listSlice_self, List.map_nil]
    have hprod : cfg.Produces [.nonterminal X] [] := by
      refine ⟨r, hr, ?_⟩
      conv_rhs => rw [← hnil]
      rw [← hx]
      exact ContextFreeRule.Rewrites.input_output
    exact hprod.single
  | alt X mode a d =>
    rcases hbs with ⟨hvb, hks, r, hr, hx, hseq, _, _, hder⟩
    rcases (BSRElem.isComplete_alt_iff _ X mode a d i j k).mp hcomp with ⟨seq', hseq', _, rfl⟩
    rw [hseq] at hseq'; cases hseq'
    rw [List.length_map, List.take_length] at hder
    rcases (BSRElem.validBounds_iff _).mp hvb with ⟨hij, hjk⟩
    have hprod : cfg.Produces [.nonterminal X] r.output := by
      refine ⟨r, hr, ?_⟩
      rw [← hx]
      exact ContextFreeRule.Rewrites.input_output
    exact ⟨hij.trans hjk, hks, hprod.single.trans hder⟩

end CFGSoundness

/-! ### Part 2: Completeness and Exactness for Non-Left-Recursive CFGs -/

section CFGCompleteness

variable {T : Type u}

/-- Absence of direct and indirect left recursion (acyclicity of the nullable-prefix left-corner
relation, matching Section 6 `main.tex:411-413`): `rank : cfg.NT → ℕ` strictly decreases along
every left-corner call `r.input → B` preceded only by nullable symbols. -/
def CFGNoLeftRec (cfg : ContextFreeGrammar T) (rank : cfg.NT → ℕ) : Prop :=
  ∀ r ∈ cfg.rules, ∀ (d : ℕ) (B : cfg.NT),
    r.output[d]? = some (.nonterminal B) →
    cfg.Derives (r.output.take d) [] →
    rank B < rank r.input

/-- Characterization of `CFGNoLeftRec`. -/
theorem cfgNoLeftRec_iff {cfg : ContextFreeGrammar T} {rank : cfg.NT → ℕ} :
    CFGNoLeftRec cfg rank ↔
      ∀ r ∈ cfg.rules, ∀ (d : ℕ) (B : cfg.NT),
        r.output[d]? = some (.nonterminal B) →
        cfg.Derives (r.output.take d) [] →
        rank B < rank r.input :=
  Iff.rfl

section CFGCompleteProofs

variable {cfg : ContextFreeGrammar T} [DecidableEq cfg.NT]
variable {ruleList : List (ContextFreeRule T cfg.NT)}

/-- Step 1: In a closed, sound state of a non-left-recursive CFG, every demanded nonterminal
`(X, j)` returns at least one outcome (`some h` or `none`) in `st.popped`. -/
private theorem pegll_cfg_demanded_pops
    {rank : cfg.NT → ℕ} (hnlr : CFGNoLeftRec cfg rank)
    {s : List T} {st : PEGLLState cfg.NT}
    (hcrf : CRFClosed (ofCFGRules cfg ruleList) st)
    (hproc : ∀ d ∈ st.seen, DescProcessed (ofCFGRules cfg ruleList) s st d)
    (hsound : CFGSoundInv cfg ruleList s st)
    (X : cfg.NT) (j : ℕ) (hj : j ≤ s.length)
    (hdem : ⟨firstSlot (ofCFGRules cfg ruleList) X, j, j⟩ ∈ st.seen) :
    ∃ res : Option ℕ, ⟨X, j, res⟩ ∈ st.popped := by
  let G := ofCFGRules cfg ruleList
  have hmain : ∀ (rem : ℕ) (rk : ℕ) (X : cfg.NT) (j : ℕ),
      j ≤ s.length → s.length - j = rem → rank X = rk →
      ⟨firstSlot G X, j, j⟩ ∈ st.seen →
      ∃ res : Option ℕ, ⟨X, j, res⟩ ∈ st.popped := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | _ rem ihRem =>
      intro rk
      induction rk using Nat.strong_induction_on with
      | _ rk ihRk =>
        intro X j hjs hrem hrk hseen0
        have hrec : ∀ (Y : cfg.NT) (cI : ℕ),
            j ≤ cI → cI ≤ s.length →
            (j < cI ∨ rank Y < rank X) →
            ⟨firstSlot G Y, cI, cI⟩ ∈ st.seen →
            ∃ res : Option ℕ, ⟨Y, cI, res⟩ ∈ st.popped := by
          intro Y cI hjcI hcIs hlt hYseen
          by_cases hjl : j < cI
          · exact ihRem (s.length - cI) (by omega) (rank Y) Y cI hcIs rfl rfl hYseen
          · have hrlt : rank Y < rank X := hlt.resolve_left hjl
            have hEq : cI = j := by omega
            subst hEq
            exact ihRk (rank Y) (hrk ▸ hrlt) Y cI hcIs hrem rfl hYseen
        have hstepAlt : ∀ (a : ℕ) (seq : List (Atom T cfg.NT)),
            (G.rules X).alts[a]? = some seq →
            ∀ (remD : ℕ) (d cI : ℕ),
              seq.length - d = remD → d ≤ seq.length →
              ⟨.alt X .uFail a d, j, cI⟩ ∈ st.seen →
              (∃ res, ⟨X, j, res⟩ ∈ st.popped) ∨
              (∀ slotF, failurePath G X .uFail a = some slotF → ⟨slotF, j, j⟩ ∈ st.seen) := by
          intro a seq hseq remD
          induction remD with
          | zero =>
            intro d cI hremD hdle hseen
            have hat : seq[d]? = none := List.getElem?_eq_none (by omega)
            exact Or.inl ⟨some cI, (hproc _ hseen).alt_end hseq hat |>.2.1⟩
          | succ m ihm =>
            intro d cI hremD hdle hseen
            have hdlt : d < seq.length := by omega
            have hss := hsound.seen_sound _ hseen
            rcases hss with ⟨hjcI, hcIs, r, hr, hx, hseq', _, hder⟩
            dsimp only at hjcI hcIs
            rw [hseq] at hseq'; cases hseq'
            have hdlt_r : d < r.output.length := by rwa [List.length_map] at hdlt
            have hat : (r.output.map symbolToAtom)[d]? =
                some (symbolToAtom (r.output[d]'hdlt_r)) := by
              rw [List.getElem?_map, List.getElem?_eq_getElem hdlt_r]; rfl
            cases hsym : r.output[d]'hdlt_r with
            | terminal c =>
              rw [hsym] at hat
              by_cases hm : s[cI]? = some c
              · have hseen' := ((hproc _ hseen).alt_term hseq hat).1 hm |>.2
                exact ihm (d + 1) (cI + 1) (by omega) hdlt hseen'
              · exact Or.inr fun slotF hfp ↦ ((hproc _ hseen).alt_term hseq hat).2 hm slotF hfp
            | nonterminal Y =>
              rw [hsym] at hat
              rcases (hproc _ hseen).alt_nt hseq hat with ⟨hnode, hme, hfe⟩
              have hYseen := hcrf.crf_demanded (Y, cI) hnode
              have hdec : j < cI ∨ rank Y < rank X := by
                by_cases hltj : j < cI
                · exact Or.inl hltj
                · right
                  have hjEq : j = cI := by omega
                  subst hjEq
                  rw [listSlice_self, List.map_nil] at hder
                  have hgetY : r.output[d]? = some (.nonterminal Y) := by
                    rw [List.getElem?_eq_getElem hdlt_r, hsym]
                  have hltY := hnlr r hr d Y hgetY hder
                  rwa [hx] at hltY
              rcases hrec Y cI hjcI hcIs hdec hYseen with ⟨resY, hpopY⟩
              cases resY with
              | some h =>
                have heff := hcrf.match_closed _ hme _ hpopY rfl rfl h rfl
                have hseen' := (heff.of_regular rfl (ofCFGRules_not_lookahead cfg ruleList _)).2
                exact ihm (d + 1) h (by omega) hdlt hseen'
              | none =>
                refine Or.inr fun slotF hfp ↦ ?_
                have heff := hcrf.fail_closed _ (hfe slotF hfp) _ hpopY rfl rfl rfl
                exact heff.of_nonLookahead (ofCFGRules_not_lookahead cfg ruleList _)
        have haltsLoop : ∀ (remA a : ℕ),
            (G.rules X).alts.length - a = remA → a ≤ (G.rules X).alts.length →
            (if a < (G.rules X).alts.length then ⟨.alt X .uFail a 0, j, j⟩ ∈ st.seen
             else ⟨.failSlot X, j, j⟩ ∈ st.seen) →
            ∃ res, ⟨X, j, res⟩ ∈ st.popped := by
          intro remA
          induction remA with
          | zero =>
            intro a hremA hale hseenA
            have hnotlt : ¬ a < (G.rules X).alts.length := by omega
            simp only [hnotlt, ↓reduceIte] at hseenA
            exact ⟨none, (hproc _ hseenA).failSlot⟩
          | succ m ihm =>
            intro a hremA hale hseenA
            have halt : a < (G.rules X).alts.length := by omega
            simp only [halt, ↓reduceIte] at hseenA
            have hseq : (G.rules X).alts[a]? = some ((G.rules X).alts[a]'halt) :=
              List.getElem?_eq_getElem halt
            rcases hstepAlt a _ hseq ((G.rules X).alts[a]'halt).length 0 j
              (Nat.sub_zero _) (Nat.zero_le _) hseenA with hpop | hfail
            · exact hpop
            · apply ihm (a + 1) (by omega) halt
              by_cases hlt1 : a + 1 < (G.rules X).alts.length
              · simp only [hlt1, ↓reduceIte]
                exact hfail (.alt X .uFail (a + 1) 0) (failurePath_of_lt G X .uFail a hlt1)
              · simp only [hlt1, ↓reduceIte]
                exact hfail (.failSlot X) (failurePath_uFail_of_ge G X a hlt1)
        apply haltsLoop (G.rules X).alts.length 0 (Nat.sub_zero _) (Nat.zero_le _)
        cases hem : (G.rules X).alts.isEmpty with
        | true =>
          rw [firstSlot_of_alts_empty G X hem] at hseen0
          have hlen0 : (G.rules X).alts.length = 0 := by rw [List.isEmpty_iff.mp hem]; rfl
          simp only [hlen0, Nat.not_lt_zero, ↓reduceIte]
          exact hseen0
        | false =>
          rw [firstSlot_of_unordered G X hem (ofCFGRules_rules_kind cfg ruleList X)] at hseen0
          have hpos : 0 < (G.rules X).alts.length := by
            cases halts : (G.rules X).alts with
            | nil => rw [halts] at hem; simp at hem
            | cons _ _ => simp
          simp only [hpos, ↓reduceIte]
          exact hseen0
  exact hmain (s.length - j) (rank X) X j hj rfl rfl hdem

/-- Step 2: Because every demanded nonterminal returns at least one outcome, every alternate
`a < (G.rules X).alts.length` of a demanded nonterminal `X` is entered at `(j, j)` in either
`.uFail` or `.uPass` mode. -/
private theorem pegll_cfg_all_alts_entered
    {rank : cfg.NT → ℕ} (hnlr : CFGNoLeftRec cfg rank)
    {s : List T} {st : PEGLLState cfg.NT}
    (hcrf : CRFClosed (ofCFGRules cfg ruleList) st)
    (hproc : ∀ d ∈ st.seen, DescProcessed (ofCFGRules cfg ruleList) s st d)
    (hsound : CFGSoundInv cfg ruleList s st)
    (X : cfg.NT) (j : ℕ)
    (hdem : ⟨firstSlot (ofCFGRules cfg ruleList) X, j, j⟩ ∈ st.seen) :
    ∀ a < ((ofCFGRules cfg ruleList).rules X).alts.length,
      ∃ mode : AltMode, (mode = .uFail ∨ mode = .uPass) ∧
        ⟨.alt X mode a 0, j, j⟩ ∈ st.seen := by
  let G := ofCFGRules cfg ruleList
  intro a ha
  induction a with
  | zero =>
    have hne : (G.rules X).alts.isEmpty = false := by
      cases halts : (G.rules X).alts with
      | nil => rw [halts] at ha; simp at ha
      | cons _ _ => rfl
    rw [firstSlot_of_unordered G X hne (ofCFGRules_rules_kind cfg ruleList X)] at hdem
    exact ⟨.uFail, Or.inl rfl, hdem⟩
  | succ a ih =>
    rcases ih (Nat.lt_of_succ_lt ha) with ⟨mode, hmode, hseen0⟩
    have hseq : (G.rules X).alts[a]? = some ((G.rules X).alts[a]'(Nat.lt_of_succ_lt ha)) :=
      List.getElem?_eq_getElem (Nat.lt_of_succ_lt ha)
    have hstep : ∀ (remD d cI : ℕ),
        ((G.rules X).alts[a]'(Nat.lt_of_succ_lt ha)).length - d = remD →
        d ≤ ((G.rules X).alts[a]'(Nat.lt_of_succ_lt ha)).length →
        ⟨.alt X mode a d, j, cI⟩ ∈ st.seen →
        ∃ mode', (mode' = .uFail ∨ mode' = .uPass) ∧ ⟨.alt X mode' (a + 1) 0, j, j⟩ ∈ st.seen := by
      intro remD
      induction remD with
      | zero =>
        intro d cI hremD hdle hseen
        have hat : ((G.rules X).alts[a]'(Nat.lt_of_succ_lt ha))[d]? = none :=
          List.getElem?_eq_none (by omega)
        have hpn : passNext G X mode a = some (.alt X .uPass (a + 1) 0) := by
          rcases hmode with rfl | rfl
          · exact passNext_uFail_of_lt G X a ha
          · exact passNext_uPass_of_lt G X a ha
        exact ⟨.uPass, Or.inr rfl, ((hproc _ hseen).alt_end hseq hat).2.2 _ hpn⟩
      | succ m ihm =>
        intro d cI hremD hdle hseen
        have hdlt : d < ((G.rules X).alts[a]'(Nat.lt_of_succ_lt ha)).length := by omega
        have hss := hsound.seen_sound _ hseen
        rcases hss with ⟨_, hcIs, r, _, _, hseq', _, _⟩
        dsimp only at hcIs
        have hseq_eq : ((G.rules X).alts[a]'(Nat.lt_of_succ_lt ha)) =
            r.output.map symbolToAtom := by
          dsimp only [G] at hseq
          rw [hseq] at hseq'
          exact Option.some.inj hseq'
        have hdlt_r : d < r.output.length := by
          rw [hseq_eq, List.length_map] at hdlt; exact hdlt
        have hat : ((G.rules X).alts[a]'(Nat.lt_of_succ_lt ha))[d]? =
            some (symbolToAtom (r.output[d]'hdlt_r)) := by
          rw [hseq_eq, List.getElem?_map, List.getElem?_eq_getElem hdlt_r]; rfl
        have hfp : failurePath G X mode a = some (.alt X mode (a + 1) 0) :=
          failurePath_of_lt G X mode a ha
        cases hsym : r.output[d]'hdlt_r with
        | terminal c =>
          rw [hsym] at hat
          by_cases hm : s[cI]? = some c
          · exact ihm (d + 1) (cI + 1) (by omega) hdlt (((hproc _ hseen).alt_term hseq hat).1 hm).2
          · exact ⟨mode, hmode, ((hproc _ hseen).alt_term hseq hat).2 hm _ hfp⟩
        | nonterminal Y =>
          rw [hsym] at hat
          rcases (hproc _ hseen).alt_nt hseq hat with ⟨hnode, hme, hfe⟩
          have hYseen := hcrf.crf_demanded (Y, cI) hnode
          rcases pegll_cfg_demanded_pops hnlr hcrf hproc hsound Y cI hcIs hYseen with ⟨resY, hpopY⟩
          cases resY with
          | some h =>
            have heff := hcrf.match_closed _ hme _ hpopY rfl rfl h rfl
            have hseen' := (heff.of_regular rfl (ofCFGRules_not_lookahead cfg ruleList _)).2
            exact ihm (d + 1) h (by omega) hdlt hseen'
          | none =>
            have heff := hcrf.fail_closed _ (hfe _ hfp) _ hpopY rfl rfl rfl
            exact ⟨mode, hmode, heff.of_nonLookahead (ofCFGRules_not_lookahead cfg ruleList _)⟩
    exact hstep _ 0 j (Nat.sub_zero _) (Nat.zero_le _) hseen0

mutual
  /-- Step 3a: Every `ParseTree` of a demanded nonterminal `(X, i)` is materialized in `st.popped`
  and as a complete BSR element in `st.bsr`. -/
  private theorem parseTree_complete
      {rank : cfg.NT → ℕ} (hnlr : CFGNoLeftRec cfg rank)
      {s : List T} {st : PEGLLState cfg.NT}
      (hcrf : CRFClosed (ofCFGRules cfg ruleList) st)
      (hproc : ∀ d ∈ st.seen, DescProcessed (ofCFGRules cfg ruleList) s st d)
      (hsound : CFGSoundInv cfg ruleList s st)
      {X : cfg.NT} {i k : ℕ} :
      ParseTree (ofCFGRules cfg ruleList) s X i k →
      ⟨firstSlot (ofCFGRules cfg ruleList) X, i, i⟩ ∈ st.seen →
      ⟨X, i, some k⟩ ∈ st.popped ∧
      ∃ e ∈ st.bsr, e.slot.head = X ∧ e.left = i ∧ e.right = k ∧
        e.IsComplete (ofCFGRules cfg ruleList)
    | .empty X _ a i halt _, hdem => by
      have haltLt : a < ((ofCFGRules cfg ruleList).rules X).alts.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at halt; cases halt
      rcases pegll_cfg_all_alts_entered hnlr hcrf hproc hsound X i hdem a haltLt with
        ⟨mode, _, hseen⟩
      rcases (hproc _ hseen).alt_end halt rfl with ⟨hemp, hpop, _⟩
      exact ⟨hpop, ⟨.emptyDone X mode a, i, i, i⟩, hemp rfl, rfl, rfl, rfl,
        (BSRElem.isComplete_emptyDone_iff _ X mode a i i i).mpr halt⟩
    | .node X _ a seq halt hne i k ch, hdem => by
      have haltLt : a < ((ofCFGRules cfg ruleList).rules X).alts.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at halt; cases halt
      rcases pegll_cfg_all_alts_entered hnlr hcrf hproc hsound X i hdem a
        haltLt with ⟨mode, _, hseen0⟩
      rcases seqTree_complete hnlr hcrf hproc hsound ch halt mode hseen0 with ⟨hseenEnd, hbsr⟩
      have hat : seq[seq.length]? = none := List.getElem?_eq_none (Nat.le_refl _)
      have hpop := ((hproc _ hseenEnd).alt_end halt hat).2.1
      rcases hbsr hne with ⟨piv, hbm⟩
      exact ⟨hpop, ⟨.alt X mode a seq.length, i, piv, k⟩, hbm, rfl, rfl, rfl,
        (BSRElem.isComplete_alt_iff _ X mode a seq.length i piv k).mpr ⟨seq, halt, hne, rfl⟩⟩

  /-- Step 3b: Every `SeqTree` starting from an entered alternate `⟨.alt X mode a 0, i, i⟩ ∈ seen`
  advances to `⟨.alt X mode a d, i, k⟩ ∈ seen` and (for `0 < d`) records a BSR element. -/
  private theorem seqTree_complete
      {rank : cfg.NT → ℕ} (hnlr : CFGNoLeftRec cfg rank)
      {s : List T} {st : PEGLLState cfg.NT}
      (hcrf : CRFClosed (ofCFGRules cfg ruleList) st)
      (hproc : ∀ d ∈ st.seen, DescProcessed (ofCFGRules cfg ruleList) s st d)
      (hsound : CFGSoundInv cfg ruleList s st)
      {X : cfg.NT} {mode₀ : AltMode} {a : ℕ} {seq : List (Atom T cfg.NT)} {d i k : ℕ} :
      SeqTree (ofCFGRules cfg ruleList) s X mode₀ a seq d i k →
      ((ofCFGRules cfg ruleList).rules X).alts[a]? = some seq →
      ∀ (mode : AltMode),
      ⟨.alt X mode a 0, i, i⟩ ∈ st.seen →
      ⟨.alt X mode a d, i, k⟩ ∈ st.seen ∧
      (0 < d → ∃ piv, ⟨.alt X mode a d, i, piv, k⟩ ∈ st.bsr)
    | .nil i _, _, _, hseen0 => ⟨hseen0, fun h0 ↦ absurd h0 (Nat.lt_irrefl 0)⟩
    | .snocTerm prev hat hget, halt, mode, hseen0 => by
      rcases seqTree_complete hnlr hcrf hproc hsound prev halt mode hseen0 with ⟨hseenPrev, _⟩
      rcases ((hproc _ hseenPrev).alt_term halt hat).1 hget with ⟨hbsr', hseen'⟩
      exact ⟨hseen', fun _ ↦ ⟨_, hbsr'⟩⟩
    | .snocNt prev hat child, halt, mode, hseen0 => by
      rcases seqTree_complete hnlr hcrf hproc hsound prev halt mode hseen0 with ⟨hseenPrev, _⟩
      rcases (hproc _ hseenPrev).alt_nt halt hat with ⟨hnode, hme, _⟩
      have hYdem := hcrf.crf_demanded _ hnode
      rcases parseTree_complete hnlr hcrf hproc hsound child hYdem with ⟨hpopY, _⟩
      have heff := hcrf.match_closed _ hme _ hpopY rfl rfl _ rfl
      rcases heff.of_regular rfl (ofCFGRules_not_lookahead cfg ruleList _) with ⟨hbsr', hseen'⟩
      exact ⟨hseen', fun _ ↦ ⟨_, hbsr'⟩⟩
    | .snocAnd _ hat, halt, _, _ => by
      rcases ofCFGRules_alt_mem_rule cfg halt with ⟨r, _, _, hmap⟩
      rw [hmap] at hat
      rcases List.mem_map.mp (List.mem_of_getElem? hat) with ⟨sym, _, hEq⟩
      cases sym <;> cases hEq
    | .snocNot _ hat, halt, _, _ => by
      rcases ofCFGRules_alt_mem_rule cfg halt with ⟨r, _, _, hmap⟩
      rw [hmap] at hat
      rcases List.mem_map.mp (List.mem_of_getElem? hat) with ⟨sym, _, hEq⟩
      cases sym <;> cases hEq
end

end CFGCompleteProofs

/-- Completeness of PEGLL for every non-left-recursive Mathlib `ContextFreeGrammar`: every
derivation tree of `cfg.initial` spanning `[0, k]` is recorded in both `popped` and `bsr`. -/
theorem pegll_cfg_complete (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    {ruleList : List (ContextFreeRule T cfg.NT)} [DecidableEq T]
    (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules)
    {rank : cfg.NT → ℕ} (hnlr : CFGNoLeftRec cfg rank)
    {nts : List cfg.NT} (hnts : ∀ X : cfg.NT, X ∈ nts)
    {s : List T} {k : ℕ}
    (t : ParseTree (ofCFGRules cfg ruleList) s cfg.initial 0 k) :
    ⟨cfg.initial, 0, some k⟩ ∈ (run (ofCFGRules cfg ruleList) nts s).popped ∧
    ∃ e ∈ (run (ofCFGRules cfg ruleList) nts s).bsr,
      e.slot.head = cfg.initial ∧ e.left = 0 ∧ e.right = k ∧
      e.IsComplete (ofCFGRules cfg ruleList) := by
  rcases pegll_run_closed (G := ofCFGRules cfg ruleList) hnts s with ⟨hstart, hcrf, hproc⟩
  have hsound := pegll_cfg_sound cfg hrl nts s
  exact parseTree_complete hnlr hcrf hproc hsound t hstart

/-- Headline exactness theorem for non-left-recursive Mathlib `ContextFreeGrammar`s (Abstract
`main.tex:50`, Section 4.3 `main.tex:351-386`, Section 6 `main.tex:411-413`): for any CFG `cfg`
with a strict left-corner ranking `CFGNoLeftRec cfg rank`, the following four conditions are
equivalent for every input string `w`:
1. `w ∈ cfg.language` (Mathlib `ContextFreeGrammar.language`);
2. `⟨cfg.initial, 0, some w.length⟩ ∈ (run (ofCFGRules cfg ruleList) nts w).popped`;
3. `∃ e ∈ (run (ofCFGRules cfg ruleList) nts w).bsr` complete for `cfg.initial` spanning
   `[0, w.length]`;
4. `extractResult (ofCFGRules cfg ruleList) (run (ofCFGRules cfg ruleList) nts w) =`
   `some w.length`. -/
theorem pegll_cfg_exact (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    {ruleList : List (ContextFreeRule T cfg.NT)} [DecidableEq T]
    (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules)
    {rank : cfg.NT → ℕ} (hnlr : CFGNoLeftRec cfg rank)
    {nts : List cfg.NT} (hnts : ∀ X : cfg.NT, X ∈ nts) (w : List T) :
    (w ∈ cfg.language ↔
      ⟨cfg.initial, 0, some w.length⟩ ∈ (run (ofCFGRules cfg ruleList) nts w).popped) ∧
    (w ∈ cfg.language ↔
      ∃ e ∈ (run (ofCFGRules cfg ruleList) nts w).bsr,
        e.slot.head = cfg.initial ∧ e.left = 0 ∧ e.right = w.length ∧
        e.IsComplete (ofCFGRules cfg ruleList)) ∧
    (w ∈ cfg.language ↔
      extractResult (ofCFGRules cfg ruleList) (run (ofCFGRules cfg ruleList) nts w) =
        some w.length) := by
  let G := ofCFGRules cfg ruleList
  have h1 : w ∈ cfg.language ↔ ⟨cfg.initial, 0, some w.length⟩ ∈ (run G nts w).popped := by
    constructor
    · intro hw
      rcases (ofCFGRules_mem_language_iff cfg hrl w).mp hw with ⟨t⟩
      exact (pegll_cfg_complete cfg hrl hnlr hnts t).1
    · intro hpop
      have hps := (pegll_cfg_sound cfg hrl nts w).pop_sound _ hpop w.length rfl
      rw [listSlice_zero_length] at hps
      rw [ContextFreeGrammar.mem_language_iff]
      exact hps.2.2
  have h2 : w ∈ cfg.language ↔
      ∃ e ∈ (run G nts w).bsr,
        e.slot.head = cfg.initial ∧ e.left = 0 ∧ e.right = w.length ∧ e.IsComplete G := by
    constructor
    · intro hw
      rcases (ofCFGRules_mem_language_iff cfg hrl w).mp hw with ⟨t⟩
      exact (pegll_cfg_complete cfg hrl hnlr hnts t).2
    · rintro ⟨e, he, hhead, hleft, hright, hce⟩
      have hs := pegll_cfg_completeBSR_sound cfg hrl nts w he hce
      rw [hhead, hleft, hright, listSlice_zero_length] at hs
      rw [ContextFreeGrammar.mem_language_iff]
      exact hs.2.2
  have h3 : w ∈ cfg.language ↔ extractResult G (run G nts w) = some w.length := by
    rw [h2, extractResult_eq_some_iff]
    constructor
    · rintro ⟨e, he, hhead, hleft, hright, hce⟩
      refine ⟨⟨e, he, hhead, hleft, hce, hright⟩, ?_⟩
      intro e' he' _ _ _
      exact (pegll_bsr_validBounds (G := G) hnts w he').2
    · rintro ⟨⟨e, he, hhead, hleft, hce, hright⟩, _⟩
      exact ⟨e, he, hhead, hleft, hright, hce⟩
  exact ⟨h1, h2, h3⟩

end CFGCompleteness

/-! ### Part 3: Unordered Choice Single-Outcome Characterization (Section 4.3, Figure 11) -/

section UnorderedChoice

variable {T : Type u} {NT : Type v}

/-- Inductive evidence that sequence `seq` matches `s[j..h)` relative to the `popped` outcomes of a
closed PEGLL state `st` (supporting terminals, nonterminals, and lookahead). -/
inductive StateSeqMatch (G : PEGLLGrammar T NT) (s : List T) (st : PEGLLState NT)
    (seq : List (Atom T NT)) : ℕ → ℕ → ℕ → Prop
  | zero (j : ℕ) : StateSeqMatch G s st seq 0 j j
  | stepTerm {d j k : ℕ} {a : T}
      (hprev : StateSeqMatch G s st seq d j k)
      (hat : seq[d]? = some (.term a)) (hget : s[k]? = some a) :
      StateSeqMatch G s st seq (d + 1) j (k + 1)
  | stepNt {d j k h : ℕ} {Y : NT}
      (hprev : StateSeqMatch G s st seq d j k)
      (hat : seq[d]? = some (.nt Y)) (hpop : ⟨Y, k, some h⟩ ∈ st.popped) :
      StateSeqMatch G s st seq (d + 1) j h
  | stepAnd {d j k h : ℕ} {Y : NT}
      (hprev : StateSeqMatch G s st seq d j k)
      (hat : seq[d]? = some (.andNt Y)) (hpop : ⟨Y, k, some h⟩ ∈ st.popped) :
      StateSeqMatch G s st seq (d + 1) j k
  | stepNot {d j k : ℕ} {Y : NT}
      (hprev : StateSeqMatch G s st seq d j k)
      (hat : seq[d]? = some (.notNt Y)) (hpop : ⟨Y, k, none⟩ ∈ st.popped) :
      StateSeqMatch G s st seq (d + 1) j k

/-- Inductive evidence that sequence `seq` fails starting at `j` relative to the `popped` outcomes
of a closed PEGLL state `st`. -/
def StateSeqFail (G : PEGLLGrammar T NT) (s : List T) (st : PEGLLState NT)
    (seq : List (Atom T NT)) (j : ℕ) : Prop :=
  ∃ (d k : ℕ) (atom : Atom T NT),
    StateSeqMatch G s st seq d j k ∧ seq[d]? = some atom ∧
    match atom with
    | .term a => s[k]? ≠ some a
    | .nt Y => ⟨Y, k, none⟩ ∈ st.popped
    | .andNt Y => ⟨Y, k, none⟩ ∈ st.popped
    | .notNt Y => ∃ h, ⟨Y, k, some h⟩ ∈ st.popped

/-- Helper: walking a `StateSeqMatch` inside a closed state `st` from `⟨.alt X mode a 0, j, j⟩`. -/
private theorem seen_of_stateSeqMatch {G : PEGLLGrammar T NT} {s : List T} {st : PEGLLState NT}
    (hcrf : CRFClosed G st) (hproc : ∀ d ∈ st.seen, DescProcessed G s st d)
    {X : NT} {mode : AltMode} {a d j k : ℕ} {seq : List (Atom T NT)}
    (hseq : (G.rules X).alts[a]? = some seq)
    (hseen0 : ⟨.alt X mode a 0, j, j⟩ ∈ st.seen)
    (hm : StateSeqMatch G s st seq d j k) :
    ⟨.alt X mode a d, j, k⟩ ∈ st.seen ∧ (0 < d → ∃ piv, ⟨.alt X mode a d, j, piv, k⟩ ∈ st.bsr) := by
  induction hm with
  | zero => exact ⟨hseen0, fun h0 ↦ absurd h0 (Nat.lt_irrefl 0)⟩
  | stepTerm _ hat hget ih =>
    rcases ((hproc _ (ih hseen0).1).alt_term hseq hat).1 hget with ⟨hb, hs⟩
    exact ⟨hs, fun _ ↦ ⟨_, hb⟩⟩
  | @stepNt d' _ _ _ Y _ hat hpop ih =>
    rcases (hproc _ (ih hseen0).1).alt_nt hseq hat with ⟨_, hme, _⟩
    have heff := hcrf.match_closed _ hme _ hpop rfl rfl _ rfl
    have hlk := isLookaheadBeforeDot_alt_succ_nt (m := mode) G hseq hat
    rcases heff.of_regular rfl hlk with ⟨hb, hs⟩
    exact ⟨hs, fun _ ↦ ⟨_, hb⟩⟩
  | @stepAnd d' _ _ _ Y _ hat hpop ih =>
    rcases (hproc _ (ih hseen0).1).alt_andNt hseq hat with ⟨_, hme, _⟩
    have heff := hcrf.match_closed _ hme _ hpop rfl rfl _ rfl
    have hlk := isLookaheadBeforeDot_alt_succ_andNt (m := mode) G hseq hat
    rcases heff.of_lookahead rfl hlk with ⟨hb, hs⟩
    exact ⟨hs, fun _ ↦ ⟨_, hb⟩⟩
  | @stepNot d' _ _ Y _ hat hpop ih =>
    rcases (hproc _ (ih hseen0).1).alt_notNt hseq hat with ⟨_, _, hfe⟩
    have heff := hcrf.fail_closed _ hfe _ hpop rfl rfl rfl
    have hlk := isLookaheadBeforeDot_alt_succ_notNt (m := mode) G hseq hat
    rcases heff.of_lookahead hlk with ⟨hb, hs⟩
    exact ⟨hs, fun _ ↦ ⟨_, hb⟩⟩

/-- Helper: a `StateSeqFail` triggers `failurePath G X mode a` in a closed state `st`. -/
private theorem failurePath_seen_of_stateSeqFail {G : PEGLLGrammar T NT} {s : List T}
    {st : PEGLLState NT} (hcrf : CRFClosed G st) (hproc : ∀ d ∈ st.seen, DescProcessed G s st d)
    {X : NT} {mode : AltMode} {a j : ℕ} {seq : List (Atom T NT)}
    (hseq : (G.rules X).alts[a]? = some seq)
    (hseen0 : ⟨.alt X mode a 0, j, j⟩ ∈ st.seen)
    (hf : StateSeqFail G s st seq j)
    {slotF : Slot NT} (hfp : failurePath G X mode a = some slotF) :
    ⟨slotF, j, j⟩ ∈ st.seen := by
  have hft : isFailureTarget slotF = true := by
    by_cases hlt : a + 1 < (G.rules X).alts.length
    · rw [failurePath_of_lt G X mode a hlt, Option.some.injEq] at hfp; subst hfp; rfl
    · cases mode with
      | std => rw [failurePath_std_of_ge G X a hlt, Option.some.injEq] at hfp; subst hfp; rfl
      | uFail => rw [failurePath_uFail_of_ge G X a hlt, Option.some.injEq] at hfp; subst hfp; rfl
      | uPass => rw [failurePath_uPass_of_ge G X a hlt] at hfp; cases hfp
  have hnlk : isLookaheadBeforeDot G slotF = false := by
    by_cases hlt : a + 1 < (G.rules X).alts.length
    · rw [failurePath_of_lt G X mode a hlt, Option.some.injEq] at hfp; subst hfp; simp
    · cases mode with
      | std => rw [failurePath_std_of_ge G X a hlt, Option.some.injEq] at hfp; subst hfp; simp
      | uFail => rw [failurePath_uFail_of_ge G X a hlt, Option.some.injEq] at hfp; subst hfp; simp
      | uPass => rw [failurePath_uPass_of_ge G X a hlt] at hfp; cases hfp
  rcases hf with ⟨d, k, atom, hm, hat, hfail⟩
  have hseenD := (seen_of_stateSeqMatch hcrf hproc hseq hseen0 hm).1
  cases atom with
  | term c => exact ((hproc _ hseenD).alt_term hseq hat).2 hfail slotF hfp
  | nt Y =>
    rcases (hproc _ hseenD).alt_nt hseq hat with ⟨_, _, hfe⟩
    exact (hcrf.fail_closed _ (hfe slotF hfp) _ hfail rfl rfl rfl).of_nonLookahead hnlk
  | andNt Y =>
    rcases (hproc _ hseenD).alt_andNt hseq hat with ⟨_, _, hfe⟩
    exact (hcrf.fail_closed _ (hfe slotF hfp) _ hfail rfl rfl rfl).of_nonLookahead hnlk
  | notNt Y =>
    rcases (hproc _ hseenD).alt_notNt hseq hat with ⟨_, hme, _⟩
    rcases hfail with ⟨h, hpop⟩
    exact (hcrf.match_closed _ (hme slotF hfp) _ hpop rfl rfl h rfl).of_failureTarget hft

/-- Figure 11 unordered-choice propagation theorem (`main.tex:351-386`): in any closed state `st`
for an unordered rule `(G.rules X).kind = .unordered` demanded at `j`:
1. If every alternate fails (`StateSeqFail`), then `⟨X, j, none⟩ ∈ st.popped`.
2. If every earlier alternate `a' < a` either matches or fails, and alternate `a` matches `[j, h)`,
   then `⟨X, j, some h⟩ ∈ st.popped` and a complete BSR element for `(X, j, h)` lies in `st.bsr`. -/
theorem pegll_unordered_choice_complete {G : PEGLLGrammar T NT} {s : List T} {st : PEGLLState NT}
    (hcrf : CRFClosed G st) (hproc : ∀ d ∈ st.seen, DescProcessed G s st d)
    {X : NT} (hunord : (G.rules X).kind = .unordered) {j : ℕ}
    (hdem : ⟨firstSlot G X, j, j⟩ ∈ st.seen) :
    ((∀ (a : ℕ) seq, (G.rules X).alts[a]? = some seq → StateSeqFail G s st seq j) →
      ⟨X, j, none⟩ ∈ st.popped) ∧
    (∀ (a : ℕ) seq h, (G.rules X).alts[a]? = some seq →
      (∀ a' < a, ∀ seq', (G.rules X).alts[a']? = some seq' →
        (∃ h', StateSeqMatch G s st seq' seq'.length j h') ∨ StateSeqFail G s st seq' j) →
      StateSeqMatch G s st seq seq.length j h →
      ⟨X, j, some h⟩ ∈ st.popped ∧
      ∃ e ∈ st.bsr, e.slot.head = X ∧ e.left = j ∧ e.right = h ∧ e.IsComplete G) := by
  constructor
  · intro hall
    have hfailChain : ∀ a ≤ (G.rules X).alts.length,
        if a < (G.rules X).alts.length then ⟨.alt X .uFail a 0, j, j⟩ ∈ st.seen
        else ⟨.failSlot X, j, j⟩ ∈ st.seen := by
      intro a
      induction a with
      | zero =>
        intro _
        cases hem : (G.rules X).alts.isEmpty with
        | true =>
          rw [firstSlot_of_alts_empty G X hem] at hdem
          have hlen0 : (G.rules X).alts.length = 0 := by rw [List.isEmpty_iff.mp hem]; rfl
          simp only [hlen0, Nat.not_lt_zero, ↓reduceIte]
          exact hdem
        | false =>
          rw [firstSlot_of_unordered G X hem hunord] at hdem
          have hpos : 0 < (G.rules X).alts.length := by
            cases halts : (G.rules X).alts with
            | nil => rw [halts] at hem; simp at hem
            | cons _ _ => simp
          simp only [hpos, ↓reduceIte]
          exact hdem
      | succ a ih =>
        intro ha1
        have halt : a < (G.rules X).alts.length := by omega
        have hseenA := ih (Nat.le_of_lt halt)
        simp only [halt, ↓reduceIte] at hseenA
        have hseq : (G.rules X).alts[a]? = some ((G.rules X).alts[a]'halt) :=
          List.getElem?_eq_getElem halt
        have hf := hall a _ hseq
        by_cases hlt1 : a + 1 < (G.rules X).alts.length
        · simp only [hlt1, ↓reduceIte]
          exact failurePath_seen_of_stateSeqFail hcrf hproc hseq hseenA hf
            (failurePath_of_lt G X .uFail a hlt1)
        · simp only [hlt1, ↓reduceIte]
          exact failurePath_seen_of_stateSeqFail hcrf hproc hseq hseenA hf
            (failurePath_uFail_of_ge G X a hlt1)
    have hfailSlot := hfailChain (G.rules X).alts.length (Nat.le_refl _)
    simp only [Nat.lt_irrefl, ↓reduceIte] at hfailSlot
    exact (hproc _ hfailSlot).failSlot
  · intro a seq h hseq hearlier hm
    have halt : a < (G.rules X).alts.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hseq; cases hseq
    have hentered : ∀ a' ≤ a, ∃ mode, (mode = .uFail ∨ mode = .uPass) ∧
        ⟨.alt X mode a' 0, j, j⟩ ∈ st.seen := by
      intro a'
      induction a' with
      | zero =>
        intro _
        have hne : (G.rules X).alts.isEmpty = false := by
          cases halts : (G.rules X).alts with
          | nil => rw [halts] at halt; simp at halt
          | cons _ _ => rfl
        rw [firstSlot_of_unordered G X hne hunord] at hdem
        exact ⟨.uFail, Or.inl rfl, hdem⟩
      | succ a' ih =>
        intro ha'le
        have ha'lt : a' < a := by omega
        have ha'len : a' + 1 < (G.rules X).alts.length := by omega
        rcases ih (Nat.le_of_lt ha'lt) with ⟨mode, hmode, hseen'⟩
        have hseq' : (G.rules X).alts[a']? = some ((G.rules X).alts[a']'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        rcases hearlier a' ha'lt _ hseq' with ⟨h', hm'⟩ | hf'
        · have hseenEnd := (seen_of_stateSeqMatch hcrf hproc hseq' hseen' hm').1
          let s' := (G.rules X).alts[a']'(by omega)
          have hatEnd : s'[s'.length]? = none := List.getElem?_eq_none (Nat.le_refl _)
          have hpn : passNext G X mode a' = some (.alt X .uPass (a' + 1) 0) := by
            rcases hmode with rfl | rfl
            · exact passNext_uFail_of_lt G X a' ha'len
            · exact passNext_uPass_of_lt G X a' ha'len
          exact ⟨.uPass, Or.inr rfl, ((hproc _ hseenEnd).alt_end hseq' hatEnd).2.2 _ hpn⟩
        · have hfp : failurePath G X mode a' = some (.alt X mode (a' + 1) 0) :=
            failurePath_of_lt G X mode a' ha'len
          exact ⟨mode, hmode, failurePath_seen_of_stateSeqFail hcrf hproc hseq' hseen' hf' hfp⟩
    rcases hentered a (Nat.le_refl a) with ⟨mode, _, hseenA⟩
    rcases seen_of_stateSeqMatch hcrf hproc hseq hseenA hm with ⟨hseenEnd, hbsr⟩
    have hatEnd : seq[seq.length]? = none := List.getElem?_eq_none (Nat.le_refl _)
    rcases (hproc _ hseenEnd).alt_end hseq hatEnd with ⟨hemp, hpop, _⟩
    refine ⟨hpop, ?_⟩
    cases seq with
    | nil =>
      have hjh : j = h := by cases hm; rfl
      subst hjh
      exact ⟨⟨.emptyDone X mode a, j, j, j⟩, hemp rfl, rfl, rfl, rfl,
        (BSRElem.isComplete_emptyDone_iff G X mode a j j j).mpr hseq⟩
    | cons hd0 tl0 =>
      rcases hbsr (by simp) with ⟨piv, hbm⟩
      exact ⟨⟨.alt X mode a (hd0 :: tl0).length, j, piv, h⟩, hbm, rfl, rfl, rfl,
        (BSRElem.isComplete_alt_iff G X mode a (hd0 :: tl0).length j piv h).mpr
          ⟨hd0 :: tl0, hseq, by simp, rfl⟩⟩

end UnorderedChoice

end Papers.arxiv_2205_04600

end
