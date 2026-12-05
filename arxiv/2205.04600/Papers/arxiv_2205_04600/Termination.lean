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

public import Papers.arxiv_2205_04600.PEGLL

/-!
# Termination and Index Bounds of the PEGLL Main Loop

Formalization of the bounded-execution and BSR index-bounds guarantees for the PEGLL main loop
(Section 3 `main.tex:109`, Section 4 Figure 2 `main.tex:123-133`) of Moss, Harrington, and Hoppe,
*Parsing Expression GLL* (`arXiv:2205.04600`).

## Main definitions

- `Papers.arxiv_2205_04600.BoundsInv`: deduplication and index-bounds invariant preserved by every
  PEGLL transition.
- `Papers.arxiv_2205_04600.termMeasure`: strictly decreasing termination potential
  `2 * (N - |seen|) + |queue|`.
- `Papers.arxiv_2205_04600.run`: canonical terminating execution of the PEGLL main loop over a
  finite grammar enumerated by `nts`.

## Main results

- `Papers.arxiv_2205_04600.pegll_terminates`: unconditional termination of `run G nts s` with
  `queue = []` and `BoundsInv` on every finite grammar (including left-recursive grammars).
- `Papers.arxiv_2205_04600.pegll_bsr_validBounds`: every BSR element emitted by `run G nts s`
  satisfies `i ≤ j ≤ k ≤ s.length`.
-/

public section

namespace Papers.arxiv_2205_04600

universe u v

private theorem nodup_length_le_of_subset {α : Type*} {l U : List α}
    (hnd : l.Nodup) (hsub : l ⊆ U) : l.length ≤ U.length := by
  classical
  have h1 : l.toFinset.card ≤ U.toFinset.card :=
    Finset.card_le_card (fun x hx ↦ List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
  rw [List.toFinset_card_of_nodup hnd] at h1
  exact h1.trans (List.toFinset_card_le U)

section Termination

variable {T : Type u} {NT : Type v}

/-- Bounds and deduplication invariant preserved by every PEGLL step. -/
structure BoundsInv (G : PEGLLGrammar T NT) (nts : List NT) (s : List T)
    (st : PEGLLState NT) : Prop where
  seen_nodup : st.seen.Nodup
  seen_valid : ∀ d ∈ st.seen, d ∈ validDescriptors G nts s.length
  seen_bounds : ∀ d ∈ st.seen, d.cU ≤ d.cI ∧ d.cI ≤ s.length
  queue_in_seen : ∀ d ∈ st.queue, d ∈ st.seen
  bsr_bounds : ∀ e ∈ st.bsr, e.ValidBounds ∧ e.right ≤ s.length
  pop_bounds : ∀ p ∈ st.popped, p.pos ≤ s.length ∧ ∀ h, p.result = some h → p.pos ≤ h ∧ h ≤ s.length
  crf_bounds : ∀ v ∈ st.crfNodes, v.2 ≤ s.length
  match_bounds : ∀ e ∈ st.matchEdges,
    e.1.2 ≤ s.length ∧ e.2.left ≤ e.1.2 ∧ e.2.slot ∈ validSlots G nts
  fail_bounds : ∀ e ∈ st.failEdges,
    e.1.2 ≤ s.length ∧ e.2.left ≤ e.1.2 ∧ e.2.slot ∈ validSlots G nts

/-- Termination potential `2 * (N - |seen|) + |queue|`. Every `addDesc` is non-increasing on this
measure, and popping one descriptor from `queue` strictly decreases it by at least `1`. -/
def termMeasure (G : PEGLLGrammar T NT) (nts : List NT) (n : ℕ) (st : PEGLLState NT) : ℕ :=
  2 * ((validDescriptors G nts n).length - st.seen.length) + st.queue.length

private theorem foldl_boundsInv {α : Type*} {G : PEGLLGrammar T NT} {nts : List NT} {s : List T}
    (f : PEGLLState NT → α → PEGLLState NT) (l : List α)
    (hf : ∀ st a, a ∈ l → BoundsInv G nts s st →
      BoundsInv G nts s (f st a) ∧
      termMeasure G nts s.length (f st a) ≤ termMeasure G nts s.length st)
    {st : PEGLLState NT} (hinv : BoundsInv G nts s st) :
    BoundsInv G nts s (l.foldl f st) ∧
    termMeasure G nts s.length (l.foldl f st) ≤ termMeasure G nts s.length st := by
  induction l generalizing st with
  | nil => exact ⟨hinv, Nat.le_refl _⟩
  | cons a as ih =>
    rcases hf st a List.mem_cons_self hinv with ⟨hinv1, hm1⟩
    rcases ih (fun st' a' ha' h ↦ hf st' a' (List.mem_cons_of_mem _ ha') h) hinv1 with
      ⟨hinv2, hm2⟩
    exact ⟨hinv2, hm2.trans hm1⟩

variable [DecidableEq NT]

private theorem addDesc_boundsInv {G : PEGLLGrammar T NT} {nts : List NT} {s : List T}
    {st : PEGLLState NT} (hinv : BoundsInv G nts s st) {d : Descriptor NT}
    (hL : d.slot ∈ validSlots G nts) (hbd : d.cU ≤ d.cI ∧ d.cI ≤ s.length) :
    BoundsInv G nts s (addDesc st d) ∧
    termMeasure G nts s.length (addDesc st d) ≤ termMeasure G nts s.length st := by
  by_cases hm : d ∈ st.seen
  · rw [addDesc_of_mem hm]
    exact ⟨hinv, Nat.le_refl _⟩
  · rw [addDesc_of_not_mem hm]
    have hdv : d ∈ validDescriptors G nts s.length :=
      mem_validDescriptors hL (hbd.1.trans hbd.2) hbd.2
    have hnd' : (d :: st.seen).Nodup := List.nodup_cons.mpr ⟨hm, hinv.seen_nodup⟩
    have hsub' : (d :: st.seen) ⊆ validDescriptors G nts s.length := fun x hx ↦
      (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hdv) (hinv.seen_valid x)
    have hlen : (d :: st.seen).length ≤ (validDescriptors G nts s.length).length :=
      nodup_length_le_of_subset hnd' hsub'
    refine ⟨⟨hnd', hsub', ?_, ?_, hinv.bsr_bounds, hinv.pop_bounds,
      hinv.crf_bounds, hinv.match_bounds, hinv.fail_bounds⟩, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hbd
      · exact hinv.seen_bounds x hx'
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hinv.queue_in_seen x hx')
    · unfold termMeasure
      simp only [List.length_cons] at hlen ⊢
      omega

private theorem addMatch_boundsInv {G : PEGLLGrammar T NT} {nts : List NT} {s : List T}
    {st : PEGLLState NT} (hinv : BoundsInv G nts s st)
    {L : Slot NT} {i j h : ℕ}
    (hL : L ∈ validSlots G nts) (hij : i ≤ j) (hjh : j ≤ h) (hhs : h ≤ s.length) :
    BoundsInv G nts s (addMatch G st L i j h) ∧
    termMeasure G nts s.length (addMatch G st L i j h) ≤ termMeasure G nts s.length st := by
  cases hf : isFailureTarget L with
  | true =>
    rw [addMatch_of_failureTarget G st hf]
    exact addDesc_boundsInv hinv hL ⟨Nat.le_refl i, hij.trans (hjh.trans hhs)⟩
  | false =>
    cases hl : isLookaheadBeforeDot G L with
    | true =>
      rw [addMatch_of_lookahead G st hf hl]
      have hinv1 : BoundsInv G nts s { st with bsr := addUnique ⟨L, i, j, j⟩ st.bsr } :=
        ⟨hinv.seen_nodup, hinv.seen_valid, hinv.seen_bounds, hinv.queue_in_seen,
         fun e he ↦ (mem_addUnique.mp he).elim
           (fun hEq ↦ hEq ▸ ⟨(BSRElem.validBounds_iff _).mpr ⟨hij, Nat.le_refl j⟩, hjh.trans hhs⟩)
           (hinv.bsr_bounds e),
         hinv.pop_bounds, hinv.crf_bounds, hinv.match_bounds, hinv.fail_bounds⟩
      exact addDesc_boundsInv hinv1 hL ⟨hij, hjh.trans hhs⟩
    | false =>
      rw [addMatch_of_normal G st hf hl]
      have hinv1 : BoundsInv G nts s { st with bsr := addUnique ⟨L, i, j, h⟩ st.bsr } :=
        ⟨hinv.seen_nodup, hinv.seen_valid, hinv.seen_bounds, hinv.queue_in_seen,
         fun e he ↦ (mem_addUnique.mp he).elim
           (fun hEq ↦ hEq ▸ ⟨(BSRElem.validBounds_iff _).mpr ⟨hij, hjh⟩, hhs⟩) (hinv.bsr_bounds e),
         hinv.pop_bounds, hinv.crf_bounds, hinv.match_bounds, hinv.fail_bounds⟩
      exact addDesc_boundsInv hinv1 hL ⟨hij.trans hjh, hhs⟩

private theorem addFail_boundsInv {G : PEGLLGrammar T NT} {nts : List NT} {s : List T}
    {st : PEGLLState NT} (hinv : BoundsInv G nts s st)
    {L : Slot NT} {i j : ℕ}
    (hL : L ∈ validSlots G nts) (hij : i ≤ j) (hjs : j ≤ s.length) :
    BoundsInv G nts s (addFail G st L i j) ∧
    termMeasure G nts s.length (addFail G st L i j) ≤ termMeasure G nts s.length st := by
  cases hl : isLookaheadBeforeDot G L with
  | true =>
    rw [addFail_of_lookahead G st hl]
    have hinv1 : BoundsInv G nts s { st with bsr := addUnique ⟨L, i, j, j⟩ st.bsr } :=
      ⟨hinv.seen_nodup, hinv.seen_valid, hinv.seen_bounds, hinv.queue_in_seen,
       fun e he ↦ (mem_addUnique.mp he).elim
         (fun hEq ↦ hEq ▸ ⟨(BSRElem.validBounds_iff _).mpr ⟨hij, Nat.le_refl j⟩, hjs⟩)
         (hinv.bsr_bounds e),
       hinv.pop_bounds, hinv.crf_bounds, hinv.match_bounds, hinv.fail_bounds⟩
    exact addDesc_boundsInv hinv1 hL ⟨hij, hjs⟩
  | false =>
    rw [addFail_of_not_lookahead G st hl]
    exact addDesc_boundsInv hinv hL ⟨Nat.le_refl i, hij.trans hjs⟩

private theorem callEnsureNode_boundsInv {G : PEGLLGrammar T NT} {nts : List NT} {s : List T}
    (hnts : ∀ X : NT, X ∈ nts) {st : PEGLLState NT} (hinv : BoundsInv G nts s st)
    {X : NT} {j : ℕ} (hjs : j ≤ s.length) :
    BoundsInv G nts s (callEnsureNode G st X j) ∧
    termMeasure G nts s.length (callEnsureNode G st X j) ≤ termMeasure G nts s.length st := by
  by_cases hv : (X, j) ∈ st.crfNodes
  · rw [callEnsureNode_of_mem G hv]; exact ⟨hinv, Nat.le_refl _⟩
  · rw [callEnsureNode_of_not_mem G hv, addNt_eq_addDesc]
    have hinv0 : BoundsInv G nts s { st with crfNodes := (X, j) :: st.crfNodes } :=
      ⟨hinv.seen_nodup, hinv.seen_valid, hinv.seen_bounds, hinv.queue_in_seen,
       hinv.bsr_bounds, hinv.pop_bounds,
       fun v hv' ↦ (List.mem_cons.mp hv').elim (fun hEq ↦ hEq ▸ hjs) (hinv.crf_bounds v),
       hinv.match_bounds, hinv.fail_bounds⟩
    exact addDesc_boundsInv hinv0 (mem_validSlots_firstSlot G (hnts X)) ⟨Nat.le_refl j, hjs⟩

private theorem callAddMatchEdge_boundsInv {G : PEGLLGrammar T NT} {nts : List NT} {s : List T}
    {st : PEGLLState NT} (hinv : BoundsInv G nts s st)
    {Lm : Slot NT} {X : NT} {i j : ℕ}
    (hLm : Lm ∈ validSlots G nts) (hij : i ≤ j) (hjs : j ≤ s.length) :
    BoundsInv G nts s (callAddMatchEdge G st Lm X i j) ∧
    termMeasure G nts s.length (callAddMatchEdge G st Lm X i j) ≤
      termMeasure G nts s.length st := by
  by_cases he : ((X, j), ⟨Lm, i⟩) ∈ st.matchEdges
  · rw [callAddMatchEdge_of_mem G he]; exact ⟨hinv, Nat.le_refl _⟩
  · rw [callAddMatchEdge_of_not_mem G he]
    have hinv' : BoundsInv G nts s { st with matchEdges := ((X, j), ⟨Lm, i⟩) :: st.matchEdges } :=
      ⟨hinv.seen_nodup, hinv.seen_valid, hinv.seen_bounds, hinv.queue_in_seen,
       hinv.bsr_bounds, hinv.pop_bounds, hinv.crf_bounds,
       fun e he' ↦ (List.mem_cons.mp he').elim
         (fun hEq ↦ hEq ▸ ⟨hjs, hij, hLm⟩) (hinv.match_bounds e),
       hinv.fail_bounds⟩
    refine foldl_boundsInv _ _ (fun acc p hp hacc ↦ ?_) hinv'
    by_cases hmatch : p.nt = X ∧ p.pos = j
    · rw [ite_eq_left hmatch]
      cases hres : p.result with
      | none => exact ⟨hacc, Nat.le_refl _⟩
      | some h =>
        have hpbd := (hinv'.pop_bounds p hp).2 h hres
        rw [hmatch.2] at hpbd
        exact addMatch_boundsInv hacc hLm hij hpbd.1 hpbd.2
    · simp only [hmatch, ↓reduceIte]; exact ⟨hacc, Nat.le_refl _⟩

private theorem callAddFailEdge_boundsInv {G : PEGLLGrammar T NT} {nts : List NT} {s : List T}
    {st : PEGLLState NT} (hinv : BoundsInv G nts s st)
    {Lf : Slot NT} {X : NT} {i j : ℕ}
    (hLf : Lf ∈ validSlots G nts) (hij : i ≤ j) (hjs : j ≤ s.length) :
    BoundsInv G nts s (callAddFailEdge G st Lf X i j) ∧
    termMeasure G nts s.length (callAddFailEdge G st Lf X i j) ≤ termMeasure G nts s.length st := by
  by_cases he : ((X, j), ⟨Lf, i⟩) ∈ st.failEdges
  · rw [callAddFailEdge_of_mem G he]; exact ⟨hinv, Nat.le_refl _⟩
  · rw [callAddFailEdge_of_not_mem G he]
    have hinv' : BoundsInv G nts s { st with failEdges := ((X, j), ⟨Lf, i⟩) :: st.failEdges } :=
      ⟨hinv.seen_nodup, hinv.seen_valid, hinv.seen_bounds, hinv.queue_in_seen,
       hinv.bsr_bounds, hinv.pop_bounds, hinv.crf_bounds, hinv.match_bounds,
       fun e he' ↦ (List.mem_cons.mp he').elim
         (fun hEq ↦ hEq ▸ ⟨hjs, hij, hLf⟩) (hinv.fail_bounds e)⟩
    refine foldl_boundsInv _ _ (fun acc p _ hacc ↦ ?_) hinv'
    by_cases hmatch : p.nt = X ∧ p.pos = j ∧ p.result = none
    · rw [ite_eq_left hmatch]
      exact addFail_boundsInv hacc hLf hij hjs
    · simp only [hmatch, ↓reduceIte]; exact ⟨hacc, Nat.le_refl _⟩

private theorem call_boundsInv {G : PEGLLGrammar T NT} {nts : List NT} {s : List T}
    (hnts : ∀ X : NT, X ∈ nts) {st : PEGLLState NT} (hinv : BoundsInv G nts s st)
    {mTarget fTarget : Option (Slot NT)} {X : NT} {i j : ℕ}
    (hmT : ∀ Lm, mTarget = some Lm → Lm ∈ validSlots G nts)
    (hfT : ∀ Lf, fTarget = some Lf → Lf ∈ validSlots G nts)
    (hij : i ≤ j) (hjs : j ≤ s.length) :
    BoundsInv G nts s (call G st mTarget fTarget X i j) ∧
    termMeasure G nts s.length (call G st mTarget fTarget X i j) ≤
      termMeasure G nts s.length st := by
  rcases callEnsureNode_boundsInv hnts hinv hjs with ⟨hinv₁, hm₁⟩
  cases mTarget with
  | none =>
    cases fTarget with
    | none => rw [call_none_none]; exact ⟨hinv₁, hm₁⟩
    | some Lf =>
      rw [call_none_some]
      rcases callAddFailEdge_boundsInv hinv₁ (hfT Lf rfl) hij hjs with ⟨hinv₂, hm₂⟩
      exact ⟨hinv₂, hm₂.trans hm₁⟩
  | some Lm =>
    rcases callAddMatchEdge_boundsInv hinv₁ (hmT Lm rfl) hij hjs with ⟨hinv₂, hm₂⟩
    cases fTarget with
    | none => rw [call_some_none]; exact ⟨hinv₂, hm₂.trans hm₁⟩
    | some Lf =>
      rw [call_some_some]
      rcases callAddFailEdge_boundsInv hinv₂ (hfT Lf rfl) hij hjs with ⟨hinv₃, hm₃⟩
      exact ⟨hinv₃, hm₃.trans (hm₂.trans hm₁)⟩

private theorem rtn_boundsInv {G : PEGLLGrammar T NT} {nts : List NT} {s : List T}
    {st : PEGLLState NT} (hinv : BoundsInv G nts s st)
    {X : NT} {j : ℕ} {res : Option ℕ}
    (hj : j ≤ s.length) (hres : ∀ h, res = some h → j ≤ h ∧ h ≤ s.length) :
    BoundsInv G nts s (rtn G st X j res) ∧
    termMeasure G nts s.length (rtn G st X j res) ≤ termMeasure G nts s.length st := by
  by_cases hp : ⟨X, j, res⟩ ∈ st.popped
  · rw [rtn_of_mem G hp]; exact ⟨hinv, Nat.le_refl _⟩
  · have hinv1 : BoundsInv G nts s { st with popped := ⟨X, j, res⟩ :: st.popped } :=
      ⟨hinv.seen_nodup, hinv.seen_valid, hinv.seen_bounds, hinv.queue_in_seen,
       hinv.bsr_bounds,
       fun p hp' ↦ (List.mem_cons.mp hp').elim
         (fun hEq ↦ hEq ▸ ⟨hj, hres⟩) (hinv.pop_bounds p),
       hinv.crf_bounds, hinv.match_bounds, hinv.fail_bounds⟩
    cases res with
    | some h =>
      rw [rtn_of_not_mem_some G hp]
      rcases hres h rfl with ⟨hjh, hhs⟩
      refine foldl_boundsInv _ _ (fun acc e he hacc ↦ ?_) hinv1
      by_cases hme : e.1 = (X, j)
      · simp only [hme, ↓reduceIte]
        have hebd := hinv1.match_bounds e he
        have hij : e.2.left ≤ j := by
          have := hebd.2.1; rw [hme] at this; exact this
        exact addMatch_boundsInv hacc hebd.2.2 hij hjh hhs
      · simp only [hme, ↓reduceIte]; exact ⟨hacc, Nat.le_refl _⟩
    | none =>
      rw [rtn_of_not_mem_none G hp]
      refine foldl_boundsInv _ _ (fun acc e he hacc ↦ ?_) hinv1
      by_cases hfe : e.1 = (X, j)
      · simp only [hfe, ↓reduceIte]
        have hebd := hinv1.fail_bounds e he
        have hij : e.2.left ≤ j := by
          have := hebd.2.1; rw [hfe] at this; exact this
        exact addFail_boundsInv hacc hebd.2.2 hij hj
      · simp only [hfe, ↓reduceIte]; exact ⟨hacc, Nat.le_refl _⟩

private theorem processDesc_boundsInv [DecidableEq T] {G : PEGLLGrammar T NT} {nts : List NT}
    {s : List T} (hnts : ∀ X : NT, X ∈ nts) {st : PEGLLState NT} (hinv : BoundsInv G nts s st)
    {d : Descriptor NT} (hbd : d.cU ≤ d.cI ∧ d.cI ≤ s.length) :
    BoundsInv G nts s (processDesc G s st d) ∧
    termMeasure G nts s.length (processDesc G s st d) ≤ termMeasure G nts s.length st := by
  rcases d with ⟨slot, cU, cI⟩
  dsimp only at hbd
  cases slot with
  | failSlot X =>
    rw [processDesc_failSlot]
    exact rtn_boundsInv hinv (hbd.1.trans hbd.2) (fun _ hc ↦ by cases hc)
  | emptyDone X m a =>
    rw [processDesc_emptyDone]; exact ⟨hinv, Nat.le_refl _⟩
  | alt X mode altIdx dot =>
    cases hseq : (G.rules X).alts[altIdx]? with
    | none =>
      rw [processDesc_alt_none G s st hseq]; exact ⟨hinv, Nat.le_refl _⟩
    | some seq =>
      cases hat : seq[dot]? with
      | none =>
        rw [processDesc_alt_end G s st hseq hat]
        dsimp only
        let bsr' := if seq.isEmpty then
          addUnique ⟨.emptyDone X mode altIdx, cU, cI, cI⟩ st.bsr else st.bsr
        have hinv1 : BoundsInv G nts s { st with bsr := bsr' } := by
          cases he : seq.isEmpty with
          | true =>
            simp only [bsr', he, ↓reduceIte]
            exact ⟨hinv.seen_nodup, hinv.seen_valid, hinv.seen_bounds, hinv.queue_in_seen,
              fun e hm ↦ (mem_addUnique.mp hm).elim
                (fun hEq ↦ hEq ▸ ⟨(BSRElem.validBounds_iff _).mpr ⟨hbd.1, Nat.le_refl cI⟩,
                  hbd.2⟩)
                (hinv.bsr_bounds e),
              hinv.pop_bounds, hinv.crf_bounds, hinv.match_bounds, hinv.fail_bounds⟩
          | false =>
            simp only [bsr', he, Bool.false_eq_true, ↓reduceIte]
            exact hinv
        rcases rtn_boundsInv (X := X) (j := cU) (res := some cI) hinv1 (hbd.1.trans hbd.2)
          (fun h hh ↦ by cases hh; exact hbd) with ⟨hinv2, hm2⟩
        cases hpn : passNext G X mode altIdx with
        | none => exact ⟨hinv2, hm2⟩
        | some Lp =>
          rcases addDesc_boundsInv (d := ⟨Lp, cU, cU⟩) hinv2
            (mem_validSlots_passNext G (hnts X) mode altIdx hpn)
            ⟨Nat.le_refl cU, hbd.1.trans hbd.2⟩ with ⟨hinv3, hm3⟩
          exact ⟨hinv3, hm3.trans hm2⟩
      | some atom =>
        have hdot_le : dot + 1 ≤ seq.length := by
          by_contra hgt
          have hnone := List.getElem?_eq_none (by omega : seq.length ≤ dot)
          rw [hnone] at hat; cases hat
        have hLnext : Slot.alt X mode altIdx (dot + 1) ∈ validSlots G nts :=
          mem_validSlots_alt G (hnts X) mode hseq hdot_le
        have hLf : ∀ Lf, failurePath G X mode altIdx = some Lf → Lf ∈ validSlots G nts :=
          fun Lf hEq ↦ mem_validSlots_failurePath G (hnts X) mode altIdx hEq
        cases atom with
        | term a =>
          by_cases hm : s[cI]? = some a
          · rw [processDesc_alt_term_match G s st hseq hat hm]
            have hlt : cI < s.length := by
              by_contra hge
              simp [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hm
            let bsr' := addUnique ⟨.alt X mode altIdx (dot + 1), cU, cI, cI + 1⟩ st.bsr
            have hinv1 : BoundsInv G nts s { st with bsr := bsr' } :=
              ⟨hinv.seen_nodup, hinv.seen_valid, hinv.seen_bounds, hinv.queue_in_seen,
               fun e he ↦ (mem_addUnique.mp he).elim
                 (fun hEq ↦ hEq ▸ ⟨(BSRElem.validBounds_iff _).mpr ⟨hbd.1, Nat.le_succ cI⟩, hlt⟩)
                 (hinv.bsr_bounds e),
               hinv.pop_bounds, hinv.crf_bounds, hinv.match_bounds, hinv.fail_bounds⟩
            exact addDesc_boundsInv hinv1 hLnext ⟨Nat.le_succ_of_le hbd.1, hlt⟩
          · cases hfp : failurePath G X mode altIdx with
            | none =>
              rw [processDesc_alt_term_fail_none G s st hseq hat hm hfp]
              exact ⟨hinv, Nat.le_refl _⟩
            | some slotF =>
              rw [processDesc_alt_term_fail_some G s st hseq hat hm hfp]
              exact addDesc_boundsInv hinv (hLf slotF hfp)
                ⟨Nat.le_refl cU, hbd.1.trans hbd.2⟩
        | nt Y =>
          rw [processDesc_alt_nt G s st hseq hat]
          exact call_boundsInv hnts hinv (fun _ hEq ↦ by cases hEq; exact hLnext) hLf hbd.1 hbd.2
        | andNt Y =>
          rw [processDesc_alt_andNt G s st hseq hat]
          exact call_boundsInv hnts hinv (fun _ hEq ↦ by cases hEq; exact hLnext) hLf hbd.1 hbd.2
        | notNt Y =>
          rw [processDesc_alt_notNt G s st hseq hat]
          exact call_boundsInv hnts hinv hLf (fun _ hEq ↦ by cases hEq; exact hLnext) hbd.1 hbd.2

/-- Every non-empty `stepDesc` preserves `BoundsInv` and strictly decreases `termMeasure`. -/
theorem stepDesc_boundsInv_and_measure [DecidableEq T] {G : PEGLLGrammar T NT} {nts : List NT}
    {s : List T} (hnts : ∀ X : NT, X ∈ nts) {st : PEGLLState NT} (hinv : BoundsInv G nts s st)
    (hne : st.queue ≠ []) :
    BoundsInv G nts s (stepDesc G s st) ∧
    termMeasure G nts s.length (stepDesc G s st) < termMeasure G nts s.length st := by
  cases hq : st.queue with
  | nil => exact absurd hq hne
  | cons d rest =>
    rw [stepDesc_of_queue_cons G s hq]
    have hd_seen : d ∈ st.seen := hinv.queue_in_seen d (hq ▸ List.mem_cons_self)
    have hbd : d.cU ≤ d.cI ∧ d.cI ≤ s.length := hinv.seen_bounds d hd_seen
    have hinv_pop : BoundsInv G nts s { st with queue := rest } :=
      ⟨hinv.seen_nodup, hinv.seen_valid, hinv.seen_bounds,
       fun x hx ↦ hinv.queue_in_seen x (hq ▸ List.mem_cons_of_mem _ hx),
       hinv.bsr_bounds, hinv.pop_bounds, hinv.crf_bounds, hinv.match_bounds, hinv.fail_bounds⟩
    rcases processDesc_boundsInv hnts hinv_pop hbd with ⟨hinv', hm'⟩
    refine ⟨hinv', ?_⟩
    have hdrop : termMeasure G nts s.length { st with queue := rest } <
        termMeasure G nts s.length st := by
      unfold termMeasure
      simp only [hq, List.length_cons]
      omega
    exact Nat.lt_of_le_of_lt hm' hdrop

/-- `initState` satisfies `BoundsInv`. -/
theorem initState_boundsInv {G : PEGLLGrammar T NT} {nts : List NT} (hnts : ∀ X : NT, X ∈ nts)
    (s : List T) : BoundsInv G nts s (initState G) := by
  refine ⟨by simp, ?_, ?_, ?_, by simp, by simp, by simp, by simp, by simp⟩
  · intro d hd
    rw [initState_seen, List.mem_singleton] at hd; subst hd
    exact mem_validDescriptors (mem_validSlots_firstSlot G (hnts G.start))
      (Nat.zero_le s.length) (Nat.zero_le s.length)
  · intro d hd
    rw [initState_seen, List.mem_singleton] at hd; subst hd
    exact ⟨Nat.le_refl 0, Nat.zero_le s.length⟩
  · intro d hd
    rw [initState_queue] at hd; rw [initState_seen]; exact hd

/-- `runFuel` terminates with an empty queue whenever `fuel ≥ termMeasure st`. -/
theorem runFuel_terminates [DecidableEq T] {G : PEGLLGrammar T NT} {nts : List NT} {s : List T}
    (hnts : ∀ X : NT, X ∈ nts) :
    ∀ (fuel : ℕ) (st : PEGLLState NT),
      BoundsInv G nts s st →
      termMeasure G nts s.length st ≤ fuel →
      (runFuel G s fuel st).queue = [] ∧ BoundsInv G nts s (runFuel G s fuel st) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hinv hm
    rw [runFuel_zero]
    cases hq : st.queue with
    | nil => exact ⟨rfl, hinv⟩
    | cons d rest =>
      unfold termMeasure at hm
      rw [hq, List.length_cons] at hm
      omega
  | succ f ih =>
    intro st hinv hm
    cases hq : st.queue with
    | nil =>
      rw [runFuel_succ_of_empty G s f hq]
      exact ⟨hq, hinv⟩
    | cons d rest =>
      rw [runFuel_succ_of_cons G s f hq]
      have hne : st.queue ≠ [] := by rw [hq]; simp
      rcases stepDesc_boundsInv_and_measure hnts hinv hne with ⟨hinv', hlt⟩
      exact ih (stepDesc G s st) hinv' (by omega)

/-- Canonical terminating execution of the PEGLL main loop (Figure 2 `main.tex:123-133`) over a
finite grammar with nonterminal enumeration `nts`. -/
@[expose]
def run [DecidableEq T] (G : PEGLLGrammar T NT) (nts : List NT) (s : List T) : PEGLLState NT :=
  runFuel G s (2 * (validDescriptors G nts s.length).length + 1) (initState G)

/-- Unconditional termination theorem for PEGLL (Figure 2, `main.tex:125-133`): on every finite
grammar `G` (enumerated by `nts`) and every finite input string `s`, `run G nts s` exhausts the
descriptor queue (`queue = []`) and preserves all index bounds. -/
theorem pegll_terminates [DecidableEq T] {G : PEGLLGrammar T NT} {nts : List NT}
    (hnts : ∀ X : NT, X ∈ nts) (s : List T) :
    (run G nts s).queue = [] ∧ BoundsInv G nts s (run G nts s) := by
  have hinit := initState_boundsInv (G := G) hnts s
  have hmeas : termMeasure G nts s.length (initState G) ≤
      2 * (validDescriptors G nts s.length).length + 1 := by
    unfold termMeasure
    simp only [initState_seen, initState_queue, List.length_singleton]
    omega
  exact runFuel_terminates hnts _ (initState G) hinit hmeas

/-- BSR bounds theorem (`main.tex:109`): every BSR element `(L, i, j, k)` recorded by PEGLL
satisfies `i ≤ j ≤ k ≤ s.length`. -/
theorem pegll_bsr_validBounds [DecidableEq T] {G : PEGLLGrammar T NT} {nts : List NT}
    (hnts : ∀ X : NT, X ∈ nts) (s : List T) {e : BSRElem NT} (he : e ∈ (run G nts s).bsr) :
    e.ValidBounds ∧ e.right ≤ s.length :=
  (pegll_terminates hnts s).2.bsr_bounds e he

end Termination

end Papers.arxiv_2205_04600

end
