/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiguang Feng, Xishun Zhao, "The Complexity
   and Expressive Power of Second-Order Extended Logic", arXiv:2209.04837,
   https://arxiv.org/abs/2209.04837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04837.BoundedFixedPoint

/-!
# Bounded Fixed-Point Logic to Stratified Datalog: `FO(BFP) ≡ S-DATALOG`

This module proves the converse inclusion `FO(BFP) ⊆ S-DATALOG` on **all** structures and combines
it with `sdatalog_to_foBFP` from `Papers.arxiv_2209_04837.BoundedFixedPoint` to establish the full
equivalence `S-DATALOG ≡ FO(BFP)` (`revisedhorn.tex:886-888`, used for Corollary 6).

## Main results

* `Papers.arxiv_2209_04837.foBFP_to_sdatalog`: every `FO(BFP)` formula is equivalent on all
  structures to an `S-DATALOG` formula.
* `Papers.arxiv_2209_04837.sdatalog_equiv_foBFP`: `S-DATALOG` and `FO(BFP)` have the same
  expressive power on all structures.
-/

public section

universe u v w

open FirstOrder Language

namespace Papers.arxiv_2209_04837

section BFPToSDatalog

/-! ### Part 1: Arity Prepender and Rule Remapping Helpers -/

/-- Prepend a distinguished IDB `0` of arity `a` before `m` auxiliary IDBs of arities `ar`. -/
private abbrev addZeroArity (a : ℕ) {m : ℕ} (ar : Fin m → ℕ) : Fin (m + 1) → ℕ :=
  Fin.cases (motive := fun _ => ℕ) a ar

/-- Construct a `RelInterp (addZeroArity a ar) M` from an interpretation `I₀` at `0` and
interpretations `Iaux` on `Fin m`. -/
private def mkZeroInterp {a m : ℕ} {ar : Fin m → ℕ} {M : Type w}
    (I₀ : Set (Fin a → M)) (Iaux : RelInterp ar M) : RelInterp (addZeroArity a ar) M :=
  Fin.cases (motive := fun i => Set (Fin (addZeroArity a ar i) → M)) I₀ Iaux

private theorem mkZeroInterp_zero {a m : ℕ} {ar : Fin m → ℕ} {M : Type w}
    (I₀ : Set (Fin a → M)) (Iaux : RelInterp ar M) :
    mkZeroInterp I₀ Iaux 0 = I₀ := rfl

private theorem mkZeroInterp_succ {a m : ℕ} {ar : Fin m → ℕ} {M : Type w}
    (I₀ : Set (Fin a → M)) (Iaux : RelInterp ar M) (i : Fin m) :
    mkZeroInterp I₀ Iaux (Fin.succ i) = Iaux i := rfl

private def mapLit {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂) {α : Type} :
    Literal L₁ α → Literal L₂ α
  | ⟨pos, .equal t₁ t₂⟩ => ⟨pos, .equal (f.onTerm t₁) (f.onTerm t₂)⟩
  | ⟨pos, .rel r args⟩ => ⟨pos, .rel (f.onRelation r) (fun j => f.onTerm (args j))⟩

private theorem realize_mapLit {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    {M : Type w} [inst₁ : L₁.Structure M] [inst₂ : Language.Structure L₂ M]
    [hExp : @LHom.IsExpansionOn _ _ f M inst₁ inst₂] {α : Type}
    (l : Literal L₁ α) (v : α → M) :
    @Literal.Realize L₂ α M inst₂ (mapLit f l) v ↔ @Literal.Realize L₁ α M inst₁ l v := by
  rcases l with ⟨pos, a⟩
  cases a with
  | equal t₁ t₂ =>
      simp only [mapLit, Literal.realize_mk, AtomFormula.realize_equal]
      cases pos <;> simp [LHom.realize_onTerm]
  | rel r args =>
      simp only [mapLit, Literal.realize_mk, AtomFormula.realize_rel]
      have hargs : (fun j => @Term.realize L₂ M inst₂ _ v (f.onTerm (args j))) =
          (fun j => @Term.realize L₁ M inst₁ _ v (args j)) := by
        funext j; exact LHom.realize_onTerm f (args j) v
      have hrel : @Structure.RelMap L₂ M inst₂ _ (f.onRelation r)
            (fun j => @Term.realize L₁ M inst₁ _ v (args j)) ↔
          @Structure.RelMap L₁ M inst₁ _ r (fun j => @Term.realize L₁ M inst₁ _ v (args j)) :=
        iff_of_eq (@LHom.map_onRelation _ _ f M inst₁ inst₂ hExp _ r _)
      rw [hargs]
      cases pos <;> simp [hrel]

/-- Remap a `DatalogRule` along a language homomorphism `f : L₁ →ᴸ L₂` and an arity-preserving
IDB index map `g : Fin n₁ → Fin n₂`. -/
private abbrev mapRuleWithIDB {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    {n₁ n₂ : ℕ} {ar₁ : Fin n₁ → ℕ} {ar₂ : Fin n₂ → ℕ}
    (g : Fin n₁ → Fin n₂) (hg : ∀ i, ar₂ (g i) = ar₁ i)
    (r : DatalogRule L₁ ar₁) : DatalogRule L₂ ar₂ where
  width := r.width
  head := ⟨g r.head.rel, fun j => f.onTerm (r.head.args (Fin.cast (hg r.head.rel) j))⟩
  body := r.body.map fun α =>
    ⟨α.bound, g α.rel, fun j => f.onTerm (α.args (Fin.cast (hg α.rel) j))⟩
  lits := r.lits.map (mapLit f)
  foGuards := r.foGuards.map f.onFormula

private theorem isDatalogRule_mapRuleWithIDB {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    {n₁ n₂ : ℕ} {ar₁ : Fin n₁ → ℕ} {ar₂ : Fin n₂ → ℕ}
    (g : Fin n₁ → Fin n₂) (hg : ∀ i, ar₂ (g i) = ar₁ i)
    {r : DatalogRule L₁ ar₁} (hr : r.IsAtomicBody ∧ r.HasOnlyLiteralGuards) :
    (mapRuleWithIDB f g hg r).IsAtomicBody ∧ (mapRuleWithIDB f g hg r).HasOnlyLiteralGuards := by
  refine ⟨fun α hα => ?_, ?_⟩
  · obtain ⟨α', hα', hαeq⟩ := List.mem_map.mp hα
    subst hαeq
    exact hr.1 α' hα'
  · have h2 : r.foGuards = [] := hr.2
    simp [mapRuleWithIDB, DatalogRule.hasOnlyLiteralGuards_def, h2]

private theorem bodyHolds_mapRuleWithIDB {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    {n₁ n₂ : ℕ} {ar₁ : Fin n₁ → ℕ} {ar₂ : Fin n₂ → ℕ}
    (g : Fin n₁ → Fin n₂) (hg : ∀ i, ar₂ (g i) = ar₁ i)
    {M : Type w} [inst₁ : L₁.Structure M] [inst₂ : Language.Structure L₂ M]
    [hExp : @LHom.IsExpansionOn _ _ f M inst₁ inst₂]
    (I₁ : RelInterp ar₁ M) (I₂ : RelInterp ar₂ M)
    (hI : ∀ i (t : Fin (ar₂ (g i)) → M), t ∈ I₂ (g i) ↔ (t ∘ Fin.cast (hg i).symm) ∈ I₁ i)
    (r : DatalogRule L₁ ar₁) (u : Fin r.width → M) :
    @DatalogRule.BodyHolds L₂ _ ar₂ M inst₂ (mapRuleWithIDB f g hg r) I₂ u ↔
      @DatalogRule.BodyHolds L₁ _ ar₁ M inst₁ r I₁ u := by
  simp only [DatalogRule.bodyHolds_def, mapRuleWithIDB]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · intro h α hα z
      have hα' := h _ (List.mem_map.mpr ⟨α, hα, rfl⟩) z
      rw [hI] at hα'
      convert hα' using 1
      funext j
      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
      exact (LHom.realize_onTerm f (α.args j) (Sum.elim u z)).symm
    · intro h α hα z
      obtain ⟨α', hα', hαeq⟩ := List.mem_map.mp hα
      subst hαeq
      rw [hI]
      convert h α' hα' z using 1
      funext j
      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
      exact LHom.realize_onTerm f (α'.args j) (Sum.elim u z)
  · constructor
    · intro h l hl
      exact (realize_mapLit f l u).mp (h _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
    · intro h l hl
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      exact (realize_mapLit f l' u).mpr (h l' hl')
  · constructor
    · intro h φ hφ
      have h' := h _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩)
      rwa [LHom.realize_onFormula] at h'
    · intro h φ hφ
      obtain ⟨φ', hφ', rfl⟩ := List.mem_map.mp hφ
      rw [LHom.realize_onFormula]
      exact h φ' hφ'

private theorem headTuple_mapRuleWithIDB {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    {n₁ n₂ : ℕ} {ar₁ : Fin n₁ → ℕ} {ar₂ : Fin n₂ → ℕ}
    (g : Fin n₁ → Fin n₂) (hg : ∀ i, ar₂ (g i) = ar₁ i)
    {M : Type w} [inst₁ : L₁.Structure M] [inst₂ : Language.Structure L₂ M]
    [hExp : @LHom.IsExpansionOn _ _ f M inst₁ inst₂]
    (r : DatalogRule L₁ ar₁) (u : Fin r.width → M) :
    (fun j => @Term.realize L₂ M inst₂ _ u ((mapRuleWithIDB f g hg r).head.args j)) ∘
        Fin.cast (hg r.head.rel).symm =
      fun j => @Term.realize L₁ M inst₁ _ u (r.head.args j) := by
  funext j
  simp only [Function.comp_apply, mapRuleWithIDB, Fin.cast_cast, Fin.cast_eq_self]
  exact LHom.realize_onTerm f (r.head.args j) u

/-! ### Part 2: Compilation Specifications for `BFPFormula` and `BFPBody` -/

/-- Compiled `S-DATALOG` representation of an `FO(BFP)` formula `φ : BFPFormula L free`. -/
private structure FormulaProgSpec {L : Language.{u, v}} {free : ℕ}
    (φ : BFPFormula L free) : Type (max u v + 1) where
  L_out : Language.{u, v}
  SP : StratifiedProg L L_out
  relSym : L_out.Relations free
  isSDatalog : SP.IsSDatalog
  realize : ∀ (M : Type w) [inst : L.Structure M] (v : Fin free → M),
    @Structure.RelMap L_out M (@StratifiedProg.eval _ _ SP M inst) free relSym v ↔ φ.Realize v

/-- Compiled single-stratum auxiliary `DATALOG` representation of an existential-positive
`BFPBody L k n` with `free ≤ n` ambient parameters. IDB `0` holds the bound recursion relation
`(v, xs) ∈ I 0` of arity `free + k`; auxiliary IDBs `Fin.succ i` compute sub-bodies acyclically
over IDB `0` and the stratified prefix `SP`. -/
private structure BodyAuxSpec {L : Language.{u, v}} (free : ℕ) {k n : ℕ}
    (hfree : free ≤ n) (b : BFPBody L k n) : Type (max u v + 1) where
  L_out : Language.{u, v}
  SP : StratifiedProg L L_out
  isSDatalog : SP.IsSDatalog
  auxCount : ℕ
  auxArity : Fin auxCount → ℕ
  res : Fin auxCount
  hres : auxArity res = n
  rules : List (DatalogRule L_out (addZeroArity (free + k) auxArity))
  rules_isDatalog : ∀ r ∈ rules, r.IsAtomicBody ∧ r.HasOnlyLiteralGuards
  canon_spec : ∀ (M : Type w) [inst : L.Structure M] (I₀ : Set (Fin (free + k) → M)),
    ∃ canon : RelInterp (addZeroArity (free + k) auxArity) M,
      canon 0 = I₀ ∧
      (∀ u : Fin n → M, (u ∘ Fin.cast hres) ∈ canon (Fin.succ res) ↔
        b.Realize {xs : Fin k → M | Fin.append (u ∘ Fin.castLE hfree) xs ∈ I₀} u) ∧
      (∀ r ∈ rules, ∀ u : Fin r.width → M,
        @DatalogRule.BodyHolds L_out _ _ M (@StratifiedProg.eval _ _ SP M inst) r canon u →
        (fun j => @Term.realize L_out M (@StratifiedProg.eval _ _ SP M inst) _ u (r.head.args j)) ∈
          canon r.head.rel)
  rules_complete : ∀ (M : Type w) [inst : L.Structure M]
    (I : RelInterp (addZeroArity (free + k) auxArity) M),
    (∀ r ∈ rules, ∀ u : Fin r.width → M,
      @DatalogRule.BodyHolds L_out _ _ M (@StratifiedProg.eval _ _ SP M inst) r I u →
      (fun j => @Term.realize L_out M (@StratifiedProg.eval _ _ SP M inst) _ u (r.head.args j)) ∈
        I r.head.rel) →
    ∀ u : Fin n → M,
      b.Realize {xs : Fin k → M | Fin.append (u ∘ Fin.castLE hfree) xs ∈ I 0} u →
      (u ∘ Fin.cast hres) ∈ I (Fin.succ res)

/-! ### Part 3: Combinators for `FormulaProgSpec` and `BodyAuxSpec` -/

/-- Helper: a single non-recursive 1-IDB stratum with a single rule of arity `m` whose head is
`0(headArgs)` and whose body has no IDB atoms and no FO guards. -/
private abbrev oneRuleStratum {L : Language.{u, v}} {width m : ℕ}
    (headArgs : Fin m → L.Term (Fin width)) (lits : List (Literal L (Fin width))) :
    DatalogProgram L where
  numIDB := 1
  arity := fun _ => m
  rules := [{ width := width, head := ⟨0, headArgs⟩, body := [], lits := lits, foGuards := [] }]

private theorem isDatalog_oneRuleStratum {L : Language.{u, v}} {width m : ℕ}
    (headArgs : Fin m → L.Term (Fin width)) (lits : List (Literal L (Fin width))) :
    (oneRuleStratum headArgs lits).IsDatalog := by
  intro r hr
  simp only [oneRuleStratum, List.mem_singleton] at hr
  subst hr
  exact ⟨fun _ h => by simp at h, rfl⟩

private theorem mem_lfp_oneRuleStratum {L : Language.{u, v}} {width m : ℕ}
    (headArgs : Fin m → L.Term (Fin width)) (lits : List (Literal L (Fin width)))
    {M : Type w} [L.Structure M] (v : Fin m → M) :
    v ∈ (oneRuleStratum headArgs lits).lfp M 0 ↔
      ∃ u : Fin width → M, (∀ l ∈ lits, l.Realize u) ∧ (fun j => (headArgs j).realize u) = v := by
  let P := oneRuleStratum headArgs lits
  have hstep : ∀ R : RelInterp P.arity M, P.step M R 0 =
      {t | ∃ u : Fin width → M, (∀ l ∈ lits, l.Realize u) ∧
        (fun j => (headArgs j).realize u) = t} := by
    intro R; ext t
    rw [DatalogProgram.mem_step_iff]
    simp only [P, oneRuleStratum, List.mem_singleton, exists_eq_left,
      DatalogRule.bodyHolds_def, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      true_and, and_true, Sigma.mk.inj_iff, heq_eq_eq, Set.mem_ofPred_eq]
  have hle : P.lfp M 0 ⊆ {t | ∃ u : Fin width → M, (∀ l ∈ lits, l.Realize u) ∧
      (fun j => (headArgs j).realize u) = t} := by
    let S : RelInterp P.arity M := fun _ =>
      {t | ∃ u : Fin width → M, (∀ l ∈ lits, l.Realize u) ∧
        (fun j => (headArgs j).realize u) = t}
    have hpre : P.step M S ≤ S := fun i => by
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; rw [hstep]
    exact (P.step M).lfp_le hpre 0
  constructor
  · intro hv; exact hle hv
  · intro hv
    have heq := congrFun ((P.step M).map_lfp) 0
    change v ∈ (P.step M).lfp 0
    rw [← heq, hstep]
    exact hv

/-- Shared helper for `.conj` and `.disj` of two `BFPBody` specifications. -/
private def combineBodyAux {L : Language.{u, v}} {free k n : ℕ} {hfree : free ≤ n}
    {b₁ b₂ : BFPBody L k n} (isConj : Bool)
    (s₁ : BodyAuxSpec.{u, v, w} free hfree b₁)
    (s₂ : BodyAuxSpec.{u, v, w} free hfree b₂) :
    BodyAuxSpec.{u, v, w} free hfree (if isConj then .conj b₁ b₂ else .disj b₁ b₂) := by
  let SP₂' := s₂.SP.map s₁.SP.inc
  let L_out := s₂.SP.targetLang s₁.L_out
  let SP : StratifiedProg L L_out := s₁.SP.append SP₂'
  let f₁ : s₁.L_out →ᴸ L_out := SP₂'.inc
  let f₂ : s₂.L_out →ᴸ L_out := s₂.SP.mapHom s₁.SP.inc
  let auxCount := (s₁.auxCount + s₂.auxCount) + 1
  let auxArity : Fin auxCount → ℕ :=
    Fin.snoc (Fin.append s₁.auxArity s₂.auxArity) n
  let res : Fin auxCount := Fin.last (s₁.auxCount + s₂.auxCount)
  have hres : auxArity res = n := Fin.snoc_last (α := fun _ => ℕ) n _
  let emb₁ : Fin (s₁.auxCount + 1) → Fin (auxCount + 1) :=
    Fin.cases (motive := fun _ => Fin (auxCount + 1)) 0
      (fun i => Fin.succ (Fin.castSucc (Fin.castAdd s₂.auxCount i)))
  let emb₂ : Fin (s₂.auxCount + 1) → Fin (auxCount + 1) :=
    Fin.cases (motive := fun _ => Fin (auxCount + 1)) 0
      (fun j => Fin.succ (Fin.castSucc (Fin.natAdd s₁.auxCount j)))
  have hemb₁ : ∀ i, addZeroArity (free + k) auxArity (emb₁ i) =
      addZeroArity (free + k) s₁.auxArity i := fun i => by
    refine Fin.cases rfl (fun j => ?_) i
    simp only [emb₁, addZeroArity, Fin.cases_succ, auxArity, Fin.snoc_castSucc, Fin.append_left]
  have hemb₂ : ∀ i, addZeroArity (free + k) auxArity (emb₂ i) =
      addZeroArity (free + k) s₂.auxArity i := fun i => by
    refine Fin.cases rfl (fun j => ?_) i
    simp only [emb₂, addZeroArity, Fin.cases_succ, auxArity, Fin.snoc_castSucc, Fin.append_right]
  have hres₁Ar : addZeroArity (free + k) auxArity (emb₁ (Fin.succ s₁.res)) = n := by
    rw [hemb₁, addZeroArity, Fin.cases_succ, s₁.hres]
  have hres₂Ar : addZeroArity (free + k) auxArity (emb₂ (Fin.succ s₂.res)) = n := by
    rw [hemb₂, addZeroArity, Fin.cases_succ, s₂.hres]
  let atom₁ : RevisedAtom L_out (addZeroArity (free + k) auxArity) (Fin n) :=
    ⟨0, emb₁ (Fin.succ s₁.res), fun q => .var (.inl (Fin.cast hres₁Ar q))⟩
  let atom₂ : RevisedAtom L_out (addZeroArity (free + k) auxArity) (Fin n) :=
    ⟨0, emb₂ (Fin.succ s₂.res), fun q => .var (.inl (Fin.cast hres₂Ar q))⟩
  let headRes : RelAtom L_out (addZeroArity (free + k) auxArity) (Fin n) :=
    ⟨Fin.succ res, fun q => .var (Fin.cast hres q)⟩
  let topRules : List (DatalogRule L_out (addZeroArity (free + k) auxArity)) :=
    if isConj then
      [{ width := n, head := headRes, body := [atom₁, atom₂], lits := [], foGuards := [] }]
    else
      [{ width := n, head := headRes, body := [atom₁], lits := [], foGuards := [] },
       { width := n, head := headRes, body := [atom₂], lits := [], foGuards := [] }]
  let rules₁ := s₁.rules.map (mapRuleWithIDB f₁ emb₁ hemb₁)
  let rules₂ := s₂.rules.map (mapRuleWithIDB f₂ emb₂ hemb₂)
  let rules := topRules ++ rules₁ ++ rules₂
  have hExp₁ : ∀ (M : Type w) [inst : L.Structure M],
      @LHom.IsExpansionOn _ _ f₁ M (@StratifiedProg.eval _ _ s₁.SP M inst)
        (@StratifiedProg.eval _ _ SP M inst) := by
    intro M inst
    have heq := StratifiedProg.eval_append s₁.SP SP₂' M (inst := inst)
    rw [show @StratifiedProg.eval _ _ SP M inst =
      @StratifiedProg.eval _ _ SP₂' M (@StratifiedProg.eval _ _ s₁.SP M inst) from heq]
    exact @StratifiedProg.eval_inc_isExpansionOn _ _ SP₂' M (@StratifiedProg.eval _ _ s₁.SP M inst)
  have hExp₂ : ∀ (M : Type w) [inst : L.Structure M],
      @LHom.IsExpansionOn _ _ f₂ M (@StratifiedProg.eval _ _ s₂.SP M inst)
        (@StratifiedProg.eval _ _ SP M inst) := by
    intro M inst
    have heq := StratifiedProg.eval_append s₁.SP SP₂' M (inst := inst)
    rw [show @StratifiedProg.eval _ _ SP M inst =
      @StratifiedProg.eval _ _ SP₂' M (@StratifiedProg.eval _ _ s₁.SP M inst) from heq]
    have hInc := @StratifiedProg.eval_inc_isExpansionOn _ _ s₁.SP M inst
    exact @StratifiedProg.eval_map_isExpansionOn _ _ _ s₁.SP.inc s₂.SP M inst
      (@StratifiedProg.eval _ _ s₁.SP M inst) hInc
  refine
    { L_out := L_out
      SP := SP
      isSDatalog := StratifiedProg.isSDatalog_append s₁.isSDatalog
        (StratifiedProg.isSDatalog_map s₁.SP.inc s₂.isSDatalog)
      auxCount := auxCount
      auxArity := auxArity
      res := res
      hres := hres
      rules := rules
      rules_isDatalog := ?_
      canon_spec := ?_
      rules_complete := ?_ }
  · intro r hr
    simp only [rules, List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · cases isConj <;> simp only [topRules, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      · rcases hr with rfl | rfl
        · exact ⟨fun α hα => by simp only [List.mem_singleton] at hα; subst hα; rfl, rfl⟩
        · exact ⟨fun α hα => by simp only [List.mem_singleton] at hα; subst hα; rfl, rfl⟩
      · subst hr
        refine ⟨fun α hα => ?_, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hα
        rcases hα with rfl | rfl <;> rfl
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      exact isDatalogRule_mapRuleWithIDB f₁ emb₁ hemb₁ (s₁.rules_isDatalog r' hr')
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      exact isDatalogRule_mapRuleWithIDB f₂ emb₂ hemb₂ (s₂.rules_isDatalog r' hr')
  · intro M inst I₀
    obtain ⟨c₁, hc₁0, hc₁res, hc₁cl⟩ := s₁.canon_spec M I₀
    obtain ⟨c₂, hc₂0, hc₂res, hc₂cl⟩ := s₂.canon_spec M I₀
    have har₁ : ∀ i : Fin s₁.auxCount,
        auxArity (Fin.castSucc (Fin.castAdd s₂.auxCount i)) = s₁.auxArity i := fun i => by
      simp [auxArity, Fin.snoc_castSucc, Fin.append_left]
    have har₂ : ∀ j : Fin s₂.auxCount,
        auxArity (Fin.castSucc (Fin.natAdd s₁.auxCount j)) = s₂.auxArity j := fun j =>
      (Fin.snoc_castSucc (α := fun _ => ℕ) n (Fin.append s₁.auxArity s₂.auxArity)
        (Fin.natAdd s₁.auxCount j)).trans (Fin.append_right s₁.auxArity s₂.auxArity j)
    let canonAux : RelInterp auxArity M :=
      Fin.lastCases (motive := fun idx => Set (Fin (auxArity idx) → M))
        {t |
          let u : Fin n → M := t ∘ Fin.cast hres.symm
          let R : Set (Fin k → M) := {xs | Fin.append (u ∘ Fin.castLE hfree) xs ∈ I₀}
          if isConj then b₁.Realize R u ∧ b₂.Realize R u else b₁.Realize R u ∨ b₂.Realize R u}
        (fun ab =>
          Fin.addCases (motive := fun ab' => Set (Fin (auxArity (Fin.castSucc ab')) → M))
            (fun i => {t | (t ∘ Fin.cast (har₁ i).symm) ∈ c₁ (Fin.succ i)})
            (fun j => {t | (t ∘ Fin.cast (har₂ j).symm) ∈ c₂ (Fin.succ j)})
            ab)
    let canon : RelInterp (addZeroArity (free + k) auxArity) M := mkZeroInterp I₀ canonAux
    have hcanon_emb₁ : ∀ (i : Fin (s₁.auxCount + 1))
        (t : Fin (addZeroArity (free + k) auxArity (emb₁ i)) → M),
        t ∈ canon (emb₁ i) ↔ (t ∘ Fin.cast (hemb₁ i).symm) ∈ c₁ i := fun i => by
      refine Fin.cases (fun t => ?_) (fun j t => ?_) i
      · simp only [emb₁, Fin.cases_zero, canon, mkZeroInterp_zero, hc₁0]; rfl
      · simp only [emb₁, Fin.cases_succ, canon, mkZeroInterp_succ, canonAux,
          Fin.lastCases_castSucc, Fin.addCases_left]; rfl
    have hcanon_emb₂ : ∀ (i : Fin (s₂.auxCount + 1))
        (t : Fin (addZeroArity (free + k) auxArity (emb₂ i)) → M),
        t ∈ canon (emb₂ i) ↔ (t ∘ Fin.cast (hemb₂ i).symm) ∈ c₂ i := fun i => by
      refine Fin.cases (fun t => ?_) (fun j t => ?_) i
      · simp only [emb₂, Fin.cases_zero, canon, mkZeroInterp_zero, hc₂0]; rfl
      · simp only [emb₂, Fin.cases_succ, canon, mkZeroInterp_succ, canonAux,
          Fin.lastCases_castSucc, Fin.addCases_right]; rfl
    refine ⟨canon, rfl, ?_, ?_⟩
    · intro u
      let u' := (u ∘ Fin.cast hres) ∘ Fin.cast hres.symm
      have hu : u' = u := by funext q; simp [u']
      simp only [canon, mkZeroInterp_succ, canonAux, res, Fin.lastCases_last]
      change (if isConj then
          b₁.Realize {xs | Fin.append (u' ∘ Fin.castLE hfree) xs ∈ I₀} u' ∧
          b₂.Realize {xs | Fin.append (u' ∘ Fin.castLE hfree) xs ∈ I₀} u'
        else
          b₁.Realize {xs | Fin.append (u' ∘ Fin.castLE hfree) xs ∈ I₀} u' ∨
          b₂.Realize {xs | Fin.append (u' ∘ Fin.castLE hfree) xs ∈ I₀} u') ↔ _
      rw [hu]
      cases isConj <;> rfl
    · intro r hr u hbody
      simp only [rules, List.mem_append] at hr
      rcases hr with (hr | hr) | hr
      · have hEval₁ : ∀ w : Fin n → M,
            @RevisedAtom.Holds L_out _ _ _ M (@StratifiedProg.eval _ _ SP M inst)
              atom₁ canon w →
            b₁.Realize {xs | Fin.append (w ∘ Fin.castLE hfree) xs ∈ I₀} w := by
          intro w h1
          have h1' := h1 Fin.elim0
          rw [hcanon_emb₁] at h1'
          have hEq : ((fun j => @Term.realize L_out M (@StratifiedProg.eval _ _ SP M inst) _
              (Sum.elim w Fin.elim0) (atom₁.args j)) ∘ Fin.cast (hemb₁ (Fin.succ s₁.res)).symm) =
              w ∘ Fin.cast s₁.hres := funext fun j => congrArg w (Fin.ext rfl)
          rw [hEq] at h1'
          exact (hc₁res w).mp h1'
        have hEval₂ : ∀ w : Fin n → M,
            @RevisedAtom.Holds L_out _ _ _ M (@StratifiedProg.eval _ _ SP M inst)
              atom₂ canon w →
            b₂.Realize {xs | Fin.append (w ∘ Fin.castLE hfree) xs ∈ I₀} w := by
          intro w h2
          have h2' := h2 Fin.elim0
          rw [hcanon_emb₂] at h2'
          have hEq : ((fun j => @Term.realize L_out M (@StratifiedProg.eval _ _ SP M inst) _
              (Sum.elim w Fin.elim0) (atom₂.args j)) ∘ Fin.cast (hemb₂ (Fin.succ s₂.res)).symm) =
              w ∘ Fin.cast s₂.hres := funext fun j => congrArg w (Fin.ext rfl)
          rw [hEq] at h2'
          exact (hc₂res w).mp h2'
        cases isConj <;> simp only [topRules, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        · rcases hr with rfl | rfl
          · let u' := (u ∘ Fin.cast hres) ∘ Fin.cast hres.symm
            have hu : u' = u := by funext q; simp [u']
            have h1 := hEval₁ u (hbody.1 atom₁ (by simp))
            simp only [headRes, Term.realize_var, canon, mkZeroInterp_succ, canonAux, res,
              Fin.lastCases_last]
            change b₁.Realize {xs | Fin.append (u' ∘ Fin.castLE hfree) xs ∈ I₀} u' ∨ _
            rw [hu]; exact Or.inl h1
          · let u' := (u ∘ Fin.cast hres) ∘ Fin.cast hres.symm
            have hu : u' = u := by funext q; simp [u']
            have h2 := hEval₂ u (hbody.1 atom₂ (by simp))
            simp only [headRes, Term.realize_var, canon, mkZeroInterp_succ, canonAux, res,
              Fin.lastCases_last]
            change _ ∨ b₂.Realize {xs | Fin.append (u' ∘ Fin.castLE hfree) xs ∈ I₀} u'
            rw [hu]; exact Or.inr h2
        · subst hr
          let u' := (u ∘ Fin.cast hres) ∘ Fin.cast hres.symm
          have hu : u' = u := by funext q; simp [u']
          have h1 := hEval₁ u (hbody.1 atom₁ (by simp))
          have h2 := hEval₂ u (hbody.1 atom₂ (by simp))
          simp only [headRes, Term.realize_var, canon, mkZeroInterp_succ, canonAux, res,
            Fin.lastCases_last]
          change b₁.Realize {xs | Fin.append (u' ∘ Fin.castLE hfree) xs ∈ I₀} u' ∧
            b₂.Realize {xs | Fin.append (u' ∘ Fin.castLE hfree) xs ∈ I₀} u'
          rw [hu]; exact ⟨h1, h2⟩
      · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        rw [@bodyHolds_mapRuleWithIDB _ _ f₁ _ _ _ _ emb₁ hemb₁ M
          (@StratifiedProg.eval _ _ s₁.SP M inst) (@StratifiedProg.eval _ _ SP M inst) (hExp₁ M)
          c₁ canon hcanon_emb₁ r' u] at hbody
        change _ ∈ canon (emb₁ r'.head.rel)
        rw [hcanon_emb₁, @headTuple_mapRuleWithIDB _ _ f₁ _ _ _ _ emb₁ hemb₁ M
          (@StratifiedProg.eval _ _ s₁.SP M inst) (@StratifiedProg.eval _ _ SP M inst) (hExp₁ M)
          r' u]
        exact hc₁cl r' hr' u hbody
      · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        rw [@bodyHolds_mapRuleWithIDB _ _ f₂ _ _ _ _ emb₂ hemb₂ M
          (@StratifiedProg.eval _ _ s₂.SP M inst) (@StratifiedProg.eval _ _ SP M inst) (hExp₂ M)
          c₂ canon hcanon_emb₂ r' u] at hbody
        change _ ∈ canon (emb₂ r'.head.rel)
        rw [hcanon_emb₂, @headTuple_mapRuleWithIDB _ _ f₂ _ _ _ _ emb₂ hemb₂ M
          (@StratifiedProg.eval _ _ s₂.SP M inst) (@StratifiedProg.eval _ _ SP M inst) (hExp₂ M)
          r' u]
        exact hc₂cl r' hr' u hbody
  · intro M inst I hI u hb
    let I₁ : RelInterp (addZeroArity (free + k) s₁.auxArity) M :=
      fun i => {t | (t ∘ Fin.cast (hemb₁ i)) ∈ I (emb₁ i)}
    let I₂ : RelInterp (addZeroArity (free + k) s₂.auxArity) M :=
      fun i => {t | (t ∘ Fin.cast (hemb₂ i)) ∈ I (emb₂ i)}
    have hI₁_eq : ∀ i (t : Fin (addZeroArity (free + k) auxArity (emb₁ i)) → M),
        t ∈ I (emb₁ i) ↔ (t ∘ Fin.cast (hemb₁ i).symm) ∈ I₁ i := fun i t => by
      simp only [I₁, Set.mem_ofPred_eq]
      have ht : (t ∘ Fin.cast (hemb₁ i).symm) ∘ Fin.cast (hemb₁ i) = t := by funext q; simp
      rw [ht]
    have hI₂_eq : ∀ i (t : Fin (addZeroArity (free + k) auxArity (emb₂ i)) → M),
        t ∈ I (emb₂ i) ↔ (t ∘ Fin.cast (hemb₂ i).symm) ∈ I₂ i := fun i t => by
      simp only [I₂, Set.mem_ofPred_eq]
      have ht : (t ∘ Fin.cast (hemb₂ i).symm) ∘ Fin.cast (hemb₂ i) = t := by funext q; simp
      rw [ht]
    have hI₁_closed : ∀ r ∈ s₁.rules, ∀ w : Fin r.width → M,
        @DatalogRule.BodyHolds s₁.L_out _ _ M (@StratifiedProg.eval _ _ s₁.SP M inst) r I₁ w →
        (fun j => @Term.realize s₁.L_out M (@StratifiedProg.eval _ _ s₁.SP M inst) _ w
          (r.head.args j)) ∈ I₁ r.head.rel := by
      intro r hr w hw
      have hw' : @DatalogRule.BodyHolds L_out _ _ M (@StratifiedProg.eval _ _ SP M inst)
          (mapRuleWithIDB f₁ emb₁ hemb₁ r) I w :=
        (@bodyHolds_mapRuleWithIDB _ _ f₁ _ _ _ _ emb₁ hemb₁ M
          (@StratifiedProg.eval _ _ s₁.SP M inst) (@StratifiedProg.eval _ _ SP M inst) (hExp₁ M)
          I₁ I hI₁_eq r w).mpr hw
      have hhead : (fun j => @Term.realize L_out M (@StratifiedProg.eval _ _ SP M inst) _ w
          ((mapRuleWithIDB f₁ emb₁ hemb₁ r).head.args j)) ∈ I (emb₁ r.head.rel) :=
        hI (mapRuleWithIDB f₁ emb₁ hemb₁ r)
          (by simp only [rules, rules₁, List.mem_append]
              exact Or.inl (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))) w hw'
      rw [hI₁_eq, @headTuple_mapRuleWithIDB _ _ f₁ _ _ _ _ emb₁ hemb₁ M
        (@StratifiedProg.eval _ _ s₁.SP M inst) (@StratifiedProg.eval _ _ SP M inst) (hExp₁ M)
        r w] at hhead
      exact hhead
    have hI₂_closed : ∀ r ∈ s₂.rules, ∀ w : Fin r.width → M,
        @DatalogRule.BodyHolds s₂.L_out _ _ M (@StratifiedProg.eval _ _ s₂.SP M inst) r I₂ w →
        (fun j => @Term.realize s₂.L_out M (@StratifiedProg.eval _ _ s₂.SP M inst) _ w
          (r.head.args j)) ∈ I₂ r.head.rel := by
      intro r hr w hw
      have hw' : @DatalogRule.BodyHolds L_out _ _ M (@StratifiedProg.eval _ _ SP M inst)
          (mapRuleWithIDB f₂ emb₂ hemb₂ r) I w :=
        (@bodyHolds_mapRuleWithIDB _ _ f₂ _ _ _ _ emb₂ hemb₂ M
          (@StratifiedProg.eval _ _ s₂.SP M inst) (@StratifiedProg.eval _ _ SP M inst) (hExp₂ M)
          I₂ I hI₂_eq r w).mpr hw
      have hhead : (fun j => @Term.realize L_out M (@StratifiedProg.eval _ _ SP M inst) _ w
          ((mapRuleWithIDB f₂ emb₂ hemb₂ r).head.args j)) ∈ I (emb₂ r.head.rel) :=
        hI (mapRuleWithIDB f₂ emb₂ hemb₂ r)
          (by simp only [rules, rules₂, List.mem_append]
              exact Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩)) w hw'
      rw [hI₂_eq, @headTuple_mapRuleWithIDB _ _ f₂ _ _ _ _ emb₂ hemb₂ M
        (@StratifiedProg.eval _ _ s₂.SP M inst) (@StratifiedProg.eval _ _ SP M inst) (hExp₂ M)
        r w] at hhead
      exact hhead
    have hI₁0 : I₁ 0 = I 0 := by ext t; change (t ∘ Fin.cast rfl) ∈ I 0 ↔ t ∈ I 0; rfl
    have hI₂0 : I₂ 0 = I 0 := by ext t; change (t ∘ Fin.cast rfl) ∈ I 0 ↔ t ∈ I 0; rfl
    have hA1 : b₁.Realize {xs | Fin.append (u ∘ Fin.castLE hfree) xs ∈ I 0} u →
        @RevisedAtom.Holds L_out _ _ _ M (@StratifiedProg.eval _ _ SP M inst) atom₁ I u := by
      intro hb1 z
      have hm := s₁.rules_complete M I₁ hI₁_closed u (by rwa [hI₁0])
      change ((u ∘ Fin.cast s₁.hres) ∘ Fin.cast (hemb₁ (Fin.succ s₁.res))) ∈
        I (emb₁ (Fin.succ s₁.res)) at hm
      have heq : (fun j => @Term.realize L_out M (@StratifiedProg.eval _ _ SP M inst) _
          (Sum.elim u z) (atom₁.args j)) =
          (u ∘ Fin.cast s₁.hres) ∘ Fin.cast (hemb₁ (Fin.succ s₁.res)) :=
        funext fun j => congrArg u (Fin.ext rfl)
      change (fun j => _) ∈ I (emb₁ (Fin.succ s₁.res))
      rwa [heq]
    have hA2 : b₂.Realize {xs | Fin.append (u ∘ Fin.castLE hfree) xs ∈ I 0} u →
        @RevisedAtom.Holds L_out _ _ _ M (@StratifiedProg.eval _ _ SP M inst) atom₂ I u := by
      intro hb2 z
      have hm := s₂.rules_complete M I₂ hI₂_closed u (by rwa [hI₂0])
      change ((u ∘ Fin.cast s₂.hres) ∘ Fin.cast (hemb₂ (Fin.succ s₂.res))) ∈
        I (emb₂ (Fin.succ s₂.res)) at hm
      have heq : (fun j => @Term.realize L_out M (@StratifiedProg.eval _ _ SP M inst) _
          (Sum.elim u z) (atom₂.args j)) =
          (u ∘ Fin.cast s₂.hres) ∘ Fin.cast (hemb₂ (Fin.succ s₂.res)) :=
        funext fun j => congrArg u (Fin.ext rfl)
      change (fun j => _) ∈ I (emb₂ (Fin.succ s₂.res))
      rwa [heq]
    cases isConj <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb
    · rw [BFPBody.realize_disj] at hb
      rcases hb with hb1 | hb2
      · let r1 : DatalogRule L_out (addZeroArity (free + k) auxArity) :=
          { width := n, head := headRes, body := [atom₁], lits := [], foGuards := [] }
        have hr1 : r1 ∈ rules := by simp [rules, topRules, r1]
        have hbody1 : @DatalogRule.BodyHolds L_out _ _ M (@StratifiedProg.eval _ _ SP M inst)
            r1 I u :=
          ⟨fun α hα => by simp only [r1, List.mem_singleton] at hα; subst hα; exact hA1 hb1,
           fun _ h => by simp [r1] at h, fun _ h => by simp [r1] at h⟩
        exact hI r1 hr1 u hbody1
      · let r2 : DatalogRule L_out (addZeroArity (free + k) auxArity) :=
          { width := n, head := headRes, body := [atom₂], lits := [], foGuards := [] }
        have hr2 : r2 ∈ rules := by simp [rules, topRules, r2]
        have hbody2 : @DatalogRule.BodyHolds L_out _ _ M (@StratifiedProg.eval _ _ SP M inst)
            r2 I u :=
          ⟨fun α hα => by simp only [r2, List.mem_singleton] at hα; subst hα; exact hA2 hb2,
           fun _ h => by simp [r2] at h, fun _ h => by simp [r2] at h⟩
        exact hI r2 hr2 u hbody2
    · rw [BFPBody.realize_conj] at hb
      let r12 : DatalogRule L_out (addZeroArity (free + k) auxArity) :=
        { width := n, head := headRes, body := [atom₁, atom₂], lits := [], foGuards := [] }
      have hr12 : r12 ∈ rules := by simp [rules, topRules, r12]
      have hbody12 : @DatalogRule.BodyHolds L_out _ _ M (@StratifiedProg.eval _ _ SP M inst)
          r12 I u :=
        ⟨fun α hα => by
            simp only [r12, List.mem_cons, List.not_mem_nil, or_false] at hα
            rcases hα with rfl | rfl
            · exact hA1 hb.1
            · exact hA2 hb.2,
         fun _ h => by simp [r12] at h, fun _ h => by simp [r12] at h⟩
      exact hI r12 hr12 u hbody12

/-! ### Part 4: Mutual Compilation of `BFPFormula` and `BFPBody` to `S-DATALOG` -/

mutual
private noncomputable def compileFormula {L : Language.{u, v}} :
    {free : ℕ} → (φ : BFPFormula L free) → FormulaProgSpec.{u, v, w} φ
  | free, .ofFO ψ => by
      have h := boundedFormula_to_sdatalog.{w, u, v} (free := free) (k := 0) ψ
      refine
        { L_out := Classical.choose h
          SP := Classical.choose (Classical.choose_spec h)
          relSym := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
          isSDatalog :=
            (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).1
          realize := fun M inst v =>
            ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2 M v).trans
              ?_ }
      change @BoundedFormula.Realize L M inst _ _ ψ (v ∘ Fin.castAdd 0) (v ∘ Fin.natAdd free) ↔
        @BoundedFormula.Realize L M inst _ _ ψ v default
      exact iff_of_eq (congrArg₂ (@BoundedFormula.Realize L M inst _ _ ψ)
        (funext fun _ => rfl) (funext fun j => j.elim0))
  | free, .neg ψ => by
      let s := compileFormula ψ
      let P := oneRuleStratum (fun j : Fin free => .var j)
          [⟨false, .rel s.relSym (fun j => .var j)⟩]
      let SP : StratifiedProg L (addRels s.L_out P.arity) := s.SP.append (.cons P (.nil _))
      refine
        { L_out := addRels s.L_out P.arity
          SP := SP
          relSym := .inr ⟨⟨0, rfl⟩⟩
          isSDatalog := StratifiedProg.isSDatalog_append s.isSDatalog
            ⟨isDatalog_oneRuleStratum _ _, trivial⟩
          realize := fun M inst v => ?_ }
      have hev := StratifiedProg.eval_append s.SP (.cons P (.nil _)) M (inst := inst)
      change @Structure.RelMap (addRels s.L_out P.arity) M
          (@StratifiedProg.eval _ _ SP M inst) free (.inr ⟨⟨0, rfl⟩⟩) v ↔ ¬ ψ.Realize v
      rw [show @StratifiedProg.eval _ _ SP M inst =
        @addRelsStruct s.L_out _ P.arity M (@StratifiedProg.eval _ _ s.SP M inst)
          (@DatalogProgram.lfp s.L_out P M (@StratifiedProg.eval _ _ s.SP M inst)) from hev]
      change v ∈ @DatalogProgram.lfp s.L_out P M (@StratifiedProg.eval _ _ s.SP M inst) 0 ↔ _
      rw [@mem_lfp_oneRuleStratum s.L_out _ _ _ _ M (@StratifiedProg.eval _ _ s.SP M inst) v]
      simp only [List.mem_singleton, forall_eq, Literal.realize_mk, AtomFormula.realize_rel,
        Term.realize_var, Bool.false_eq_true, ↓reduceIte, exists_eq_right]
      exact not_congr (s.realize M v)
  | free, .conj ψ₁ ψ₂ => by
      let s₁ := compileFormula ψ₁
      let s₂ := compileFormula ψ₂
      let SP₂' := s₂.SP.map s₁.SP.inc
      let L₁₂ := s₂.SP.targetLang s₁.L_out
      let SP₁₂ : StratifiedProg L L₁₂ := s₁.SP.append SP₂'
      let r₁ : L₁₂.Relations free := SP₂'.inc.onRelation s₁.relSym
      let r₂ : L₁₂.Relations free := (s₂.SP.mapHom s₁.SP.inc).onRelation s₂.relSym
      let P := oneRuleStratum (fun j : Fin free => .var j)
          [⟨true, .rel r₁ (fun j => .var j)⟩, ⟨true, .rel r₂ (fun j => .var j)⟩]
      let SP : StratifiedProg L (addRels L₁₂ P.arity) := SP₁₂.append (.cons P (.nil _))
      refine
        { L_out := addRels L₁₂ P.arity
          SP := SP
          relSym := .inr ⟨⟨0, rfl⟩⟩
          isSDatalog := StratifiedProg.isSDatalog_append
            (StratifiedProg.isSDatalog_append s₁.isSDatalog
              (StratifiedProg.isSDatalog_map s₁.SP.inc s₂.isSDatalog))
            ⟨isDatalog_oneRuleStratum _ _, trivial⟩
          realize := fun M inst v => ?_ }
      have hev := StratifiedProg.eval_append SP₁₂ (.cons P (.nil _)) M (inst := inst)
      have hev12 := StratifiedProg.eval_append s₁.SP SP₂' M (inst := inst)
      let inst₁ := @StratifiedProg.eval _ _ s₁.SP M inst
      let inst₂ := @StratifiedProg.eval _ _ s₂.SP M inst
      let inst₁₂ := @StratifiedProg.eval _ _ SP₁₂ M inst
      change @Structure.RelMap (addRels L₁₂ P.arity) M
          (@StratifiedProg.eval _ _ SP M inst) free (.inr ⟨⟨0, rfl⟩⟩) v ↔
        ψ₁.Realize v ∧ ψ₂.Realize v
      rw [show @StratifiedProg.eval _ _ SP M inst =
        @addRelsStruct L₁₂ _ P.arity M inst₁₂ (@DatalogProgram.lfp L₁₂ P M inst₁₂) from hev]
      change v ∈ @DatalogProgram.lfp L₁₂ P M inst₁₂ 0 ↔ _
      rw [@mem_lfp_oneRuleStratum L₁₂ _ _ _ _ M inst₁₂ v]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Literal.realize_mk, AtomFormula.realize_rel, Term.realize_var, ↓reduceIte,
        exists_eq_right]
      have hExp₁ : @LHom.IsExpansionOn _ _ SP₂'.inc M inst₁ inst₁₂ := by
        rw [show inst₁₂ = @StratifiedProg.eval _ _ SP₂' M inst₁ from hev12]
        exact @StratifiedProg.eval_inc_isExpansionOn _ _ SP₂' M inst₁
      have hExp₂ : @LHom.IsExpansionOn _ _ (s₂.SP.mapHom s₁.SP.inc) M inst₂ inst₁₂ := by
        rw [show inst₁₂ = @StratifiedProg.eval _ _ SP₂' M inst₁ from hev12]
        have hInc := @StratifiedProg.eval_inc_isExpansionOn _ _ s₁.SP M inst
        exact @StratifiedProg.eval_map_isExpansionOn _ _ _ s₁.SP.inc s₂.SP M inst inst₁ hInc
      have hr1 : @Structure.RelMap L₁₂ M inst₁₂ free r₁ v ↔ ψ₁.Realize v :=
        (iff_of_eq (@LHom.map_onRelation _ _ SP₂'.inc M inst₁ inst₁₂ hExp₁ _ s₁.relSym v)).trans
          (s₁.realize M v)
      have hr2 : @Structure.RelMap L₁₂ M inst₁₂ free r₂ v ↔ ψ₂.Realize v :=
        (iff_of_eq (@LHom.map_onRelation _ _ (s₂.SP.mapHom s₁.SP.inc) M inst₂ inst₁₂ hExp₂ _
          s₂.relSym v)).trans (s₂.realize M v)
      exact and_congr hr1 hr2
  | free, .ex ψ => by
      let s := compileFormula ψ
      let P := oneRuleStratum (width := free + 1) (m := free)
          (fun j : Fin free => .var j.castSucc)
          [⟨true, .rel s.relSym (fun j => .var j)⟩]
      let SP : StratifiedProg L (addRels s.L_out P.arity) := s.SP.append (.cons P (.nil _))
      refine
        { L_out := addRels s.L_out P.arity
          SP := SP
          relSym := .inr ⟨⟨0, rfl⟩⟩
          isSDatalog := StratifiedProg.isSDatalog_append s.isSDatalog
            ⟨isDatalog_oneRuleStratum _ _, trivial⟩
          realize := fun M inst v => ?_ }
      have hev := StratifiedProg.eval_append s.SP (.cons P (.nil _)) M (inst := inst)
      change @Structure.RelMap (addRels s.L_out P.arity) M
          (@StratifiedProg.eval _ _ SP M inst) free (.inr ⟨⟨0, rfl⟩⟩) v ↔
        ∃ x : M, ψ.Realize (Fin.snoc v x)
      rw [show @StratifiedProg.eval _ _ SP M inst =
        @addRelsStruct s.L_out _ P.arity M (@StratifiedProg.eval _ _ s.SP M inst)
          (@DatalogProgram.lfp s.L_out P M (@StratifiedProg.eval _ _ s.SP M inst)) from hev]
      change v ∈ @DatalogProgram.lfp s.L_out P M (@StratifiedProg.eval _ _ s.SP M inst) 0 ↔ _
      rw [@mem_lfp_oneRuleStratum s.L_out _ _ _ _ M (@StratifiedProg.eval _ _ s.SP M inst) v]
      simp only [List.mem_singleton, forall_eq, Literal.realize_mk, AtomFormula.realize_rel,
        Term.realize_var, ↓reduceIte]
      constructor
      · rintro ⟨u, hu, hinit⟩
        refine ⟨u (Fin.last free), (s.realize M (Fin.snoc v (u (Fin.last free)))).mp ?_⟩
        convert hu using 1
        funext j
        refine Fin.lastCases (by simp [Fin.snoc_last]) (fun q => ?_) j
        simp only [Fin.snoc_castSucc]
        exact (congrFun hinit q).symm
      · rintro ⟨x, hx⟩
        refine ⟨Fin.snoc v x, (s.realize M (Fin.snoc v x)).mpr hx, ?_⟩
        funext q; exact Fin.snoc_castSucc (α := fun _ => M) x v q
  | free, .bfp (k := k) body args => by
      let hfree : free ≤ free + k := Nat.le_add_right free k
      let s := compileBody free hfree body
      let fbRule : DatalogRule s.L_out (addZeroArity (free + k) s.auxArity) :=
        { width := free + k
          head := ⟨0, fun j => .var j⟩
          body := [⟨0, Fin.succ s.res, fun j => .var (.inl (Fin.cast s.hres j))⟩]
          lits := []
          foGuards := [] }
      let P : DatalogProgram s.L_out :=
        { numIDB := s.auxCount + 1
          arity := addZeroArity (free + k) s.auxArity
          rules := fbRule :: s.rules }
      let r0 : (addRels s.L_out P.arity).Relations (free + k) := .inr ⟨⟨0, rfl⟩⟩
      let Q := oneRuleStratum (L := addRels s.L_out P.arity) (width := free) (m := free)
          (fun a : Fin free => .var a)
          [⟨true, .rel r0
            (Fin.append (fun a : Fin free => .var a)
              (fun j : Fin k =>
                (addRelsInl s.L_out P.arity).onTerm (s.SP.inc.onTerm (args j))))⟩]
      let SP : StratifiedProg L (addRels (addRels s.L_out P.arity) Q.arity) :=
        s.SP.append (.cons P (.cons Q (.nil _)))
      have hP : P.IsDatalog := by
        intro r hr
        simp only [P, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact ⟨fun α hα => by simp only [fbRule, List.mem_singleton] at hα; subst hα; rfl, rfl⟩
        · exact s.rules_isDatalog r hr
      refine
        { L_out := addRels (addRels s.L_out P.arity) Q.arity
          SP := SP
          relSym := .inr ⟨⟨0, rfl⟩⟩
          isSDatalog := StratifiedProg.isSDatalog_append s.isSDatalog
            ⟨hP, isDatalog_oneRuleStratum _ _, trivial⟩
          realize := fun M inst v => ?_ }
      let instMid := @StratifiedProg.eval _ _ s.SP M inst
      let instP := @addRelsStruct s.L_out _ P.arity M instMid
        (@DatalogProgram.lfp s.L_out P M instMid)
      have hev := StratifiedProg.eval_append s.SP (.cons P (.cons Q (.nil _))) M (inst := inst)
      change @Structure.RelMap (addRels (addRels s.L_out P.arity) Q.arity) M
          (@StratifiedProg.eval _ _ SP M inst) free (.inr ⟨⟨0, rfl⟩⟩) v ↔
        (BFPFormula.bfp body args).Realize v
      rw [show @StratifiedProg.eval _ _ SP M inst =
        @addRelsStruct (addRels s.L_out P.arity) _ Q.arity M instP
          (@DatalogProgram.lfp (addRels s.L_out P.arity) Q M instP) from hev]
      change v ∈ @DatalogProgram.lfp (addRels s.L_out P.arity) Q M instP 0 ↔ _
      rw [@mem_lfp_oneRuleStratum (addRels s.L_out P.arity) _ _ _ _ M instP v]
      simp only [List.mem_singleton, forall_eq, Literal.realize_mk, AtomFormula.realize_rel,
        Term.realize_var, ↓reduceIte, exists_eq_right]
      have _ : @LHom.IsExpansionOn _ _ s.SP.inc M inst instMid :=
        StratifiedProg.eval_inc_isExpansionOn s.SP M
      have _ : @LHom.IsExpansionOn _ _ (addRelsInl s.L_out P.arity) M instMid instP :=
        addRelsInl_isExpansionOn M _
      have hArgs : (fun j : Fin (free + k) =>
          @Term.realize (addRels s.L_out P.arity) M instP _ v
            (Fin.append (fun a : Fin free => .var a)
              (fun j : Fin k =>
                (addRelsInl s.L_out P.arity).onTerm (s.SP.inc.onTerm (args j))) j)) =
          Fin.append v (fun j => (args j).realize v) := by
        funext i
        refine Fin.addCases (fun a => ?_) (fun j => ?_) i
        · simp [Fin.append_left]
        · simp only [Fin.append_right]
          rw [(addRelsInl s.L_out P.arity).realize_onTerm, s.SP.inc.realize_onTerm]
      change (fun j => @Term.realize (addRels s.L_out P.arity) M instP _ v
          (Fin.append (fun a : Fin free => .var a)
            (fun j : Fin k =>
              (addRelsInl s.L_out P.arity).onTerm (s.SP.inc.onTerm (args j))) j)) ∈
          @DatalogProgram.lfp s.L_out P M instMid 0 ↔ _
      rw [hArgs, BFPFormula.realize_bfp]
      have hPlfp : ∀ (w : Fin free → M) (xs : Fin k → M),
          Fin.append w xs ∈ @DatalogProgram.lfp s.L_out P M instMid 0 ↔
            xs ∈ (BFPBody.stepHom body w).lfp := by
        intro w xs
        have hcastLE : ∀ (w' : Fin free → M) (ys : Fin k → M),
            Fin.append w' ys ∘ Fin.castLE hfree = w' := fun w' ys => by
          funext a
          have h : Fin.castLE hfree a = Fin.castAdd k a := Fin.ext rfl
          simp only [Function.comp_apply, h, Fin.append_left]
        constructor
        · intro hmem
          let I₀ : Set (Fin (free + k) → M) :=
            {u | u ∘ Fin.natAdd free ∈ (BFPBody.stepHom body (u ∘ Fin.castLE hfree)).lfp}
          obtain ⟨canon, hc0, hcres, hccl⟩ := s.canon_spec M I₀
          have hpre : @DatalogProgram.step s.L_out P M instMid canon ≤ canon := by
            intro i t ⟨r, hr, u, hbody, hhead⟩
            have hrel_eq : r.head.rel = i := (Sigma.mk.inj hhead).1
            have hval_eq : HEq (fun j => @Term.realize s.L_out M instMid _ u (r.head.args j)) t :=
              (Sigma.mk.inj hhead).2
            subst hrel_eq
            have ht : (fun j => @Term.realize s.L_out M instMid _ u (r.head.args j)) = t :=
              eq_of_heq hval_eq
            rw [← ht]
            simp only [P, List.mem_cons] at hr
            rcases hr with rfl | hr
            · have hresM : (u ∘ Fin.cast s.hres) ∈ canon (Fin.succ s.res) := by
                have h1 := hbody.1
                  ⟨0, Fin.succ s.res, fun j => .var (.inl (Fin.cast s.hres j))⟩
                  (List.mem_singleton.mpr rfl) Fin.elim0
                exact h1
              have hB := (hcres u).mp hresM
              have hset : {ys : Fin k → M | Fin.append (u ∘ Fin.castLE hfree) ys ∈ I₀} =
                  (BFPBody.stepHom body (u ∘ Fin.castLE hfree)).lfp := by
                ext ys
                simp only [Set.mem_ofPred_eq, I₀, hcastLE]
                have hright : Fin.append (u ∘ Fin.castLE hfree) ys ∘ Fin.natAdd free = ys := by
                  funext j; exact Fin.append_right _ _ j
                rw [hright]
              rw [hset] at hB
              have hu_split : u = Fin.append (u ∘ Fin.castLE hfree) (u ∘ Fin.natAdd free) := by
                funext q
                refine Fin.addCases (fun a => ?_) (fun b => ?_) q
                · simp only [Fin.append_left, Function.comp_apply]
                  exact congrArg u (Fin.ext rfl)
                · simp only [Fin.append_right, Function.comp_apply]
              have hstep_mem : u ∘ Fin.natAdd free ∈
                  BFPBody.stepHom body (u ∘ Fin.castLE hfree)
                    (BFPBody.stepHom body (u ∘ Fin.castLE hfree)).lfp := by
                change BFPBody.Realize _ body _
                rwa [← hu_split]
              rw [(BFPBody.stepHom body (u ∘ Fin.castLE hfree)).map_lfp] at hstep_mem
              change u ∈ canon 0
              rw [hc0]
              exact hstep_mem
            · exact hccl r hr u hbody
          have hle := (@DatalogProgram.step s.L_out P M instMid).lfp_le hpre 0 hmem
          rw [hc0] at hle
          have hright : Fin.append w xs ∘ Fin.natAdd free = xs :=
            funext fun j => Fin.append_right w xs j
          have hle' : Fin.append w xs ∘ Fin.natAdd free ∈
              (BFPBody.stepHom body (Fin.append w xs ∘ Fin.castLE hfree)).lfp := hle
          rwa [hcastLE, hright] at hle'
        · intro hmem
          let S : Set (Fin k → M) :=
            {ys | Fin.append w ys ∈ @DatalogProgram.lfp s.L_out P M instMid 0}
          have hPlfp_closed : ∀ r ∈ s.rules, ∀ u : Fin r.width → M,
              @DatalogRule.BodyHolds s.L_out _ _ M instMid r
                (@DatalogProgram.lfp s.L_out P M instMid) u →
              (fun j => @Term.realize s.L_out M instMid _ u (r.head.args j)) ∈
                @DatalogProgram.lfp s.L_out P M instMid r.head.rel := by
            intro r hr u hu
            have hfp := congrFun (@DatalogProgram.step s.L_out P M instMid).map_lfp r.head.rel
            change _ ∈ (@DatalogProgram.step s.L_out P M instMid).lfp r.head.rel
            rw [← hfp]
            exact ⟨r, by simp [P, hr], u, hu, rfl⟩
          have hpre : BFPBody.stepHom body w S ≤ S := by
            intro ys hys
            have hys' : body.Realize S (Fin.append w ys) := hys
            have hB : body.Realize
                {zs | Fin.append ((Fin.append w ys) ∘ Fin.castLE hfree) zs ∈
                  @DatalogProgram.lfp s.L_out P M instMid 0} (Fin.append w ys) := by
              simpa only [S, hcastLE] using hys'
            have hres_mem := s.rules_complete M (@DatalogProgram.lfp s.L_out P M instMid)
              hPlfp_closed (Fin.append w ys) hB
            have hfp := congrFun (@DatalogProgram.step s.L_out P M instMid).map_lfp 0
            change Fin.append w ys ∈ (@DatalogProgram.step s.L_out P M instMid).lfp 0
            rw [← hfp]
            refine ⟨fbRule, by simp [P], Fin.append w ys, ?_, rfl⟩
            refine ⟨fun α hα _ => ?_, fun _ h => by simp [fbRule] at h,
              fun _ h => by simp [fbRule] at h⟩
            simp only [fbRule, List.mem_singleton] at hα
            subst hα
            exact hres_mem
          exact (BFPBody.stepHom body w).lfp_le hpre hmem
      exact hPlfp v (fun j => (args j).realize v)

private noncomputable def compileBody {L : Language.{u, v}} (free : ℕ) :
    {k n : ℕ} → (hfree : free ≤ n) → (b : BFPBody L k n) → BodyAuxSpec.{u, v, w} free hfree b
  | k, n, hfree, .base ψ => by
      let s := compileFormula ψ
      let r0 : DatalogRule s.L_out (addZeroArity (free + k) (fun _ : Fin 1 => n)) :=
        { width := n
          head := ⟨Fin.succ 0, fun j => .var j⟩
          body := []
          lits := [⟨true, .rel s.relSym (fun j => .var j)⟩]
          foGuards := [] }
      refine
        { L_out := s.L_out
          SP := s.SP
          isSDatalog := s.isSDatalog
          auxCount := 1
          auxArity := fun _ => n
          res := 0
          hres := rfl
          rules := [r0]
          rules_isDatalog := fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            exact ⟨fun _ h => by simp [r0] at h, rfl⟩
          canon_spec := fun M inst I₀ => by
            refine ⟨mkZeroInterp I₀ (fun _ => {u | ψ.Realize u}), rfl, fun _ => Iff.rfl, ?_⟩
            intro r hr u hbody
            simp only [List.mem_singleton] at hr; subst hr
            have hl := hbody.2.1 ⟨true, .rel s.relSym (fun j => .var j)⟩ (by simp [r0])
            simp only [Literal.realize_mk, AtomFormula.realize_rel,
              Term.realize_var, ↓reduceIte] at hl
            exact (s.realize M u).mp hl
          rules_complete := fun M inst I hI u hb => by
            have hbody : @DatalogRule.BodyHolds s.L_out _ _ M
                (@StratifiedProg.eval _ _ s.SP M inst) r0 I u :=
              ⟨fun _ h => by simp [r0] at h,
               fun l hl => by
                 simp only [r0, List.mem_singleton] at hl; subst hl
                 simp only [Literal.realize_mk, AtomFormula.realize_rel,
                   Term.realize_var, ↓reduceIte]
                 exact (s.realize M u).mpr hb,
               fun _ h => by simp [r0] at h⟩
            exact hI r0 (by simp) u hbody }
  | k, n, hfree, .recAtom ts => by
      let recArgs : Fin (free + k) → L.Term (Fin n ⊕ Fin 0) :=
        Fin.append (fun a : Fin free => .var (.inl (Fin.castLE hfree a)))
          (fun j : Fin k => (ts j).relabel Sum.inl)
      let r0 : DatalogRule L (addZeroArity (free + k) (fun _ : Fin 1 => n)) :=
        { width := n
          head := ⟨Fin.succ 0, fun j => .var j⟩
          body := [⟨0, 0, recArgs⟩]
          lits := []
          foGuards := [] }
      have hEval : ∀ (M : Type w) [L.Structure M] (u : Fin n → M),
          (fun j => (recArgs j).realize (Sum.elim u Fin.elim0)) =
            Fin.append (u ∘ Fin.castLE hfree) (fun j => (ts j).realize u) := by
        intro M _ u; funext i
        refine Fin.addCases (fun a => ?_) (fun j => ?_) i
        · simp [recArgs, Fin.append_left]
        · simp only [recArgs, Fin.append_right, Term.realize_relabel]
          rfl
      refine
        { L_out := L
          SP := .nil L
          isSDatalog := trivial
          auxCount := 1
          auxArity := fun _ => n
          res := 0
          hres := rfl
          rules := [r0]
          rules_isDatalog := fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            exact ⟨fun α hα => by simp only [r0, List.mem_singleton] at hα; subst hα; rfl, rfl⟩
          canon_spec := fun M _ I₀ => by
            refine ⟨mkZeroInterp I₀
              (fun _ => {u | Fin.append (u ∘ Fin.castLE hfree) (fun j => (ts j).realize u) ∈ I₀}),
              rfl, fun _ => Iff.rfl, ?_⟩
            intro r hr u hbody
            simp only [List.mem_singleton] at hr; subst hr
            have h1 := hbody.1 ⟨0, 0, recArgs⟩ (by simp [r0]) Fin.elim0
            change Fin.append (u ∘ Fin.castLE hfree) (fun j => (ts j).realize u) ∈ I₀
            rw [← hEval M u]
            exact h1
          rules_complete := fun M _ I hI u hb => by
            have hbody : DatalogRule.BodyHolds r0 I u :=
              ⟨fun α hα z => by
                 simp only [r0, List.mem_singleton] at hα; subst hα
                 have hz : z = Fin.elim0 := Subsingleton.elim z Fin.elim0
                 subst hz
                 change (fun j => (recArgs j).realize (Sum.elim u Fin.elim0)) ∈ I 0
                 rw [hEval M u]
                 exact hb,
               fun _ h => by simp [r0] at h,
               fun _ h => by simp [r0] at h⟩
            exact hI r0 (by simp) u hbody }
  | _, _, hfree, .conj b₁ b₂ =>
      combineBodyAux true (compileBody free hfree b₁) (compileBody free hfree b₂)
  | _, _, hfree, .disj b₁ b₂ =>
      combineBodyAux false (compileBody free hfree b₁) (compileBody free hfree b₂)
  | k, n, hfree, .ex b' => by
      let hfree' : free ≤ n + 1 := Nat.le_succ_of_le hfree
      let s := compileBody free hfree' b'
      let auxCount := s.auxCount + 1
      let auxArity : Fin auxCount → ℕ := Fin.snoc s.auxArity n
      let res : Fin auxCount := Fin.last s.auxCount
      have hres : auxArity res = n := Fin.snoc_last (α := fun _ => ℕ) n s.auxArity
      let emb : Fin (s.auxCount + 1) → Fin (auxCount + 1) :=
        Fin.cases (motive := fun _ => Fin (auxCount + 1)) 0
          (fun i => Fin.succ (Fin.castSucc i))
      have hemb : ∀ i, addZeroArity (free + k) auxArity (emb i) =
          addZeroArity (free + k) s.auxArity i := fun i => by
        refine Fin.cases rfl (fun j => ?_) i
        simp only [emb, addZeroArity, Fin.cases_succ, auxArity, Fin.snoc_castSucc]
      have hresAr : addZeroArity (free + k) auxArity (emb (Fin.succ s.res)) = n + 1 := by
        rw [hemb, addZeroArity, Fin.cases_succ, s.hres]
      let exRule : DatalogRule s.L_out (addZeroArity (free + k) auxArity) :=
        { width := n + 1
          head := ⟨Fin.succ res, fun j => .var (Fin.cast hres j).castSucc⟩
          body := [⟨0, emb (Fin.succ s.res), fun j => .var (.inl (Fin.cast hresAr j))⟩]
          lits := []
          foGuards := [] }
      let rules := exRule :: s.rules.map (mapRuleWithIDB (LHom.id s.L_out) emb hemb)
      have hsnoc_castLE : ∀ {M : Type w} (u : Fin n → M) (x : M),
          Fin.snoc u x ∘ Fin.castLE hfree' = u ∘ Fin.castLE hfree := fun u x => by
        funext a
        have h : Fin.castLE hfree' a = (Fin.castLE hfree a).castSucc := Fin.ext rfl
        simp only [Function.comp_apply, h, Fin.snoc_castSucc]
      refine
        { L_out := s.L_out
          SP := s.SP
          isSDatalog := s.isSDatalog
          auxCount := auxCount
          auxArity := auxArity
          res := res
          hres := hres
          rules := rules
          rules_isDatalog := fun r hr => by
            simp only [rules, List.mem_cons] at hr
            rcases hr with rfl | hr
            · exact ⟨fun α hα => by
                simp only [exRule, List.mem_singleton] at hα; subst hα; rfl, rfl⟩
            · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
              exact isDatalogRule_mapRuleWithIDB (LHom.id s.L_out) emb hemb
                (s.rules_isDatalog r' hr')
          canon_spec := fun M inst I₀ => by
            obtain ⟨c, hc0, hcres, hccl⟩ := s.canon_spec M I₀
            have har : ∀ i : Fin s.auxCount, auxArity (Fin.castSucc i) = s.auxArity i := fun i =>
              Fin.snoc_castSucc (α := fun _ => ℕ) n s.auxArity i
            let canonAux : RelInterp auxArity M :=
              Fin.lastCases (motive := fun idx => Set (Fin (auxArity idx) → M))
                {t | ∃ x : M,
                  ((Fin.snoc (t ∘ Fin.cast hres.symm) x) ∘ Fin.cast s.hres) ∈ c (Fin.succ s.res)}
                (fun i => {t | (t ∘ Fin.cast (har i).symm) ∈ c (Fin.succ i)})
            let canon : RelInterp (addZeroArity (free + k) auxArity) M := mkZeroInterp I₀ canonAux
            have hcanon_emb : ∀ (i : Fin (s.auxCount + 1))
                (t : Fin (addZeroArity (free + k) auxArity (emb i)) → M),
                t ∈ canon (emb i) ↔ (t ∘ Fin.cast (hemb i).symm) ∈ c i := fun i => by
              refine Fin.cases (fun t => ?_) (fun j t => ?_) i
              · simp only [emb, Fin.cases_zero, canon, mkZeroInterp_zero, hc0]; rfl
              · simp only [emb, Fin.cases_succ, canon, mkZeroInterp_succ, canonAux,
                  Fin.lastCases_castSucc]; rfl
            refine ⟨canon, rfl, ?_, ?_⟩
            · intro u
              have hu : (u ∘ Fin.cast hres) ∘ Fin.cast hres.symm = u := by funext q; simp
              simp only [canon, mkZeroInterp_succ, canonAux, res, Fin.lastCases_last]
              change (∃ x : M,
                  (Fin.snoc ((u ∘ Fin.cast hres) ∘ Fin.cast hres.symm) x ∘ Fin.cast s.hres) ∈
                    c (Fin.succ s.res)) ↔ _
              rw [hu, BFPBody.realize_ex]
              refine exists_congr fun x => (hcres (Fin.snoc u x)).trans ?_
              rw [hsnoc_castLE]
            · intro r hr u hbody
              simp only [rules, List.mem_cons] at hr
              rcases hr with rfl | hr
              · have h1 := hbody.1
                  ⟨0, emb (Fin.succ s.res), fun j => .var (.inl (Fin.cast hresAr j))⟩
                  (by simp [exRule]) Fin.elim0
                rw [hcanon_emb] at h1
                simp only [exRule, Term.realize_var, canon, mkZeroInterp_succ, canonAux, res,
                  Fin.lastCases_last]
                change ∃ x : M,
                  ((Fin.snoc ((fun j => u (Fin.cast hres j).castSucc) ∘ Fin.cast hres.symm) x) ∘
                    Fin.cast s.hres) ∈ c (Fin.succ s.res)
                refine ⟨u (Fin.last n), ?_⟩
                have hs : (fun j => u (Fin.cast hres j).castSucc) ∘ Fin.cast hres.symm =
                    Fin.init u := funext fun q => by simp [Fin.init]
                have heq : ((Fin.snoc ((fun j => u (Fin.cast hres j).castSucc) ∘
                    Fin.cast hres.symm) (u (Fin.last n))) ∘ Fin.cast s.hres) =
                    (fun j => @Term.realize s.L_out M (@StratifiedProg.eval _ _ s.SP M inst) _
                      (Sum.elim u Fin.elim0) (.var (.inl (Fin.cast hresAr j)))) ∘
                      Fin.cast (hemb (Fin.succ s.res)).symm := by
                  rw [hs, Fin.snoc_init_self]
                  exact funext fun j => congrArg u (Fin.ext rfl)
                rw [heq]
                exact h1
              · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
                have hId : @LHom.IsExpansionOn _ _ (LHom.id s.L_out) M
                    (@StratifiedProg.eval _ _ s.SP M inst)
                    (@StratifiedProg.eval _ _ s.SP M inst) :=
                  @LHom.id_isExpansionOn s.L_out M (@StratifiedProg.eval _ _ s.SP M inst)
                rw [@bodyHolds_mapRuleWithIDB _ _ (LHom.id s.L_out) _ _ _ _ emb hemb M
                  (@StratifiedProg.eval _ _ s.SP M inst) (@StratifiedProg.eval _ _ s.SP M inst)
                  hId c canon hcanon_emb r' u] at hbody
                change _ ∈ canon (emb r'.head.rel)
                rw [hcanon_emb, @headTuple_mapRuleWithIDB _ _ (LHom.id s.L_out) _ _ _ _ emb hemb M
                  (@StratifiedProg.eval _ _ s.SP M inst) (@StratifiedProg.eval _ _ s.SP M inst)
                  hId r' u]
                exact hccl r' hr' u hbody
          rules_complete := fun M inst I hI u hb => by
            obtain ⟨x, hx⟩ := hb
            let I' : RelInterp (addZeroArity (free + k) s.auxArity) M :=
              fun i => {t | (t ∘ Fin.cast (hemb i)) ∈ I (emb i)}
            have hI'_eq : ∀ i (t : Fin (addZeroArity (free + k) auxArity (emb i)) → M),
                t ∈ I (emb i) ↔ (t ∘ Fin.cast (hemb i).symm) ∈ I' i := fun i t => by
              simp only [I', Set.mem_ofPred_eq]
              have ht : (t ∘ Fin.cast (hemb i).symm) ∘ Fin.cast (hemb i) = t := by funext q; simp
              rw [ht]
            have hI'_closed : ∀ r ∈ s.rules, ∀ w : Fin r.width → M,
                @DatalogRule.BodyHolds s.L_out _ _ M (@StratifiedProg.eval _ _ s.SP M inst)
                  r I' w →
                (fun j => @Term.realize s.L_out M (@StratifiedProg.eval _ _ s.SP M inst) _ w
                  (r.head.args j)) ∈ I' r.head.rel := by
              intro r hr w hw
              have hId : @LHom.IsExpansionOn _ _ (LHom.id s.L_out) M
                  (@StratifiedProg.eval _ _ s.SP M inst)
                  (@StratifiedProg.eval _ _ s.SP M inst) :=
                @LHom.id_isExpansionOn s.L_out M (@StratifiedProg.eval _ _ s.SP M inst)
              have hw' :=
                (@bodyHolds_mapRuleWithIDB _ _ (LHom.id s.L_out) _ _ _ _ emb hemb M
                  (@StratifiedProg.eval _ _ s.SP M inst) (@StratifiedProg.eval _ _ s.SP M inst)
                  hId I' I hI'_eq r w).mpr hw
              have hhead : (fun j => @Term.realize s.L_out M
                  (@StratifiedProg.eval _ _ s.SP M inst) _ w
                  ((mapRuleWithIDB (LHom.id s.L_out) emb hemb r).head.args j)) ∈
                  I (emb r.head.rel) :=
                hI (mapRuleWithIDB (LHom.id s.L_out) emb hemb r)
                  (by simp only [rules, List.mem_cons]
                      exact Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))
                  w hw'
              rw [hI'_eq, @headTuple_mapRuleWithIDB _ _ (LHom.id s.L_out) _ _ _ _ emb hemb M
                (@StratifiedProg.eval _ _ s.SP M inst) (@StratifiedProg.eval _ _ s.SP M inst)
                hId r w] at hhead
              exact hhead
            have hI'0 : I' 0 = I 0 := by ext t; change (t ∘ Fin.cast rfl) ∈ I 0 ↔ t ∈ I 0; rfl
            have hmem' := s.rules_complete M I' hI'_closed (Fin.snoc u x)
              (by rwa [hI'0, hsnoc_castLE])
            change ((Fin.snoc u x ∘ Fin.cast s.hres) ∘ Fin.cast (hemb (Fin.succ s.res))) ∈
              I (emb (Fin.succ s.res)) at hmem'
            have hbody : @DatalogRule.BodyHolds s.L_out _ _ M
                (@StratifiedProg.eval _ _ s.SP M inst) exRule I (Fin.snoc u x) :=
              ⟨fun α hα z => by
                 simp only [exRule, List.mem_singleton] at hα; subst hα
                 have heq : (fun j => @Term.realize s.L_out M (@StratifiedProg.eval _ _ s.SP M inst)
                     _ (Sum.elim (Fin.snoc u x) z) (.var (.inl (Fin.cast hresAr j)))) =
                     (Fin.snoc u x ∘ Fin.cast s.hres) ∘ Fin.cast (hemb (Fin.succ s.res)) :=
                   funext fun j => congrArg (Fin.snoc u x) (Fin.ext rfl)
                 rw [heq]; exact hmem',
               fun _ h => by simp [exRule] at h,
               fun _ h => by simp [exRule] at h⟩
            have hres' : (fun j => @Term.realize s.L_out M (@StratifiedProg.eval _ _ s.SP M inst)
                _ (Fin.snoc u x) (exRule.head.args j)) ∈ I (Fin.succ res) :=
              hI exRule (by simp [rules]) (Fin.snoc u x) hbody
            have heq : u ∘ Fin.cast hres =
                fun j => @Term.realize s.L_out M (@StratifiedProg.eval _ _ s.SP M inst)
                  _ (Fin.snoc u x) (exRule.head.args j) := by
              funext j
              simp only [Function.comp_apply, exRule, Term.realize_var, Fin.snoc_castSucc]
            rwa [heq] }
end

/-! ### Part 5: `FO(BFP) ⊆ S-DATALOG` and Full Equivalence `S-DATALOG ≡ FO(BFP)` -/

/-- **Converse half (`FO(BFP) ⊆ S-DATALOG`)**: Every `FO(BFP)` formula is equivalent on **all**
structures to an `S-DATALOG` formula (`revisedhorn.tex:886-888`, used for Corollary 6). -/
theorem foBFP_to_sdatalog {L : Language.{u, v}} {free : ℕ}
    (φ : BFPFormula L free) :
    ∃ F : StratifiedFormula L free, F.IsSDatalog ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M),
        F.Realize a ↔ φ.Realize a := by
  let s := compileFormula.{u, v, w} φ
  let P := oneRuleStratum (fun j : Fin free => .var j)
      [⟨true, .rel s.relSym (fun j => .var j)⟩]
  let F : StratifiedFormula L free :=
    { midLang := s.L_out
      prefixProg := s.SP
      final := ⟨P, 0, rfl⟩ }
  refine ⟨F, ⟨s.isSDatalog, isDatalog_oneRuleStratum _ _⟩, fun M inst a => ?_⟩
  change a ∈ @DatalogProgram.lfp s.L_out P M (@StratifiedProg.eval _ _ s.SP M inst) 0 ↔ φ.Realize a
  rw [@mem_lfp_oneRuleStratum s.L_out _ _ _ _ M (@StratifiedProg.eval _ _ s.SP M inst) a]
  simp only [List.mem_singleton, forall_eq, Literal.realize_mk, AtomFormula.realize_rel,
    Term.realize_var, ↓reduceIte, exists_eq_right]
  exact s.realize M a

/-- **Equivalence `S-DATALOG ≡ FO(BFP)`** (`revisedhorn.tex:886-888`, Kolaitis 1991, used in
Corollary 6): On **all** structures, stratified Datalog and bounded fixed-point logic have the
exact same expressive power. -/
theorem sdatalog_equiv_foBFP {L : Language.{u, v}} {free : ℕ} :
    (∀ F : StratifiedFormula L free, F.IsSDatalog →
      ∃ φ : BFPFormula L free,
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), φ.Realize a ↔ F.Realize a) ∧
    (∀ φ : BFPFormula L free,
      ∃ F : StratifiedFormula L free, F.IsSDatalog ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), F.Realize a ↔ φ.Realize a) :=
  ⟨fun F hF => sdatalog_to_foBFP F hF, fun φ => foBFP_to_sdatalog φ⟩

end BFPToSDatalog

end Papers.arxiv_2209_04837
