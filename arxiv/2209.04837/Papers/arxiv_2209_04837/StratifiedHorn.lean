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

public import Papers.arxiv_2209_04837.Expressiveness
public import Papers.arxiv_2209_04837.BFPToSDatalog
public import Papers.arxiv_2209_04837.FixedPointCollapse
import Mathlib.Tactic.FinCases

/-!
# Stratified Horn Hierarchy `SO-HORN_∞`, Corollary 6, and Main Theorem 3

This module formalizes Definition 6, Proposition 5, Corollary 6, and Theorem 3 of Section 4 of
Feng and Zhao (`arXiv:2209.04837`):

* **Definition 6 (`def:SO-HORN_s`)**: The inductive hierarchy `SO-HORN_s` (`s ≥ 1`, represented by
  `level : ℕ` for `s = level + 1`), along with `SO-HORN_∞`, `SO-HORN*_∞`, and `SO-HORN^r_∞`.
* **Proposition 5**: `SO-HORN_∞ ≡ S-DATALOG`, `SO-HORN*_∞ ≡ S-DATALOG*`, and
  `SO-HORN^r_∞ ≡ S-DATALOG^r` on all structures over any relational-and-constant vocabulary.
* **Corollary 6**: `SO-HORN_∞ ≡ SO-HORN*_∞ ≡ FO(BFP)` on all structures over any
  relational-and-constant vocabulary.
* **Theorem 3**: On all finite structures over any relational-and-constant vocabulary,
  `SO-HORN ⊂ SO-HORN* ⊂ SO-HORN^r` and `SO-HORN^r ≡ SO-HORN^{*r} ≡ SO-HORN^r_∞ ≡ FO(LFP)`.
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure Cslib.Logic.FO

universe u v w

/-! ### Definition 6: Stratified Second-Order Horn Logic `SO-HORN_s` -/

mutual

  /-- A stratified second-order Horn formula of level `level + 1` (`SO-HORN_{level + 1}`,
  Definition 6). Level `0` corresponds to `SO-HORN_1 = SO-HORN`. -/
  inductive SOHornStratFormula (L : Language.{u, v}) : ℕ → ℕ → Type (max u v)
    | mk {level free numRel : ℕ} (arity : Fin numRel → ℕ) (quant : Fin numRel → SOQuantifier)
        (clauses : StratClauseList L level arity free) :
        SOHornStratFormula L level free

  /-- A list of stratified Horn clauses. -/
  inductive StratClauseList (L : Language.{u, v}) :
      ℕ → {numRel : ℕ} → (Fin numRel → ℕ) → ℕ → Type (max u v)
    | nil {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ} :
        StratClauseList L level arity free
    | cons {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ}
        (head : StratHornClause L level arity free)
        (tail : StratClauseList L level arity free) :
        StratClauseList L level arity free

  /-- A stratified Horn clause at level `level + 1`, allowing sub-level formulas and their
  negations as additional body guards. -/
  inductive StratHornClause (L : Language.{u, v}) :
      ℕ → {numRel : ℕ} → (Fin numRel → ℕ) → ℕ → Type (max u v)
    | mk {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ} (width : ℕ)
        (body : List (RevisedAtom L arity (Fin free ⊕ Fin width)))
        (lits : List (Literal L (Fin free ⊕ Fin width)))
        (foGuards : List (L.Formula (Fin free ⊕ Fin width)))
        (stratGuards : StratGuardList L level free width)
        (head : Option (RelAtom L arity (Fin free ⊕ Fin width))) :
        StratHornClause L level arity free

  /-- A list of stratified lower-level guards. -/
  inductive StratGuardList (L : Language.{u, v}) : ℕ → ℕ → ℕ → Type (max u v)
    | nil {level vars₁ vars₂ : ℕ} : StratGuardList L level vars₁ vars₂
    | cons {level vars₁ vars₂ : ℕ} (head : StratGuard L level vars₁ vars₂)
        (tail : StratGuardList L level vars₁ vars₂) :
        StratGuardList L level vars₁ vars₂

  /-- A positive or negative guard calling a lower-level `SO-HORN_l` (`l < level + 1`)
  formula. -/
  inductive StratGuard (L : Language.{u, v}) : ℕ → ℕ → ℕ → Type (max u v)
    | mk {level vars₁ vars₂ : ℕ} (neg : Bool) (subLevel : Fin level) (ar : ℕ)
        (sub : SOHornStratFormula L subLevel.val ar)
        (args : Fin ar → L.Term (Fin vars₁ ⊕ Fin vars₂)) :
        StratGuard L level vars₁ vars₂

end

section StratSemantics

variable {L : Language.{u, v}}

mutual

  /-- Semantics of a stratified second-order Horn formula `Φ` in `M` at tuple `a`. -/
  @[expose]
  def SOHornStratFormula.Realize {M : Type w} [L.Structure M] :
      {level free : ℕ} → SOHornStratFormula L level free → (Fin free → M) → Prop
    | _, _, .mk ar quant clauses, a =>
        evalPrefix quant ar fun R => StratHornClause.ListHolds clauses R a

  /-- Conjunction semantics of a list of stratified Horn clauses. -/
  @[expose]
  def StratHornClause.ListHolds {M : Type w} [L.Structure M] {level numRel : ℕ}
      {arity : Fin numRel → ℕ} {free : ℕ} :
      StratClauseList L level arity free → RelInterp arity M → (Fin free → M) → Prop
    | .nil, _, _ => True
    | .cons C cs, R, a => StratHornClause.Holds C R a ∧ StratHornClause.ListHolds cs R a

  /-- Semantics of a single stratified Horn clause. -/
  @[expose]
  def StratHornClause.Holds {M : Type w} [L.Structure M] {level numRel : ℕ}
      {arity : Fin numRel → ℕ} {free : ℕ} :
      StratHornClause L level arity free → RelInterp arity M → (Fin free → M) → Prop
    | .mk width body lits foGuards stratGuards head, R, a =>
        ∀ x : Fin width → M,
          (∀ α ∈ body, α.Holds R (Sum.elim a x)) →
          (∀ l ∈ lits, l.Realize (Sum.elim a x)) →
          (∀ φ ∈ foGuards, φ.Realize (Sum.elim a x)) →
          StratGuard.ListHolds stratGuards (Sum.elim a x) →
          head.elim False fun h => h.Holds R (Sum.elim a x)

  /-- Conjunction semantics of a list of stratified guards. -/
  @[expose]
  def StratGuard.ListHolds {M : Type w} [L.Structure M] {level : ℕ} {vars₁ vars₂ : ℕ} :
      StratGuardList L level vars₁ vars₂ → (Fin vars₁ ⊕ Fin vars₂ → M) → Prop
    | .nil, _ => True
    | .cons g gs, v => StratGuard.Holds g v ∧ StratGuard.ListHolds gs v

  /-- Semantics of a positive or negative lower-level `SO-HORN` guard. -/
  @[expose]
  def StratGuard.Holds {M : Type w} [L.Structure M] {level : ℕ} {vars₁ vars₂ : ℕ} :
      StratGuard L level vars₁ vars₂ → (Fin vars₁ ⊕ Fin vars₂ → M) → Prop
    | .mk neg _ _ sub args, v =>
        let tup := fun j => (args j).realize v
        if neg then ¬ SOHornStratFormula.Realize sub tup else SOHornStratFormula.Realize sub tup

end

mutual

  /-- Every clause in `Φ` (and recursively every sub-guard) belongs to `SO-HORN*_∞`
  (atomic IDB bodies; base FO guards allowed). -/
  @[expose]
  def SOHornStratFormula.IsStratHornStar :
      {level free : ℕ} → SOHornStratFormula L level free → Prop
    | _, _, .mk _ _ clauses => StratHornClause.ListIsStratHornStar clauses

  /-- Clause list predicate for `SO-HORN*_∞`. -/
  @[expose]
  def StratHornClause.ListIsStratHornStar {level numRel : ℕ} {arity : Fin numRel → ℕ}
      {free : ℕ} : StratClauseList L level arity free → Prop
    | .nil => True
    | .cons C cs => StratHornClause.IsStratHornStar C ∧ StratHornClause.ListIsStratHornStar cs

  /-- Clause predicate for `SO-HORN*_∞`. -/
  @[expose]
  def StratHornClause.IsStratHornStar {level numRel : ℕ} {arity : Fin numRel → ℕ}
      {free : ℕ} : StratHornClause L level arity free → Prop
    | .mk _ body _ _ stratGuards _ =>
        (∀ α ∈ body, α.IsAtomic) ∧ StratGuard.ListIsStratHornStar stratGuards

  /-- Guard list predicate for `SO-HORN*_∞`. -/
  @[expose]
  def StratGuard.ListIsStratHornStar {level : ℕ} {vars₁ vars₂ : ℕ} :
      StratGuardList L level vars₁ vars₂ → Prop
    | .nil => True
    | .cons g gs => StratGuard.IsStratHornStar g ∧ StratGuard.ListIsStratHornStar gs

  /-- Guard predicate for `SO-HORN*_∞`. -/
  @[expose]
  def StratGuard.IsStratHornStar {level : ℕ} {vars₁ vars₂ : ℕ} :
      StratGuard L level vars₁ vars₂ → Prop
    | .mk _ _ _ sub _ => SOHornStratFormula.IsStratHornStar sub

end

mutual

  /-- Every clause in `Φ` (and recursively every sub-guard) belongs to `SO-HORN^r_∞`
  (no arbitrary FO guards; revised universal body atoms allowed). -/
  @[expose]
  def SOHornStratFormula.IsStratHornR :
      {level free : ℕ} → SOHornStratFormula L level free → Prop
    | _, _, .mk _ _ clauses => StratHornClause.ListIsStratHornR clauses

  /-- Clause list predicate for `SO-HORN^r_∞`. -/
  @[expose]
  def StratHornClause.ListIsStratHornR {level numRel : ℕ} {arity : Fin numRel → ℕ}
      {free : ℕ} : StratClauseList L level arity free → Prop
    | .nil => True
    | .cons C cs => StratHornClause.IsStratHornR C ∧ StratHornClause.ListIsStratHornR cs

  /-- Clause predicate for `SO-HORN^r_∞`. -/
  @[expose]
  def StratHornClause.IsStratHornR {level numRel : ℕ} {arity : Fin numRel → ℕ}
      {free : ℕ} : StratHornClause L level arity free → Prop
    | .mk _ _ _ foGuards stratGuards _ =>
        foGuards = [] ∧ StratGuard.ListIsStratHornR stratGuards

  /-- Guard list predicate for `SO-HORN^r_∞`. -/
  @[expose]
  def StratGuard.ListIsStratHornR {level : ℕ} {vars₁ vars₂ : ℕ} :
      StratGuardList L level vars₁ vars₂ → Prop
    | .nil => True
    | .cons g gs => StratGuard.IsStratHornR g ∧ StratGuard.ListIsStratHornR gs

  /-- Guard predicate for `SO-HORN^r_∞`. -/
  @[expose]
  def StratGuard.IsStratHornR {level : ℕ} {vars₁ vars₂ : ℕ} :
      StratGuard L level vars₁ vars₂ → Prop
    | .mk _ _ _ sub _ => SOHornStratFormula.IsStratHornR sub

end

/-- Stratified `SO-HORN_∞` (both atomic bodies and literal-only FO guards at every level). -/
@[expose]
def SOHornStratFormula.IsStratHorn {level free : ℕ} (Φ : SOHornStratFormula L level free) : Prop :=
  Φ.IsStratHornStar ∧ Φ.IsStratHornR

/-- Embed a single-level `SOHornFormula` into level-1 `SOHornStratFormula L 0`. -/
@[expose]
def StratClauseList.ofHornClauses {numRel free : ℕ} {arity : Fin numRel → ℕ} :
    List (HornClause L arity free) → StratClauseList L 0 arity free
  | [] => .nil
  | C :: cs =>
      .cons (.mk C.width C.body C.lits C.foGuards .nil C.head) (StratClauseList.ofHornClauses cs)

/-- Embed a non-stratified `SOHornFormula` into stratum level `0` of `SOHornStratFormula`. -/
@[expose]
def SOHornStratFormula.ofSOHorn {free : ℕ} (Φ : SOHornFormula L free) :
    SOHornStratFormula L 0 free :=
  .mk Φ.arity Φ.quant (StratClauseList.ofHornClauses Φ.clauses)

theorem SOHornStratFormula.realize_ofSOHorn {free : ℕ} (Φ : SOHornFormula L free)
    {M : Type w} [L.Structure M] (a : Fin free → M) :
    (SOHornStratFormula.ofSOHorn Φ).Realize a ↔ Φ.Realize a := by
  dsimp only [SOHornStratFormula.ofSOHorn, SOHornStratFormula.Realize]
  rw [SOHornFormula.realize_def]
  refine evalPrefix_congr fun R => ?_
  induction Φ.clauses with
  | nil =>
    simp [StratClauseList.ofHornClauses, StratHornClause.ListHolds]
  | cons C cs ih =>
    simp only [StratClauseList.ofHornClauses, StratHornClause.ListHolds, List.mem_cons,
      forall_eq_or_imp]
    refine and_congr ?_ ih
    constructor
    · intro h x hB hL hF
      exact h x hB hL hF trivial
    · intro h x hB hL hF _
      exact h x hB hL hF

theorem SOHornStratFormula.isStratHornStar_ofSOHorn {free : ℕ} {Φ : SOHornFormula L free}
    (h : Φ.IsHornStar) : (SOHornStratFormula.ofSOHorn Φ).IsStratHornStar := by
  dsimp only [SOHornStratFormula.ofSOHorn, SOHornStratFormula.IsStratHornStar]
  have hmem : ∀ C ∈ Φ.clauses, C.IsAtomicBody := h
  revert hmem
  induction Φ.clauses with
  | nil => intro _; trivial
  | cons C cs ih =>
    intro hmem
    simp only [StratClauseList.ofHornClauses, StratHornClause.ListIsStratHornStar,
      StratHornClause.IsStratHornStar, StratGuard.ListIsStratHornStar]
    exact ⟨⟨hmem C List.mem_cons_self, trivial⟩,
      ih (fun C' hC' => hmem C' (List.mem_cons_of_mem C hC'))⟩

theorem SOHornStratFormula.isStratHornR_ofSOHorn {free : ℕ} {Φ : SOHornFormula L free}
    (h : Φ.IsHornR) : (SOHornStratFormula.ofSOHorn Φ).IsStratHornR := by
  dsimp only [SOHornStratFormula.ofSOHorn, SOHornStratFormula.IsStratHornR]
  have hmem : ∀ C ∈ Φ.clauses, C.HasOnlyLiteralGuards := h
  revert hmem
  induction Φ.clauses with
  | nil => intro _; trivial
  | cons C cs ih =>
    intro hmem
    simp only [StratClauseList.ofHornClauses, StratHornClause.ListIsStratHornR,
      StratHornClause.IsStratHornR, StratGuard.ListIsStratHornR]
    exact ⟨⟨hmem C List.mem_cons_self, trivial⟩,
      ih (fun C' hC' => hmem C' (List.mem_cons_of_mem C hC'))⟩

theorem SOHornStratFormula.isStratHorn_ofSOHorn {free : ℕ} {Φ : SOHornFormula L free}
    (h : Φ.IsHorn) : (SOHornStratFormula.ofSOHorn Φ).IsStratHorn :=
  ⟨SOHornStratFormula.isStratHornStar_ofSOHorn h.isHornStar,
   SOHornStratFormula.isStratHornR_ofSOHorn h.isHornR⟩



end StratSemantics

/-! ### Proposition 5: `SO-HORN_∞` ↔ `S-DATALOG` Family -/

section Prop5

private lemma isRelOrConst_stratifiedOut {L L_out : Language.{u, v}} [IsRelOrConst L] :
    StratifiedProg L L_out → IsRelOrConst L_out
  | .nil _ => inferInstance
  | .cons _ rest => isRelOrConst_stratifiedOut rest

private lemma isSDatalogStar_append {L₁ L₂ L₃ : Language.{u, v}} :
    {SP₁ : StratifiedProg L₁ L₂} → {SP₂ : StratifiedProg L₂ L₃} →
    SP₁.IsSDatalogStar → SP₂.IsSDatalogStar → (SP₁.append SP₂).IsSDatalogStar
  | .nil _, _, _, h₂ => h₂
  | .cons _ _, _, h₁, h₂ => ⟨h₁.1, isSDatalogStar_append h₁.2 h₂⟩

private lemma isSDatalogStar_map {L₁ L₂ L_out : Language.{u, v}} (f : L₁ →ᴸ L₂) :
    {SP : StratifiedProg L₁ L_out} → SP.IsSDatalogStar → (SP.map f).IsSDatalogStar
  | .nil _, _ => trivial
  | .cons _ _, h => ⟨isDatalogStar_mapDatalogProgram f h.1, isSDatalogStar_map _ h.2⟩

private lemma isRelOrConst_targetLang {L₁ L₂ L_out : Language.{u, v}} [IsRelOrConst L₂] :
    (SP : StratifiedProg L₁ L_out) → IsRelOrConst (SP.targetLang L₂)
  | .nil _ => by dsimp only [StratifiedProg.targetLang]; infer_instance
  | .cons _ rest => isRelOrConst_targetLang rest

private def mapStratifiedFormula {L₁ L₂ : Language.{u, v}} {free : ℕ} (f : L₁ →ᴸ L₂)
    (F : StratifiedFormula L₁ free) : StratifiedFormula L₂ free where
  midLang := F.prefixProg.targetLang L₂
  prefixProg := F.prefixProg.map f
  final :=
    ⟨mapDatalogProgram (F.prefixProg.mapHom f) F.final.prog,
      F.final.target, F.final.arity_target⟩

private lemma isSDatalog_mapStratifiedFormula {L₁ L₂ : Language.{u, v}} {free : ℕ}
    (f : L₁ →ᴸ L₂) {F : StratifiedFormula L₁ free} (h : F.IsSDatalog) :
    (mapStratifiedFormula f F).IsSDatalog :=
  ⟨StratifiedProg.isSDatalog_map f h.1,
   isDatalog_mapDatalogProgram _ h.2⟩

private lemma isSDatalogStar_mapStratifiedFormula {L₁ L₂ : Language.{u, v}} {free : ℕ}
    (f : L₁ →ᴸ L₂) {F : StratifiedFormula L₁ free} (h : F.IsSDatalogStar) :
    (mapStratifiedFormula f F).IsSDatalogStar :=
  ⟨isSDatalogStar_map f h.1,
   isDatalogStar_mapDatalogProgram _ h.2⟩

private lemma isSDatalogR_mapStratifiedFormula {L₁ L₂ : Language.{u, v}} {free : ℕ}
    (f : L₁ →ᴸ L₂) {F : StratifiedFormula L₁ free} (h : F.IsSDatalogR) :
    (mapStratifiedFormula f F).IsSDatalogR :=
  ⟨StratifiedProg.isSDatalogR_map f h.1,
   isDatalogR_mapDatalogProgram _ h.2⟩

private lemma realize_mapStratifiedFormula {L₁ L₂ : Language.{u, v}} {free : ℕ}
    (f : L₁ →ᴸ L₂) (F : StratifiedFormula L₁ free)
    (M : Type w) [inst₁ : L₁.Structure M] [inst₂ : Language.Structure L₂ M] [f.IsExpansionOn M]
    (a : Fin free → M) :
    @StratifiedFormula.Realize L₂ free M inst₂ (mapStratifiedFormula f F) a ↔
      @StratifiedFormula.Realize L₁ free M inst₁ F a := by
  have hExp := @StratifiedProg.eval_map_isExpansionOn _ _ _ f F.prefixProg M inst₁ inst₂ _
  have hlfp := @lfp_mapDatalogProgram _ _ (F.prefixProg.mapHom f) F.final.prog M
    (@StratifiedProg.eval _ _ F.prefixProg M inst₁)
    (@StratifiedProg.eval _ _ (F.prefixProg.map f) M inst₂) hExp
  dsimp only [mapStratifiedFormula]
  rw [StratifiedFormula.realize_def, StratifiedFormula.realize_def,
    @DatalogFormula.realize_def _ _ M (@StratifiedProg.eval _ _ (F.prefixProg.map f) M inst₂),
    @DatalogFormula.realize_def _ _ M (@StratifiedProg.eval _ _ F.prefixProg M inst₁), hlfp]

private lemma append_stratFormula_as_rel {L : Language.{u, v}} {ar : ℕ}
    (F : StratifiedFormula L ar) :
    ∃ (L_out : Language.{u, v}) (SP : StratifiedProg L L_out) (sym : L_out.Relations ar),
      (F.IsSDatalog → SP.IsSDatalog) ∧
      (F.IsSDatalogStar → SP.IsSDatalogStar) ∧
      (F.IsSDatalogR → SP.IsSDatalogR) ∧
      ∀ (M : Type w) [inst : L.Structure M] (a : Fin ar → M),
        @RelMap L_out M (@StratifiedProg.eval _ _ SP M inst) ar sym a ↔
          @StratifiedFormula.Realize L ar M inst F a := by
  let L_out := addRels F.midLang F.final.prog.arity
  let SP : StratifiedProg L L_out :=
    F.prefixProg.append (.cons F.final.prog (.nil L_out))
  let sym : L_out.Relations ar := .inr ⟨⟨F.final.target, F.final.arity_target⟩⟩
  refine ⟨L_out, SP, sym, ?_, ?_, ?_, ?_⟩
  · intro hF
    exact StratifiedProg.isSDatalog_append hF.1 ⟨hF.2, trivial⟩
  · intro hF
    exact isSDatalogStar_append hF.1 ⟨hF.2, trivial⟩
  · intro hF
    exact StratifiedProg.isSDatalogR_append hF.1 ⟨hF.2, trivial⟩
  · intro M inst a
    rw [StratifiedFormula.realize_def,
      @DatalogFormula.realize_def _ _ M (@StratifiedProg.eval _ _ F.prefixProg M inst),
      StratifiedProg.eval_append]
    rfl

private abbrev negateDatalogProg {L : Language.{u, v}} {free : ℕ} (D : DatalogFormula L free) :
    DatalogProgram (addRels L D.prog.arity) where
  numIDB := 1
  arity := fun _ => free
  rules :=
    [{ width := free
       head := ⟨0, fun j => .var j⟩
       body := []
       lits :=
         [⟨false, .rel (.inr ⟨⟨D.target, D.arity_target⟩⟩) (fun j => .var j)⟩]
       foGuards := [] }]

private lemma negateDatalogProg_isDatalog {L : Language.{u, v}} {free : ℕ}
    (D : DatalogFormula L free) : (negateDatalogProg D).IsDatalog := by
  intro r hr
  rw [List.mem_singleton] at hr
  subst hr
  refine ⟨fun α hα => ?_, rfl⟩
  simp at hα

private lemma negateDatalogProg_isDatalogStar {L : Language.{u, v}} {free : ℕ}
    (D : DatalogFormula L free) : (negateDatalogProg D).IsDatalogStar :=
  fun r hr => (negateDatalogProg_isDatalog D r hr).1

private lemma negateDatalogProg_isDatalogR {L : Language.{u, v}} {free : ℕ}
    (D : DatalogFormula L free) : (negateDatalogProg D).IsDatalogR :=
  fun r hr => (negateDatalogProg_isDatalog D r hr).2

private lemma mem_lfp_negateDatalogProg {L : Language.{u, v}} {free : ℕ}
    (D : DatalogFormula L free) (M : Type w) [inst : L.Structure M] (a : Fin free → M) :
    a ∈ @DatalogProgram.lfp (addRels L D.prog.arity) (negateDatalogProg D) M
        (@addRelsStruct L D.prog.numIDB D.prog.arity M inst (D.prog.lfp M)) 0 ↔
      ¬ D.Realize (M := M) a := by
  let inst' : (addRels L D.prog.arity).Structure M :=
    @addRelsStruct L D.prog.numIDB D.prog.arity M inst (D.prog.lfp M)
  let P := negateDatalogProg D
  change a ∈ @DatalogProgram.lfp _ P M inst' 0 ↔ ¬ D.Realize (M := M) a
  constructor
  · intro ha
    let R : RelInterp P.arity M := fun _ => {b | ¬ D.Realize (M := M) b}
    have hPre : @DatalogProgram.step _ P M inst' R ≤ R := by
      intro i t ht
      rw [@DatalogProgram.mem_step_iff _ P M inst' R i t] at ht
      obtain ⟨r, hr, v, hbody, hhead⟩ := ht
      rw [List.mem_singleton] at hr
      subst hr
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hv_eq : v = t := by
        have ht' := eq_of_heq (Sigma.ext_iff.mp hhead).2
        dsimp only [P, negateDatalogProg] at ht'
        exact ht'
      subst hv_eq
      have hlit := hbody.2.1 _ List.mem_cons_self
      simp only [Literal.realize_mk] at hlit
      exact hlit
    exact (@DatalogProgram.step _ P M inst').lfp_le hPre 0 ha
  · intro hnot
    rw [DatalogProgram.lfp_def, ← (@DatalogProgram.step _ P M inst').map_lfp,
      @DatalogProgram.mem_step_iff _ P M inst']
    let r₀ : DatalogRule (addRels L D.prog.arity) P.arity :=
      { width := free
        head := ⟨0, fun j => .var j⟩
        body := []
        lits :=
          [⟨false, .rel (.inr ⟨⟨D.target, D.arity_target⟩⟩) (fun j => .var j)⟩]
        foGuards := [] }
    refine ⟨r₀, List.mem_cons_self, a, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro α hα; simp [r₀] at hα
    · intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      simp only [Literal.realize_mk]
      exact hnot
    · intro φ hφ; simp [r₀] at hφ
    · exact Sigma.ext rfl (heq_of_eq rfl)

private def mapLitHom {L₁ L₂ : Language.{u, v}} {α : Type} (f : L₁ →ᴸ L₂)
    (l : Literal L₁ α) : Literal L₂ α :=
  ⟨l.pos, match l.atom with
    | .equal t₁ t₂ => .equal (f.onTerm t₁) (f.onTerm t₂)
    | .rel r args => .rel (f.onRelation r) (fun j => f.onTerm (args j))⟩

private lemma realize_mapLitHom {L₁ L₂ : Language.{u, v}} {α : Type} (f : L₁ →ᴸ L₂)
    (l : Literal L₁ α) {M : Type w} [L₁.Structure M] [Language.Structure L₂ M] [f.IsExpansionOn M]
    (v : α → M) :
    (mapLitHom f l).Realize v ↔ l.Realize v := by
  cases l with
  | mk pos atom =>
    cases atom with
    | equal t₁ t₂ =>
      cases pos <;>
        simp [mapLitHom, Literal.realize_mk, AtomFormula.realize_equal, LHom.realize_onTerm]
    | rel r args =>
      cases pos <;> simp [mapLitHom, Literal.realize_mk, AtomFormula.realize_rel]

private abbrev mapHornClauseHom {L₁ L₂ : Language.{u, v}} {V : Type} {arity : V → ℕ} {free : ℕ}
    (f : L₁ →ᴸ L₂) (C : HornClause L₁ arity free) : HornClause L₂ arity free where
  width := C.width
  body := C.body.map fun α => ⟨α.bound, α.rel, fun j => f.onTerm (α.args j)⟩
  lits := C.lits.map (mapLitHom f)
  foGuards := C.foGuards.map f.onFormula
  head := C.head.map fun h => ⟨h.rel, fun j => f.onTerm (h.args j)⟩

private lemma isAtomicBody_mapHornClauseHom {L₁ L₂ : Language.{u, v}} {V : Type}
    {arity : V → ℕ} {free : ℕ} (f : L₁ →ᴸ L₂) {C : HornClause L₁ arity free}
    (h : C.IsAtomicBody) : (mapHornClauseHom f C).IsAtomicBody := by
  intro α' hα'
  obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
  exact h α hα

private lemma hasOnlyLit_mapHornClauseHom {L₁ L₂ : Language.{u, v}} {V : Type}
    {arity : V → ℕ} {free : ℕ} (f : L₁ →ᴸ L₂) {C : HornClause L₁ arity free}
    (h : C.HasOnlyLiteralGuards) : (mapHornClauseHom f C).HasOnlyLiteralGuards := by
  change C.foGuards.map f.onFormula = []
  rw [h]; rfl

private lemma holds_mapHornClauseHom {L₁ L₂ : Language.{u, v}} {V : Type}
    {arity : V → ℕ} {free : ℕ} (f : L₁ →ᴸ L₂) (C : HornClause L₁ arity free)
    {M : Type w} [L₁.Structure M] [Language.Structure L₂ M] [f.IsExpansionOn M]
    (R : RelInterp arity M) (a : Fin free → M) :
    (mapHornClauseHom f C).Holds R a ↔ C.Holds R a := by
  constructor
  · intro h x hB hL hF
    have hRes := h x
      (fun α' hα' u => by
        obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
        have h1 := hB α hα u
        rw [show (fun j => (f.onTerm (α.args j)).realize (Sum.elim (Sum.elim a x) u)) =
            fun j => (α.args j).realize (Sum.elim (Sum.elim a x) u) from
            funext fun j => LHom.realize_onTerm f _ _]
        exact h1)
      (fun l' hl' => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
        exact (realize_mapLitHom f l _).2 (hL l hl))
      (fun φ' hφ' => by
        obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
        simpa [LHom.realize_onFormula] using hF φ hφ)
    cases hH : C.head with
    | none =>
      simp only [mapHornClauseHom, hH, Option.map_none, Option.elim_none] at hRes ⊢
    | some hd =>
      simp only [mapHornClauseHom, hH, Option.map_some, Option.elim_some] at hRes ⊢
      rw [RelAtom.holds_def] at hRes ⊢
      rw [show (fun j => (f.onTerm (hd.args j)).realize (Sum.elim a x)) =
          fun j => (hd.args j).realize (Sum.elim a x) from
          funext fun j => LHom.realize_onTerm f _ _] at hRes
      exact hRes
  · intro h x hB hL hF
    have hRes := h x
      (fun α hα u => by
        have h1 := hB _ (List.mem_map.mpr ⟨α, hα, rfl⟩) u
        rw [show (fun j => (f.onTerm (α.args j)).realize (Sum.elim (Sum.elim a x) u)) =
            fun j => (α.args j).realize (Sum.elim (Sum.elim a x) u) from
            funext fun j => LHom.realize_onTerm f _ _] at h1
        exact h1)
      (fun l hl => (realize_mapLitHom f l _).1 (hL _ (List.mem_map.mpr ⟨l, hl, rfl⟩)))
      (fun φ hφ => by
        have h1 := hF _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩)
        simpa [LHom.realize_onFormula] using h1)
    cases hH : C.head with
    | none =>
      simp only [hH, Option.elim_none] at hRes ⊢
    | some hd =>
      simp only [mapHornClauseHom, hH, Option.map_some, Option.elim_some] at hRes ⊢
      rw [RelAtom.holds_def] at hRes ⊢
      rw [show (fun j => (f.onTerm (hd.args j)).realize (Sum.elim a x)) =
          fun j => (hd.args j).realize (Sum.elim a x) from
          funext fun j => LHom.realize_onTerm f _ _]
      exact hRes

private lemma stratGuards_to_lits {level : ℕ}
    (ih : ∀ l < level, ∀ {L' : Language.{u, v}} [IsRelOrConst L'] {free' : ℕ}
      (ψ : SOHornStratFormula L' l free'),
      ∃ F : StratifiedFormula L' free',
        (ψ.IsStratHorn → F.IsSDatalog) ∧
        (ψ.IsStratHornStar → F.IsSDatalogStar) ∧
        (ψ.IsStratHornR → F.IsSDatalogR) ∧
        ∀ (M : Type w) [L'.Structure M] (a : Fin free' → M), F.Realize a ↔ ψ.Realize a)
    {L : Language.{u, v}} [IsRelOrConst L] {vars₁ vars₂ : ℕ} :
    (gs : StratGuardList L level vars₁ vars₂) →
    ∃ (L_out : Language.{u, v}) (SP : StratifiedProg L L_out)
      (lits : List (Literal L_out (Fin vars₁ ⊕ Fin vars₂))),
      (StratGuard.ListIsStratHornStar gs ∧ StratGuard.ListIsStratHornR gs → SP.IsSDatalog) ∧
      (StratGuard.ListIsStratHornStar gs → SP.IsSDatalogStar) ∧
      (StratGuard.ListIsStratHornR gs → SP.IsSDatalogR) ∧
      ∀ (M : Type w) [L.Structure M] (v : Fin vars₁ ⊕ Fin vars₂ → M),
        (∀ l ∈ lits, @Literal.Realize L_out (Fin vars₁ ⊕ Fin vars₂) M (SP.eval M) l v) ↔
          StratGuard.ListHolds gs v
  | .nil => by
    refine ⟨L, .nil L, [], fun _ => trivial, fun _ => trivial, fun _ => trivial, ?_⟩
    intro M inst v
    simp [StratGuard.ListHolds]
  | .cons (.mk neg subLevel ar sub args) gs => by
    obtain ⟨L₁, SP₁, lits₁, h₁D, h₁S, h₁R, h₁Real⟩ := stratGuards_to_lits ih gs
    have : IsRelOrConst L₁ := isRelOrConst_stratifiedOut SP₁
    obtain ⟨F, hFD, hFS, hFR, hFReal⟩ := ih subLevel.val subLevel.isLt sub
    let F₁ : StratifiedFormula L₁ ar := mapStratifiedFormula SP₁.inc F
    obtain ⟨L₂, SP₂, sym, h₂D, h₂S, h₂R, h₂Real⟩ := append_stratFormula_as_rel F₁
    let SP := SP₁.append SP₂
    let gLit : Literal L₂ (Fin vars₁ ⊕ Fin vars₂) :=
      ⟨!neg, .rel sym (fun j => SP₂.inc.onTerm (SP₁.inc.onTerm (args j)))⟩
    let lits := gLit :: lits₁.map (mapLitHom SP₂.inc)
    refine ⟨L₂, SP, lits, ?_, ?_, ?_, ?_⟩
    · rintro ⟨hS, hR⟩
      exact StratifiedProg.isSDatalog_append (h₁D ⟨hS.2, hR.2⟩)
        (h₂D (isSDatalog_mapStratifiedFormula _ (hFD ⟨hS.1, hR.1⟩)))
    · intro hS
      exact isSDatalogStar_append (h₁S hS.2)
        (h₂S (isSDatalogStar_mapStratifiedFormula _ (hFS hS.1)))
    · intro hR
      exact StratifiedProg.isSDatalogR_append (h₁R hR.2)
        (h₂R (isSDatalogR_mapStratifiedFormula _ (hFR hR.1)))
    · intro M inst v
      let inst₁ : L₁.Structure M := SP₁.eval M
      let inst₂ : L₂.Structure M := SP₂.eval M
      have hExp₁ : SP₁.inc.IsExpansionOn M := SP₁.eval_inc_isExpansionOn M
      have hExp₂ : SP₂.inc.IsExpansionOn M := SP₂.eval_inc_isExpansionOn M
      have heval : SP.eval M = inst₂ := StratifiedProg.eval_append SP₁ SP₂ M
      have hlits₁ : (∀ l ∈ lits₁.map (mapLitHom SP₂.inc),
          @Literal.Realize L₂ (Fin vars₁ ⊕ Fin vars₂) M (SP.eval M) l v) ↔
          StratGuard.ListHolds gs v := by
        rw [heval, ← h₁Real M v]
        constructor
        · intro h l hl
          exact (realize_mapLitHom SP₂.inc l v).1 (h _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
        · intro h l' hl'
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
          exact (realize_mapLitHom SP₂.inc l v).2 (h l hl)
      have hgLit : @Literal.Realize L₂ (Fin vars₁ ⊕ Fin vars₂) M (SP.eval M) gLit v ↔
          StratGuard.Holds (StratGuard.mk neg subLevel ar sub args) v := by
        rw [heval]
        have hRel : RelMap sym (fun j => (args j).realize v) ↔
            sub.Realize (M := M) (fun j => (args j).realize v) :=
          (h₂Real M _).trans ((realize_mapStratifiedFormula SP₁.inc F M _).trans (hFReal M _))
        cases neg <;>
          simp [gLit, Literal.realize_mk, AtomFormula.realize_rel, StratGuard.Holds, hRel]
      simp only [lits, List.mem_cons, forall_eq_or_imp, StratGuard.ListHolds]
      exact and_congr hgLit hlits₁

section MapStrat

mutual
  private def mapSOHornStrat {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂) :
    {level free : ℕ} → SOHornStratFormula L₁ level free → SOHornStratFormula L₂ level free
  | _, _, .mk ar quant clauses => .mk ar quant (mapStratClauses f clauses)

private def mapStratClauses {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂) {level numRel : ℕ}
    {arity : Fin numRel → ℕ} {free : ℕ} :
    StratClauseList L₁ level arity free → StratClauseList L₂ level arity free
  | .nil => .nil
  | .cons C cs => .cons (mapStratClause f C) (mapStratClauses f cs)

private def mapStratClause {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂) {level numRel : ℕ}
    {arity : Fin numRel → ℕ} {free : ℕ} :
    StratHornClause L₁ level arity free → StratHornClause L₂ level arity free
  | .mk width body lits foGuards stratGuards head =>
      .mk width
        (body.map fun α => ⟨α.bound, α.rel, fun j => f.onTerm (α.args j)⟩)
        (lits.map (mapLitHom f))
        (foGuards.map f.onFormula)
        (mapStratGuards f stratGuards)
        (head.map fun h => ⟨h.rel, fun j => f.onTerm (h.args j)⟩)

private def mapStratGuards {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂) {level : ℕ} {vars₁ vars₂ : ℕ} :
    StratGuardList L₁ level vars₁ vars₂ → StratGuardList L₂ level vars₁ vars₂
  | .nil => .nil
  | .cons g gs => .cons (mapStratGuard f g) (mapStratGuards f gs)

private def mapStratGuard {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂) {level : ℕ} {vars₁ vars₂ : ℕ} :
    StratGuard L₁ level vars₁ vars₂ → StratGuard L₂ level vars₁ vars₂
  | .mk neg subLevel ar sub args =>
      .mk neg subLevel ar (mapSOHornStrat f sub) (fun j => f.onTerm (args j))

end

mutual
  private theorem isStratHornStar_mapSOHornStrat {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂) :
    {level free : ℕ} → (Φ : SOHornStratFormula L₁ level free) →
      Φ.IsStratHornStar → (mapSOHornStrat f Φ).IsStratHornStar
  | _, _, .mk _ _ clauses, h => isStratHornStar_mapStratClauses f clauses h

private theorem isStratHornStar_mapStratClauses {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ} :
    (cs : StratClauseList L₁ level arity free) →
      StratHornClause.ListIsStratHornStar cs →
      StratHornClause.ListIsStratHornStar (mapStratClauses f cs)
  | .nil, _ => trivial
  | .cons C cs, ⟨hC, hcs⟩ =>
      ⟨isStratHornStar_mapStratClause f C hC, isStratHornStar_mapStratClauses f cs hcs⟩

private theorem isStratHornStar_mapStratClause {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ} :
    (C : StratHornClause L₁ level arity free) →
      C.IsStratHornStar → (mapStratClause f C).IsStratHornStar
  | .mk _ body _ _ gs _, h => by
      dsimp only [StratHornClause.IsStratHornStar] at h ⊢
      refine ⟨fun α' hα' => ?_, isStratHornStar_mapStratGuards f gs h.2⟩
      obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
      exact h.1 α hα

private theorem isStratHornStar_mapStratGuards {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    {level : ℕ} {vars₁ vars₂ : ℕ} :
    (gs : StratGuardList L₁ level vars₁ vars₂) →
      StratGuard.ListIsStratHornStar gs →
      StratGuard.ListIsStratHornStar (mapStratGuards f gs)
  | .nil, _ => trivial
  | .cons g gs, ⟨hg, hgs⟩ =>
      ⟨isStratHornStar_mapStratGuard f g hg, isStratHornStar_mapStratGuards f gs hgs⟩

private theorem isStratHornStar_mapStratGuard {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    {level : ℕ} {vars₁ vars₂ : ℕ} :
    (g : StratGuard L₁ level vars₁ vars₂) →
      g.IsStratHornStar → (mapStratGuard f g).IsStratHornStar
  | .mk _ _ _ sub _, h => isStratHornStar_mapSOHornStrat f sub h

end

mutual
  private theorem isStratHornR_mapSOHornStrat {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂) :
    {level free : ℕ} → (Φ : SOHornStratFormula L₁ level free) →
      Φ.IsStratHornR → (mapSOHornStrat f Φ).IsStratHornR
  | _, _, .mk _ _ clauses, h => isStratHornR_mapStratClauses f clauses h

private theorem isStratHornR_mapStratClauses {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ} :
    (cs : StratClauseList L₁ level arity free) →
      StratHornClause.ListIsStratHornR cs →
      StratHornClause.ListIsStratHornR (mapStratClauses f cs)
  | .nil, _ => trivial
  | .cons C cs, ⟨hC, hcs⟩ =>
      ⟨isStratHornR_mapStratClause f C hC, isStratHornR_mapStratClauses f cs hcs⟩

private theorem isStratHornR_mapStratClause {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ} :
    (C : StratHornClause L₁ level arity free) →
      C.IsStratHornR → (mapStratClause f C).IsStratHornR
  | .mk _ _ _ foGuards gs _, h => by
      dsimp only [StratHornClause.IsStratHornR] at h ⊢
      refine ⟨?_, isStratHornR_mapStratGuards f gs h.2⟩
      rw [h.1]; rfl

private theorem isStratHornR_mapStratGuards {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    {level : ℕ} {vars₁ vars₂ : ℕ} :
    (gs : StratGuardList L₁ level vars₁ vars₂) →
      StratGuard.ListIsStratHornR gs →
      StratGuard.ListIsStratHornR (mapStratGuards f gs)
  | .nil, _ => trivial
  | .cons g gs, ⟨hg, hgs⟩ =>
      ⟨isStratHornR_mapStratGuard f g hg, isStratHornR_mapStratGuards f gs hgs⟩

private theorem isStratHornR_mapStratGuard {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    {level : ℕ} {vars₁ vars₂ : ℕ} :
    (g : StratGuard L₁ level vars₁ vars₂) →
      g.IsStratHornR → (mapStratGuard f g).IsStratHornR
  | .mk _ _ _ sub _, h => isStratHornR_mapSOHornStrat f sub h

end

mutual
  private theorem realize_mapSOHornStrat {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    (M : Type w) [L₁.Structure M] [Language.Structure L₂ M] [f.IsExpansionOn M] :
    {level free : ℕ} → (Φ : SOHornStratFormula L₁ level free) → (a : Fin free → M) →
      (mapSOHornStrat f Φ).Realize (M := M) a ↔ Φ.Realize (M := M) a
  | _, _, .mk _ar _quant clauses, a =>
      evalPrefix_congr fun R => realize_mapStratClauses f M clauses R a

private theorem realize_mapStratClauses {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    (M : Type w) [L₁.Structure M] [Language.Structure L₂ M] [f.IsExpansionOn M]
    {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ} :
    (cs : StratClauseList L₁ level arity free) →
      (R : RelInterp arity M) → (a : Fin free → M) →
      StratHornClause.ListHolds (mapStratClauses f cs) R a ↔
        StratHornClause.ListHolds cs R a
  | .nil, _, _ => Iff.rfl
  | .cons C cs, R, a =>
      and_congr (realize_mapStratClause f M C R a) (realize_mapStratClauses f M cs R a)

private theorem realize_mapStratClause {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    (M : Type w) [L₁.Structure M] [Language.Structure L₂ M] [f.IsExpansionOn M]
    {level numRel : ℕ} {arity : Fin numRel → ℕ} {free : ℕ} :
    (C : StratHornClause L₁ level arity free) →
      (R : RelInterp arity M) → (a : Fin free → M) →
      StratHornClause.Holds (mapStratClause f C) R a ↔ StratHornClause.Holds C R a
  | .mk width body lits foGuards gs head, R, a => by
      constructor
      · intro h x hB hL hF hG
        have hRes := h x
          (fun α' hα' u => by
            obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
            have h1 := hB α hα u
            rw [show (fun j => (f.onTerm (α.args j)).realize (Sum.elim (Sum.elim a x) u)) =
                fun j => (α.args j).realize (Sum.elim (Sum.elim a x) u) from
                funext fun j => LHom.realize_onTerm f _ _]
            exact h1)
          (fun l' hl' => by
            obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
            exact (realize_mapLitHom f l _).2 (hL l hl))
          (fun φ' hφ' => by
            obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
            simpa [LHom.realize_onFormula] using hF φ hφ)
          ((realize_mapStratGuards f M gs _).2 hG)
        cases head with
        | none => exact hRes
        | some hd =>
          dsimp only [Option.map_some, Option.elim_some] at hRes ⊢
          rw [RelAtom.holds_def] at hRes ⊢
          rw [show (fun j => (f.onTerm (hd.args j)).realize (Sum.elim a x)) =
              fun j => (hd.args j).realize (Sum.elim a x) from
              funext fun j => LHom.realize_onTerm f _ _] at hRes
          exact hRes
      · intro h x hB hL hF hG
        have hRes := h x
          (fun α hα u => by
            have h1 := hB _ (List.mem_map.mpr ⟨α, hα, rfl⟩) u
            rw [show (fun j => (f.onTerm (α.args j)).realize (Sum.elim (Sum.elim a x) u)) =
                fun j => (α.args j).realize (Sum.elim (Sum.elim a x) u) from
                funext fun j => LHom.realize_onTerm f _ _] at h1
            exact h1)
          (fun l hl => (realize_mapLitHom f l _).1 (hL _ (List.mem_map.mpr ⟨l, hl, rfl⟩)))
          (fun φ hφ => by
            have h1 := hF _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩)
            simpa [LHom.realize_onFormula] using h1)
          ((realize_mapStratGuards f M gs _).1 hG)
        cases head with
        | none => exact hRes
        | some hd =>
          dsimp only [Option.map_some, Option.elim_some] at hRes ⊢
          rw [RelAtom.holds_def] at hRes ⊢
          rw [show (fun j => (f.onTerm (hd.args j)).realize (Sum.elim a x)) =
              fun j => (hd.args j).realize (Sum.elim a x) from
              funext fun j => LHom.realize_onTerm f _ _]
          exact hRes

private theorem realize_mapStratGuards {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    (M : Type w) [L₁.Structure M] [Language.Structure L₂ M] [f.IsExpansionOn M]
    {level : ℕ} {vars₁ vars₂ : ℕ} :
    (gs : StratGuardList L₁ level vars₁ vars₂) → (v : Fin vars₁ ⊕ Fin vars₂ → M) →
      StratGuard.ListHolds (mapStratGuards f gs) v ↔ StratGuard.ListHolds gs v
  | .nil, _ => Iff.rfl
  | .cons g gs, v =>
      and_congr (realize_mapStratGuard f M g v) (realize_mapStratGuards f M gs v)

private theorem realize_mapStratGuard {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    (M : Type w) [L₁.Structure M] [Language.Structure L₂ M] [f.IsExpansionOn M]
    {level : ℕ} {vars₁ vars₂ : ℕ} :
    (g : StratGuard L₁ level vars₁ vars₂) → (v : Fin vars₁ ⊕ Fin vars₂ → M) →
      StratGuard.Holds (mapStratGuard f g) v ↔ StratGuard.Holds g v
  | .mk neg subLevel ar sub args, v => by
      dsimp only [mapStratGuard, StratGuard.Holds]
      have htup : (fun j => (f.onTerm (args j)).realize v) = fun j => (args j).realize v := by
        funext j; exact LHom.realize_onTerm f (args j) v
      rw [htup, realize_mapSOHornStrat f M sub]

end

end MapStrat

private lemma stratClauses_to_hornClauses {level numRel free : ℕ} {arity : Fin numRel → ℕ}
    (ih : ∀ l < level, ∀ {L' : Language.{u, v}} [IsRelOrConst L'] {free' : ℕ}
      (ψ : SOHornStratFormula L' l free'),
      ∃ F : StratifiedFormula L' free',
        (ψ.IsStratHorn → F.IsSDatalog) ∧
        (ψ.IsStratHornStar → F.IsSDatalogStar) ∧
        (ψ.IsStratHornR → F.IsSDatalogR) ∧
        ∀ (M : Type w) [L'.Structure M] (a : Fin free' → M), F.Realize a ↔ ψ.Realize a)
    {L : Language.{u, v}} [IsRelOrConst L] :
    (cs : StratClauseList L level arity free) →
    ∃ (L_out : Language.{u, v}) (SP : StratifiedProg L L_out)
      (clauses' : List (HornClause L_out arity free)),
      (StratHornClause.ListIsStratHornStar cs ∧ StratHornClause.ListIsStratHornR cs →
        SP.IsSDatalog) ∧
      (StratHornClause.ListIsStratHornStar cs → SP.IsSDatalogStar) ∧
      (StratHornClause.ListIsStratHornR cs → SP.IsSDatalogR) ∧
      (StratHornClause.ListIsStratHornStar cs → ∀ C ∈ clauses', C.IsAtomicBody) ∧
      (StratHornClause.ListIsStratHornR cs → ∀ C ∈ clauses', C.HasOnlyLiteralGuards) ∧
      ∀ (M : Type w) [L.Structure M] (R : RelInterp arity M) (a : Fin free → M),
        (∀ C ∈ clauses', @HornClause.Holds L_out (Fin numRel) arity free M (SP.eval M) C R a) ↔
          StratHornClause.ListHolds cs R a
  | .nil => by
    refine ⟨L, .nil L, [], fun _ => trivial, fun _ => trivial, fun _ => trivial,
      fun _ _ h => by simp at h, fun _ _ h => by simp at h, ?_⟩
    intro M inst R a
    simp [StratHornClause.ListHolds]
  | .cons (.mk width body lits foGuards stratGuards head) cs => by
    obtain ⟨L₁, SP₁, cs₁, h₁D, h₁S, h₁R, h₁CS, h₁CR, h₁Real⟩ :=
      stratClauses_to_hornClauses ih cs
    have : IsRelOrConst L₁ := isRelOrConst_stratifiedOut SP₁
    let gs₁ := mapStratGuards SP₁.inc stratGuards
    obtain ⟨L₂, SP₂, extraLits, h₂D, h₂S, h₂R, h₂Real⟩ := stratGuards_to_lits ih gs₁
    let f₂ : L₁ →ᴸ L₂ := SP₂.inc
    let f₁₂ : L →ᴸ L₂ := f₂.comp SP₁.inc
    let C₀ : HornClause L arity free := ⟨width, body, lits, foGuards, head⟩
    let C₁ := mapHornClauseHom f₁₂ C₀
    let C' : HornClause L₂ arity free :=
      { width := width
        body := C₁.body
        lits := C₁.lits ++ extraLits
        foGuards := C₁.foGuards
        head := C₁.head }
    let cs' := C' :: cs₁.map (mapHornClauseHom f₂)
    refine ⟨L₂, SP₁.append SP₂, cs', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨⟨_, hgsS⟩, hcsS⟩, ⟨_, hgsR⟩, hcsR⟩
      exact StratifiedProg.isSDatalog_append (h₁D ⟨hcsS, hcsR⟩)
        (h₂D ⟨isStratHornStar_mapStratGuards SP₁.inc stratGuards hgsS,
              isStratHornR_mapStratGuards SP₁.inc stratGuards hgsR⟩)
    · rintro ⟨⟨_, hgsS⟩, hcsS⟩
      exact isSDatalogStar_append (h₁S hcsS)
        (h₂S (isStratHornStar_mapStratGuards SP₁.inc stratGuards hgsS))
    · rintro ⟨⟨_, hgsR⟩, hcsR⟩
      exact StratifiedProg.isSDatalogR_append (h₁R hcsR)
        (h₂R (isStratHornR_mapStratGuards SP₁.inc stratGuards hgsR))
    · rintro ⟨⟨hCB, _⟩, hcsS⟩ C_mem hMem
      rw [List.mem_cons] at hMem
      rcases hMem with rfl | hMem'
      · exact isAtomicBody_mapHornClauseHom f₁₂ (C := C₀) hCB
      · obtain ⟨Cprev, hCprev, rfl⟩ := List.mem_map.mp hMem'
        exact isAtomicBody_mapHornClauseHom f₂ (h₁CS hcsS Cprev hCprev)
    · rintro ⟨⟨hCF, _⟩, hcsR⟩ C_mem hMem
      rw [List.mem_cons] at hMem
      rcases hMem with rfl | hMem'
      · exact hasOnlyLit_mapHornClauseHom f₁₂ (C := C₀) hCF
      · obtain ⟨Cprev, hCprev, rfl⟩ := List.mem_map.mp hMem'
        exact hasOnlyLit_mapHornClauseHom f₂ (h₁CR hcsR Cprev hCprev)
    · intro M inst R a
      let inst₁ : L₁.Structure M := SP₁.eval M
      let inst₂ : L₂.Structure M := SP₂.eval M
      have hExp₁ : SP₁.inc.IsExpansionOn M := SP₁.eval_inc_isExpansionOn M
      have hExp₂ : SP₂.inc.IsExpansionOn M := SP₂.eval_inc_isExpansionOn M
      have hExp₁₂ : f₁₂.IsExpansionOn M :=
        ⟨fun g xs => (hExp₂.map_onFunction _ xs).trans (hExp₁.map_onFunction g xs),
         fun r xs => (hExp₂.map_onRelation _ xs).trans (hExp₁.map_onRelation r xs)⟩
      have heval : (SP₁.append SP₂).eval M = inst₂ := StratifiedProg.eval_append SP₁ SP₂ M
      rw [heval]
      simp only [cs', List.mem_cons, forall_eq_or_imp, StratHornClause.ListHolds]
      refine and_congr ?_ ?_
      · have hgs := h₂Real M
        have hgs_map : ∀ v : Fin free ⊕ Fin width → M,
            StratGuard.ListHolds gs₁ v ↔ StratGuard.ListHolds stratGuards v :=
          fun v => realize_mapStratGuards SP₁.inc M stratGuards v
        constructor
        · intro hC' x hB hL hF hG
          let x_B : ∀ α ∈ C₁.body, α.Holds R (Sum.elim a x) := fun α' hα' u => by
            obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
            have h1 := hB α hα u
            rw [show (fun j => (f₁₂.onTerm (α.args j)).realize (Sum.elim (Sum.elim a x) u)) =
                fun j => (α.args j).realize (Sum.elim (Sum.elim a x) u) from
                funext fun j => LHom.realize_onTerm f₁₂ _ _]
            exact h1
          let x_L : ∀ l ∈ C₁.lits ++ extraLits,
              @Literal.Realize L₂ (Fin free ⊕ Fin width) M inst₂ l (Sum.elim a x) := by
            intro l hl
            rcases List.mem_append.mp hl with hl₁ | hl₂
            · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl₁
              exact (realize_mapLitHom f₁₂ l₀ _).2 (hL l₀ hl₀)
            · exact ((hgs (Sum.elim a x)).2 ((hgs_map _).2 hG)) l hl₂
          let x_F : ∀ φ ∈ C₁.foGuards,
              @Formula.Realize L₂ M inst₂ (Fin free ⊕ Fin width) φ (Sum.elim a x) :=
            fun φ' hφ' => by
              obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
              exact (LHom.realize_onFormula f₁₂ φ).2 (hF φ hφ)
          have hRes := hC' x x_B x_L x_F
          cases head with
          | none => exact hRes
          | some hd =>
            dsimp only [C', C₁, mapHornClauseHom, C₀, Option.map_some,
              Option.elim_some] at hRes ⊢
            rw [RelAtom.holds_def] at hRes ⊢
            rw [show (fun j => (f₁₂.onTerm (hd.args j)).realize (Sum.elim a x)) =
                fun j => (hd.args j).realize (Sum.elim a x) from
                funext fun j => LHom.realize_onTerm f₁₂ _ _] at hRes
            exact hRes
        · intro hC x hB hL hF
          have hB₀ : ∀ α ∈ body, α.Holds R (Sum.elim a x) := fun α hα u => by
            have h1 := hB _ (List.mem_map.mpr ⟨α, hα, rfl⟩) u
            rw [show (fun j => (f₁₂.onTerm (α.args j)).realize (Sum.elim (Sum.elim a x) u)) =
                fun j => (α.args j).realize (Sum.elim (Sum.elim a x) u) from
                funext fun j => LHom.realize_onTerm f₁₂ _ _] at h1
            exact h1
          have hL₀ : ∀ l ∈ lits, l.Realize (Sum.elim a x) := fun l hl =>
            (realize_mapLitHom f₁₂ l _).1
              (hL _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩)))
          have hF₀ : ∀ φ ∈ foGuards, φ.Realize (Sum.elim a x) := fun φ hφ =>
            (LHom.realize_onFormula f₁₂ φ).1 (hF _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩))
          have hG₀ : StratGuard.ListHolds stratGuards (Sum.elim a x) :=
            (hgs_map (Sum.elim a x)).1
              ((hgs (Sum.elim a x)).1 (fun l hl => hL l (List.mem_append_right _ hl)))
          have hRes := hC x hB₀ hL₀ hF₀ hG₀
          cases head with
          | none => exact hRes
          | some hd =>
            dsimp only [C', C₁, mapHornClauseHom, C₀, Option.map_some,
              Option.elim_some] at hRes ⊢
            rw [RelAtom.holds_def] at hRes ⊢
            rw [show (fun j => (f₁₂.onTerm (hd.args j)).realize (Sum.elim a x)) =
                fun j => (hd.args j).realize (Sum.elim a x) from
                funext fun j => LHom.realize_onTerm f₁₂ _ _]
            exact hRes
      · rw [← h₁Real M R a]
        constructor
        · intro h C₀ hC₀
          exact (holds_mapHornClauseHom f₂ C₀ R a).1 (h _ (List.mem_map.mpr ⟨C₀, hC₀, rfl⟩))
        · intro h C' hC'
          obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC'
          exact (holds_mapHornClauseHom f₂ C₀ R a).2 (h C₀ hC₀)

theorem soHornStrat_to_sdatalog (level : ℕ) :
    ∀ {L : Language.{u, v}} [IsRelOrConst L] {free : ℕ}
      (Φ : SOHornStratFormula L level free),
      ∃ F : StratifiedFormula L free,
        (Φ.IsStratHorn → F.IsSDatalog) ∧
        (Φ.IsStratHornStar → F.IsSDatalogStar) ∧
        (Φ.IsStratHornR → F.IsSDatalogR) ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), F.Realize a ↔ Φ.Realize a := by
  refine Nat.strongRecOn (motive := fun lvl =>
      ∀ {L : Language.{u, v}} [IsRelOrConst L] {free : ℕ} (Φ : SOHornStratFormula L lvl free),
      ∃ F : StratifiedFormula L free,
        (Φ.IsStratHorn → F.IsSDatalog) ∧
        (Φ.IsStratHornStar → F.IsSDatalogStar) ∧
        (Φ.IsStratHornR → F.IsSDatalogR) ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), F.Realize a ↔ Φ.Realize a)
      level fun lvl ih L _ free Φ => ?_
  cases Φ with
  | mk arity quant clauses =>
    obtain ⟨L_mid, SP, clauses', hSD, hSS, hSR, hCS, hCR, hReal⟩ :=
      stratClauses_to_hornClauses ih clauses
    have : IsRelOrConst L_mid := isRelOrConst_stratifiedOut SP
    let Ψ : SOHornFormula L_mid free := ⟨_, arity, quant, clauses'⟩
    obtain ⟨D, hDD, hDS, hDR, hDReal⟩ := (prop4_soHorn_equiv_neg_datalog.{u, v, w}).1 Ψ
    let F : StratifiedFormula L free :=
      { midLang := addRels L_mid D.prog.arity
        prefixProg := SP.append (.cons D.prog (.nil _))
        final := ⟨negateDatalogProg D, 0, rfl⟩ }
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · rintro ⟨hS, hR⟩
      exact ⟨StratifiedProg.isSDatalog_append (hSD ⟨hS, hR⟩)
          ⟨hDD (fun C hC => ⟨hCS hS C hC, hCR hR C hC⟩), trivial⟩,
        negateDatalogProg_isDatalog D⟩
    · intro hS
      exact ⟨isSDatalogStar_append (hSS hS) ⟨hDS (hCS hS), trivial⟩,
        negateDatalogProg_isDatalogStar D⟩
    · intro hR
      exact ⟨StratifiedProg.isSDatalogR_append (hSR hR) ⟨hDR (hCR hR), trivial⟩,
        negateDatalogProg_isDatalogR D⟩
    · intro M inst a
      let _ : L_mid.Structure M := SP.eval M
      dsimp only [F]
      rw [StratifiedFormula.realize_def, StratifiedProg.eval_append]
      let instOut := @StratifiedProg.eval _ _ (.cons D.prog (.nil _)) M (SP.eval M)
      rw [@DatalogFormula.realize_def _ _ M instOut]
      change a ∈ @DatalogProgram.lfp (addRels L_mid D.prog.arity) (negateDatalogProg D) M
          (@addRelsStruct L_mid D.prog.numIDB D.prog.arity M (SP.eval M) (D.prog.lfp M)) 0 ↔ _
      rw [mem_lfp_negateDatalogProg D M a, hDReal M a]
      dsimp only [SOHornStratFormula.Realize]
      rw [SOHornFormula.realize_def]
      dsimp only [Ψ]
      have hEquiv := evalPrefix_congr (q := quant) fun R => hReal M R a
      rw [hEquiv, not_not]

end Prop5

end Papers.arxiv_2209_04837
