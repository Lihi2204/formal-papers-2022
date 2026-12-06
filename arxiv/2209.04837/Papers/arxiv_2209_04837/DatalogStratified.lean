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

public import Papers.arxiv_2209_04837.Datalog

/-!
# Stratified DATALOG, Proposition 3, and 0-ary Body Elimination

This module formalizes Definitions 4 & 5, Proposition 3 (`S-DATALOG ≡ S-DATALOG*`), and 0-ary body
atom elimination on nonempty structures from Section 3 of Feng and Zhao (`arXiv:2209.04837`):

* **Definitions 4 & 5**: `S-DATALOG`, `S-DATALOG*`, and `S-DATALOG^r` stratified programs and
  formulas (`addRels`, `StratifiedProg`, `StratifiedFormula`).
* **Proposition 3 (`pro:S-DALG=S-DALG^*`)**: `S-DATALOG` and `S-DATALOG*` have the same
  expressive power on all structures.
* **0-ary body elimination** (`revisedhorn.tex:614-624`): on nonempty structures, 0-ary IDB
  symbols can be eliminated from rule bodies while preserving `DATALOG` / `DATALOG*` / `DATALOG^r`
  and least fixed points.

## Main definitions

* `Papers.arxiv_2209_04837.addRels`, `Papers.arxiv_2209_04837.StratifiedProg`,
  `Papers.arxiv_2209_04837.StratifiedFormula`: stratified Datalog programs and formulas.

## Main results

* `Papers.arxiv_2209_04837.prop3_sdatalog_equiv_sdatalogStar`: Proposition 3.
* `Papers.arxiv_2209_04837.elim_nullary_idb_body`: 0-ary IDB body elimination on nonempty
  structures.
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure

universe u v w

/-! ### Definitions 4 & 5: Stratified Datalog (`S-DATALOG`, `S-DATALOG*`, `S-DATALOG^r`) -/

/-- Extend a language `L` by `n` new relation symbols of arities `ar : Fin n → ℕ`, preserving
universe levels `{u, v}`. -/
@[expose]
def addRels (L : Language.{u, v}) {n : ℕ} (ar : Fin n → ℕ) : Language.{u, v} where
  Functions k := L.Functions k
  Relations k := L.Relations k ⊕ ULift.{v} {i : Fin n // ar i = k}

/-- `addRels` preserves `IsRelOrConst`. -/
instance instIsRelOrConstAddRels (L : Language.{u, v}) [IsRelOrConst L] {n : ℕ} (ar : Fin n → ℕ) :
    IsRelOrConst (addRels L ar) where
  empty_fun m := IsRelOrConst.empty_fun (L := L) m

/-- Language inclusion `L →ᴸ addRels L ar`. -/
@[expose]
def addRelsInl (L : Language.{u, v}) {n : ℕ} (ar : Fin n → ℕ) : L →ᴸ addRels L ar where
  onFunction _ f := f
  onRelation _ r := .inl r

theorem addRelsInl_onFunction (L : Language.{u, v}) {n : ℕ} (ar : Fin n → ℕ) {k : ℕ}
    (f : L.Functions k) : (addRelsInl L ar).onFunction f = f := rfl

theorem addRelsInl_onRelation (L : Language.{u, v}) {n : ℕ} (ar : Fin n → ℕ) {k : ℕ}
    (r : L.Relations k) : (addRelsInl L ar).onRelation r = .inl r := rfl

/-- Functorial action of `addRels` on language homomorphisms. -/
@[expose]
def liftAddRels {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂) {n : ℕ} (ar : Fin n → ℕ) :
    addRels L₁ ar →ᴸ addRels L₂ ar where
  onFunction _ g := f.onFunction g
  onRelation _
    | .inl r => .inl (f.onRelation r)
    | .inr i => .inr i

/-- Structure expansion of `M` by `R : RelInterp ar M`. -/
@[expose, instance_reducible]
def addRelsStruct {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ}
    (M : Type w) [inst : L.Structure M] (R : RelInterp ar M) : (addRels L ar).Structure M where
  funMap f xs := @Structure.funMap L M inst _ f xs
  RelMap
    | .inl r, xs => @Structure.RelMap L M inst _ r xs
    | .inr ⟨⟨i, hi⟩⟩, xs => xs ∘ Fin.cast hi ∈ R i

theorem funMap_addRelsStruct {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ}
    (M : Type w) [inst : L.Structure M] (R : RelInterp ar M) {k : ℕ}
    (f : (addRels L ar).Functions k) (xs : Fin k → M) :
    @Structure.funMap (addRels L ar) M (addRelsStruct M R) k f xs =
      @Structure.funMap L M inst k f xs := rfl

theorem relMap_addRelsStruct_inl {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ}
    (M : Type w) [inst : L.Structure M] (R : RelInterp ar M) {k : ℕ}
    (r : L.Relations k) (xs : Fin k → M) :
    @Structure.RelMap (addRels L ar) M (addRelsStruct M R) k (.inl r) xs ↔
      @Structure.RelMap L M inst k r xs := Iff.rfl

theorem relMap_addRelsStruct_inr {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ}
    (M : Type w) [inst : L.Structure M] (R : RelInterp ar M) {k : ℕ}
    (i : Fin n) (hi : ar i = k) (xs : Fin k → M) :
    @Structure.RelMap (addRels L ar) M (addRelsStruct M R) k (.inr ⟨⟨i, hi⟩⟩) xs ↔
      xs ∘ Fin.cast hi ∈ R i := Iff.rfl

theorem addRelsInl_isExpansionOn {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ}
    (M : Type w) [inst : L.Structure M] (R : RelInterp ar M) :
    @LHom.IsExpansionOn _ _ (addRelsInl L ar) M inst (addRelsStruct M R) :=
  @LHom.IsExpansionOn.mk _ _ (addRelsInl L ar) M inst (addRelsStruct M R)
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem liftAddRels_isExpansionOn {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂) {n : ℕ}
    (ar : Fin n → ℕ) (M : Type w) [inst₁ : L₁.Structure M] [inst₂ : Language.Structure L₂ M]
    [f.IsExpansionOn M] (R : RelInterp ar M) :
    @LHom.IsExpansionOn _ _ (liftAddRels f ar) M
      (@addRelsStruct L₁ n ar M inst₁ R) (@addRelsStruct L₂ n ar M inst₂ R) := by
  refine @LHom.IsExpansionOn.mk _ _ (liftAddRels f ar) M
    (@addRelsStruct L₁ n ar M inst₁ R) (@addRelsStruct L₂ n ar M inst₂ R)
    (fun g xs => f.map_onFunction g xs) (fun r xs => ?_)
  cases r with
  | inl r => exact f.map_onRelation r xs
  | inr i => cases i with | up val => cases val; rfl

/-- Lift a `DatalogProgram` along a language homomorphism `f : L₁ →ᴸ L₂`. -/
abbrev mapDatalogProgram {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂) (P : DatalogProgram L₁) :
    DatalogProgram L₂ where
  numIDB := P.numIDB
  arity := P.arity
  rules := P.rules.map fun r =>
    { width := r.width
      head := ⟨r.head.rel, fun j => f.onTerm (r.head.args j)⟩
      body := r.body.map fun α => ⟨α.bound, α.rel, fun j => f.onTerm (α.args j)⟩
      lits := r.lits.map fun l =>
        ⟨l.pos, match l.atom with
          | .equal t₁ t₂ => .equal (f.onTerm t₁) (f.onTerm t₂)
          | .rel rs args => .rel (f.onRelation rs) (fun j => f.onTerm (args j))⟩
      foGuards := r.foGuards.map f.onFormula }

theorem isDatalog_mapDatalogProgram {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    {P : DatalogProgram L₁} (h : P.IsDatalog) : (mapDatalogProgram f P).IsDatalog := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  obtain ⟨hat, hlit⟩ := h r hr
  refine ⟨fun α' hα' => ?_, by change r.foGuards.map _ = []; rw [hlit]; rfl⟩
  obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
  exact hat α hα

theorem isDatalogStar_mapDatalogProgram {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    {P : DatalogProgram L₁} (h : P.IsDatalogStar) : (mapDatalogProgram f P).IsDatalogStar := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  intro α' hα'
  obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
  exact h r hr α hα

theorem isDatalogR_mapDatalogProgram {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    {P : DatalogProgram L₁} (h : P.IsDatalogR) : (mapDatalogProgram f P).IsDatalogR := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  change r.foGuards.map _ = []
  rw [h r hr]; rfl

theorem lfp_mapDatalogProgram {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂)
    (P : DatalogProgram L₁) (M : Type w) [L₁.Structure M] [Language.Structure L₂ M]
    [f.IsExpansionOn M] :
    (mapDatalogProgram f P).lfp M = P.lfp M := by
  have hstep : (mapDatalogProgram f P).step M = P.step M := by
    apply OrderHom.ext
    funext R i; ext t
    simp only [DatalogProgram.mem_step_iff]
    constructor
    · rintro ⟨r', hr', v, hbody, hhead⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      refine ⟨r, hr, v, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro α hα u
        have := hbody.1 _ (List.mem_map.mpr ⟨α, hα, rfl⟩) u
        simpa [RevisedAtom.holds_def, LHom.realize_onTerm] using this
      · intro l hl
        have := hbody.2.1 _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
        cases l with
        | mk pos atom =>
          cases atom with
          | equal t₁ t₂ =>
            cases pos <;>
              simpa [Literal.realize_mk, AtomFormula.realize_equal, LHom.realize_onTerm] using this
          | rel rs args =>
            cases pos <;>
              simpa [Literal.realize_mk, AtomFormula.realize_rel, LHom.realize_onTerm,
                LHom.map_onRelation] using this
      · intro φ hφ
        have := hbody.2.2 _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩)
        rwa [LHom.realize_onFormula] at this
      · simpa [LHom.realize_onTerm] using hhead
    · rintro ⟨r, hr, v, hbody, hhead⟩
      refine ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, v, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro α' hα' u
        obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
        simpa [RevisedAtom.holds_def, LHom.realize_onTerm] using hbody.1 α hα u
      · intro l' hl'
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
        have := hbody.2.1 l hl
        cases l with
        | mk pos atom =>
          cases atom with
          | equal t₁ t₂ =>
            cases pos <;>
              simpa [Literal.realize_mk, AtomFormula.realize_equal, LHom.realize_onTerm] using this
          | rel rs args =>
            cases pos <;>
              simpa [Literal.realize_mk, AtomFormula.realize_rel, LHom.realize_onTerm,
                LHom.map_onRelation] using this
      · intro φ' hφ'
        obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
        rw [LHom.realize_onFormula]
        exact hbody.2.2 φ hφ
      · simpa [LHom.realize_onTerm] using hhead
  rw [DatalogProgram.lfp_def, DatalogProgram.lfp_def, hstep]

private theorem lhom_isExpansionOn_comp {L₁ L₂ L₃ : Language.{u, v}}
    (f : L₁ →ᴸ L₂) (g : L₂ →ᴸ L₃) (M : Type w)
    [inst₁ : L₁.Structure M] [inst₂ : Language.Structure L₂ M]
    [inst₃ : Language.Structure L₃ M]
    (hf : @LHom.IsExpansionOn _ _ f M inst₁ inst₂)
    (hg : @LHom.IsExpansionOn _ _ g M inst₂ inst₃) :
    @LHom.IsExpansionOn _ _ (g.comp f) M inst₁ inst₃ :=
  @LHom.IsExpansionOn.mk _ _ (g.comp f) M inst₁ inst₃
    (fun φ xs => (@LHom.map_onFunction _ _ g M inst₂ inst₃ hg _ (f.onFunction φ) xs).trans
      (@LHom.map_onFunction _ _ f M inst₁ inst₂ hf _ φ xs))
    (fun r xs => (@LHom.map_onRelation _ _ g M inst₂ inst₃ hg _ (f.onRelation r) xs).trans
      (@LHom.map_onRelation _ _ f M inst₁ inst₂ hf _ r xs))

/-- A stratified Datalog program `Σ = (Π₀, Π₁, …, Π_{n-1})` (Definitions 4 & 5,
`revisedhorn.tex:772-820`), where each stratum `Π_m` is a Datalog program whose extensional
vocabulary is the base language extended by all IDBs of previous strata. -/
inductive StratifiedProg : (L : Language.{u, v}) → (L_out : Language.{u, v}) → Type (max u v + 1)
  | nil (L : Language.{u, v}) : StratifiedProg L L
  | cons {L L_out : Language.{u, v}} (P : DatalogProgram L)
      (rest : StratifiedProg (addRels L P.arity) L_out) : StratifiedProg L L_out

namespace StratifiedProg

/-- All strata are `DATALOG` programs (`S-DATALOG`, Definition 4). -/
@[expose]
def IsSDatalog : {L L_out : Language.{u, v}} → StratifiedProg L L_out → Prop
  | _, _, .nil _ => True
  | _, _, .cons P rest => P.IsDatalog ∧ rest.IsSDatalog

/-- All strata are `DATALOG*` programs (`S-DATALOG*`, Definition 5). -/
@[expose]
def IsSDatalogStar : {L L_out : Language.{u, v}} → StratifiedProg L L_out → Prop
  | _, _, .nil _ => True
  | _, _, .cons P rest => P.IsDatalogStar ∧ rest.IsSDatalogStar

/-- All strata are `DATALOG^r` programs (`S-DATALOG^r`, Definition 5). -/
@[expose]
def IsSDatalogR : {L L_out : Language.{u, v}} → StratifiedProg L L_out → Prop
  | _, _, .nil _ => True
  | _, _, .cons P rest => P.IsDatalogR ∧ rest.IsSDatalogR

/-- Sequential evaluation `A[Σ] = (…(A[Π₀])[Π₁]…)[Πₙ]` (`revisedhorn.tex:778-782`). -/
@[expose, instance_reducible]
def eval {L L_out : Language.{u, v}} :
    StratifiedProg L L_out → (M : Type w) → [L.Structure M] → L_out.Structure M
  | .nil _, _, inst => inst
  | .cons P rest, M, inst =>
    @eval _ _ rest M (@addRelsStruct _ _ P.arity M inst (@DatalogProgram.lfp _ P M inst))

/-- Canonical inclusion `L →ᴸ L_out` of the base vocabulary into the output vocabulary of `Σ`. -/
@[expose]
def inc {L L_out : Language.{u, v}} : StratifiedProg L L_out → (L →ᴸ L_out)
  | .nil L => LHom.id L
  | .cons P rest => rest.inc.comp (addRelsInl L P.arity)

theorem eval_inc_isExpansionOn {L L_out : Language.{u, v}} :
    (SP : StratifiedProg L L_out) → (M : Type w) → [inst : L.Structure M] →
    @LHom.IsExpansionOn _ _ SP.inc M inst (@eval _ _ SP M inst)
  | .nil _, M, inst => @LHom.id_isExpansionOn _ M inst
  | .cons P rest, M, inst =>
    let instMid := @addRelsStruct _ _ P.arity M inst (@DatalogProgram.lfp _ P M inst)
    @lhom_isExpansionOn_comp _ _ _ (addRelsInl L P.arity) rest.inc M inst instMid
      (@eval _ _ rest M instMid)
      (@addRelsInl_isExpansionOn _ _ P.arity M inst (@DatalogProgram.lfp _ P M inst))
      (eval_inc_isExpansionOn rest M (inst := instMid))

/-- Append two stratified programs. -/
@[expose]
def append {L₁ L₂ L₃ : Language.{u, v}} :
    StratifiedProg L₁ L₂ → StratifiedProg L₂ L₃ → StratifiedProg L₁ L₃
  | .nil _, SP₂ => SP₂
  | .cons P rest, SP₂ => .cons P (rest.append SP₂)

theorem eval_append {L₁ L₂ L₃ : Language.{u, v}} :
    (SP₁ : StratifiedProg L₁ L₂) → (SP₂ : StratifiedProg L₂ L₃) → (M : Type w) →
    [inst : L₁.Structure M] →
    @eval _ _ (SP₁.append SP₂) M inst = @eval _ _ SP₂ M (@eval _ _ SP₁ M inst)
  | .nil _, _, _, _ => rfl
  | .cons P rest, SP₂, M, inst =>
    eval_append rest SP₂ M
      (inst := @addRelsStruct _ _ P.arity M inst (@DatalogProgram.lfp _ P M inst))

theorem isSDatalog_append {L₁ L₂ L₃ : Language.{u, v}} :
    {SP₁ : StratifiedProg L₁ L₂} → {SP₂ : StratifiedProg L₂ L₃} →
    SP₁.IsSDatalog → SP₂.IsSDatalog → (SP₁.append SP₂).IsSDatalog
  | .nil _, _, _, h₂ => h₂
  | .cons _ _, _, h₁, h₂ => ⟨h₁.1, isSDatalog_append h₁.2 h₂⟩

theorem isSDatalogR_append {L₁ L₂ L₃ : Language.{u, v}} :
    {SP₁ : StratifiedProg L₁ L₂} → {SP₂ : StratifiedProg L₂ L₃} →
    SP₁.IsSDatalogR → SP₂.IsSDatalogR → (SP₁.append SP₂).IsSDatalogR
  | .nil _, _, _, h₂ => h₂
  | .cons _ _, _, h₁, h₂ => ⟨h₁.1, isSDatalogR_append h₁.2 h₂⟩

/-- Target output language when lifting a stratified program `Σ : StratifiedProg L₁ L_out`
along `f : L₁ →ᴸ L₂`. -/
@[expose]
def targetLang {L₁ L_out : Language.{u, v}} :
    StratifiedProg L₁ L_out → Language.{u, v} → Language.{u, v}
  | .nil _, L₂ => L₂
  | .cons P rest, L₂ => rest.targetLang (addRels L₂ P.arity)

/-- Lift a stratified program along a language homomorphism `f : L₁ →ᴸ L₂`. -/
@[expose]
def map {L₁ L₂ L_out : Language.{u, v}} (f : L₁ →ᴸ L₂) :
    (SP : StratifiedProg L₁ L_out) → StratifiedProg L₂ (SP.targetLang L₂)
  | .nil _ => .nil L₂
  | .cons P rest =>
    .cons (mapDatalogProgram f P) (rest.map (liftAddRels f P.arity))

/-- Output language homomorphism `L_out →ᴸ Σ.targetLang L₂` induced by lifting along `f`. -/
@[expose]
def mapHom {L₁ L₂ L_out : Language.{u, v}} (f : L₁ →ᴸ L₂) :
    (SP : StratifiedProg L₁ L_out) → (L_out →ᴸ SP.targetLang L₂)
  | .nil _ => f
  | .cons P rest => rest.mapHom (liftAddRels f P.arity)

theorem isSDatalog_map {L₁ L₂ L_out : Language.{u, v}} (f : L₁ →ᴸ L₂) :
    {SP : StratifiedProg L₁ L_out} → SP.IsSDatalog → (SP.map f).IsSDatalog
  | .nil _, _ => trivial
  | .cons _ _, h => ⟨isDatalog_mapDatalogProgram f h.1, isSDatalog_map _ h.2⟩

theorem isSDatalogR_map {L₁ L₂ L_out : Language.{u, v}} (f : L₁ →ᴸ L₂) :
    {SP : StratifiedProg L₁ L_out} → SP.IsSDatalogR → (SP.map f).IsSDatalogR
  | .nil _, _ => trivial
  | .cons _ _, h => ⟨isDatalogR_mapDatalogProgram f h.1, isSDatalogR_map _ h.2⟩

theorem eval_map_isExpansionOn {L₁ L₂ L_out : Language.{u, v}} :
    (f : L₁ →ᴸ L₂) → (SP : StratifiedProg L₁ L_out) → (M : Type w) →
    [inst₁ : L₁.Structure M] → [inst₂ : L₂.Structure M] →
    [@LHom.IsExpansionOn _ _ f M inst₁ inst₂] →
    @LHom.IsExpansionOn _ _ (SP.mapHom f) M (@eval _ _ SP M inst₁) (@eval _ _ (SP.map f) M inst₂)
  | f, .nil _, M, inst₁, inst₂, hExp => hExp
  | f, .cons P rest, M, inst₁, inst₂, hExp => by
    have hlfp : @DatalogProgram.lfp _ (mapDatalogProgram f P) M inst₂ =
        @DatalogProgram.lfp _ P M inst₁ :=
      @lfp_mapDatalogProgram _ _ f P M inst₁ inst₂ hExp
    have hExpMid : @LHom.IsExpansionOn _ _ (liftAddRels f P.arity) M
        (@addRelsStruct _ _ P.arity M inst₁ (@DatalogProgram.lfp _ P M inst₁))
        (@addRelsStruct _ _ P.arity M inst₂ (@DatalogProgram.lfp _ P M inst₁)) :=
      @liftAddRels_isExpansionOn _ _ f _ P.arity M inst₁ inst₂ hExp
        (@DatalogProgram.lfp _ P M inst₁)
    have hIH := @eval_map_isExpansionOn _ _ _ (liftAddRels f P.arity) rest M
      (@addRelsStruct _ _ P.arity M inst₁ (@DatalogProgram.lfp _ P M inst₁))
      (@addRelsStruct _ _ P.arity M inst₂ (@DatalogProgram.lfp _ P M inst₁)) hExpMid
    change @LHom.IsExpansionOn _ _ (rest.mapHom (liftAddRels f P.arity)) M
      (@eval _ _ rest M (@addRelsStruct _ _ P.arity M inst₁ (@DatalogProgram.lfp _ P M inst₁)))
      (@eval _ _ (rest.map (liftAddRels f P.arity)) M
        (@addRelsStruct _ _ P.arity M inst₂
          (@DatalogProgram.lfp _ (mapDatalogProgram f P) M inst₂)))
    rw [hlfp]
    exact hIH

end StratifiedProg

/-- A stratified Datalog formula `(Σ, P)` of arity `free` (`revisedhorn.tex:783-786`):
a sequence of strata `Σ` followed by a final stratum `final` with designated target IDB `target`. -/
structure StratifiedFormula (L : Language.{u, v}) (free : ℕ) : Type (max u v + 1) where
  /-- Accumulated language after the prefix strata. -/
  midLang : Language.{u, v}
  /-- Prefix strata. -/
  prefixProg : StratifiedProg L midLang
  /-- Final stratum and target IDB. -/
  final : DatalogFormula midLang free

namespace StratifiedFormula

variable {L : Language.{u, v}} {free : ℕ}

/-- Semantics of a stratified Datalog formula. -/
@[expose]
def Realize {M : Type w} [inst : L.Structure M] (F : StratifiedFormula L free)
    (a : Fin free → M) : Prop :=
  @DatalogFormula.Realize _ _ M (@StratifiedProg.eval _ _ F.prefixProg M inst) F.final a

theorem realize_def {M : Type w} [inst : L.Structure M] (F : StratifiedFormula L free)
    (a : Fin free → M) :
    F.Realize a ↔
      @DatalogFormula.Realize _ _ M (@StratifiedProg.eval _ _ F.prefixProg M inst)
        F.final a := by rfl

/-- `S-DATALOG` formula. -/
@[expose]
def IsSDatalog (F : StratifiedFormula L free) : Prop :=
  F.prefixProg.IsSDatalog ∧ F.final.prog.IsDatalog

/-- `S-DATALOG*` formula. -/
@[expose]
def IsSDatalogStar (F : StratifiedFormula L free) : Prop :=
  F.prefixProg.IsSDatalogStar ∧ F.final.prog.IsDatalogStar

/-- `S-DATALOG^r` formula. -/
@[expose]
def IsSDatalogR (F : StratifiedFormula L free) : Prop :=
  F.prefixProg.IsSDatalogR ∧ F.final.prog.IsDatalogR

/-- Embed a single-stratum `DatalogFormula` into `StratifiedFormula`. -/
@[expose]
def ofDatalog (F : DatalogFormula L free) : StratifiedFormula L free where
  midLang := L
  prefixProg := .nil L
  final := F

theorem realize_ofDatalog {M : Type w} [L.Structure M] (F : DatalogFormula L free)
    (a : Fin free → M) : (ofDatalog F).Realize a ↔ F.Realize a := by rfl

end StratifiedFormula

/-! ### Proposition 3: `S-DATALOG ≡ S-DATALOG*` -/

section Prop3

variable {L : Language.{u, v}}

private theorem le_sum_of_mem_strat {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.mem_cons] at hx
    simp only [List.sum_cons]
    rcases hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (ih hx).trans (Nat.le_add_left _ _)

/-- Every first-order `BoundedFormula` is definable by a relation symbol introduced by an
`S-DATALOG` stratified program (using negation in a new stratum for `.imp` and `.all`). -/
theorem boundedFormula_to_sdatalog.{w', u', v'} {L : Language.{u', v'}}
    {free k : ℕ} (φ : L.BoundedFormula (Fin free) k) :
    ∃ (L_out : Language.{u', v'}) (SP : StratifiedProg L L_out)
      (relSym : L_out.Relations (free + k)),
      SP.IsSDatalog ∧
      ∀ (M : Type w') [inst : L.Structure M],
        let _ := @StratifiedProg.eval _ _ SP M inst
        ∀ v : Fin (free + k) → M, Structure.RelMap relSym v ↔ flatEval φ v := by
  induction φ with
  | falsum =>
    rename_i k
    let P : DatalogProgram L := { numIDB := 1, arity := fun _ => free + k, rules := [] }
    refine ⟨addRels L P.arity, .cons P (.nil _), .inr ⟨⟨0, rfl⟩⟩,
      ⟨fun _ h => by simp [P] at h, trivial⟩, fun M _ v => ?_⟩
    change v ∈ P.lfp M 0 ↔ flatEval ⊥ v
    have hbot : P.lfp M = ⊥ := le_antisymm ((P.step M).lfp_le (fun i t ht => by
      obtain ⟨_, hr, _⟩ := ht; simp [P] at hr)) bot_le
    simp [hbot, flatEval_def]
  | equal t₁ t₂ =>
    rename_i k
    let P : DatalogProgram L :=
      { numIDB := 1, arity := fun _ => free + k
        rules := [{ width := free + k, head := ⟨0, fun j => .var j⟩, body := [],
                    lits := [Literal.eq (flatTerm t₁) (flatTerm t₂)], foGuards := [] }] }
    refine ⟨addRels L P.arity, .cons P (.nil _), .inr ⟨⟨0, rfl⟩⟩,
      ⟨?_, trivial⟩, fun M _ v => ?_⟩
    · intro r hr; simp only [P, List.mem_singleton] at hr; subst hr
      exact ⟨fun _ h => by simp at h, rfl⟩
    · change v ∈ P.lfp M 0 ↔ flatEval (t₁.bdEqual t₂) v
      have hlfp : P.lfp M = P.step M (P.lfp M) := (P.step M).map_lfp.symm
      rw [hlfp, DatalogProgram.mem_step_iff]
      simp only [P, List.mem_singleton, flatEval_def, BoundedFormula.realize_bdEqual]
      constructor
      · rintro ⟨_, rfl, w, hw, hh⟩
        have hweq : w = v := funext fun j => congrFun (eq_of_heq (Sigma.ext_iff.mp hh).2) j
        subst hweq
        have hlit := hw.2.1 _ List.mem_cons_self
        simpa [Literal.realize_eq, realize_flatTerm] using hlit
      · intro h
        refine ⟨_, rfl, v, ⟨fun _ hm => by simp at hm, fun l hl => ?_, fun _ hm => by simp at hm⟩,
          rfl⟩
        simp only [List.mem_singleton] at hl; subst hl
        simpa [Literal.realize_eq, realize_flatTerm] using h
  | rel rs args =>
    rename_i k l
    let P : DatalogProgram L :=
      { numIDB := 1, arity := fun _ => free + k
        rules := [{ width := free + k, head := ⟨0, fun j => .var j⟩, body := [],
                    lits := [⟨true, .rel rs (fun j => flatTerm (args j))⟩], foGuards := [] }] }
    refine ⟨addRels L P.arity, .cons P (.nil _), .inr ⟨⟨0, rfl⟩⟩,
      ⟨?_, trivial⟩, fun M _ v => ?_⟩
    · intro r hr; simp only [P, List.mem_singleton] at hr; subst hr
      exact ⟨fun _ h => by simp at h, rfl⟩
    · change v ∈ P.lfp M 0 ↔ flatEval (BoundedFormula.rel rs args) v
      have hlfp : P.lfp M = P.step M (P.lfp M) := (P.step M).map_lfp.symm
      rw [hlfp, DatalogProgram.mem_step_iff]
      simp only [P, List.mem_singleton, flatEval_def]
      change _ ↔ Structure.RelMap rs fun j =>
        Term.realize (Sum.elim (v ∘ Fin.castAdd k) (v ∘ Fin.natAdd free)) (args j)
      constructor
      · rintro ⟨_, rfl, w, hw, hh⟩
        have hweq : w = v := funext fun j => congrFun (eq_of_heq (Sigma.ext_iff.mp hh).2) j
        subst hweq
        have hlit := hw.2.1 _ List.mem_cons_self
        simpa [Literal.realize_mk, AtomFormula.realize_rel, realize_flatTerm] using hlit
      · intro h
        refine ⟨_, rfl, v, ⟨fun _ hm => by simp at hm, fun l hl => ?_, fun _ hm => by simp at hm⟩,
          rfl⟩
        simp only [List.mem_singleton] at hl; subst hl
        simpa [Literal.realize_mk, AtomFormula.realize_rel, realize_flatTerm] using h
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rename_i k
    obtain ⟨L₁, SP₁, r₁, hD₁, hE₁⟩ := ih₁
    obtain ⟨L₂, SP₂, r₂, hD₂, hE₂⟩ := ih₂
    let SP₂' : StratifiedProg L₁ (SP₂.targetLang L₁) := SP₂.map SP₁.inc
    let r₁' : (SP₂.targetLang L₁).Relations (free + k) := SP₂'.inc.onRelation r₁
    let r₂' : (SP₂.targetLang L₁).Relations (free + k) := (SP₂.mapHom SP₁.inc).onRelation r₂
    let P_imp : DatalogProgram (SP₂.targetLang L₁) :=
      { numIDB := 1
        arity := fun _ => free + k
        rules :=
          [ { width := free + k, head := ⟨0, fun j => .var j⟩, body := [],
              lits := [⟨false, .rel r₁' (fun j => .var j)⟩], foGuards := [] }
          , { width := free + k, head := ⟨0, fun j => .var j⟩, body := [],
              lits := [⟨true, .rel r₂' (fun j => .var j)⟩], foGuards := [] } ] }
    let SP_all := (SP₁.append SP₂').append (.cons P_imp (.nil _))
    refine ⟨addRels (SP₂.targetLang L₁) P_imp.arity, SP_all, .inr ⟨⟨0, rfl⟩⟩, ?_,
      fun M inst v => ?_⟩
    · refine StratifiedProg.isSDatalog_append
        (StratifiedProg.isSDatalog_append hD₁ (StratifiedProg.isSDatalog_map SP₁.inc hD₂))
        ⟨?_, trivial⟩
      intro r hr; simp only [P_imp, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨fun _ h => by simp at h, rfl⟩
    · have hEval : @StratifiedProg.eval _ _ SP_all M inst =
          @addRelsStruct _ _ P_imp.arity M (@StratifiedProg.eval _ _ (SP₁.append SP₂') M inst)
            (@DatalogProgram.lfp _ P_imp M
              (@StratifiedProg.eval _ _ (SP₁.append SP₂') M inst)) := by
        simp only [SP_all, StratifiedProg.eval_append, StratifiedProg.eval]
      let inst₁ := @StratifiedProg.eval _ _ SP₁ M inst
      have hExp₁ : @LHom.IsExpansionOn _ _ SP₁.inc M inst inst₁ :=
        @StratifiedProg.eval_inc_isExpansionOn _ _ SP₁ M inst
      let inst₂ := @StratifiedProg.eval _ _ SP₂ M inst
      let instMid := @StratifiedProg.eval _ _ (SP₁.append SP₂') M inst
      have hMidEq : instMid = @StratifiedProg.eval _ _ SP₂' M inst₁ :=
        StratifiedProg.eval_append SP₁ SP₂' M (inst := inst)
      have hExpInc : @LHom.IsExpansionOn _ _ SP₂'.inc M inst₁ instMid := by
        rw [hMidEq]; exact @StratifiedProg.eval_inc_isExpansionOn _ _ SP₂' M inst₁
      have hExpMap : @LHom.IsExpansionOn _ _ (SP₂.mapHom SP₁.inc) M inst₂ instMid := by
        rw [hMidEq]
        exact @StratifiedProg.eval_map_isExpansionOn _ _ _ SP₁.inc SP₂ M inst inst₁ hExp₁
      have hr₁' : ∀ w : Fin (free + k) → M,
          @Structure.RelMap _ _ instMid _ r₁' w ↔ flatEval φ₁ w := fun w => by
        have hm := @LHom.map_onRelation _ _ SP₂'.inc M inst₁ instMid hExpInc _ r₁ w
        exact iff_of_eq hm |>.trans (hE₁ M w)
      have hr₂' : ∀ w : Fin (free + k) → M,
          @Structure.RelMap _ _ instMid _ r₂' w ↔ flatEval φ₂ w := fun w => by
        have hm := @LHom.map_onRelation _ _ (SP₂.mapHom SP₁.inc) M inst₂ instMid hExpMap _ r₂ w
        exact iff_of_eq hm |>.trans (hE₂ M w)
      change @Structure.RelMap _ _ (@StratifiedProg.eval _ _ SP_all M inst) _ _ v ↔
        flatEval (φ₁.imp φ₂) v
      rw [hEval]
      change v ∈ @DatalogProgram.lfp _ P_imp M instMid 0 ↔ flatEval (φ₁.imp φ₂) v
      have hlfp : @DatalogProgram.lfp _ P_imp M instMid =
          @DatalogProgram.step _ P_imp M instMid (@DatalogProgram.lfp _ P_imp M instMid) :=
        (@DatalogProgram.step _ P_imp M instMid).map_lfp.symm
      rw [hlfp, DatalogProgram.mem_step_iff]
      simp only [P_imp, List.mem_cons, List.not_mem_nil, or_false, flatEval_def,
        BoundedFormula.realize_imp]
      constructor
      · rintro ⟨_, rfl | rfl, w, hw, hh⟩
        · have hweq : w = v := funext fun j => congrFun (eq_of_heq (Sigma.ext_iff.mp hh).2) j
          subst hweq
          have hlit := hw.2.1 _ List.mem_cons_self
          simp only [Literal.realize_mk, Bool.false_eq_true, ↓reduceIte, AtomFormula.realize_rel,
            Term.realize_var] at hlit
          intro h1; exact absurd ((hr₁' w).2 h1) hlit
        · have hweq : w = v := funext fun j => congrFun (eq_of_heq (Sigma.ext_iff.mp hh).2) j
          subst hweq
          have hlit := hw.2.1 _ List.mem_cons_self
          simp only [Literal.realize_mk, ↓reduceIte, AtomFormula.realize_rel,
            Term.realize_var] at hlit
          intro _; exact (hr₂' w).1 hlit
      · intro h
        by_cases h1 : flatEval φ₁ v
        · refine ⟨_, .inr rfl, v, ⟨fun _ hm => by simp at hm, fun l hl => ?_,
            fun _ hm => by simp at hm⟩, rfl⟩
          simp only [List.mem_singleton] at hl; subst hl
          exact (hr₂' v).2 (h h1)
        · refine ⟨_, .inl rfl, v, ⟨fun _ hm => by simp at hm, fun l hl => ?_,
            fun _ hm => by simp at hm⟩, rfl⟩
          simp only [List.mem_singleton] at hl; subst hl
          exact fun hr => h1 ((hr₁' v).1 hr)
  | all ψ ih =>
    rename_i k
    obtain ⟨L₁, SP₁, r₁, hD₁, hE₁⟩ := ih
    let PA : DatalogProgram L₁ :=
      { numIDB := 1, arity := fun _ => free + k
        rules := [{ width := free + k + 1
                    head := ⟨0, fun j => .var (Fin.castSucc j)⟩
                    body := []
                    lits := [⟨false, .rel r₁ (fun j => .var (Fin.cast (by omega) j))⟩]
                    foGuards := [] }] }
    let PB : DatalogProgram (addRels L₁ PA.arity) :=
      { numIDB := 1, arity := fun _ => free + k
        rules := [{ width := free + k
                    head := ⟨0, fun j => .var j⟩
                    body := []
                    lits := [⟨false, .rel (.inr ⟨⟨0, rfl⟩⟩) (fun j => .var j)⟩]
                    foGuards := [] }] }
    let SP_end : StratifiedProg L₁ (addRels (addRels L₁ PA.arity) PB.arity) :=
      .cons PA (.cons PB (.nil _))
    refine ⟨_, SP₁.append SP_end, .inr ⟨⟨0, rfl⟩⟩,
      StratifiedProg.isSDatalog_append hD₁ ⟨?_, ?_, trivial⟩, fun M inst v => ?_⟩
    · intro r hr; simp only [PA, List.mem_singleton] at hr; subst hr
      exact ⟨fun _ h => by simp at h, rfl⟩
    · intro r hr; simp only [PB, List.mem_singleton] at hr; subst hr
      exact ⟨fun _ h => by simp at h, rfl⟩
    · rw [StratifiedProg.eval_append]
      let inst₁ := @StratifiedProg.eval _ _ SP₁ M inst
      let instA := @addRelsStruct _ _ PA.arity M inst₁ (@DatalogProgram.lfp _ PA M inst₁)
      change v ∈ @DatalogProgram.lfp _ PB M instA 0 ↔ flatEval ψ.all v
      have hlfpB : @DatalogProgram.lfp _ PB M instA =
          @DatalogProgram.step _ PB M instA (@DatalogProgram.lfp _ PB M instA) :=
        (@DatalogProgram.step _ PB M instA).map_lfp.symm
      have hlfpA : @DatalogProgram.lfp _ PA M inst₁ =
          @DatalogProgram.step _ PA M inst₁ (@DatalogProgram.lfp _ PA M inst₁) :=
        (@DatalogProgram.step _ PA M inst₁).map_lfp.symm
      have hadd : free + (k + 1) = free + k + 1 := by omega
      have hA : v ∈ @DatalogProgram.lfp _ PA M inst₁ 0 ↔
          ∃ y : M, ¬ flatEval ψ (Fin.snoc (α := fun _ => M) v y ∘ Fin.cast hadd) := by
        rw [hlfpA, DatalogProgram.mem_step_iff]
        simp only [PA, List.mem_singleton]
        constructor
        · rintro ⟨_, rfl, w, hw, hh⟩
          have hweq : ∀ q : Fin (free + k), w (Fin.castSucc q) = v q := fun q =>
            congrFun (eq_of_heq (Sigma.ext_iff.mp hh).2) q
          have hlit := hw.2.1 _ List.mem_cons_self
          simp only [Literal.realize_mk, Bool.false_eq_true, ↓reduceIte, AtomFormula.realize_rel,
            Term.realize_var] at hlit
          refine ⟨w (Fin.last (free + k)), fun hψ => hlit ?_⟩
          rw [hE₁ M]
          convert hψ using 1
          funext j
          change w (Fin.cast hadd j) =
            Fin.snoc (α := fun _ => M) v (w (Fin.last (free + k))) (Fin.cast hadd j)
          generalize Fin.cast hadd j = j'
          refine Fin.lastCases ?_ (fun q => ?_) j'
          · simp
          · simp [hweq]
        · rintro ⟨y, hy⟩
          refine ⟨_, rfl, Fin.snoc v y, ⟨fun _ hm => by simp at hm, fun l hl => ?_,
            fun _ hm => by simp at hm⟩, ?_⟩
          · simp only [List.mem_singleton] at hl; subst hl
            simp only [Literal.realize_mk, Bool.false_eq_true, ↓reduceIte, AtomFormula.realize_rel,
              Term.realize_var]
            intro h1
            rw [hE₁ M] at h1
            exact hy h1
          · refine Sigma.ext rfl (heq_of_eq (funext fun q => ?_))
            exact Fin.snoc_castSucc (α := fun _ => M) y v q
      have hSnoc : ∀ y : M, flatEval ψ (Fin.snoc (α := fun _ => M) v y ∘ Fin.cast hadd) ↔
          ψ.Realize (v ∘ Fin.castAdd k) (Fin.snoc (α := fun _ => M) (v ∘ Fin.natAdd free) y) := by
        intro y; rw [flatEval_def]
        refine iff_of_eq (congrArg₂ ψ.Realize ?_ ?_)
        · funext i
          have hi : Fin.cast hadd (Fin.castAdd (k + 1) i) = Fin.castSucc (Fin.castAdd k i) :=
            Fin.ext rfl
          change Fin.snoc (α := fun _ => M) v y (Fin.cast hadd (Fin.castAdd (k + 1) i)) =
            v (Fin.castAdd k i)
          rw [hi, Fin.snoc_castSucc]
        · funext j
          refine Fin.lastCases ?_ (fun j₀ => ?_) j
          · have hj : Fin.cast hadd (Fin.natAdd free (Fin.last k)) = Fin.last (free + k) :=
              Fin.ext (by simp)
            change Fin.snoc (α := fun _ => M) v y (Fin.cast hadd (Fin.natAdd free (Fin.last k))) =
              Fin.snoc (α := fun _ => M) (v ∘ Fin.natAdd free) y (Fin.last k)
            rw [hj, Fin.snoc_last, Fin.snoc_last]
          · have hj : Fin.cast hadd (Fin.natAdd free (Fin.castSucc j₀)) =
                Fin.castSucc (Fin.natAdd free j₀) := Fin.ext (by simp)
            change Fin.snoc (α := fun _ => M) v y
                (Fin.cast hadd (Fin.natAdd free (Fin.castSucc j₀))) =
              Fin.snoc (α := fun _ => M) (v ∘ Fin.natAdd free) y (Fin.castSucc j₀)
            rw [hj, Fin.snoc_castSucc, Fin.snoc_castSucc]
            rfl
      have hB' : v ∈ @DatalogProgram.lfp _ PB M instA 0 ↔
          ¬ (v ∈ @DatalogProgram.lfp _ PA M inst₁ 0) := by
        rw [hlfpB, DatalogProgram.mem_step_iff]
        simp only [PB, List.mem_singleton]
        constructor
        · rintro ⟨_, rfl, w, hw, hh⟩
          have hweq : w = v := funext fun j => congrFun (eq_of_heq (Sigma.ext_iff.mp hh).2) j
          subst hweq
          have hlit := hw.2.1 _ List.mem_cons_self
          exact hlit
        · intro hv
          refine ⟨_, rfl, v, ⟨fun _ hm => by simp at hm, fun l hl => ?_,
            fun _ hm => by simp at hm⟩, rfl⟩
          simp only [List.mem_singleton] at hl; subst hl
          exact hv
      rw [hB', hA]
      simp only [flatEval_def, BoundedFormula.realize_all, not_exists, not_not]
      exact forall_congr' fun y => hSnoc y

/-- Eliminate all `foGuards` from a single `DATALOG*` stratum by prepending `S-DATALOG` strata,
keeping the exact same IDB signature `(Π.numIDB, Π.arity)` definitionally. -/
private theorem elim_foGuards_stratum.{w', u', v'} {L : Language.{u', v'}}
    (P : DatalogProgram L) (hStar : P.IsDatalogStar) :
    ∃ (L_pre : Language.{u', v'}) (SP_pre : StratifiedProg L L_pre)
      (rules' : List (DatalogRule L_pre P.arity)),
      SP_pre.IsSDatalog ∧
      (⟨P.numIDB, P.arity, rules'⟩ : DatalogProgram L_pre).IsDatalog ∧
      ∀ (M : Type w') [inst : L.Structure M],
        let _ := @StratifiedProg.eval _ _ SP_pre M inst
        (⟨P.numIDB, P.arity, rules'⟩ : DatalogProgram L_pre).lfp M = P.lfp M := by
  suffices h : ∀ k : ℕ, ∀ {L₀ : Language.{u', v'}} (P₀ : DatalogProgram L₀),
      P₀.IsDatalogStar →
      (P₀.rules.map (fun r => r.foGuards.length)).sum ≤ k →
      ∃ (L_pre : Language.{u', v'}) (SP_pre : StratifiedProg L₀ L_pre)
        (rules' : List (DatalogRule L_pre P₀.arity)),
        SP_pre.IsSDatalog ∧
        (⟨P₀.numIDB, P₀.arity, rules'⟩ : DatalogProgram L_pre).IsDatalog ∧
        ∀ (M : Type w') [inst : L₀.Structure M],
          let _ := @StratifiedProg.eval _ _ SP_pre M inst
          (⟨P₀.numIDB, P₀.arity, rules'⟩ : DatalogProgram L_pre).lfp M = P₀.lfp M from
    h _ P hStar le_rfl
  intro k
  induction k with
  | zero =>
    intro L₀ P₀ hStar₀ hk
    have hLit : ∀ r ∈ P₀.rules, r.HasOnlyLiteralGuards := fun r hr => by
      have hlen : r.foGuards.length ≤ (P₀.rules.map (fun r => r.foGuards.length)).sum :=
        le_sum_of_mem_strat (List.mem_map.mpr ⟨r, hr, rfl⟩)
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨L₀, .nil L₀, P₀.rules, trivial, fun r hr => ⟨hStar₀ r hr, hLit r hr⟩,
      fun _ _ => congrArg _ (by cases P₀; rfl)⟩
  | succ k ih =>
    classical
    intro L₀ P₀ hStar₀ hk
    by_cases hAllLit : ∀ r ∈ P₀.rules, r.HasOnlyLiteralGuards
    · exact ⟨L₀, .nil L₀, P₀.rules, trivial, fun r hr => ⟨hStar₀ r hr, hAllLit r hr⟩,
        fun _ _ => congrArg _ (by cases P₀; rfl)⟩
    · push Not at hAllLit
      obtain ⟨r₀, hr₀, hne⟩ := hAllLit
      obtain ⟨φ, hφ⟩ := List.exists_mem_of_ne_nil r₀.foGuards hne
      obtain ⟨L₁, SP₁, relφ, hSD₁, hEval₁⟩ := boundedFormula_to_sdatalog.{w', u', v'} φ
      let mapRule (f : L₀ →ᴸ L₁) (r : DatalogRule L₀ P₀.arity) : DatalogRule L₁ P₀.arity :=
        { width := r.width
          head := ⟨r.head.rel, fun j => f.onTerm (r.head.args j)⟩
          body := r.body.map fun α => ⟨α.bound, α.rel, fun j => f.onTerm (α.args j)⟩
          lits := r.lits.map fun l =>
            ⟨l.pos, match l.atom with
              | .equal t₁ t₂ => .equal (f.onTerm t₁) (f.onTerm t₂)
              | .rel rs args => .rel (f.onRelation rs) (fun j => f.onTerm (args j))⟩
          foGuards := r.foGuards.map f.onFormula }
      let rwRule (r : DatalogRule L₀ P₀.arity) : DatalogRule L₁ P₀.arity :=
        let r1 := mapRule SP₁.inc r
        { width := r.width
          head := r1.head
          body := r1.body
          lits := if h : r = r₀ then
            ⟨true, .rel relφ (fun j => .var (Fin.cast (by rw [h]; omega) j))⟩ :: r1.lits
          else r1.lits
          foGuards := if h : r = r₀ then
            (r.foGuards.erase (h ▸ φ)).map SP₁.inc.onFormula
          else r1.foGuards }
      let P₁ : DatalogProgram L₁ := ⟨P₀.numIDB, P₀.arity, P₀.rules.map rwRule⟩
      have hStar₁ : P₁.IsDatalogStar := by
        intro r' hr'
        simp only [P₁, List.mem_map] at hr'
        obtain ⟨r, hr, rfl⟩ := hr'
        intro α' hα'
        obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
        exact hStar₀ r hr α hα
      have hSumLt : (P₁.rules.map (fun r => r.foGuards.length)).sum <
          (P₀.rules.map (fun r => r.foGuards.length)).sum := by
        simp only [P₁, List.map_map]
        have hle : ∀ r, (rwRule r).foGuards.length ≤ r.foGuards.length := by
          intro r
          dsimp only [rwRule]
          split_ifs with heq
          · subst heq; simp only [List.length_map]; exact List.length_erase_le
          · simp [mapRule]
        have hlt : (rwRule r₀).foGuards.length < r₀.foGuards.length := by
          dsimp only [rwRule]
          simp only [↓reduceDIte, List.length_map]
          rw [List.length_erase_of_mem hφ]
          have := List.length_pos_of_mem hφ; omega
        have hSumAux : ∀ (rs : List (DatalogRule L₀ P₀.arity)),
            (rs.map (fun x => (rwRule x).foGuards.length)).sum ≤
              (rs.map (fun x => x.foGuards.length)).sum := by
          intro rs
          induction rs with
          | nil => simp
          | cons a as iha =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (hle a) iha
        have hStrict : ∀ (rs : List (DatalogRule L₀ P₀.arity)), r₀ ∈ rs →
            (rs.map (fun x => (rwRule x).foGuards.length)).sum <
              (rs.map (fun x => x.foGuards.length)).sum := by
          intro rs hrs
          induction rs with
          | nil => simp at hrs
          | cons r rs ihs =>
            simp only [List.mem_cons] at hrs
            simp only [List.map_cons, List.sum_cons]
            rcases hrs with rfl | hrs
            · have := hSumAux rs; omega
            · have := hle r; have := ihs hrs; omega
        exact hStrict P₀.rules hr₀
      have hLfp₁ : ∀ (M : Type w') [inst : L₀.Structure M],
          @DatalogProgram.lfp _ P₁ M (@StratifiedProg.eval _ _ SP₁ M inst) = P₀.lfp M := by
        intro M inst
        let _ : L₁.Structure M := @StratifiedProg.eval _ _ SP₁ M inst
        have _ : SP₁.inc.IsExpansionOn M := @StratifiedProg.eval_inc_isExpansionOn _ _ SP₁ M inst
        have hstep : P₁.step M = P₀.step M := by
          apply OrderHom.ext; funext R i; ext t
          simp only [DatalogProgram.mem_step_iff]
          have hBodyMap : ∀ (r : DatalogRule L₀ P₀.arity) (v : Fin r.width → M),
              (mapRule SP₁.inc r).BodyHolds R v ↔ r.BodyHolds R v := fun r v => by
            constructor
            · intro hb
              refine ⟨fun α hα u => ?_, fun l hl => ?_, fun ψ hψ => ?_⟩
              · have := hb.1 _ (List.mem_map.mpr ⟨α, hα, rfl⟩) u
                simpa [RevisedAtom.holds_def, LHom.realize_onTerm] using this
              · have := hb.2.1 _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
                cases l with
                | mk pos atom =>
                  cases atom with
                  | equal t₁ t₂ =>
                    cases pos <;>
                      simpa [Literal.realize_mk, AtomFormula.realize_equal, LHom.realize_onTerm]
                        using this
                  | rel rs args =>
                    cases pos <;>
                      simpa [Literal.realize_mk, AtomFormula.realize_rel, LHom.realize_onTerm,
                        LHom.map_onRelation] using this
              · have := hb.2.2 _ (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
                rwa [LHom.realize_onFormula] at this
            · intro hb
              refine ⟨fun α' hα' u => ?_, fun l' hl' => ?_, fun ψ' hψ' => ?_⟩
              · obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
                simpa [RevisedAtom.holds_def, LHom.realize_onTerm] using hb.1 α hα u
              · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
                have := hb.2.1 l hl
                cases l with
                | mk pos atom =>
                  cases atom with
                  | equal t₁ t₂ =>
                    cases pos <;>
                      simpa [Literal.realize_mk, AtomFormula.realize_equal, LHom.realize_onTerm]
                        using this
                  | rel rs args =>
                    cases pos <;>
                      simpa [Literal.realize_mk, AtomFormula.realize_rel, LHom.realize_onTerm,
                        LHom.map_onRelation] using this
              · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hψ'
                rw [LHom.realize_onFormula]; exact hb.2.2 ψ hψ
          have hFlatφ : ∀ v : Fin r₀.width → M, flatEval φ (v ∘ Fin.cast (by omega)) ↔
              φ.Realize v := fun v => by
            change BoundedFormula.Realize φ _ _ ↔ BoundedFormula.Realize φ v default
            exact iff_of_eq (congrArg₂ (BoundedFormula.Realize (M := M) φ)
              (funext fun _ => rfl) (Subsingleton.elim _ _))
          constructor
          · rintro ⟨r', hr', v, hbody, hhead⟩
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
            refine ⟨r, hr, v, ?_, ?_⟩
            · by_cases heq : r = r₀
              · subst heq
                have hlit0 := hbody.2.1
                  ⟨true, .rel relφ (fun j => .var (Fin.cast (by change r.width + 0 = r.width; omega)
                    j))⟩
                  (by dsimp only [rwRule]; simp only [↓reduceDIte]; exact List.mem_cons_self)
                simp only [Literal.realize_mk, ↓reduceIte, AtomFormula.realize_rel,
                  Term.realize_var] at hlit0
                have hφv : φ.Realize v := (hFlatφ v).1 ((@hEval₁ M inst _).1 hlit0)
                have hmr : (mapRule SP₁.inc r).BodyHolds R v :=
                  ⟨hbody.1, fun l hl => hbody.2.1 l (by
                      dsimp only [rwRule]; simp only [↓reduceDIte]
                      exact List.mem_cons_of_mem _ hl),
                  fun ψ' hψ' => by
                    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hψ'
                    by_cases hψφ : ψ = φ
                    · subst hψφ
                      rw [LHom.realize_onFormula]; exact hφv
                    · exact hbody.2.2 _ (by
                        dsimp only [rwRule]; simp only [↓reduceDIte]
                        exact List.mem_map.mpr ⟨ψ, (List.mem_erase_of_ne hψφ).mpr hψ, rfl⟩)⟩
                exact (hBodyMap r v).1 hmr
              · have hmr : (mapRule SP₁.inc r).BodyHolds R v :=
                  ⟨hbody.1, fun l hl => hbody.2.1 l
                    (by dsimp only [rwRule]; simp only [heq, ↓reduceDIte]; exact hl),
                   fun ψ hψ => hbody.2.2 ψ
                    (by dsimp only [rwRule]; simp only [heq, ↓reduceDIte]; exact hψ)⟩
                exact (hBodyMap r v).1 hmr
            · simpa [rwRule, mapRule, LHom.realize_onTerm] using hhead
          · rintro ⟨r, hr, v, hbody, hhead⟩
            refine ⟨rwRule r, List.mem_map.mpr ⟨r, hr, rfl⟩, v, ?_, ?_⟩
            · have hmr := (hBodyMap r v).2 hbody
              by_cases heq : r = r₀
              · subst heq
                refine ⟨hmr.1, fun l hl => ?_, fun ψ' hψ' => ?_⟩
                · dsimp only [rwRule] at hl
                  simp only [↓reduceDIte, List.mem_cons] at hl
                  rcases hl with rfl | hl
                  · simp only [Literal.realize_mk, ↓reduceIte, AtomFormula.realize_rel,
                      Term.realize_var]
                    exact (@hEval₁ M inst _).2 ((hFlatφ v).2 (hbody.2.2 φ hφ))
                  · exact hmr.2.1 l hl
                · dsimp only [rwRule] at hψ'
                  simp only [↓reduceDIte] at hψ'
                  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hψ'
                  rw [LHom.realize_onFormula]
                  exact hbody.2.2 ψ (List.mem_of_mem_erase hψ)
              · refine ⟨hmr.1, fun l hl => ?_, fun ψ hψ => ?_⟩
                · dsimp only [rwRule] at hl; simp only [heq, ↓reduceDIte] at hl; exact hmr.2.1 l hl
                · dsimp only [rwRule] at hψ; simp only [heq, ↓reduceDIte] at hψ; exact hmr.2.2 ψ hψ
            · simpa [rwRule, mapRule, LHom.realize_onTerm] using hhead
        rw [DatalogProgram.lfp_def, DatalogProgram.lfp_def, hstep]
      obtain ⟨L_pre, SP₂, rules', hSD₂, hDat', hLfp₂⟩ := ih P₁ hStar₁ (by omega)
      refine ⟨L_pre, SP₁.append SP₂, rules', StratifiedProg.isSDatalog_append hSD₁ hSD₂, hDat',
        fun M inst => ?_⟩
      dsimp only
      rw [StratifiedProg.eval_append]
      exact (@hLfp₂ M (@StratifiedProg.eval _ _ SP₁ M inst)).trans (hLfp₁ M)

/-- Every `S-DATALOG*` stratified program can be translated to an `S-DATALOG` program whose output
structure expands the original output structure along a language homomorphism `h`. -/
private theorem sdatalogStar_prog_to_sdatalog.{w', u', v'} {L L_out : Language.{u', v'}}
    (SP : StratifiedProg L L_out) (hStar : SP.IsSDatalogStar) :
    ∃ (L_out' : Language.{u', v'}) (SP' : StratifiedProg L L_out') (h : L_out →ᴸ L_out'),
      SP'.IsSDatalog ∧
      ∀ (M : Type w') [inst : L.Structure M],
        @LHom.IsExpansionOn _ _ h M (@StratifiedProg.eval _ _ SP M inst)
          (@StratifiedProg.eval _ _ SP' M inst) := by
  induction SP with
  | nil L₀ =>
    exact ⟨L₀, .nil L₀, LHom.id L₀, trivial, fun M inst => @LHom.id_isExpansionOn _ M inst⟩
  | cons P rest ih =>
    rename_i L₀ L_out
    obtain ⟨L_pre, SP_pre, rules', hSD_pre, hDat', hLfp'⟩ :=
      elim_foGuards_stratum.{w', u', v'} P hStar.1
    obtain ⟨L₂, SP_rest, h_rest, hSD_rest, hExp_rest⟩ := ih hStar.2
    let P' : DatalogProgram L_pre := ⟨P.numIDB, P.arity, rules'⟩
    let fMid : addRels L₀ P.arity →ᴸ addRels L_pre P'.arity :=
      liftAddRels SP_pre.inc P.arity
    let SP_rest' : StratifiedProg (addRels L_pre P'.arity)
      (SP_rest.targetLang (addRels L_pre P'.arity)) :=
      SP_rest.map fMid
    let SP_total := SP_pre.append (.cons P' SP_rest')
    refine ⟨_, SP_total, (SP_rest.mapHom fMid).comp h_rest,
      StratifiedProg.isSDatalog_append hSD_pre ⟨hDat', StratifiedProg.isSDatalog_map fMid hSD_rest⟩,
      fun M inst => ?_⟩
    let instPre := @StratifiedProg.eval _ _ SP_pre M inst
    have hExpPre : @LHom.IsExpansionOn _ _ SP_pre.inc M inst instPre :=
      @StratifiedProg.eval_inc_isExpansionOn _ _ SP_pre M inst
    have hlfp : @DatalogProgram.lfp _ P' M instPre = @DatalogProgram.lfp _ P M inst := hLfp' M
    let instMid₁ := @addRelsStruct _ _ P.arity M inst (@DatalogProgram.lfp _ P M inst)
    let instMid₂ := @addRelsStruct _ _ P'.arity M instPre (@DatalogProgram.lfp _ P' M instPre)
    have hExpMid : @LHom.IsExpansionOn _ _ fMid M instMid₁ instMid₂ := by
      change @LHom.IsExpansionOn _ _ (liftAddRels SP_pre.inc P.arity) M instMid₁
        (@addRelsStruct _ _ P.arity M instPre (@DatalogProgram.lfp _ P' M instPre))
      rw [hlfp]
      exact @liftAddRels_isExpansionOn _ _ SP_pre.inc _ P.arity M inst instPre hExpPre
        (@DatalogProgram.lfp _ P M inst)
    have h1 := @hExp_rest M instMid₁
    have h2 := @StratifiedProg.eval_map_isExpansionOn _ _ _ fMid SP_rest M instMid₁ instMid₂ hExpMid
    have hEvalTot : @StratifiedProg.eval _ _ SP_total M inst =
        @StratifiedProg.eval _ _ SP_rest' M instMid₂ := by
      simp only [SP_total, StratifiedProg.eval_append, StratifiedProg.eval]
    rw [hEvalTot]
    exact @lhom_isExpansionOn_comp _ _ _ h_rest (SP_rest.mapHom fMid) M
      (@StratifiedProg.eval _ _ rest M instMid₁)
      (@StratifiedProg.eval _ _ SP_rest M instMid₁)
      (@StratifiedProg.eval _ _ SP_rest' M instMid₂) h1 h2

/-- **Proposition 3** (`pro:S-DALG=S-DALG^*`, `revisedhorn.tex:821-870`):
`S-DATALOG` and `S-DATALOG*` have the same expressive power on all structures. -/
theorem prop3_sdatalog_equiv_sdatalogStar {free : ℕ} (F : StratifiedFormula L free)
    (hStar : F.IsSDatalogStar) :
    ∃ F' : StratifiedFormula L free,
      F'.IsSDatalog ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M), F'.Realize a ↔ F.Realize a := by
  obtain ⟨L₁, SP₁, h₁, hSD₁, hExp₁⟩ :=
    sdatalogStar_prog_to_sdatalog.{w, u, v} F.prefixProg hStar.1
  let P_lifted := mapDatalogProgram h₁ F.final.prog
  have hStarLifted : P_lifted.IsDatalogStar := isDatalogStar_mapDatalogProgram h₁ hStar.2
  obtain ⟨L₂, SP₂, rules', hSD₂, hDat', hLfp'⟩ :=
    elim_foGuards_stratum.{w, u, v} P_lifted hStarLifted
  let P_final : DatalogProgram L₂ := ⟨P_lifted.numIDB, P_lifted.arity, rules'⟩
  refine ⟨⟨L₂, SP₁.append SP₂, ⟨P_final, F.final.target, F.final.arity_target⟩⟩,
    ⟨StratifiedProg.isSDatalog_append hSD₁ hSD₂, hDat'⟩, fun M inst a => ?_⟩
  rw [StratifiedFormula.realize_def, StratifiedFormula.realize_def, StratifiedProg.eval_append]
  let instOrig := @StratifiedProg.eval _ _ F.prefixProg M inst
  let inst₁ := @StratifiedProg.eval _ _ SP₁ M inst
  let inst₂ := @StratifiedProg.eval _ _ SP₂ M inst₁
  rw [@DatalogFormula.realize_def _ _ M inst₂, @DatalogFormula.realize_def _ _ M instOrig]
  have hExp : @LHom.IsExpansionOn _ _ h₁ M instOrig inst₁ := hExp₁ M
  have h1 := @hLfp' M inst₁
  have h2 := @lfp_mapDatalogProgram _ _ h₁ F.final.prog M instOrig inst₁ hExp
  have hstep1 := congrArg (· F.final.target) h1
  have hstep2 := congrArg (· F.final.target) h2
  change a ∘ Fin.cast F.final.arity_target ∈
      @DatalogProgram.lfp _ P_final M inst₂ F.final.target ↔
    a ∘ Fin.cast F.final.arity_target ∈ @DatalogProgram.lfp _ F.final.prog M instOrig F.final.target
  rw [hstep1, hstep2]

end Prop3

/-! ### 0-ary Body Atom Elimination on Nonempty Structures (`revisedhorn.tex:614-624`) -/

section NullaryElim

variable {L : Language.{u, v}}

/-- Lift every IDB symbol of arity `0` to arity `1`, replacing 0-ary atoms with 1-ary atoms
applied to a fresh dummy variable (head or body). On nonempty structures, the 1-ary lifted IDB
holds of every element iff the original 0-ary IDB held (`revisedhorn.tex:614-624`). -/
theorem elim_nullary_idb_body (P : DatalogProgram L) :
    ∃ (P' : DatalogProgram L)
      (hnum : P'.numIDB = P.numIDB)
      (har : ∀ i : Fin P.numIDB, P'.arity (Fin.cast hnum.symm i) =
        if P.arity i = 0 then 1 else P.arity i),
      (∀ i, 0 < P'.arity i) ∧
      (P.IsDatalog → P'.IsDatalog) ∧
      (P.IsDatalogStar → P'.IsDatalogStar) ∧
      (P.IsDatalogR → P'.IsDatalogR) ∧
      ∀ (M : Type w) [L.Structure M] [Nonempty M] (i : Fin P.numIDB),
        (∀ h0 : P.arity i = 0, ∀ x : M,
          (fun _ : Fin (P'.arity (Fin.cast hnum.symm i)) => x) ∈ P'.lfp M (Fin.cast hnum.symm i) ↔
            (fun j : Fin (P.arity i) => (h0 ▸ j).elim0) ∈ P.lfp M i) ∧
        (∀ hne : P.arity i ≠ 0, ∀ t : Fin (P.arity i) → M,
          t ∘ Fin.cast (by rw [har i]; simp [hne]) ∈
              P'.lfp M (Fin.cast hnum.symm i) ↔
            t ∈ P.lfp M i) := by
  let ar' : Fin P.numIDB → ℕ := fun i => if P.arity i = 0 then 1 else P.arity i
  have har'_pos : ∀ i, 0 < ar' i := fun i => by
    dsimp only [ar']; split_ifs with h <;> omega
  have har'_ne : ∀ {i}, P.arity i ≠ 0 → ar' i = P.arity i := fun h => by
    dsimp only [ar']; exact ite_eq_right_iff.mpr fun h0 => absurd h0 h
  let liftAtom {w : ℕ} (dummy : L.Term (Fin w)) (a : RelAtom L P.arity (Fin w)) :
      RelAtom L ar' (Fin w) :=
    ⟨a.rel, fun j => if h0 : P.arity a.rel = 0 then dummy
      else a.args (Fin.cast (har'_ne h0) j)⟩
  let liftRev {w : ℕ} (dummy : L.Term (Fin w)) (α : RevisedAtom L P.arity (Fin w)) :
      RevisedAtom L ar' (Fin w) :=
    ⟨α.bound, α.rel, fun j => if h0 : P.arity α.rel = 0 then dummy.relabel Sum.inl
      else α.args (Fin.cast (har'_ne h0) j)⟩
  let liftRule (r : DatalogRule L P.arity) : DatalogRule L ar' :=
    let w' := r.width + 1
    let liftV : Fin r.width → Fin w' := Fin.castSucc
    let dummy : L.Term (Fin w') := .var (Fin.last r.width)
    let liftHeadAtom : RelAtom L P.arity (Fin w') :=
      ⟨r.head.rel, fun j => (r.head.args j).relabel liftV⟩
    { width := w'
      head := liftAtom dummy liftHeadAtom
      body := r.body.map fun α =>
        liftRev dummy ⟨α.bound, α.rel, fun j => (α.args j).relabel (Sum.map liftV id)⟩
      lits := r.lits.map (Literal.relabel liftV)
      foGuards := r.foGuards.map (Formula.relabel liftV) }
  let P' : DatalogProgram L := ⟨P.numIDB, ar', P.rules.map liftRule⟩
  refine ⟨P', rfl, fun _ => rfl, har'_pos, ?_, ?_, ?_, fun M _ hne => ?_⟩
  · intro hD r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨hat, hlit⟩ := hD r hr
    refine ⟨fun α' hα' => ?_, ?_⟩
    · obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
      exact hat α hα
    · change r.foGuards.map _ = []
      rw [hlit]; rfl
  · intro hS r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    intro α' hα'
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
    exact hS r hr α hα
  · intro hR r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    change r.foGuards.map _ = []
    rw [hR r hr]; rfl
  · -- Relate `P'.lfp M` and `P.lfp M` by direct pre-fixed point comparison!
    obtain ⟨x₀⟩ := hne
    let encode (R : RelInterp P.arity M) : RelInterp ar' M := fun i =>
      if h0 : P.arity i = 0 then
        {t | (fun j : Fin (P.arity i) => (h0 ▸ j).elim0) ∈ R i}
      else
        {t | t ∘ Fin.cast (har'_ne h0).symm ∈ R i}
    let decodeAll (S : RelInterp ar' M) : RelInterp P.arity M := fun i =>
      if h0 : P.arity i = 0 then
        {t | ∀ x : M, (fun _ : Fin (ar' i) => x) ∈ S i}
      else
        {t | t ∘ Fin.cast (har'_ne h0) ∈ S i}
    have hlfp_P : P.lfp M = P.step M (P.lfp M) := (P.step M).map_lfp.symm
    have hlfp_P' : P'.lfp M = P'.step M (P'.lfp M) := (P'.step M).map_lfp.symm
    have hBodyEnc : ∀ (R : RelInterp P.arity M) (r : DatalogRule L P.arity)
        (v : Fin r.width → M) (y : M),
        (liftRule r).BodyHolds (encode R) (Fin.snoc v y) ↔ r.BodyHolds R v := by
      intro R r v y
      have hcomp : (Fin.snoc v y : Fin (r.width + 1) → M) ∘ Fin.castSucc = v :=
        funext fun j => Fin.snoc_castSucc (α := fun _ => M) y v j
      constructor
      · intro hb
        refine ⟨fun α hα u => ?_, fun l hl => ?_, fun φ hφ => ?_⟩
        · have h1 := hb.1 _ (List.mem_map.mpr ⟨α, hα, rfl⟩) u
          dsimp only [liftRev, encode] at h1 ⊢
          by_cases h0 : P.arity α.rel = 0
          · simp only [h0, ↓reduceDIte] at h1
            change (fun j : Fin (P.arity α.rel) => (h0 ▸ j).elim0) ∈ R α.rel at h1
            convert h1 using 1; funext j; exact (h0 ▸ j).elim0
          · simp only [h0, ↓reduceDIte] at h1
            change _ ∈ R α.rel at h1
            convert h1 using 1; funext j
            simp only [Function.comp_def, Term.realize_relabel, Fin.cast_cast, Fin.cast_eq_self]
            congr 1; funext x; cases x with
            | inl a => exact (congrFun hcomp a).symm
            | inr b => rfl
        · have h1 := hb.2.1 _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
          simpa [Literal.realize_relabel, hcomp] using h1
        · have h1 := hb.2.2 _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩)
          simpa [Formula.realize_relabel, hcomp] using h1
      · intro hb
        refine ⟨fun α' hα' u => ?_, fun l' hl' => ?_, fun φ' hφ' => ?_⟩
        · obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
          have h1 := hb.1 α hα u
          dsimp only [liftRev, encode]
          by_cases h0 : P.arity α.rel = 0
          · simp only [h0, ↓reduceDIte]
            change (fun j : Fin (P.arity α.rel) => (h0 ▸ j).elim0) ∈ R α.rel
            convert h1 using 1; funext j; exact (h0 ▸ j).elim0
          · simp only [h0, ↓reduceDIte]
            change _ ∈ R α.rel
            convert h1 using 1; funext j
            simp only [Function.comp_def, Term.realize_relabel, Fin.cast_cast, Fin.cast_eq_self]
            congr 1; funext x; cases x with
            | inl a => exact congrFun hcomp a
            | inr b => rfl
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
          simpa [Literal.realize_relabel, hcomp] using hb.2.1 l hl
        · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
          simpa [Formula.realize_relabel, hcomp] using hb.2.2 φ hφ
    have hPre₁ : P'.step M (encode (P.lfp M)) ≤ encode (P.lfp M) := by
      intro i t ht
      rw [DatalogProgram.mem_step_iff] at ht
      obtain ⟨r', hr', w, hbody, hhead⟩ := ht
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      have hrel : r.head.rel = i := congrArg Sigma.fst hhead
      subst hrel
      have hw : w = Fin.snoc (w ∘ Fin.castSucc) (w (Fin.last r.width)) := by
        funext j; exact Fin.lastCases (by simp) (fun q => by simp) j
      rw [hw] at hbody hhead
      have hb := (hBodyEnc (P.lfp M) r (w ∘ Fin.castSucc) (w (Fin.last r.width))).1 hbody
      dsimp only [encode]
      split_ifs with h0
      · change _ ∈ P.lfp M r.head.rel
        rw [hlfp_P, DatalogProgram.mem_step_iff]
        exact ⟨r, hr, w ∘ Fin.castSucc, hb,
          Sigma.ext rfl (heq_of_eq (funext fun j => (h0 ▸ j).elim0))⟩
      · change t ∘ Fin.cast (har'_ne h0).symm ∈ P.lfp M r.head.rel
        rw [hlfp_P, DatalogProgram.mem_step_iff]
        refine ⟨r, hr, w ∘ Fin.castSucc, hb, Sigma.ext rfl (heq_of_eq (funext fun j => ?_))⟩
        have h2 := congrFun (eq_of_heq (Sigma.ext_iff.mp hhead).2) (Fin.cast (har'_ne h0).symm j)
        dsimp only [liftRule, liftAtom] at h2
        simp only [h0, ↓reduceDIte, Fin.cast_cast, Fin.cast_eq_self] at h2
        have hcomp : (Fin.snoc (w ∘ Fin.castSucc) (w (Fin.last r.width)) :
            Fin (r.width + 1) → M) ∘ Fin.castSucc = w ∘ Fin.castSucc :=
          funext fun q => Fin.snoc_castSucc (α := fun _ => M) _ _ q
        simpa [Term.realize_relabel, hcomp] using h2
    have hLe₁ : P'.lfp M ≤ encode (P.lfp M) := (P'.step M).lfp_le hPre₁
    have hPre₂ : P.step M (decodeAll (P'.lfp M)) ≤ decodeAll (P'.lfp M) := by
      intro i t ht
      rw [DatalogProgram.mem_step_iff] at ht
      obtain ⟨r, hr, v, hbody, hhead⟩ := ht
      have hrel : r.head.rel = i := (Sigma.ext_iff.mp hhead).1
      subst hrel
      have hb' : ∀ y : M, (liftRule r).BodyHolds (P'.lfp M) (Fin.snoc v y) := by
        intro y
        have hcomp : (Fin.snoc v y : Fin (r.width + 1) → M) ∘ Fin.castSucc = v :=
          funext fun j => Fin.snoc_castSucc (α := fun _ => M) y v j
        refine ⟨fun α' hα' u => ?_, fun l' hl' => ?_, fun φ' hφ' => ?_⟩
        · obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hα'
          have h1 := hbody.1 α hα u
          dsimp only [liftRev, decodeAll] at h1 ⊢
          by_cases h0 : P.arity α.rel = 0
          · simp only [h0, ↓reduceDIte] at h1 ⊢
            change ∀ x : M, (fun _ : Fin (ar' α.rel) => x) ∈ P'.lfp M α.rel at h1
            convert h1 y using 1; funext j
            simp [Fin.snoc_last]
          · simp only [h0, ↓reduceDIte] at h1 ⊢
            change _ ∈ P'.lfp M α.rel at h1
            convert h1 using 1; funext j
            simp only [Function.comp_def, Term.realize_relabel]
            congr 1; funext x; cases x with
            | inl a => exact congrFun hcomp a
            | inr b => rfl
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
          simpa [Literal.realize_relabel, hcomp] using hbody.2.1 l hl
        · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
          simpa [Formula.realize_relabel, hcomp] using hbody.2.2 φ hφ
      dsimp only [decodeAll]
      split_ifs with h0
      · change ∀ x : M, (fun _ : Fin (ar' r.head.rel) => x) ∈ P'.lfp M r.head.rel
        intro y
        rw [hlfp_P', DatalogProgram.mem_step_iff]
        refine ⟨liftRule r, List.mem_map.mpr ⟨r, hr, rfl⟩, Fin.snoc v y, hb' y, ?_⟩
        refine Sigma.ext rfl (heq_of_eq (funext fun _ => ?_))
        dsimp only [liftRule, liftAtom]
        simp [h0, Fin.snoc_last]
      · change t ∘ Fin.cast (har'_ne h0) ∈ P'.lfp M r.head.rel
        rw [hlfp_P', DatalogProgram.mem_step_iff]
        refine ⟨liftRule r, List.mem_map.mpr ⟨r, hr, rfl⟩, Fin.snoc v x₀, hb' x₀, ?_⟩
        refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
        dsimp only [liftRule, liftAtom]
        simp only [h0, ↓reduceDIte]
        have h2 := congrFun (eq_of_heq (Sigma.ext_iff.mp hhead).2) (Fin.cast (har'_ne h0) j)
        have hcomp : (Fin.snoc v x₀ : Fin (r.width + 1) → M) ∘ Fin.castSucc = v :=
          funext fun q => Fin.snoc_castSucc (α := fun _ => M) _ _ q
        simpa [Term.realize_relabel, hcomp] using h2
    have hLe₂ : P.lfp M ≤ decodeAll (P'.lfp M) := (P.step M).lfp_le hPre₂
    intro i
    refine ⟨fun h0 x => ⟨fun hx => ?_, fun hx => ?_⟩, fun hne t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · have h1 := hLe₁ i hx
      dsimp only [encode] at h1
      simp only [h0, ↓reduceDIte] at h1
      exact h1
    · have h2 := hLe₂ i hx
      dsimp only [decodeAll] at h2
      simp only [h0, ↓reduceDIte] at h2
      exact h2 x
    · have h1 := hLe₁ i ht
      dsimp only [encode] at h1
      simp only [hne, ↓reduceDIte] at h1
      change (t ∘ Fin.cast _) ∘ Fin.cast _ ∈ P.lfp M i at h1
      simpa [Function.comp_def, Fin.cast_cast] using h1
    · have h2 := hLe₂ i ht
      dsimp only [decodeAll] at h2
      simp only [hne, ↓reduceDIte] at h2
      change t ∘ Fin.cast _ ∈ P'.lfp M i at h2
      simpa [Function.comp_def, Fin.cast_cast] using h2

end NullaryElim

end Papers.arxiv_2209_04837

