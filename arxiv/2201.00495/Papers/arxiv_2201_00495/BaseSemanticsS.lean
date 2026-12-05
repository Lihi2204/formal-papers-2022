module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Kiselyov, Jeremy Yallop, "let (rec)
   insertion without Effects, Lights or Magic", arXiv:2201.00495,
   https://arxiv.org/abs/2201.00495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00495.BaseSemantics
import Mathlib.Tactic.Ring

/-!
# Intensional `S` Semantics of `Base` (Fig. 3(d)) and Concrete `Base` Evaluations

This module formalizes the intensional `S` denotational semantics of `Base` (§2.1, `main.tex`
L540–575, Fig. 3(d)) in both AST form (`DS`, `mk*S`, `substS`, `bindS`, `bindRecS`, `evalBaseS`)
and literal Fig. 3(d) string form (`DStr`, `evalBaseStr`), proves their exact commutation via
`BaseExpr.pretty` (`evalBaseStr_eq_pretty`), proves location independence (`evalBaseS_locIndep`),
and establishes the exact `R` and `S` denotations of the paper's `Base` programs `baseT1`,
`baseSq`, `baseGib5`, and `baseAck2`.
-/

namespace Papers.arxiv_2201_00495

open OmegaCompletePartialOrder

public section

/-! ### Intensional `S` Semantics of `Base` (AST Form) -/

/-- Symbolic naming environment `Env_S = Nom ↣ Nom` for `S` semantics. -/
public abbrev EnvS : Type := DMap Name Name

/-- AST-valued symbolic denotation `D_S = Env_S → Loc → BaseExpr_⊥`. -/
public abbrev DS : Type := EnvS → Loc → Flat BaseExpr

/-- String-valued Fig. 3(d) symbolic denotation `D_S^{str} = Env_S → Loc → String_⊥`. -/
public abbrev DStr : Type := EnvS → Loc → Flat String

/-- Symbolic variable reference `mkvar_S x`: looks up `ρ(x)`, preserving unbound names visibly
so scope extrusion (`clgib5Extruded`, §3.1 L1000–1002) is faithfully represented. -/
@[expose] public def mkVarS (x : Name) : DS :=
  fun ρ _ => Flat.val (.var ((ρ.lookup x).getD x))

/-- Symbolic integer literal. -/
@[expose] public def mkIntS (n : ℤ) : DS := fun _ _ => Flat.val (.intLit n)

/-- Symbolic boolean literal. -/
@[expose] public def mkBoolS (b : Bool) : DS := fun _ _ => Flat.val (.boolLit b)

/-- Symbolic unary operation. -/
@[expose] public def mkUnOpS (op : BaseUnOp) (d : DS) : DS :=
  fun ρ ℓ => Flat.bindCPO (d ρ (1 :: ℓ)) fun e => Flat.val (.unOp op e)

/-- Symbolic binary operation. -/
@[expose] public def mkBinOpS (op : BaseBinOp) (d₁ d₂ : DS) : DS :=
  fun ρ ℓ =>
    Flat.bindCPO (d₁ ρ (1 :: ℓ)) fun e₁ =>
      Flat.bindCPO (d₂ ρ (2 :: ℓ)) fun e₂ => Flat.val (.binOp op e₁ e₂)

/-- Symbolic lambda abstraction `mklam_S v d` (Fig. 3(d), L547–549). -/
@[expose] public def mkLamS (v : Name) (d : DS) : DS :=
  fun ρ ℓ => Flat.bindCPO (d (ρ.insert v v) (1 :: ℓ)) fun e => Flat.val (.lam v e)

/-- Symbolic application `mkapp_S d₁ d₂` (Fig. 3(d), L551–553). -/
@[expose] public def mkAppS (d₁ d₂ : DS) : DS :=
  fun ρ ℓ =>
    Flat.bindCPO (d₁ ρ (1 :: ℓ)) fun e₁ =>
      Flat.bindCPO (d₂ ρ (2 :: ℓ)) fun e₂ => Flat.val (.app e₁ e₂)

/-- Symbolic conditional `mkif_S dc dt de`. -/
@[expose] public def mkIfS (dc dt de : DS) : DS :=
  fun ρ ℓ =>
    Flat.bindCPO (dc ρ (1 :: ℓ)) fun ec =>
      Flat.bindCPO (dt ρ (2 :: ℓ)) fun et =>
        Flat.bindCPO (de ρ (3 :: ℓ)) fun ee => Flat.val (.ite ec et ee)

/-- Symbolic let-binding `mklet_S v d₁ d₂` (Fig. 3(d), L555–559). -/
@[expose] public def mkLetS (v : Name) (d₁ d₂ : DS) : DS :=
  fun ρ ℓ =>
    Flat.bindCPO (d₁ ρ (1 :: ℓ)) fun e₁ =>
      Flat.bindCPO (d₂ (ρ.insert v v) (2 :: ℓ)) fun e₂ => Flat.val (.letIn v e₁ e₂)

/-- Evaluate a list of symbolic `let rec` bindings inside an extended environment `ρ'`. -/
@[expose] public def evalBindsS : List (Name × DS) → EnvS → Loc → ℕ → Flat (List (Name × BaseExpr))
  | [], _, _, _ => Flat.val []
  | (x, d) :: rest, ρ', ℓ, idx =>
    Flat.bindCPO (d ρ' (idx :: ℓ)) fun e =>
      Flat.bindCPO (evalBindsS rest ρ' ℓ (idx + 1)) fun erest => Flat.val ((x, e) :: erest)

/-- Symbolic mutually recursive `mkletrec_S bs body`. -/
@[expose] public def mkLetRecS (bs : List (Name × DS)) (body : DS) : DS :=
  fun ρ ℓ =>
    let ρ' := bs.foldl (fun acc p => acc.insert p.1 p.1) ρ
    Flat.bindCPO (evalBindsS bs ρ' ℓ 1) fun ebs =>
      Flat.bindCPO (body ρ' (0 :: ℓ)) fun eb => Flat.val (.letRec ebs eb)

/-- Symbolic environment substitution `ρ[n' ↦ n | n' ∈ aliases]` (`main.tex` L868). -/
@[expose] public def substEnvS (n : Name) (aliases : Finset Name) (ρ : EnvS) : EnvS where
  toFun x := if x ∈ aliases then some n else ρ.lookup x
  dom := aliases ∪ ρ.dom
  mem_dom x := by
    by_cases hx : x ∈ aliases
    · simp [hx]
    · simp [hx, ρ.mem_dom_iff_lookup]

/-- Lookup law for `substEnvS` at an aliased name `x ∈ aliases`. -/
theorem substEnvS_lookup_of_mem {n x : Name} {aliases : Finset Name} {ρ : EnvS}
    (hx : x ∈ aliases) : (substEnvS n aliases ρ).lookup x = some n := by
  change (if x ∈ aliases then some n else ρ.lookup x) = some n
  simp [hx]

/-- Lookup law for `substEnvS` at a non-aliased name `x ∉ aliases`. -/
theorem substEnvS_lookup_of_not_mem {n x : Name} {aliases : Finset Name} {ρ : EnvS}
    (hx : x ∉ aliases) : (substEnvS n aliases ρ).lookup x = ρ.lookup x := by
  change (if x ∈ aliases then some n else ρ.lookup x) = ρ.lookup x
  simp [hx]

/-- Conditional lookup law for `substEnvS`. -/
theorem substEnvS_lookup_eq (n x : Name) (aliases : Finset Name) (ρ : EnvS) :
    (substEnvS n aliases ρ).lookup x = if x ∈ aliases then some n else ρ.lookup x := rfl

/-- Evaluation equations for the `S` semantic combinators. -/
theorem mkVarS_apply (x : Name) (ρ : EnvS) (ℓ : Loc) :
    mkVarS x ρ ℓ = Flat.val (.var ((ρ.lookup x).getD x)) := rfl
theorem mkIntS_apply (n : ℤ) (ρ : EnvS) (ℓ : Loc) :
    mkIntS n ρ ℓ = Flat.val (.intLit n) := rfl
theorem mkBoolS_apply (b : Bool) (ρ : EnvS) (ℓ : Loc) :
    mkBoolS b ρ ℓ = Flat.val (.boolLit b) := rfl
theorem mkUnOpS_apply (op : BaseUnOp) (d : DS) (ρ : EnvS) (ℓ : Loc) :
    mkUnOpS op d ρ ℓ = Flat.bindCPO (d ρ (1 :: ℓ)) fun e => Flat.val (.unOp op e) := rfl
theorem mkBinOpS_apply (op : BaseBinOp) (d₁ d₂ : DS) (ρ : EnvS) (ℓ : Loc) :
    mkBinOpS op d₁ d₂ ρ ℓ =
      Flat.bindCPO (d₁ ρ (1 :: ℓ)) fun e₁ =>
        Flat.bindCPO (d₂ ρ (2 :: ℓ)) fun e₂ => Flat.val (.binOp op e₁ e₂) := rfl
theorem mkLamS_apply (v : Name) (d : DS) (ρ : EnvS) (ℓ : Loc) :
    mkLamS v d ρ ℓ =
      Flat.bindCPO (d (ρ.insert v v) (1 :: ℓ)) fun e => Flat.val (.lam v e) := rfl
theorem mkAppS_apply (d₁ d₂ : DS) (ρ : EnvS) (ℓ : Loc) :
    mkAppS d₁ d₂ ρ ℓ =
      Flat.bindCPO (d₁ ρ (1 :: ℓ)) fun e₁ =>
        Flat.bindCPO (d₂ ρ (2 :: ℓ)) fun e₂ => Flat.val (.app e₁ e₂) := rfl
theorem mkIfS_apply (dc dt de : DS) (ρ : EnvS) (ℓ : Loc) :
    mkIfS dc dt de ρ ℓ =
      Flat.bindCPO (dc ρ (1 :: ℓ)) fun ec =>
        Flat.bindCPO (dt ρ (2 :: ℓ)) fun et =>
          Flat.bindCPO (de ρ (3 :: ℓ)) fun ee => Flat.val (.ite ec et ee) := rfl
theorem mkLetS_apply (v : Name) (d₁ d₂ : DS) (ρ : EnvS) (ℓ : Loc) :
    mkLetS v d₁ d₂ ρ ℓ =
      Flat.bindCPO (d₁ ρ (1 :: ℓ)) fun e₁ =>
        Flat.bindCPO (d₂ (ρ.insert v v) (2 :: ℓ)) fun e₂ => Flat.val (.letIn v e₁ e₂) := rfl
@[simp] theorem evalBindsS_nil (ρ' : EnvS) (ℓ : Loc) (idx : ℕ) :
    evalBindsS [] ρ' ℓ idx = Flat.val [] := rfl
@[simp] theorem evalBindsS_cons (x : Name) (d : DS) (rest : List (Name × DS))
    (ρ' : EnvS) (ℓ : Loc) (idx : ℕ) :
    evalBindsS ((x, d) :: rest) ρ' ℓ idx =
      Flat.bindCPO (d ρ' (idx :: ℓ)) fun e =>
        Flat.bindCPO (evalBindsS rest ρ' ℓ (idx + 1)) fun erest =>
          Flat.val ((x, e) :: erest) := rfl
theorem mkLetRecS_apply (bs : List (Name × DS)) (body : DS) (ρ : EnvS) (ℓ : Loc) :
    mkLetRecS bs body ρ ℓ =
      let ρ' := bs.foldl (fun acc p => acc.insert p.1 p.1) ρ
      Flat.bindCPO (evalBindsS bs ρ' ℓ 1) fun ebs =>
        Flat.bindCPO (body ρ' (0 :: ℓ)) fun eb => Flat.val (.letRec ebs eb) := rfl

/-- Symbolic alias substitution `subst_S n aliases d` (`main.tex` L867–868). -/
@[expose] public def substS (n : Name) (aliases : Finset Name) (d : DS) : DS :=
  fun ρ ℓ => d (substEnvS n aliases ρ) ℓ

theorem substS_apply (n : Name) (aliases : Finset Name) (d : DS) (ρ : EnvS) (ℓ : Loc) :
    substS n aliases d ρ ℓ = d (substEnvS n aliases ρ) ℓ := rfl

/-- Simultaneous symbolic alias substitution across `(primary, aliases)` pairs. -/
@[expose] public def substAllS (aliasList : List (Name × Finset Name)) (d : DS) : DS :=
  aliasList.foldr (fun p acc => substS p.1 p.2 acc) d

@[simp] theorem substAllS_nil (d : DS) : substAllS [] d = d := rfl
@[simp] theorem substAllS_cons (p : Name × Finset Name) (rest : List (Name × Finset Name))
    (d : DS) : substAllS (p :: rest) d = substS p.1 p.2 (substAllS rest d) := rfl

/-- Materialize an ordered list of canonical symbolic virtual bindings as nested `mkLetS` + `substS`
(`bind`, §3.1 L848–856). -/
@[expose] public def bindS {C : Type*} (classes : List (VClass DS C)) (body : DS) : DS :=
  classes.foldr (fun cls acc =>
    match cls.rhs with
    | .inl d => mkLetS cls.name d (substS cls.name cls.aliases acc)
    | .inr _ => acc) body

theorem bindS_eq_foldr {C : Type*} (classes : List (VClass DS C)) (body : DS) :
    bindS classes body =
      classes.foldr (fun cls acc =>
        match cls.rhs with
        | .inl d => mkLetS cls.name d (substS cls.name cls.aliases acc)
        | .inr _ => acc) body := rfl

@[simp] theorem bindS_nil {C : Type*} (body : DS) : bindS (C := C) [] body = body := rfl

theorem bindS_cons_inl {C : Type*} (n : Name) (d : DS) (al : Finset Name)
    (rest : List (VClass DS C)) (body : DS) :
    bindS (⟨n, .inl d, al⟩ :: rest) body = mkLetS n d (substS n al (bindS rest body)) := rfl

theorem bindS_cons_inr {C : Type*} (n : Name) (c : C) (al : Finset Name)
    (rest : List (VClass DS C)) (body : DS) :
    bindS (⟨n, .inr c, al⟩ :: rest) body = bindS rest body := rfl

/-- Materialize a list of canonical symbolic virtual bindings as a single `mkLetRecS` block
(§3.2 L1137–1144). -/
@[expose] public def bindRecS {C : Type*} (classes : List (VClass DS C)) (body : DS) : DS :=
  let aliasList := classes.map fun cls => (cls.name, cls.aliases)
  let recBinds : List (Name × DS) :=
    classes.filterMap fun cls =>
      match cls.rhs with
      | .inl d => some (cls.name, substAllS aliasList d)
      | .inr _ => none
  mkLetRecS recBinds (substAllS aliasList body)

theorem bindRecS_eq {C : Type*} (classes : List (VClass DS C)) (body : DS) :
    bindRecS classes body =
      let aliasList := classes.map fun cls => (cls.name, cls.aliases)
      let recBinds : List (Name × DS) :=
        classes.filterMap fun cls =>
          match cls.rhs with
          | .inl d => some (cls.name, substAllS aliasList d)
          | .inr _ => none
      mkLetRecS recBinds (substAllS aliasList body) := rfl

mutual
/-- Compositional AST-valued `S`-denotation `E_S[e]` of a `TypedBase` expression. -/
@[expose] public def evalBaseS : {t : BaseTy} → TypedBase t → DS
  | _, .var x _ => mkVarS x
  | _, .intLit n => mkIntS n
  | _, .boolLit b => mkBoolS b
  | _, .unOp op e => mkUnOpS op (evalBaseS e)
  | _, .binOp op e₁ e₂ => mkBinOpS op (evalBaseS e₁) (evalBaseS e₂)
  | _, .lam x _ body => mkLamS x (evalBaseS body)
  | _, .app e₁ e₂ => mkAppS (evalBaseS e₁) (evalBaseS e₂)
  | _, .ite c e₁ e₂ => mkIfS (evalBaseS c) (evalBaseS e₁) (evalBaseS e₂)
  | _, .letIn x e₁ e₂ => mkLetS x (evalBaseS e₁) (evalBaseS e₂)
  | _, .letRec binds body => mkLetRecS (evalBaseBindsS binds) (evalBaseS body)

/-- Compositional AST-valued `S`-denotation of `TypedBaseBinds`. -/
@[expose] public def evalBaseBindsS : TypedBaseBinds → List (Name × DS)
  | .nil => []
  | .cons x rhs rest => (x, evalBaseS rhs) :: evalBaseBindsS rest
end

/-- AST-valued symbolic program meaning `M_S[e] = E_S[e] ∅ []`. -/
@[expose] public def meaningBaseS {t : BaseTy} (e : TypedBase t) : Flat BaseExpr :=
  evalBaseS e DMap.empty []

/-! ### Fig. 3(d) String-Valued `S` Semantics and Commutation with `BaseExpr.pretty` -/

/-- String-valued `mkvar` (Fig. 3(b)/(d)). -/
@[expose] public def mkVarStr (x : Name) : DStr :=
  fun ρ _ => Flat.val ((ρ.lookup x).getD x).showName

/-- String-valued `mkint_S` (Fig. 3(d), L541). -/
@[expose] public def mkIntStr (n : ℤ) : DStr := fun _ _ => Flat.val (showInt n)

/-- String-valued `mkbool_S`. -/
@[expose] public def mkBoolStr (b : Bool) : DStr :=
  fun _ _ => Flat.val (if b then "true" else "false")

/-- String-valued `mkunop_S`. -/
@[expose] public def mkUnOpStr (op : BaseUnOp) (d : DStr) : DStr :=
  fun ρ ℓ => Flat.bindCPO (d ρ (1 :: ℓ)) fun s =>
    match op with | .succ => Flat.val ("(succ " ++ s ++ ")")

/-- String-valued `mkbinop_S` (Fig. 3(d), L543–545). -/
@[expose] public def mkBinOpStr (op : BaseBinOp) (d₁ d₂ : DStr) : DStr :=
  fun ρ ℓ =>
    Flat.bindCPO (d₁ ρ (1 :: ℓ)) fun s₁ =>
      Flat.bindCPO (d₂ ρ (2 :: ℓ)) fun s₂ => Flat.val ("(" ++ s₁ ++ op.symbol ++ s₂ ++ ")")

/-- String-valued `mklam_S` (Fig. 3(d), L547–549). -/
@[expose] public def mkLamStr (v : Name) (d : DStr) : DStr :=
  fun ρ ℓ => Flat.bindCPO (d (ρ.insert v v) (1 :: ℓ)) fun s =>
    Flat.val ("(λ" ++ v.showName ++ ". " ++ s ++ ")")

/-- String-valued `mkapp_S` (Fig. 3(d), L551–553). -/
@[expose] public def mkAppStr (d₁ d₂ : DStr) : DStr :=
  fun ρ ℓ =>
    Flat.bindCPO (d₁ ρ (1 :: ℓ)) fun s₁ =>
      Flat.bindCPO (d₂ ρ (2 :: ℓ)) fun s₂ => Flat.val ("(" ++ s₁ ++ " " ++ s₂ ++ ")")

/-- String-valued `mkif_S`. -/
@[expose] public def mkIfStr (dc dt de : DStr) : DStr :=
  fun ρ ℓ =>
    Flat.bindCPO (dc ρ (1 :: ℓ)) fun sc =>
      Flat.bindCPO (dt ρ (2 :: ℓ)) fun st =>
        Flat.bindCPO (de ρ (3 :: ℓ)) fun se =>
          Flat.val ("(if " ++ sc ++ " then " ++ st ++ " else " ++ se ++ ")")

/-- String-valued `mklet_S` (Fig. 3(d), L555–559). -/
@[expose] public def mkLetStr (v : Name) (d₁ d₂ : DStr) : DStr :=
  fun ρ ℓ =>
    Flat.bindCPO (d₁ ρ (1 :: ℓ)) fun s₁ =>
      Flat.bindCPO (d₂ (ρ.insert v v) (2 :: ℓ)) fun s₂ =>
        Flat.val ("(let " ++ v.showName ++ "=" ++ s₁ ++ " in " ++ s₂ ++ ")")

/-- String-valued `let rec` binding formatter. -/
@[expose] public def evalBindsStr : List (Name × DStr) → EnvS → Loc → ℕ → Flat (List String)
  | [], _, _, _ => Flat.val []
  | (x, d) :: rest, ρ', ℓ, idx =>
    Flat.bindCPO (d ρ' (idx :: ℓ)) fun s =>
      Flat.bindCPO (evalBindsStr rest ρ' ℓ (idx + 1)) fun srest =>
        Flat.val ((x.showName ++ "=" ++ s) :: srest)

/-- String-valued `mkletrec_S`. -/
@[expose] public def mkLetRecStr (bs : List (Name × DStr)) (body : DStr) : DStr :=
  fun ρ ℓ =>
    let ρ' := bs.foldl (fun acc p => acc.insert p.1 p.1) ρ
    Flat.bindCPO (evalBindsStr bs ρ' ℓ 1) fun sbs =>
      Flat.bindCPO (body ρ' (0 :: ℓ)) fun sb =>
        Flat.val ("(let rec " ++ String.intercalate " and " sbs ++ " in " ++ sb ++ ")")

mutual
/-- Direct Fig. 3(d) string-valued `S`-denotation of a `TypedBase` expression. -/
@[expose] public def evalBaseStr : {t : BaseTy} → TypedBase t → DStr
  | _, .var x _ => mkVarStr x
  | _, .intLit n => mkIntStr n
  | _, .boolLit b => mkBoolStr b
  | _, .unOp op e => mkUnOpStr op (evalBaseStr e)
  | _, .binOp op e₁ e₂ => mkBinOpStr op (evalBaseStr e₁) (evalBaseStr e₂)
  | _, .lam x _ body => mkLamStr x (evalBaseStr body)
  | _, .app e₁ e₂ => mkAppStr (evalBaseStr e₁) (evalBaseStr e₂)
  | _, .ite c e₁ e₂ => mkIfStr (evalBaseStr c) (evalBaseStr e₁) (evalBaseStr e₂)
  | _, .letIn x e₁ e₂ => mkLetStr x (evalBaseStr e₁) (evalBaseStr e₂)
  | _, .letRec binds body => mkLetRecStr (evalBaseBindsStr binds) (evalBaseStr body)

/-- Direct Fig. 3(d) string-valued `S`-denotation of `TypedBaseBinds`. -/
@[expose] public def evalBaseBindsStr : TypedBaseBinds → List (Name × DStr)
  | .nil => []
  | .cons x rhs rest => (x, evalBaseStr rhs) :: evalBaseBindsStr rest
end

/-- String-valued Fig. 3(d) program meaning `M_S^{str}[e]`. -/
@[expose] public def meaningBaseStr {t : BaseTy} (e : TypedBase t) : Flat String :=
  evalBaseStr e DMap.empty []

/-- Helper mapping `BaseExpr.pretty` over `Flat BaseExpr`. -/
@[expose] public def flatPretty (x : Flat BaseExpr) : Flat String :=
  Flat.bindCPO x fun e => Flat.val e.pretty

private theorem evalBaseBindsS_map_fst :
    (bs : TypedBaseBinds) → (ρ : EnvS) →
      (evalBaseBindsStr bs).foldl (fun acc p => acc.insert p.1 p.1) ρ =
      (evalBaseBindsS bs).foldl (fun acc p => acc.insert p.1 p.1) ρ
  | .nil, _ => rfl
  | .cons x _ rest, ρ => evalBaseBindsS_map_fst rest (ρ.insert x x)

mutual
/-- Commutation between Fig. 3(d) string semantics `evalBaseStr` and AST semantics `evalBaseS`
via `BaseExpr.pretty`. -/
theorem evalBaseStr_eq_pretty :
    {t : BaseTy} → (e : TypedBase t) → (ρ : EnvS) → (ℓ : Loc) →
      evalBaseStr e ρ ℓ = flatPretty (evalBaseS e ρ ℓ)
  | _, .var _ _, _, _ => rfl
  | _, .intLit _, _, _ => rfl
  | _, .boolLit _, _, _ => rfl
  | _, .unOp op e, ρ, ℓ => by
    simp only [evalBaseStr, evalBaseS, mkUnOpStr, mkUnOpS]
    rw [evalBaseStr_eq_pretty e ρ (1 :: ℓ)]
    cases evalBaseS e ρ (1 :: ℓ) with
    | bot => rfl
    | up _ => cases op; rfl
  | _, .binOp op e₁ e₂, ρ, ℓ => by
    simp only [evalBaseStr, evalBaseS, mkBinOpStr, mkBinOpS]
    rw [evalBaseStr_eq_pretty e₁ ρ (1 :: ℓ), evalBaseStr_eq_pretty e₂ ρ (2 :: ℓ)]
    cases evalBaseS e₁ ρ (1 :: ℓ) with
    | bot => rfl
    | up _ => cases evalBaseS e₂ ρ (2 :: ℓ) <;> rfl
  | _, .lam x _ body, ρ, ℓ => by
    simp only [evalBaseStr, evalBaseS, mkLamStr, mkLamS]
    rw [evalBaseStr_eq_pretty body (ρ.insert x x) (1 :: ℓ)]
    cases evalBaseS body (ρ.insert x x) (1 :: ℓ) <;> rfl
  | _, .app e₁ e₂, ρ, ℓ => by
    simp only [evalBaseStr, evalBaseS, mkAppStr, mkAppS]
    rw [evalBaseStr_eq_pretty e₁ ρ (1 :: ℓ), evalBaseStr_eq_pretty e₂ ρ (2 :: ℓ)]
    cases evalBaseS e₁ ρ (1 :: ℓ) with
    | bot => rfl
    | up _ => cases evalBaseS e₂ ρ (2 :: ℓ) <;> rfl
  | _, .ite c e₁ e₂, ρ, ℓ => by
    simp only [evalBaseStr, evalBaseS, mkIfStr, mkIfS]
    rw [evalBaseStr_eq_pretty c ρ (1 :: ℓ), evalBaseStr_eq_pretty e₁ ρ (2 :: ℓ),
      evalBaseStr_eq_pretty e₂ ρ (3 :: ℓ)]
    cases evalBaseS c ρ (1 :: ℓ) with
    | bot => rfl
    | up _ =>
      cases evalBaseS e₁ ρ (2 :: ℓ) with
      | bot => rfl
      | up _ => cases evalBaseS e₂ ρ (3 :: ℓ) <;> rfl
  | _, .letIn x e₁ e₂, ρ, ℓ => by
    simp only [evalBaseStr, evalBaseS, mkLetStr, mkLetS]
    rw [evalBaseStr_eq_pretty e₁ ρ (1 :: ℓ), evalBaseStr_eq_pretty e₂ (ρ.insert x x) (2 :: ℓ)]
    cases evalBaseS e₁ ρ (1 :: ℓ) with
    | bot => rfl
    | up _ => cases evalBaseS e₂ (ρ.insert x x) (2 :: ℓ) <;> rfl
  | _, .letRec binds body, ρ, ℓ => by
    simp only [evalBaseStr, evalBaseS, mkLetRecStr, mkLetRecS]
    rw [evalBaseBindsS_map_fst binds ρ]
    rw [evalBaseBindsStr_eq_pretty binds _ ℓ 1, evalBaseStr_eq_pretty body _ (0 :: ℓ)]
    cases evalBindsS (evalBaseBindsS binds) _ ℓ 1 with
    | bot => rfl
    | up _ => cases evalBaseS body _ (0 :: ℓ) <;> rfl

/-- Auxiliary commutation for `evalBindsStr` vs `evalBindsS` via `BaseExpr.prettyBinds`. -/
theorem evalBaseBindsStr_eq_pretty :
    (bs : TypedBaseBinds) → (ρ : EnvS) → (ℓ : Loc) → (idx : ℕ) →
      evalBindsStr (evalBaseBindsStr bs) ρ ℓ idx =
      Flat.bindCPO (evalBindsS (evalBaseBindsS bs) ρ ℓ idx) fun ebs =>
        Flat.val (BaseExpr.prettyBinds ebs)
  | .nil, _, _, _ => rfl
  | .cons x rhs rest, ρ, ℓ, idx => by
    simp only [evalBaseBindsStr, evalBaseBindsS, evalBindsStr, evalBindsS]
    rw [evalBaseStr_eq_pretty rhs ρ (idx :: ℓ), evalBaseBindsStr_eq_pretty rest ρ ℓ (idx + 1)]
    cases evalBaseS rhs ρ (idx :: ℓ) with
    | bot => rfl
    | up _ => cases evalBindsS (evalBaseBindsS rest) ρ ℓ (idx + 1) <;> rfl
end

mutual
/-- `evalBaseS` is also location-independent for every `TypedBase` expression. -/
theorem evalBaseS_locIndep :
    {t : BaseTy} → (e : TypedBase t) → ∀ ρ ℓ₁ ℓ₂, evalBaseS e ρ ℓ₁ = evalBaseS e ρ ℓ₂
  | _, .var _ _, _, _, _ => rfl
  | _, .intLit _, _, _, _ => rfl
  | _, .boolLit _, _, _, _ => rfl
  | _, .unOp _ e, ρ, ℓ₁, ℓ₂ => by
    simp only [evalBaseS, mkUnOpS]
    rw [evalBaseS_locIndep e ρ (1 :: ℓ₁) (1 :: ℓ₂)]
  | _, .binOp _ e₁ e₂, ρ, ℓ₁, ℓ₂ => by
    simp only [evalBaseS, mkBinOpS]
    rw [evalBaseS_locIndep e₁ ρ (1 :: ℓ₁) (1 :: ℓ₂),
      evalBaseS_locIndep e₂ ρ (2 :: ℓ₁) (2 :: ℓ₂)]
  | _, .lam x _ body, ρ, ℓ₁, ℓ₂ => by
    simp only [evalBaseS, mkLamS]
    rw [evalBaseS_locIndep body (ρ.insert x x) (1 :: ℓ₁) (1 :: ℓ₂)]
  | _, .app e₁ e₂, ρ, ℓ₁, ℓ₂ => by
    simp only [evalBaseS, mkAppS]
    rw [evalBaseS_locIndep e₁ ρ (1 :: ℓ₁) (1 :: ℓ₂),
      evalBaseS_locIndep e₂ ρ (2 :: ℓ₁) (2 :: ℓ₂)]
  | _, .ite c e₁ e₂, ρ, ℓ₁, ℓ₂ => by
    simp only [evalBaseS, mkIfS]
    rw [evalBaseS_locIndep c ρ (1 :: ℓ₁) (1 :: ℓ₂),
      evalBaseS_locIndep e₁ ρ (2 :: ℓ₁) (2 :: ℓ₂),
      evalBaseS_locIndep e₂ ρ (3 :: ℓ₁) (3 :: ℓ₂)]
  | _, .letIn x e₁ e₂, ρ, ℓ₁, ℓ₂ => by
    simp only [evalBaseS, mkLetS]
    rw [evalBaseS_locIndep e₁ ρ (1 :: ℓ₁) (1 :: ℓ₂),
      evalBaseS_locIndep e₂ (ρ.insert x x) (2 :: ℓ₁) (2 :: ℓ₂)]
  | _, .letRec binds body, ρ, ℓ₁, ℓ₂ => by
    simp only [evalBaseS, mkLetRecS]
    rw [evalBaseBindsS_locIndep binds _ ℓ₁ ℓ₂ 1, evalBaseS_locIndep body _ (0 :: ℓ₁) (0 :: ℓ₂)]

/-- `evalBindsS` is location-independent for every `TypedBaseBinds`. -/
theorem evalBaseBindsS_locIndep :
    (bs : TypedBaseBinds) → ∀ ρ ℓ₁ ℓ₂ i,
      evalBindsS (evalBaseBindsS bs) ρ ℓ₁ i = evalBindsS (evalBaseBindsS bs) ρ ℓ₂ i
  | .nil, _, _, _, _ => rfl
  | .cons _ rhs rest, ρ, ℓ₁, ℓ₂, i => by
    simp only [evalBaseBindsS, evalBindsS]
    rw [evalBaseS_locIndep rhs ρ (i :: ℓ₁) (i :: ℓ₂),
      evalBaseBindsS_locIndep rest ρ ℓ₁ ℓ₂ (i + 1)]
end

/-! ### Exact Denotations of the Paper's `Base` Examples (§2.1, §3.2) -/

/-- `M_R[t1] = 3` (§2, L385). -/
theorem meaningBaseR_t1 : meaningBaseR baseT1 = Flat.val 3 := rfl

/-- `M_S[t1] = (1 + 2)` and `M_S^{str}[t1] = "(1+2)"` (Fig. 3(d)). -/
theorem meaningBaseS_t1 :
    meaningBaseS baseT1 = Flat.val baseT1.erase ∧
    meaningBaseStr baseT1 = Flat.val "(1+2)" :=
  ⟨rfl, rfl⟩

/-- `M_R[sq] n = n * n` and `M_R[sq] ⊥ = ⊥` (§2, L386). -/
theorem meaningBaseR_sq :
    (∀ n : ℤ, meaningBaseR baseSq (Flat.val n) = Flat.val (n * n)) ∧
    meaningBaseR baseSq ⊥ = ⊥ :=
  ⟨fun n => by
    change (evalBaseR
      (.lam (srcVar "x") .int
        (.binOp .mul (.var (srcVar "x") .int) (.var (srcVar "x") .int)))).toHom
      DMap.empty [] (Flat.val n) = Flat.val (n * n)
    simp only [evalBaseR_lam, evalBaseR_binOp, evalBaseR_var]
    rw [mkLamR_apply]
    simp only [mkBinOpR_apply, mkVarR_apply, EnvR.lookupTy_insertTy_self, Flat.bindCPO_val,
      evalBinOpR_mul],
   by
    change (evalBaseR
      (.lam (srcVar "x") .int
        (.binOp .mul (.var (srcVar "x") .int) (.var (srcVar "x") .int)))).toHom
      DMap.empty [] ⊥ = ⊥
    simp only [evalBaseR_lam, evalBaseR_binOp, evalBaseR_var]
    rw [mkLamR_apply]
    simp only [mkBinOpR_apply, mkVarR_apply, EnvR.lookupTy_insertTy_self]
    rfl⟩

/-- `M_S[sq] = (λx. (x*x))` and `M_S^{str}[sq] = "(λx. (x*x))"`. -/
theorem meaningBaseS_sq :
    meaningBaseS baseSq = Flat.val baseSq.erase ∧
    meaningBaseStr baseSq = Flat.val "(λx. (x*x))" := by
  have hS : meaningBaseS baseSq = Flat.val baseSq.erase := by
    change mkLamS (srcVar "x") (mkBinOpS .mul (mkVarS (srcVar "x")) (mkVarS (srcVar "x")))
      DMap.empty [] =
      Flat.val (.lam (srcVar "x") (.binOp .mul (.var (srcVar "x")) (.var (srcVar "x"))))
    simp only [mkLamS, mkBinOpS, mkVarS, Flat.bindCPO_val, DMap.lookup_insert, Option.getD_some]
  refine ⟨hS, ?_⟩
  rw [meaningBaseStr, evalBaseStr_eq_pretty]
  change flatPretty (meaningBaseS baseSq) = Flat.val "(λx. (x*x))"
  rw [hS]; rfl

private def gibSpec (x y : ℤ) : ℕ → ℤ
  | 0 => x
  | 1 => y
  | n + 2 => gibSpec x y (n + 1) + gibSpec x y n

private theorem gibSpec_five (x y : ℤ) : gibSpec x y 5 = 3 * x + 5 * y := by
  simp only [gibSpec]; ring

/-- Exact `R`-denotation of `baseGib5` (§2, L387–391):
`M_R[gib5] x y = 3*x + 5*y` for all `x, y : ℤ`. -/
theorem meaningBaseR_gib5 (x y : ℤ) :
    meaningBaseR baseGib5 (Flat.val x) (Flat.val y) = Flat.val (3 * x + 5 * y) := by
  let ρxy : EnvR := EnvR.insertTy
    (EnvR.insertTy DMap.empty (srcVar "x") .int (Flat.val x)) (srcVar "y") .int (Flat.val y)
  let loopTy : BaseTy := .arrow .int .int
  let vx : TypedBase .int := .var (srcVar "x") .int
  let vy : TypedBase .int := .var (srcVar "y") .int
  let vn : TypedBase .int := .var (srcVar "n") .int
  let vloop : TypedBase loopTy := .var (srcVar "loop") loopTy
  let loopBody : TypedBase loopTy :=
    .lam (srcVar "n") .int
      (.ite (.binOp .eq vn (.intLit 0)) vx
        (.ite (.binOp .eq vn (.intLit 1)) vy
          (.binOp .add
            (.app vloop (.binOp .sub vn (.intLit 1)))
            (.app vloop (.binOp .sub vn (.intLit 2))))))
  let bs : List (Name × DynDR) := [(srcVar "loop", ⟨loopTy, evalBaseR loopBody⟩)]
  let fixPair := letRecFixR bs [1, 1] ρxy
  have hfp : letRecStepR bs [1, 1] ρxy fixPair = fixPair := letRecFixR_eq bs [1, 1] ρxy
  have hfn : ∀ n : ℤ,
      fixPair.1 (Flat.val n) =
        if n = 0 then Flat.val x
        else if n = 1 then Flat.val y
        else Flat.bindCPO (fixPair.1 (Flat.val (n - 1))) fun a =>
          Flat.bindCPO (fixPair.1 (Flat.val (n - 2))) fun b => Flat.val (a + b) := fun n => by
    have h1 := congrArg (fun p : TupleR bs => p.1 (Flat.val n)) hfp
    rw [letRecStepR_eq] at h1
    simp only [evalTupleR_cons, evalTupleR_nil, extendTupleR_cons, extendTupleR_nil,
      bs, loopBody, loopTy, vx, vy, vn, vloop, evalBaseR_lam, evalBaseR_ite, evalBaseR_binOp,
      evalBaseR_app, evalBaseR_var, evalBaseR_intLit, ρxy] at h1
    rw [mkLamR_apply] at h1
    simp only [mkIfR_apply, mkBinOpR_apply, mkAppR_apply, mkVarR_apply, mkIntR_apply,
      evalBinOpR_eq, evalBinOpR_add, evalBinOpR_sub, Flat.bindCPO_val,
      EnvR.lookupTy_insertTy_self] at h1
    rw [EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "x" ≠ srcVar "n"),
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "x" ≠ srcVar "loop"),
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "x" ≠ srcVar "y"),
      EnvR.lookupTy_insertTy_self,
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "y" ≠ srcVar "n"),
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "y" ≠ srcVar "loop"),
      EnvR.lookupTy_insertTy_self,
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "loop" ≠ srcVar "n"),
      EnvR.lookupTy_insertTy_self] at h1
    by_cases h0 : n = 0
    · subst h0; simpa using h1.symm
    · by_cases h1n : n = 1
      · subst h1n; simpa using h1.symm
      · simp only [h0, h1n, decide_false, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        exact h1.symm
  have hval : ∀ k : ℕ, fixPair.1 (Flat.val (k : ℤ)) = Flat.val (gibSpec x y k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => simp [hfn 0, gibSpec]
      | 1 => simp [hfn 1, gibSpec]
      | m + 2 =>
        have hne0 : ((m + 2 : ℕ) : ℤ) ≠ 0 := by omega
        have hne1 : ((m + 2 : ℕ) : ℤ) ≠ 1 := by omega
        rw [hfn, ite_eq_right hne0, ite_eq_right hne1]
        have hm1 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
        have hm2 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
        rw [hm1, hm2, ih (m + 1) (by omega), ih m (by omega)]
        rfl
  have hmean : meaningBaseR baseGib5 (Flat.val x) (Flat.val y) = fixPair.1 (Flat.val 5) := by
    change (evalBaseR
      (.lam (srcVar "x") .int
        (.lam (srcVar "y") .int
          (.letRec (.cons (srcVar "loop") loopBody .nil)
            (.app vloop (.intLit 5)))))).toHom DMap.empty [] (Flat.val x) (Flat.val y) = _
    simp only [evalBaseR_lam, evalBaseR_letRec, evalBaseBindsR_cons, evalBaseBindsR_nil,
      evalBaseR_app, evalBaseR_intLit]
    rw [mkLamR_apply, mkLamR_apply]
    simp only [mkLetRecR_apply, mkAppR_apply, mkIntR_apply, extendTupleR_cons, extendTupleR_nil]
    dsimp only [vloop]
    rw [evalBaseR_var, mkVarR_apply, EnvR.lookupTy_insertTy_self]
  rw [hmean]
  simpa [gibSpec_five] using hval 5

/-- Exact `R`-denotation of `baseAck2` (§3.2, L1020–1025) on every element of `Flat ℤ`:
`M_R[ack2] n = 2*n + 3` for `n ≥ 0`, `M_R[ack2] n = ⊥` for `n < 0`, and `M_R[ack2] ⊥ = ⊥`. -/
theorem meaningBaseR_ack2 :
    (∀ n : ℤ, meaningBaseR baseAck2 (Flat.val n) =
      if 0 ≤ n then Flat.val (2 * n + 3) else ⊥) ∧
    meaningBaseR baseAck2 ⊥ = ⊥ := by
  let ackTy : BaseTy := .arrow .int (.arrow .int .int)
  let vm : TypedBase .int := .var (srcVar "m") .int
  let vn : TypedBase .int := .var (srcVar "n") .int
  let vack : TypedBase ackTy := .var (srcVar "ack") ackTy
  let ackBody : TypedBase ackTy :=
    .lam (srcVar "m") .int
      (.lam (srcVar "n") .int
        (.ite (.binOp .eq vm (.intLit 0)) (.binOp .add vn (.intLit 1))
          (.ite (.binOp .eq vn (.intLit 0))
            (.app (.app vack (.binOp .sub vm (.intLit 1))) (.intLit 1))
            (.app (.app vack (.binOp .sub vm (.intLit 1)))
              (.app (.app vack vm) (.binOp .sub vn (.intLit 1)))))))
  let bs : List (Name × DynDR) := [(srcVar "ack", ⟨ackTy, evalBaseR ackBody⟩)]
  let fixPair := letRecFixR bs [] DMap.empty
  have hfp : letRecStepR bs [] DMap.empty fixPair = fixPair := letRecFixR_eq bs [] DMap.empty
  have hstepEq : ∀ (f : TR ackTy) (m n : ℤ),
      (letRecStepR bs [] DMap.empty (f, BottomUnit.unit)).1 (Flat.val m) (Flat.val n) =
        if m = 0 then Flat.val (n + 1)
        else if n = 0 then f (Flat.val (m - 1)) (Flat.val 1)
        else f (Flat.val (m - 1)) (f (Flat.val m) (Flat.val (n - 1))) := fun f m n => by
    rw [letRecStepR_eq]
    simp only [evalTupleR_cons, evalTupleR_nil, extendTupleR_cons, extendTupleR_nil,
      bs, ackBody, ackTy, vm, vn, vack, evalBaseR_lam, evalBaseR_ite, evalBaseR_binOp,
      evalBaseR_app, evalBaseR_var, evalBaseR_intLit]
    rw [mkLamR_apply, mkLamR_apply]
    simp only [mkIfR_apply, mkBinOpR_apply, mkAppR_apply, mkVarR_apply, mkIntR_apply,
      evalBinOpR_eq, evalBinOpR_add, evalBinOpR_sub, Flat.bindCPO_val,
      EnvR.lookupTy_insertTy_self]
    rw [EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "m" ≠ srcVar "n"),
      EnvR.lookupTy_insertTy_self,
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "ack" ≠ srcVar "n"),
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "ack" ≠ srcVar "m"),
      EnvR.lookupTy_insertTy_self]
    simp only [Flat.bindCPO_val]
    by_cases hm : m = 0
    · subst hm; simp
    · by_cases hn : n = 0
      · subst hn; simp [hm]
      · simp [hm, hn]
  have hstepBot : ∀ (f : TR ackTy) (m : ℤ), m ≠ 0 →
      (letRecStepR bs [] DMap.empty (f, BottomUnit.unit)).1 (Flat.val m) ⊥ = ⊥ := fun f m hm => by
    rw [letRecStepR_eq]
    simp only [evalTupleR_cons, evalTupleR_nil, extendTupleR_cons, extendTupleR_nil,
      bs, ackBody, ackTy, vm, vn, vack, evalBaseR_lam, evalBaseR_ite, evalBaseR_binOp,
      evalBaseR_app, evalBaseR_var, evalBaseR_intLit]
    rw [mkLamR_apply, mkLamR_apply]
    simp only [mkIfR_apply, mkBinOpR_apply, mkAppR_apply, mkVarR_apply, mkIntR_apply,
      evalBinOpR_eq, evalBinOpR_add, evalBinOpR_sub, Flat.bindCPO_val,
      EnvR.lookupTy_insertTy_self]
    rw [EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "m" ≠ srcVar "n"),
      EnvR.lookupTy_insertTy_self]
    simp only [Flat.bindCPO_val, hm, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hfixEq : ∀ m n : ℤ,
      fixPair.1 (Flat.val m) (Flat.val n) =
        if m = 0 then Flat.val (n + 1)
        else if n = 0 then fixPair.1 (Flat.val (m - 1)) (Flat.val 1)
        else fixPair.1 (Flat.val (m - 1)) (fixPair.1 (Flat.val m) (Flat.val (n - 1))) := by
    intro m n
    have h1 := congrArg (fun p : TupleR bs => p.1 (Flat.val m) (Flat.val n)) hfp
    have hp : fixPair = (fixPair.1, BottomUnit.unit) := by
      cases fixPair with | mk a b => cases b; rfl
    rw [hp] at h1
    exact h1.symm.trans (hstepEq fixPair.1 m n)
  have hfixBot : fixPair.1 (Flat.val 2) ⊥ = ⊥ := by
    have h1 := congrArg (fun p : TupleR bs => p.1 (Flat.val 2) ⊥) hfp
    have hp : fixPair = (fixPair.1, BottomUnit.unit) := by
      cases fixPair with | mk a b => cases b; rfl
    rw [hp] at h1
    exact h1.symm.trans (hstepBot fixPair.1 2 (by decide))
  have hack0 : ∀ n : ℤ, fixPair.1 (Flat.val 0) (Flat.val n) = Flat.val (n + 1) := fun n => by
    rw [hfixEq 0 n]; simp
  have hack1 : ∀ k : ℕ, fixPair.1 (Flat.val 1) (Flat.val (k : ℤ)) = Flat.val ((k : ℤ) + 2) := by
    intro k; induction k with
    | zero =>
      rw [Nat.cast_zero, hfixEq 1 0]; simp [hack0]
    | succ k ih =>
      rw [hfixEq 1 ((k + 1 : ℕ) : ℤ)]
      have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      simp only [show (1 : ℤ) ≠ 0 by decide, ↓reduceIte, hne, hsub, ih]
      rw [show (1 : ℤ) - 1 = 0 by decide, hack0]
      congr 1
  have hack2_pos : ∀ k : ℕ,
      fixPair.1 (Flat.val 2) (Flat.val (k : ℤ)) = Flat.val (2 * (k : ℤ) + 3) := by
    intro k; induction k with
    | zero =>
      rw [Nat.cast_zero, hfixEq 2 0]
      have h11 := hack1 1
      simp only [Nat.cast_one] at h11
      simp [show (2 : ℤ) - 1 = 1 by decide, h11]
    | succ k ih =>
      rw [hfixEq 2 ((k + 1 : ℕ) : ℤ)]
      have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      simp only [show (2 : ℤ) ≠ 0 by decide, ↓reduceIte, hne, hsub, ih]
      have harg : (2 * (k : ℤ) + 3) = ((2 * k + 3 : ℕ) : ℤ) := by omega
      rw [show (2 : ℤ) - 1 = 1 by decide, harg, hack1 (2 * k + 3)]
      congr 1
  have hack2_neg : ∀ n : ℤ, n < 0 → fixPair.1 (Flat.val 2) (Flat.val n) = ⊥ := by
    intro n hn
    let _ : OrderBot (TupleR bs) := instOrderBotTupleR bs
    have hiter : ∀ (j : ℕ) (m : ℤ), m < 0 →
        ((letRecStepR bs [] DMap.empty)^[j] ⊥).1 (Flat.val 2) (Flat.val m) = ⊥ := by
      intro j; induction j with
      | zero => intros; rfl
      | succ j ih =>
        intro m hm
        rw [Function.iterate_succ_apply']
        set prev := (letRecStepR bs [] DMap.empty)^[j] ⊥
        have hp : prev = (prev.1, BottomUnit.unit) := by
          cases prev with | mk a b => cases b; rfl
        rw [hp, hstepEq]
        have hm0 : m ≠ 0 := by omega
        simp only [show (2 : ℤ) ≠ 0 by decide, ↓reduceIte, hm0]
        rw [show prev.1 (Flat.val 2) (Flat.val (m - 1)) = ⊥ from ih (m - 1) (by omega)]
        have hbot1 : ∀ (j' : ℕ),
            ((letRecStepR bs [] DMap.empty)^[j'] ⊥).1 (Flat.val 1) ⊥ = ⊥ := by
          intro j'; cases j' with
          | zero => rfl
          | succ j'' =>
            rw [Function.iterate_succ_apply']
            set p' := (letRecStepR bs [] DMap.empty)^[j''] ⊥
            have hp' : p' = (p'.1, BottomUnit.unit) := by
              cases p' with | mk a b => cases b; rfl
            rw [hp']; exact hstepBot p'.1 1 (by decide)
        exact hbot1 j
    apply le_antisymm _ bot_le
    refine map_letRecFixR_le bs [] DMap.empty
      (fun p : TupleR bs => p.1 (Flat.val 2) (Flat.val n)) ?_ ⊥ (fun j => by rw [hiter j n hn])
    exact ωScottContinuous.of_monotone_map_ωSup
      ⟨fun _ _ h => h.1 (Flat.val 2) (Flat.val n), fun _ => rfl⟩
  have hmean : ∀ v : Flat ℤ, meaningBaseR baseAck2 v = fixPair.1 (Flat.val 2) v := fun v => by
    change (evalBaseR
      (.letRec (.cons (srcVar "ack") ackBody .nil)
        (.app vack (.intLit 2)))).toHom DMap.empty [] v = _
    simp only [evalBaseR_letRec, evalBaseBindsR_cons, evalBaseBindsR_nil,
      evalBaseR_app, evalBaseR_intLit, mkLetRecR_apply, mkAppR_apply, mkIntR_apply,
      extendTupleR_cons, extendTupleR_nil]
    dsimp only [vack]
    rw [evalBaseR_var, mkVarR_apply, EnvR.lookupTy_insertTy_self]
  refine ⟨fun n => ?_, (hmean ⊥).trans hfixBot⟩
  rw [hmean (Flat.val n)]
  by_cases h0 : 0 ≤ n
  · rw [ite_eq_left h0]
    lift n to ℕ using h0
    exact hack2_pos n
  · rw [ite_eq_right h0]
    exact hack2_neg n (by omega)

end

end Papers.arxiv_2201_00495
