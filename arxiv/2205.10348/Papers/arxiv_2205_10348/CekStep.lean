module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norman Danner, James S. Royer, "General
   Ramified Recurrence and Polynomial-time Completeness", arXiv:2205.10348,
   https://arxiv.org/abs/2205.10348. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10348.CekGadgets

/-!
# Compiling the `S₁⁻`-CEK Machine into `RS₁⁻`: Lemma `l:hs:mod` and Theorem `t:hs`

This module compiles the deterministic `S₁⁻`-CEK transition function (`CekMachine.lean`) into
safe-tier `RS₁⁻` (`eCekStep`) and wraps it in a polynomially clocked `fold_{tyNat}` (`eCekMod`,
Figure `fig:f0'`, `ms.tex:2263-2324`), proving both the ramified clocked completeness lemma
(**Lemma `l:hs:mod`**, `ms.tex:2724-2733`) and completeness of `RS₁⁻` over hereditarily sequential
types (**Theorem `t:hs`**, `ms.tex:1825-1832`).

## Main definitions

- `idxOfExpr`, `idxOfVar`: canonical static table indices for expressions and variables.
- `tyRecord`, `tyKont`, `tyCtrl`, `tyState`: ground types encoding CEK states (`ms.tex:2142-2255`).
- `encFrame`, `encEnv`, `encCtrl`, `encState`: exact `ValTree` encodings of CEK states.
- `eCekStep`: closed `RS₁⁻` implementation of `cekStepTotal` (`tyNat × safe(State) → safe(State)`).
- `eCekMod`: closed clocked `RS₁⁻` evaluator `f* : tyNat × safe(γ₁) → safe(γ₀)`.

## Main results

- `hasTypeRS1_eCekStep`, `evalVal_eCekStep_some`, `evalVal_eCekStep_final`: typing and exact
  simulation of `cekStep` and final states by `eCekStep`.
- `lemma_hs_mod_evalVal`, `lemma_hs_mod`: **Lemma `l:hs:mod`** (`ms.tex:2724-2733`).
- `theorem_hs`: **Theorem `t:hs`** (`ms.tex:1825-1832`).
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Static Index Helpers (`idxOfExpr`, `idxOfVar`) -/

/-- Canonical index of an expression `e` in `exprs` (first occurrence, or `0` if absent). -/
@[expose] def idxOfExpr (exprs : List Expr) (e : Expr) : ℕ :=
  (exprs.idxOf? e).getD 0

/-- Canonical index of a variable identifier `x` in `vars` (first occurrence, or `0` if absent). -/
@[expose] def idxOfVar (vars : List ℕ) (x : ℕ) : ℕ :=
  (vars.idxOf? x).getD 0

private theorem idxOf_spec_gen {α : Type} [DecidableEq α] :
    ∀ {l : List α} {a : α}, a ∈ l →
      ∃ hlt : (l.idxOf? a).getD 0 < l.length, l[(l.idxOf? a).getD 0]'hlt = a
  | [], _, h => absurd h (by simp)
  | b :: rest, a, h => by
    by_cases hab : b = a
    · subst hab
      have : (b :: rest).idxOf? b = some 0 := by simp [List.idxOf?_cons]
      exact ⟨by simp [this], by simp [this]⟩
    · have ha' : a ∈ rest := (List.mem_cons.mp h).resolve_left (fun heq ↦ hab heq.symm)
      obtain ⟨hlt, heq⟩ := idxOf_spec_gen ha'
      have hbeq : (b == a) = false := beq_false_of_ne hab
      have hidx : ((b :: rest).idxOf? a).getD 0 = (rest.idxOf? a).getD 0 + 1 := by
        simp only [List.idxOf?_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        cases hopt : rest.idxOf? a with
        | none =>
          have : a ∉ rest := by simpa [List.idxOf?_eq_none_iff] using hopt
          exact absurd ha' this
        | some j => simp
      exact ⟨by simp [hidx, hlt], by simp [hidx, heq]⟩

/-- If `e ∈ exprs`, then `idxOfExpr exprs e < exprs.length` and `exprs[idxOfExpr exprs e] = e`. -/
theorem idxOfExpr_spec {exprs : List Expr} {e : Expr} (he : e ∈ exprs) :
    ∃ hlt : idxOfExpr exprs e < exprs.length, exprs[idxOfExpr exprs e]'hlt = e :=
  idxOf_spec_gen he

/-- If `x ∈ vars`, then `idxOfVar vars x < vars.length` and `vars[idxOfVar vars x] = x`. -/
theorem idxOfVar_spec {vars : List ℕ} {x : ℕ} (hx : x ∈ vars) :
    ∃ hlt : idxOfVar vars x < vars.length, vars[idxOfVar vars x]'hlt = x :=
  idxOf_spec_gen hx

/-- `idxOfVar vars` is injective on `vars`. -/
theorem idxOfVar_injOn {vars : List ℕ} {x y : ℕ} (hx : x ∈ vars) (hy : y ∈ vars)
    (heq : idxOfVar vars x = idxOfVar vars y) : x = y := by
  obtain ⟨hlx, hgx⟩ := idxOfVar_spec hx
  obtain ⟨hly, hgy⟩ := idxOfVar_spec hy
  rw [← hgx, ← hgy]
  congr 1

/-! ### CEK State Ground Types and `ValTree` Encodings -/

/-- Continuation record ground type `Record = tyFin E + (Grd + unit)` (`ms.tex:2142-2146`). -/
@[expose] def tyRecord (E : ℕ) (Grd : NormTy) : NormTy :=
  .sum (tyFin E) (.sum Grd .unit)

/-- Continuation stack ground type `Kont = tyList (tyRecord E Grd)`. -/
@[expose] def tyKont (E : ℕ) (Grd : NormTy) : NormTy :=
  tyList (tyRecord E Grd)

/-- Control ground type `Context = tyFin E + Grd` (`ms.tex:2250-2251`). -/
@[expose] def tyCtrl (E : ℕ) (Grd : NormTy) : NormTy :=
  .sum (tyFin E) Grd

/-- Full CEK state ground type `State = Context × (Alist × Kont)` (`ms.tex:2254`). -/
@[expose] def tyState (E V : ℕ) (Grd : NormTy) : NormTy :=
  .prod (tyCtrl E Grd) (.prod (tyAlist V Grd) (tyKont E Grd))

/-- Inhabitedness of `tyRecord`, `tyKont`, `tyCtrl`, and `tyState`. -/
theorem isInhabited_tyState {E V : ℕ} {Grd : NormTy} (hG : Grd.isInhabited = true) :
    (tyRecord E Grd).isInhabited = true ∧
    (tyKont E Grd).isInhabited = true ∧
    (tyCtrl E Grd).isInhabited = true ∧
    (tyAlist V Grd).isInhabited = true ∧
    (tyState E V Grd).isInhabited = true := by
  have hR : (tyRecord E Grd).isInhabited = true := by
    simp [tyRecord, NormTy.isInhabited, hG]
  have hK : (tyKont E Grd).isInhabited = true := isInhabited_tyList hR
  have hC : (tyCtrl E Grd).isInhabited = true := by
    simp [tyCtrl, NormTy.isInhabited, hG]
  have hA : (tyAlist V Grd).isInhabited = true :=
    isInhabited_tyList (by simp [tyAlistEntry_eq, NormTy.isInhabited, hG])
  have hS : (tyState E V Grd).isInhabited = true := by
    simp [tyState, NormTy.isInhabited, hC, hA, hK]
  exact ⟨hR, hK, hC, hA, hS⟩

/-- Encode a `CekFrame` into `ValTree` of type `tyRecord (exprs.length - 1) (tySumList tys)`. -/
@[expose] def encFrame (exprs : List Expr) (tys : List NormTy) : CekFrame → ValTree
  | .exprFrame e =>
    .inj true (tyFin (exprs.length - 1)) (.sum (tySumList tys) .unit)
      (valFin (exprs.length - 1) (idxOfExpr exprs e))
  | .pair₂ v =>
    .inj false (tyFin (exprs.length - 1)) (.sum (tySumList tys) .unit)
      (.inj true (tySumList tys) .unit (encVal tys v))
  | .popEnv =>
    .inj false (tyFin (exprs.length - 1)) (.sum (tySumList tys) .unit)
      (.inj false (tySumList tys) .unit .unit)

/-- Encode a `ValEnv` as a decoded association list `List (ℕ × ValTree)` over `(vars, tys)`. -/
@[expose] def encEnvPairs (vars : List ℕ) (tys : List NormTy) (ρ : ValEnv) :
    List (ℕ × ValTree) :=
  ρ.map fun p ↦ (idxOfVar vars p.1, encVal tys p.2)

/-- Encode a `ValEnv` into `ValTree` of type `tyAlist (vars.length - 1) (tySumList tys)`. -/
@[expose] def encEnv (vars : List ℕ) (tys : List NormTy) (ρ : ValEnv) : ValTree :=
  encAlist (vars.length - 1) (tySumList tys) (encEnvPairs vars tys ρ)

/-- Encode a `CekCtrl` into `ValTree` of type `tyCtrl (exprs.length - 1) (tySumList tys)`. -/
@[expose] def encCtrl (exprs : List Expr) (tys : List NormTy) : CekCtrl → ValTree
  | .expr e =>
    .inj true (tyFin (exprs.length - 1)) (tySumList tys)
      (valFin (exprs.length - 1) (idxOfExpr exprs e))
  | .val v =>
    .inj false (tyFin (exprs.length - 1)) (tySumList tys) (encVal tys v)

/-- Encode a `List CekFrame` into `ValTree` of type `tyKont (exprs.length - 1) (tySumList tys)`. -/
@[expose] def encKont (exprs : List Expr) (tys : List NormTy) (k : List CekFrame) : ValTree :=
  ValTree.ofList (tyRecord (exprs.length - 1) (tySumList tys)) (k.map (encFrame exprs tys))

/-- Encode a `CekState` into `ValTree` of type `tyState`. -/
@[expose] def encState (exprs : List Expr) (vars : List ℕ) (tys : List NormTy)
    (s : CekState) : ValTree :=
  let E := exprs.length - 1
  let V := vars.length - 1
  let Grd := tySumList tys
  .pair (tyCtrl E Grd) (.prod (tyAlist V Grd) (tyKont E Grd))
    (encCtrl exprs tys s.ctrl)
    (.pair (tyAlist V Grd) (tyKont E Grd) (encEnv vars tys s.env) (encKont exprs tys s.kont))

/-- Helper: `encVal tys v` has type `tySumList tys` whenever `ValInU U v` and `U ⊆ tys`. -/
theorem hasType_encVal {U : Finset NormTy} {tys : List NormTy} (hsub : ∀ t ∈ U, t ∈ tys)
    {v : ValTree} (hv : ValInU U v) :
    (encVal tys v).HasType (tySumList tys) := by
  obtain ⟨hlt, heq⟩ := idxOfTy_spec (hsub v.tyOf hv.2)
  exact hasType_valSumList tys (idxOfTy tys v.tyOf) hlt (by rw [heq]; exact hv.1)

/-- Helper: `encFrame` has type `tyRecord` for frames satisfying `InTable`. -/
theorem hasType_encFrame {exprs : List Expr} {U : Finset NormTy} {tys : List NormTy}
    (hsub : ∀ t ∈ U, t ∈ tys) {fr : CekFrame}
    (hfr : match fr with | .exprFrame e => e ∈ exprs | .pair₂ v => ValInU U v | .popEnv => True) :
    (encFrame exprs tys fr).HasType (tyRecord (exprs.length - 1) (tySumList tys)) := by
  cases fr with
  | exprFrame e => exact .inj_left (hasType_valFin _ _)
  | pair₂ v => exact .inj_right (.inj_left (hasType_encVal hsub hfr))
  | popEnv => exact .inj_right (.inj_right .unit)

/-- Helper: `encEnv` has type `tyAlist` for environments satisfying `InTable`. -/
theorem hasType_encEnv {vars : List ℕ} {U : Finset NormTy} {tys : List NormTy}
    (hsub : ∀ t ∈ U, t ∈ tys) {ρ : ValEnv} (hρ : ∀ p ∈ ρ, p.1 ∈ vars ∧ ValInU U p.2) :
    (encEnv vars tys ρ).HasType (tyAlist (vars.length - 1) (tySumList tys)) := by
  refine hasType_ofList fun u hu ↦ ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact .pair (hasType_valFin _ _) (hasType_encVal hsub (hρ p hp).2)

/-- Helper: `encKont` has type `tyKont` for continuations satisfying `InTable`. -/
theorem hasType_encKont {exprs : List Expr} {U : Finset NormTy} {tys : List NormTy}
    (hsub : ∀ t ∈ U, t ∈ tys) {k : List CekFrame}
    (hk : ∀ fr ∈ k, match fr with
      | .exprFrame e => e ∈ exprs | .pair₂ v => ValInU U v | .popEnv => True) :
    (encKont exprs tys k).HasType (tyKont (exprs.length - 1) (tySumList tys)) := by
  refine hasType_ofList fun u hu ↦ ?_
  obtain ⟨fr, hfr, rfl⟩ := List.mem_map.mp hu
  exact hasType_encFrame hsub (hk fr hfr)

/-- Lookup equivalence between `ValEnv.lookup` and `List.find?` on `encEnvPairs`. -/
theorem find_encEnvPairs {vars : List ℕ} {tys : List NormTy} {ρ : ValEnv} {x : ℕ} {v : ValTree}
    (hx : x ∈ vars) (hρ : ∀ p ∈ ρ, p.1 ∈ vars) (hlu : ρ.lookup x = some v) :
    ((encEnvPairs vars tys ρ).find? (fun p ↦ p.1 == idxOfVar vars x)).map Prod.snd =
      some (encVal tys v) := by
  induction ρ with
  | nil => simp at hlu
  | cons p rest ih =>
    rcases p with ⟨y, w⟩
    simp only [encEnvPairs, List.map_cons, List.find?_cons]
    simp only [ValEnv.lookup_cons] at hlu
    by_cases hxp : x = y
    · subst hxp
      simp only [↓reduceIte, Option.some.injEq] at hlu
      subst hlu
      simp
    · simp only [hxp, ↓reduceIte] at hlu
      have hne : idxOfVar vars y ≠ idxOfVar vars x := fun heq ↦
        hxp (idxOfVar_injOn (hρ (y, w) List.mem_cons_self) hx heq).symm
      have hbeq : (idxOfVar vars y == idxOfVar vars x) = false := beq_false_of_ne hne
      rw [hbeq]
      exact ih (fun q hq ↦ hρ q (List.mem_cons_of_mem _ hq)) hlu

/-! ### Compiled Safe `RS₁⁻` CEK Step Function (`eCekStep`) -/

/-- Expression-control transition branch for `exprs[i]` inside `eCekStep`
(free variables: only `0`, bound to `(b₀, (ctrl, (ρ, k)))`). -/
@[expose] def eCekStepExprBranch (exprs : List Expr) (vars : List ℕ) (tys : List NormTy)
    (i : Fin (exprs.length - 1 + 1)) : Expr :=
  let E := exprs.length - 1
  let V := vars.length - 1
  let Grd := tySumList tys
  let b0 := Expr.proj true (.var 0)
  let s := Expr.proj false (.var 0)
  let rho := Expr.proj true (.proj false s)
  let kont := Expr.proj false (.proj false s)
  let mkState (c a k : Expr) : Expr := .pair c (.pair a k)
  let mkCtrlE (e' : Expr) : Expr := .inj true (tyFin E) Grd (eValFinS E (idxOfExpr exprs e'))
  let mkCtrlV (v : Expr) : Expr := .inj false (tyFin E) Grd v
  let pushExprFrame : Expr :=
    eConsS (tyRecord E Grd) (.inj true (tyFin E) (.sum Grd .unit) (eValFinS E i.1)) kont
  match exprs[i.1]?.getD .unit with
  | .var x =>
    mkState (mkCtrlV (.app (eLookup V Grd) (.pair b0 (.pair (eValFinS V (idxOfVar vars x)) rho))))
      rho kont
  | .app (.lam _ _) e₁ => mkState (mkCtrlE e₁) rho pushExprFrame
  | .unit =>
    if _ : NormTy.unit ∈ tys then
      mkState (mkCtrlV (eInjSumListS tys (idxOfTy tys .unit) eUnitS)) rho kont
    else s
  | .pair e₁ _ => mkState (mkCtrlE e₁) rho pushExprFrame
  | .proj _ e => mkState (mkCtrlE e) rho pushExprFrame
  | .inj _ _ _ e => mkState (mkCtrlE e) rho pushExprFrame
  | .case e₀ _ _ _ _ => mkState (mkCtrlE e₀) rho pushExprFrame
  | .constr _ e => mkState (mkCtrlE e) rho pushExprFrame
  | .destr _ e => mkState (mkCtrlE e) rho pushExprFrame
  | .fold P γ (.lam z body) e₁ =>
    mkState (mkCtrlE (expandFold P γ z body e₁)) rho kont
  | _ => s

/-- Generic safe data-type destructor `eGrdDestrAny tys : safeTy Grd → safeTy Grd`, destructing
any `.mu Q` summand in `tys` without requiring the syntactic tag `P` to be passed separately. -/
@[expose] def eGrdDestrAny (tys : List NormTy) : Expr :=
  .lam 0 (eCaseSumListS tys 1 2 (.var 0) fun i ↦
    match tys[i.1]'i.2 with
    | .mu Q =>
      if _ : Q.applyNorm (.mu Q) ∈ tys then
        eInjSumListS tys (idxOfTy tys (Q.applyNorm (.mu Q))) (.destrS Q (.var 2))
      else eDefaultS (tySumList tys)
    | _ => eDefaultS (tySumList tys))

/-- Typing of `eGrdDestrAny tys`. -/
theorem hasTypeRS1_eGrdDestrAny (tys : List NormTy) (hne : tys ≠ [])
    (hinh : ∀ t ∈ tys, t.isInhabited = true) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eGrdDestrAny tys)
      (.arrow (safeTy (tySumList tys)) (safeTy (tySumList tys))) := by
  have hgi := isInhabited_tySumList tys hinh
  refine .lam (by simp [hgi]) ?_
  refine hasTypeRS1_eCaseSumListS tys hne hinh 1 2 (by omega) (by simp) (fun i ↦ ?_)
    (.var (by simp) (by simp [hgi])) (fun i ↦ ?_)
  · cases tys[i.1]'i.2 with
    | mu Q =>
      dsimp only
      by_cases hm : Q.applyNorm (.mu Q) ∈ tys
      · simp only [dite_eq_left hm]
        exact not_mem_fv_eInjSumListS _ _ _ 1 (by simp)
      · simp only [dite_eq_right hm, fv_eDefaultS hgi, Finset.notMem_empty, not_false_eq_true]
    | _ => simp [fv_eDefaultS hgi]
  · have hi_inh := hinh _ (List.getElem_mem i.2)
    cases hti : tys[i.1]'i.2 with
    | mu Q =>
      dsimp only
      by_cases hm : Q.applyNorm (.mu Q) ∈ tys
      · simp only [dite_eq_left hm]
        obtain ⟨hlt, heq⟩ := idxOfTy_spec hm
        refine hasTypeRS1_eInjSumListS tys _ hlt hinh ?_
        rw [heq]
        have hvar : HasTypeRS1 (Ctx.extend (Ctx.extend Γ 0 (safeTy (tySumList tys))) 2
            (safeTy (.mu Q))) (.var 2) (.ground (.safeMu Q)) :=
          .var (by simp [safeTy_mu])
            (by simpa [hti, safeTy_mu] using
              (show (safeTy (tys[i.1]'i.2)).isInhabited = true by simp [hi_inh]))
        exact .destrS hvar
      · simp only [dite_eq_right hm]; exact hasTypeRS1_eDefaultS hgi _
    | _ => exact hasTypeRS1_eDefaultS hgi _

/-- Exact semantics of `eGrdDestrAny tys` on any encoded constructor value `.constr Q a`. -/
theorem evalVal_eGrdDestrAny (tys : List NormTy) (hinh : ∀ t ∈ tys, t.isInhabited = true)
    {Q : PolyF} {e : Expr} {ρ : ValEnv} {a : ValTree}
    (hm : NormTy.mu Q ∈ tys) (hu : Q.applyNorm (.mu Q) ∈ tys)
    (ha : a.HasType (Q.applyNorm (.mu Q)))
    (he : EvalVal e ρ (encVal tys (.constr Q a))) :
    EvalVal (.app (eGrdDestrAny tys) e) ρ (encVal tys a) := by
  have hgi := isInhabited_tySumList tys hinh
  obtain ⟨hi, heqi⟩ := idxOfTy_spec hm
  obtain ⟨hr, _⟩ := idxOfTy_spec hu
  refine .app he ?_
  refine evalVal_eCaseSumListS tys (idxOfTy tys (.mu Q)) hi 1 2 (by omega) (fun i ↦ ?_)
    (EvalVal.var (v := encVal tys (.constr Q a)) (by simp)) ?_
  · cases tys[i.1]'i.2 with
    | mu Q' =>
      dsimp only
      by_cases hmq : Q'.applyNorm (.mu Q') ∈ tys
      · simp only [dite_eq_left hmq]
        exact not_mem_fv_eInjSumListS _ _ _ 1 (by simp)
      · simp only [dite_eq_right hmq, fv_eDefaultS hgi, Finset.notMem_empty, not_false_eq_true]
    | _ => simp [fv_eDefaultS hgi]
  · simp only [heqi, hu, ↓reduceDIte]
    have hd : EvalVal (.destrS Q (.var 2))
        ((ρ.extend 0 (encVal tys (.constr Q a))).extend 2 (.constr Q a)) a :=
      .destrS (EvalVal.var (v := .constr Q a) (by simp))
    simpa [encVal_eq, ValTree.tyOf_eq_of_hasType ha] using
      evalVal_eInjSumListS tys (idxOfTy tys (Q.applyNorm (.mu Q))) hr hd

/-- Value-control `exprFrame exprs[i]` transition branch inside `eCekStep`
(free variables: `0` = `(b₀, s)`, `3` = `v : Grd`, `5` = `(fr, k') : Record × Kont`). -/
@[expose] def eCekStepFrameBranch (exprs : List Expr) (vars : List ℕ) (tys : List NormTy)
    (i : Fin (exprs.length - 1 + 1)) : Expr :=
  let E := exprs.length - 1
  let V := vars.length - 1
  let Grd := tySumList tys
  let s := Expr.proj false (.var 0)
  let rho := Expr.proj true (.proj false s)
  let v := Expr.var 3
  let kont' := Expr.proj false (.var 5)
  let mkState (c a k : Expr) : Expr := .pair c (.pair a k)
  let mkCtrlE (e' : Expr) : Expr := .inj true (tyFin E) Grd (eValFinS E (idxOfExpr exprs e'))
  let mkCtrlV (val : Expr) : Expr := .inj false (tyFin E) Grd val
  let popFrame : Expr :=
    .inj false (tyFin E) (.sum Grd .unit) (.inj false Grd .unit eUnitS)
  let pair2Frame (val : Expr) : Expr :=
    .inj false (tyFin E) (.sum Grd .unit) (.inj true Grd .unit val)
  match exprs[i.1]?.getD .unit with
  | .app (.lam z body) _ =>
    mkState (mkCtrlE body)
      (eConsS (tyAlistEntry V Grd) (.pair (eValFinS V (idxOfVar vars z)) v) rho)
      (eConsS (tyRecord E Grd) popFrame kont')
  | .pair _ e₂ =>
    mkState (mkCtrlE e₂) rho (eConsS (tyRecord E Grd) (pair2Frame v) kont')
  | .proj b _ =>
    mkState (mkCtrlV (.app (eGrdProj tys b) v)) rho kont'
  | .inj b t₁ t₂ _ =>
    mkState (mkCtrlV (.app (eGrdInj tys b t₁ t₂) v)) rho kont'
  | .case _ x₁ e₁ x₂ e₂ =>
    .app (.lam 8 (.case (.proj true (.var 8))
      9 (mkState (mkCtrlE e₁)
          (eConsS (tyAlistEntry V Grd)
            (.pair (eValFinS V (idxOfVar vars x₁)) (.proj false (.var 8)))
            rho)
          (eConsS (tyRecord E Grd) popFrame kont'))
      10 (mkState (mkCtrlE e₂)
          (eConsS (tyAlistEntry V Grd)
            (.pair (eValFinS V (idxOfVar vars x₂)) (.proj false (.var 8)))
            rho)
          (eConsS (tyRecord E Grd) popFrame kont'))))
      (.app (eGrdSplitSum tys) v)
  | .constr P _ =>
    mkState (mkCtrlV (.app (eGrdConstr tys P) v)) rho kont'
  | .destr _ _ =>
    mkState (mkCtrlV (.app (eGrdDestrAny tys) v)) rho kont'
  | _ => s

/-- Closed safe `RS₁⁻` single-step CEK simulator `eCekStep : tyNat × safe(State) → safe(State)`. -/
@[expose] def eCekStep (exprs : List Expr) (vars : List ℕ) (tys : List NormTy) : Expr :=
  let E := exprs.length - 1
  let V := vars.length - 1
  let Grd := tySumList tys
  let s := Expr.proj false (.var 0)
  let ctrl := Expr.proj true s
  let rho := Expr.proj true (.proj false s)
  let kont := Expr.proj false (.proj false s)
  let mkState (c a k : Expr) : Expr := .pair c (.pair a k)
  let mkCtrlV (val : Expr) : Expr := .inj false (tyFin E) Grd val
  .lam 0
    (.case ctrl
      1 (eCaseFinS E 2 (.var 1) (eCekStepExprBranch exprs vars tys))
      3 (.case (.destrS (polyList (tyRecord E Grd)) kont)
          4 s
          5 (.case (.proj true (.var 5))
              6 (eCaseFinS E 7 (.var 6) (eCekStepFrameBranch exprs vars tys))
              11 (.case (.var 11)
                  12 (mkState (mkCtrlV (.app (eGrdPair tys) (.pair (.var 12) (.var 3))))
                      rho (.proj false (.var 5)))
                  13 (mkState (mkCtrlV (.var 3))
                      (.app (eTailS (tyAlistEntry V Grd)) rho)
                      (.proj false (.var 5)))))))

/-- Free variables of a well-typed `RS₁⁻` expression are bound in its context. -/
theorem hasTypeRS1_fv_mem {Γ : Ctx RTy} {e : Expr} {τ : RS1Ty}
    (h : HasTypeRS1 Γ e τ) : ∀ w ∈ e.fv, ∃ σ, Γ.lookup w = some σ := by
  induction h with
  | var hlu _ =>
    intro w hw; simp only [Expr.fv_var,
      Finset.mem_singleton] at hw; subst hw; exact ⟨_, hlu⟩
  | @lam _ u _ _ _ _ _ ih =>
    intro w hw; simp only [Expr.fv_lam,
      Finset.mem_erase] at hw
    obtain ⟨σ, hσ⟩ := ih w hw.2; rw [Ctx.lookup_extend_ne _ hw.1] at hσ; exact ⟨σ, hσ⟩
  | app _ _ ih₀ ih₁ | pair _ _ ih₀ ih₁ | fold _ _ _ ih₀ ih₁ =>
    intro w hw; simp only [Expr.fv_lam, Expr.fv_app, Expr.fv_pair,
      Expr.fv_fold,
                  Finset.mem_union] at hw
    exact hw.elim (ih₀ w) (ih₁ w)
  | unit => intro w hw; simp at hw
  | proj _ ih | inj _ _ _ ih | constr _ _ ih | destr _ ih | constrS _ _ ih | destrS _ ih
  | toSafe _ ih | toNorm _ _ ih | prim _ _ _ ih =>
    intro w hw; exact ih w (by simpa using hw)
  | @case _ _ z₁ _ z₂ _ _ _ _ _ _ _ _ ih₀ ih₁ ih₂ =>
    intro w hw; simp only [
      Expr.fv_case,
                  Finset.mem_union, Finset.mem_erase] at hw
    rcases hw with (h0 | ⟨hne1, h1⟩) | ⟨hne2, h2⟩
    · exact ih₀ w h0
    · obtain ⟨σ, hσ⟩ := ih₁ w h1; rw [Ctx.lookup_extend_ne _ hne1] at hσ; exact ⟨σ, hσ⟩
    · obtain ⟨σ, hσ⟩ := ih₂ w h2; rw [Ctx.lookup_extend_ne _ hne2] at hσ; exact ⟨σ, hσ⟩

/-- Free variables of a well-typed `S₁⁻` expression are bound in its context. -/
theorem hasTypeS1_fv_mem {Γ : Ctx NormTy} {e : Expr} {τ : S1Ty}
    (h : HasTypeS1 Γ e τ) : ∀ w ∈ e.fv, ∃ σ, Γ.lookup w = some σ := by
  induction h with
  | var hlu _ =>
    intro w hw; simp only [Expr.fv_var,
      Finset.mem_singleton] at hw; subst hw; exact ⟨_, hlu⟩
  | @lam _ u _ _ _ _ _ ih =>
    intro w hw; simp only [Expr.fv_lam,
      Finset.mem_erase] at hw
    obtain ⟨σ, hσ⟩ := ih w hw.2; rw [Ctx.lookup_extend_ne _ hw.1] at hσ; exact ⟨σ, hσ⟩
  | app _ _ ih₀ ih₁ | pair _ _ ih₀ ih₁ | fold _ _ _ ih₀ ih₁ =>
    intro w hw; simp only [Expr.fv_lam, Expr.fv_app, Expr.fv_pair,
      Expr.fv_fold,
                  Finset.mem_union] at hw
    exact hw.elim (ih₀ w) (ih₁ w)
  | unit => intro w hw; simp at hw
  | proj _ ih | inj _ _ _ ih | constr _ _ ih | destr _ ih =>
    intro w hw; exact ih w (by simpa using hw)
  | @case _ _ z₁ _ z₂ _ _ _ _ _ _ _ ih₀ ih₁ ih₂ =>
    intro w hw; simp only [
      Expr.fv_case,
                  Finset.mem_union, Finset.mem_erase] at hw
    rcases hw with (h0 | ⟨hne1, h1⟩) | ⟨hne2, h2⟩
    · exact ih₀ w h0
    · obtain ⟨σ, hσ⟩ := ih₁ w h1; rw [Ctx.lookup_extend_ne _ hne1] at hσ; exact ⟨σ, hσ⟩
    · obtain ⟨σ, hσ⟩ := ih₂ w h2; rw [Ctx.lookup_extend_ne _ hne2] at hσ; exact ⟨σ, hσ⟩

/-- Closed `RS₁⁻` expressions have empty free-variable sets. -/
theorem fv_empty_of_hasTypeRS1_nil {e : Expr} {τ : RS1Ty}
    (h : HasTypeRS1 [] e τ) : e.fv = ∅ := by
  ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
  obtain ⟨σ, hσ⟩ := hasTypeRS1_fv_mem h x hx; simp at hσ

private theorem not_mem_fv_of_hasTypeRS1_nil {e : Expr} {τ : RS1Ty}
    (h : HasTypeRS1 [] e τ) (y : ℕ) : y ∉ e.fv := by
  rw [fv_empty_of_hasTypeRS1_nil h]; exact Finset.notMem_empty y

private theorem isInhabited_cekDom {E V : ℕ} {Grd : NormTy}
    (hS : (tyState E V Grd).isInhabited = true) :
    (RTy.prod (.normMu polyNat) (safeTy (tyState E V Grd))).isInhabited = true := by
  simp [hS, show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]

/-- Typing of `eCekStepExprBranch` (and freshness of variable `2`). -/
private theorem eCekStepExprBranch_spec (exprs : List Expr) (vars : List ℕ) (tys : List NormTy)
    (hinh : ∀ t ∈ tys, t.isInhabited = true) (Γ : Ctx RTy)
    (h0 : Γ.lookup 0 = some (.prod (.normMu polyNat)
      (safeTy (tyState (exprs.length - 1) (vars.length - 1) (tySumList tys)))))
    (i : Fin (exprs.length - 1 + 1)) :
    2 ∉ (eCekStepExprBranch exprs vars tys i).fv ∧
    HasTypeRS1 Γ (eCekStepExprBranch exprs vars tys i)
      (.ground (safeTy (tyState (exprs.length - 1) (vars.length - 1) (tySumList tys)))) := by
  revert i
  set E := exprs.length - 1; set V := vars.length - 1; set Grd := tySumList tys
  intro i
  have hG : Grd.isInhabited = true := isInhabited_tySumList tys hinh
  obtain ⟨hR, hK, hC, hA, hS⟩ := isInhabited_tyState (E := E) (V := V) hG
  have hDom := isInhabited_cekDom hS
  have hv0 : HasTypeRS1 Γ (.var 0) (.ground (.prod (.normMu polyNat) (safeTy (tyState E V Grd)))) :=
    .var h0 hDom
  have hb0 : HasTypeRS1 Γ (.proj true (.var 0)) (.ground (.normMu polyNat)) := .proj (b := true) hv0
  have hs : HasTypeRS1 Γ (.proj false (.var 0)) (.ground (safeTy (tyState E V Grd))) :=
    .proj (b := false) hv0
  have hst_pair : HasTypeRS1 Γ (.proj false (.var 0))
      (.ground (.prod (safeTy (tyCtrl E Grd))
        (.prod (safeTy (tyAlist V Grd)) (safeTy (tyKont E Grd))))) :=
    hs
  have hrho : HasTypeRS1 Γ (.proj true (.proj false (.proj false (.var 0))))
      (.ground (safeTy (tyAlist V Grd))) :=
    .proj (b := true) (.proj (b := false) hst_pair)
  have hkont : HasTypeRS1 Γ (.proj false (.proj false (.proj false (.var 0))))
      (.ground (safeTy (tyKont E Grd))) :=
    .proj (b := false) (.proj (b := false) hst_pair)
  have hpush : HasTypeRS1 Γ
      (eConsS (tyRecord E Grd) (.inj true (tyFin E) (.sum Grd .unit) (eValFinS E i.1))
        (.proj false (.proj false (.proj false (.var 0)))))
      (.ground (safeTy (tyKont E Grd))) :=
    hasTypeRS1_eConsS hR
      (hasTypeRS1_injS (b := true) (isInhabited_tyFin E) (by simp [NormTy.isInhabited, hG])
        (hasTypeRS1_eValFinS E i.1 Γ))
      hkont
  have hmkE : ∀ e', HasTypeRS1 Γ
      (.inj true (tyFin E) Grd (eValFinS E (idxOfExpr exprs e')))
      (.ground (safeTy (tyCtrl E Grd))) :=
    fun e' ↦ hasTypeRS1_injS (b := true) (isInhabited_tyFin E) hG (hasTypeRS1_eValFinS E _ Γ)
  have hmkV : ∀ {ev}, HasTypeRS1 Γ ev (.ground (safeTy Grd)) →
      HasTypeRS1 Γ (.inj false (tyFin E) Grd ev) (.ground (safeTy (tyCtrl E Grd))) :=
    fun hev ↦ hasTypeRS1_injS (b := false) (isInhabited_tyFin E) hG hev
  unfold eCekStepExprBranch
  dsimp only
  generalize exprs[i.1]?.getD .unit = curExpr
  cases curExpr with
  | var x =>
    refine ⟨?_, .pair (hmkV (.app (hasTypeRS1_eLookup V hG Γ)
      (.pair hb0 (.pair (hasTypeRS1_eValFinS V _ Γ) hrho)))) (.pair hrho hkont)⟩
    have hfv_lk := not_mem_fv_of_hasTypeRS1_nil (hasTypeRS1_eLookup V hG []) 2
    simp [V, Grd, hfv_lk]
  | app f e₁ =>
    cases f with
    | lam z body =>
      exact ⟨by simp, .pair (hmkE e₁) (.pair hrho hpush)⟩
    | _ => exact ⟨by simp, hs⟩
  | unit =>
    by_cases hu : NormTy.unit ∈ tys
    · simp only [dite_eq_left hu]
      obtain ⟨hu_lt, hu_eq⟩ := idxOfTy_spec hu
      refine ⟨by simp only [Expr.fv_var, Expr.fv_pair,
        Expr.fv_proj,
                   Expr.fv_inj,
                   Finset.mem_union, not_or]; exact
          ⟨not_mem_fv_eInjSumListS _ _ _ 2 (by simp), by simp⟩,
        .pair (hmkV (hasTypeRS1_eInjSumListS tys _ hu_lt hinh
          (by rw [hu_eq]; exact hasTypeRS1_eUnitS Γ))) (.pair hrho hkont)⟩
    · simp only [dite_eq_right hu]
      exact ⟨by simp, hs⟩
  | pair e₁ _ => exact ⟨by simp, .pair (hmkE e₁) (.pair hrho hpush)⟩
  | proj _ e => exact ⟨by simp, .pair (hmkE e) (.pair hrho hpush)⟩
  | inj _ _ _ e => exact ⟨by simp, .pair (hmkE e) (.pair hrho hpush)⟩
  | case e₀ _ _ _ _ => exact ⟨by simp, .pair (hmkE e₀) (.pair hrho hpush)⟩
  | constr _ e => exact ⟨by simp, .pair (hmkE e) (.pair hrho hpush)⟩
  | destr _ e => exact ⟨by simp, .pair (hmkE e) (.pair hrho hpush)⟩
  | fold P γ f e₁ =>
    cases f with
    | lam z body =>
      exact ⟨by simp, .pair (hmkE (expandFold P γ z body e₁)) (.pair hrho hkont)⟩
    | _ => exact ⟨by simp, hs⟩
  | _ => exact ⟨by simp, hs⟩

/-- Typing of `eCekStepFrameBranch` (and freshness of variable `7`). -/
private theorem eCekStepFrameBranch_spec (exprs : List Expr) (vars : List ℕ) (tys : List NormTy)
    (hne : tys ≠ []) (hinh : ∀ t ∈ tys, t.isInhabited = true) (Γ : Ctx RTy)
    (h0 : Γ.lookup 0 = some (.prod (.normMu polyNat)
      (safeTy (tyState (exprs.length - 1) (vars.length - 1) (tySumList tys)))))
    (h3 : Γ.lookup 3 = some (safeTy (tySumList tys)))
    (h5 : Γ.lookup 5 = some (.prod (safeTy (tyRecord (exprs.length - 1) (tySumList tys)))
      (safeTy (tyKont (exprs.length - 1) (tySumList tys)))))
    (i : Fin (exprs.length - 1 + 1)) :
    7 ∉ (eCekStepFrameBranch exprs vars tys i).fv ∧
    HasTypeRS1 Γ (eCekStepFrameBranch exprs vars tys i)
      (.ground (safeTy (tyState (exprs.length - 1) (vars.length - 1) (tySumList tys)))) := by
  revert i
  set E := exprs.length - 1; set V := vars.length - 1; set Grd := tySumList tys
  intro i
  have hG : Grd.isInhabited = true := isInhabited_tySumList tys hinh
  obtain ⟨hR, hK, hC, hA, hS⟩ := isInhabited_tyState (E := E) (V := V) hG
  have hE_ent : (tyAlistEntry V Grd).isInhabited = true := by
    simp [tyAlistEntry_eq, NormTy.isInhabited, hG]
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (tyState E V Grd))).isInhabited = true := by
    simp [hS, show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  have hs : HasTypeRS1 Γ (.proj false (.var 0)) (.ground (safeTy (tyState E V Grd))) :=
    .proj (b := false) (.var h0 hDom)
  have hrho : ∀ Γ', Γ'.lookup 0 = some (.prod (.normMu polyNat) (safeTy (tyState E V Grd))) →
      HasTypeRS1 Γ' (.proj true (.proj false (.proj false (.var 0))))
        (.ground (safeTy (tyAlist V Grd))) := fun _ h0' ↦
    .proj (b := true) (.proj (b := false)
      (show HasTypeRS1 _ (.proj false (.var 0))
        (.ground (.prod (safeTy (tyCtrl E Grd))
          (.prod (safeTy (tyAlist V Grd)) (safeTy (tyKont E Grd)))))
        from .proj (b := false) (.var h0' hDom)))
  have hv : HasTypeRS1 Γ (.var 3) (.ground (safeTy Grd)) := .var h3 (by simp [hG])
  have hkont' : ∀ Γ', Γ'.lookup 5 = some (.prod (safeTy (tyRecord E Grd)) (safeTy (tyKont E Grd))) →
      HasTypeRS1 Γ' (.proj false (.var 5)) (.ground (safeTy (tyKont E Grd))) := fun _ h5' ↦
    .proj (b := false) (.var h5' (by
      simp only [
        RTy.isInhabited_safeMu, RTy.isInhabited_prod,
        RTy.isInhabited_ofNorm, RTy.isInhabited_toSafe,
        NormTy.isInhabited]
      exact Bool.and_eq_true_iff.mpr ⟨hR, hK⟩))
  have hmkE : ∀ Γ' e', HasTypeRS1 Γ'
      (.inj true (tyFin E) Grd (eValFinS E (idxOfExpr exprs e')))
      (.ground (safeTy (tyCtrl E Grd))) :=
    fun Γ' e' ↦ hasTypeRS1_injS (b := true) (isInhabited_tyFin E) hG (hasTypeRS1_eValFinS E _ Γ')
  have hmkV : ∀ {ev}, HasTypeRS1 Γ ev (.ground (safeTy Grd)) →
      HasTypeRS1 Γ (.inj false (tyFin E) Grd ev) (.ground (safeTy (tyCtrl E Grd))) :=
    fun hev ↦ hasTypeRS1_injS (b := false) (isInhabited_tyFin E) hG hev
  have hpop : ∀ Γ', HasTypeRS1 Γ'
      (.inj false (tyFin E) (.sum Grd .unit) (.inj false Grd .unit eUnitS))
      (.ground (safeTy (tyRecord E Grd))) := fun Γ' ↦
    hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (by simp [NormTy.isInhabited, hG])
      (hasTypeRS1_injS (b := false) hG rfl (hasTypeRS1_eUnitS Γ'))
  unfold eCekStepFrameBranch
  dsimp only
  generalize exprs[i.1]?.getD .unit = curExpr
  cases curExpr with
  | app f _ =>
    cases f with
    | lam z body =>
      exact ⟨by simp,
        .pair (hmkE Γ body) (.pair (hasTypeRS1_eConsS hE_ent (.pair (hasTypeRS1_eValFinS V _ Γ) hv)
          (hrho Γ h0)) (hasTypeRS1_eConsS hR (hpop Γ) (hkont' Γ h5)))⟩
    | _ => exact ⟨by simp, hs⟩
  | pair _ e₂ =>
    have hp2 : HasTypeRS1 Γ
        (.inj false (tyFin E) (.sum Grd .unit) (.inj true Grd .unit (.var 3)))
        (.ground (safeTy (tyRecord E Grd))) :=
      hasTypeRS1_injS (b := false) (isInhabited_tyFin E) (by simp [NormTy.isInhabited, hG])
        (hasTypeRS1_injS (b := true) hG rfl hv)
    exact ⟨by simp,
      .pair (hmkE Γ e₂) (.pair (hrho Γ h0) (hasTypeRS1_eConsS hR hp2 (hkont' Γ h5)))⟩
  | proj b _ =>
    have hfv := not_mem_fv_of_hasTypeRS1_nil (hasTypeRS1_eGrdProj tys hne hinh b []) 7
    exact ⟨by simp [hfv],
      .pair (hmkV (.app (hasTypeRS1_eGrdProj tys hne hinh b Γ) hv))
        (.pair (hrho Γ h0) (hkont' Γ h5))⟩
  | inj b t₁ t₂ _ =>
    have hfv := not_mem_fv_of_hasTypeRS1_nil (hasTypeRS1_eGrdInj tys hinh b t₁ t₂ []) 7
    exact ⟨by simp [hfv],
      .pair (hmkV (.app (hasTypeRS1_eGrdInj tys hinh b t₁ t₂ Γ) hv))
        (.pair (hrho Γ h0) (hkont' Γ h5))⟩
  | case _ x₁ e₁ x₂ e₂ =>
    have hfv := not_mem_fv_of_hasTypeRS1_nil (hasTypeRS1_eGrdSplitSum tys hne hinh []) 7
    refine ⟨by simp [hfv],
      .app (.lam (by simp [Grd, hG]) ?_)
        (.app (hasTypeRS1_eGrdSplitSum tys hne hinh Γ) hv)⟩
    have hv8 : HasTypeRS1 (Γ.extend 8 (safeTy (.prod tyBool Grd))) (.var 8)
        (.ground (.prod (safeTy tyBool) (safeTy Grd))) :=
      .var (by simp [safeTy_prod]) (by simp [hG])
    refine .case (Or.inr (by simp)) (.proj (b := true) hv8) ?_ ?_
    · have hv8' : HasTypeRS1 ((Γ.extend 8 (safeTy (.prod tyBool Grd))).extend 9 (safeTy .unit))
          (.var 8) (.ground (.prod (safeTy tyBool) (safeTy Grd))) :=
        .var (by simp [safeTy_prod]) (by simp [hG])
      exact .pair (hmkE _ e₁) (.pair (hasTypeRS1_eConsS hE_ent
        (.pair (hasTypeRS1_eValFinS V _ _) (.proj (b := false) hv8'))
        (hrho _ (by simp [h0]))) (hasTypeRS1_eConsS hR (hpop _) (hkont' _ (by simp [h5]))))
    · have hv8' : HasTypeRS1 ((Γ.extend 8 (safeTy (.prod tyBool Grd))).extend 10 (safeTy .unit))
          (.var 8) (.ground (.prod (safeTy tyBool) (safeTy Grd))) :=
        .var (by simp [safeTy_prod]) (by simp [hG])
      exact .pair (hmkE _ e₂) (.pair (hasTypeRS1_eConsS hE_ent
        (.pair (hasTypeRS1_eValFinS V _ _) (.proj (b := false) hv8'))
        (hrho _ (by simp [h0]))) (hasTypeRS1_eConsS hR (hpop _) (hkont' _ (by simp [h5]))))
  | constr P _ =>
    have hfv := not_mem_fv_of_hasTypeRS1_nil (hasTypeRS1_eGrdConstr tys hinh P []) 7
    exact ⟨by simp [hfv],
      .pair (hmkV (.app (hasTypeRS1_eGrdConstr tys hinh P Γ) hv))
        (.pair (hrho Γ h0) (hkont' Γ h5))⟩
  | destr _ _ =>
    have hfv := not_mem_fv_of_hasTypeRS1_nil (hasTypeRS1_eGrdDestrAny tys hne hinh []) 7
    exact ⟨by simp [hfv],
      .pair (hmkV (.app (hasTypeRS1_eGrdDestrAny tys hne hinh Γ) hv))
        (.pair (hrho Γ h0) (hkont' Γ h5))⟩
  | _ => exact ⟨by simp, hs⟩

/-- Typing of `eCekStep exprs vars tys`. -/
theorem hasTypeRS1_eCekStep (exprs : List Expr) (vars : List ℕ) (tys : List NormTy)
    (hne : tys ≠ []) (hinh : ∀ t ∈ tys, t.isInhabited = true) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eCekStep exprs vars tys)
      (.arrow (.prod (.normMu polyNat)
        (safeTy (tyState (exprs.length - 1) (vars.length - 1) (tySumList tys))))
        (safeTy (tyState (exprs.length - 1) (vars.length - 1) (tySumList tys)))) := by
  set E := exprs.length - 1
  set V := vars.length - 1
  set Grd := tySumList tys
  have hG : Grd.isInhabited = true := isInhabited_tySumList tys hinh
  obtain ⟨hR, hK, hC, hA, hS⟩ := isInhabited_tyState (E := E) (V := V) hG
  have hE_ent : (tyAlistEntry V Grd).isInhabited = true := by
    simp [tyAlistEntry_eq, NormTy.isInhabited, hG]
  have hDom := isInhabited_cekDom hS
  refine .lam hDom ?_
  have hs : ∀ Γ', Γ'.lookup 0 = some (.prod (.normMu polyNat) (safeTy (tyState E V Grd))) →
      HasTypeRS1 Γ' (.proj false (.var 0))
        (.ground (.prod (safeTy (tyCtrl E Grd)) (.prod (safeTy (tyAlist V Grd))
          (safeTy (tyKont E Grd))))) := fun _ h0 ↦
    .proj (b := false) (.var h0 hDom)
  have hctrl : HasTypeRS1 (Γ.extend 0 (.prod (.normMu polyNat) (safeTy (tyState E V Grd))))
      (.proj true (.proj false (.var 0)))
      (.ground (.sum (safeTy (tyFin E)) (safeTy Grd))) :=
    .proj (b := true) (hs _ (by simp))
  refine .case (Or.inr (by simp)) hctrl ?_ ?_
  · refine hasTypeRS1_eCaseFinS E 2 (by simp)
      (fun i ↦ (eCekStepExprBranch_spec exprs vars tys hinh
        (Ctx.extend ([] : Ctx RTy) 0 (.prod (.normMu polyNat) (safeTy (tyState E V Grd))))
        (by simp [E, V, Grd]) i).1)
      (.var (by simp) (by simp))
      (fun i ↦ (eCekStepExprBranch_spec exprs vars tys hinh _ (by simp [E, V, Grd]) i).2)
  · have hkont_mu : HasTypeRS1 ((Γ.extend 0
        (.prod (.normMu polyNat) (safeTy (tyState E V Grd)))).extend
        3 (safeTy Grd))
        (.proj false (.proj false (.proj false (.var 0))))
        (.ground (.safeMu (polyList (tyRecord E Grd)))) :=
      .proj (b := false) (.proj (b := false) (hs _ (by simp)))
    refine .case (Or.inr (by simp)) (.destrS (P := polyList (tyRecord E Grd)) hkont_mu)
      (.proj (b := false)
        (.var (γ := .prod (.normMu polyNat) (safeTy (tyState E V Grd))) (by simp) hDom)) ?_
    have hv5 : ∀ Γ', Γ'.lookup 5 =
        some (.prod (safeTy (tyRecord E Grd)) (safeTy (tyKont E Grd))) →
        HasTypeRS1 Γ' (.var 5)
          (.ground (.prod (safeTy (tyRecord E Grd)) (safeTy (tyKont E Grd)))) :=
      fun _ h5 ↦ .var h5 (by simp [hR, hK])
    refine .case (Or.inr (by simp))
      (.proj (b := true) (hv5 _ (by simp [tyKont, tyList_eq_mu, safeTy_mu])))
      ?_ ?_
    · refine hasTypeRS1_eCaseFinS E 7 (by simp)
        (fun i ↦ (eCekStepFrameBranch_spec exprs vars tys hne hinh
          (Ctx.extend (Ctx.extend (Ctx.extend ([] : Ctx RTy) 0
            (.prod (.normMu polyNat) (safeTy (tyState E V Grd))))
            3 (safeTy Grd)) 5 (.prod (safeTy (tyRecord E Grd)) (safeTy (tyKont E Grd))))
          (by simp [E, V, Grd]) (by simp [Grd]) (by simp [E, Grd]) i).1)
        (.var (by simp) (by simp))
        (fun i ↦ (eCekStepFrameBranch_spec exprs vars tys hne hinh _
          (by simp [E, V, Grd]) (by simp [Grd])
          (by simp [E, Grd, tyKont, tyList_eq_mu, safeTy_mu]) i).2)
    · refine .case (Or.inr (by simp))
        (.var (γ := .sum (safeTy Grd) (safeTy .unit)) (by simp [safeTy_eq])
          (by simp [hG])) ?_ ?_
      · exact .pair (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) hG
          (.app (hasTypeRS1_eGrdPair tys hne hinh _)
            (.pair (.var (by simp [Grd]) (by simp [Grd, hG]))
              (.var (by simp [Grd]) (by simp [Grd, hG])))))
          (.pair (.proj (b := true) (.proj (b := false) (hs _ (by simp))))
            (.proj (b := false)
              (hv5 _ (by simp [tyKont, tyList_eq_mu, safeTy_mu]))))
      · exact .pair (hasTypeRS1_injS (b := false) (isInhabited_tyFin E) hG
          (.var (by simp [Grd]) (by simp [Grd, hG])))
          (.pair (.app (hasTypeRS1_eTailS hE_ent _)
            (.proj (b := true) (.proj (b := false) (hs _ (by simp)))))
            (.proj (b := false)
              (hv5 _ (by simp [tyKont, tyList_eq_mu, safeTy_mu]))))

/-! ### Exact `EvalVal` Simulation of `cekStep` and Final States by `eCekStep` -/

/-- Exact `EvalVal` simulation of `eCekStep` on any final state `⟨.val v, ρ, []⟩`. -/
theorem evalVal_eCekStep_final (exprs : List Expr) (vars : List ℕ) (tys : List NormTy)
    {e : Expr} {ρ₀ : ValEnv} {b0 : ℕ} {v : ValTree} {ρ : ValEnv}
    (he : EvalVal e ρ₀ (.pair tyNat (tyState (exprs.length - 1) (vars.length - 1) (tySumList tys))
      (ValTree.ofNat b0) (encState exprs vars tys ⟨.val v, ρ, []⟩))) :
    EvalVal (.app (eCekStep exprs vars tys) e) ρ₀
      (encState exprs vars tys ⟨.val v, ρ, []⟩) := by
  let stV := encState exprs vars tys ⟨.val v, ρ, []⟩
  let argV := ValTree.pair tyNat (tyState (exprs.length - 1) (vars.length - 1) (tySumList tys))
    (ValTree.ofNat b0) stV
  refine .app he ?_
  refine .case (b := false)
    (.proj (b := true) (.proj (b := false) (EvalVal.var (v := argV) (by simp [argV, stV])))) ?_
  refine .case (b := true)
    (.destrS (.proj (b := false) (.proj (b := false)
      (.proj (b := false) (EvalVal.var (v := argV) (by simp [argV, stV])))))) ?_
  exact .proj (b := false) (EvalVal.var (v := argV) (by simp [argV, stV]))

/-- Exact `EvalVal` simulation of `eCekStep` whenever `cekStep s = some s'`, both `s` and `s'`
satisfy `InTable exprs vars U`, `tys` contains `U` and is closed under `tyFinset` of `U`, and
`s.env.length ≤ b0`. -/
theorem evalVal_eCekStep_some {exprs : List Expr} {vars : List ℕ} {U : Finset NormTy}
    {tys : List NormTy}
    (hne : tys ≠ []) (hinh : ∀ t ∈ tys, t.isInhabited = true)
    (hsub : ∀ t ∈ U, t ∈ tys)
    (hsub_fin : ∀ t ∈ U, ∀ s ∈ tyFinset t, s ∈ tys)
    (hvars : ∀ e ∈ exprs, ∀ x ∈ exprVars e, x ∈ vars)
    {e : Expr} {ρ₀ : ValEnv} {b0 : ℕ} {s s' : CekState}
    (hs_in : s.InTable exprs vars U) (hs'_in : s'.InTable exprs vars U)
    (hlen : s.env.length ≤ b0)
    (hstep : cekStep s = some s')
    (he : EvalVal e ρ₀ (.pair tyNat (tyState (exprs.length - 1) (vars.length - 1) (tySumList tys))
      (ValTree.ofNat b0) (encState exprs vars tys s))) :
    EvalVal (.app (eCekStep exprs vars tys) e) ρ₀ (encState exprs vars tys s') := by
  set E := exprs.length - 1
  set V := vars.length - 1
  set Grd := tySumList tys
  have hG : Grd.isInhabited = true := isInhabited_tySumList tys hinh
  obtain ⟨hR, hK, hC, hA, hS⟩ := isInhabited_tyState (E := E) (V := V) hG
  let stV := encState exprs vars tys s
  let argV := ValTree.pair tyNat (tyState E V Grd) (ValTree.ofNat b0) stV
  have hmk_state : ∀ {cE aE kE : Expr} {ρ' : ValEnv} {cV aV kV : ValTree},
      cV.HasType (tyCtrl E Grd) → aV.HasType (tyAlist V Grd) → kV.HasType (tyKont E Grd) →
      EvalVal cE ρ' cV → EvalVal aE ρ' aV → EvalVal kE ρ' kV →
      EvalVal (.pair cE (.pair aE kE)) ρ'
        (.pair (tyCtrl E Grd) (.prod (tyAlist V Grd) (tyKont E Grd))
          cV (.pair (tyAlist V Grd) (tyKont E Grd) aV kV)) := by
    intro cE aE kE ρ' cV aV kV hc ha hk hec hea hek
    have hp1 := EvalVal.pair hea hek
    rw [ValTree.tyOf_eq_of_hasType ha, ValTree.tyOf_eq_of_hasType hk] at hp1
    have hp2 := EvalVal.pair hec hp1
    rw [ValTree.tyOf_eq_of_hasType hc] at hp2
    exact hp2
  rcases s with ⟨ctrl, ρ, k⟩
  obtain ⟨hctrl_in, hρ_in, hk_in⟩ := hs_in
  have hρ_ty : (encEnv vars tys ρ).HasType (tyAlist V Grd) := hasType_encEnv hsub hρ_in
  have hk_ty : (encKont exprs tys k).HasType (tyKont E Grd) := hasType_encKont hsub hk_in
  have hrho_ev : ∀ ρ', ρ'.lookup 0 = some argV →
      EvalVal (.proj true (.proj false (.proj false (.var 0)))) ρ' (encEnv vars tys ρ) :=
    fun _ h0 ↦ .proj (b := true) (.proj (b := false) (.proj (b := false) (.var h0)))
  have hkont_ev : ∀ ρ', ρ'.lookup 0 = some argV →
      EvalVal (.proj false (.proj false (.proj false (.var 0)))) ρ' (encKont exprs tys k) :=
    fun _ h0 ↦ .proj (b := false) (.proj (b := false) (.proj (b := false) (.var h0)))
  refine .app he ?_
  cases ctrl with
  | expr ex =>
    obtain ⟨he_lt, he_eq⟩ := idxOfExpr_spec hctrl_in
    have he_le : idxOfExpr exprs ex ≤ E := by omega
    have hget : exprs[idxOfExpr exprs ex]?.getD .unit = ex := by
      rw [List.getElem?_eq_getElem he_lt]; exact he_eq
    refine .case (b := true)
      (.proj (b := true) (.proj (b := false) (EvalVal.var (v := argV) (by simp [argV, stV])))) ?_
    refine evalVal_eCaseFinS E 2 he_le
      (fun i ↦ (eCekStepExprBranch_spec exprs vars tys hinh
        (Ctx.extend ([] : Ctx RTy) 0 (.prod (.normMu polyNat) (safeTy (tyState E V Grd))))
        (by simp [E, V, Grd]) i).1)
      (EvalVal.var (v := valFin E (idxOfExpr exprs ex)) (by simp [E])) ?_
    let ρ₁ := (ρ₀.extend 0 argV).extend 1 (valFin E (idxOfExpr exprs ex))
    change EvalVal (eCekStepExprBranch exprs vars tys ⟨idxOfExpr exprs ex, by omega⟩) ρ₁ _
    unfold eCekStepExprBranch
    dsimp only
    rw [hget]
    cases ex with
    | var x =>
      simp only [cekStep_var] at hstep
      cases hlu : ρ.lookup x with
      | none => simp [hlu] at hstep
      | some v =>
        rw [hlu] at hstep; simp only [Option.map_some, Option.some.injEq] at hstep; subst hstep
        have hx_vars : x ∈ vars := hvars _ hctrl_in x (by simp)
        obtain ⟨hx_lt, _⟩ := idxOfVar_spec hx_vars
        have hfind := find_encEnvPairs (tys := tys) hx_vars (fun p hp ↦ (hρ_in p hp).1) hlu
        have harg_lk : EvalVal (.pair (.proj true (.var 0))
              (.pair (eValFinS V (idxOfVar vars x))
                (.proj true (.proj false (.proj false (.var 0)))))) ρ₁
            (.pair tyNat (.prod (tyFin V) (tyAlist V Grd)) (ValTree.ofNat b0)
              (.pair (tyFin V) (tyAlist V Grd) (valFin V (idxOfVar vars x))
                (encAlist V Grd (encEnvPairs vars tys ρ)))) := by
          have hp1 := EvalVal.pair (evalVal_eValFinS V (idxOfVar vars x) ρ₁)
            (hrho_ev ρ₁ (by simp [ρ₁]))
          rw [ValTree.tyOf_eq_of_hasType (hasType_valFin V _),
            ValTree.tyOf_eq_of_hasType hρ_ty] at hp1
          have hb0 : EvalVal (.proj true (.var 0)) ρ₁ (ValTree.ofNat b0) :=
            .proj (b := true) (EvalVal.var (v := argV) (by simp [ρ₁]))
          have hp2 := EvalVal.pair hb0 hp1
          rw [ValTree.tyOf_eq_of_hasType (ValTree.hasType_ofNat b0)] at hp2
          exact hp2
        have hlk := evalVal_eLookup V hG (by omega)
          (fun p hp ↦ by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            obtain ⟨hq_lt, _⟩ := idxOfVar_spec (hρ_in q hq).1
            exact ⟨by omega, hasType_encVal hsub (hρ_in q hq).2⟩)
          (by simpa [encEnvPairs] using hlen) hfind harg_lk
        exact hmk_state (.inj_right (hasType_encVal hsub hs'_in.1)) hρ_ty hk_ty
          (.inj hlk) (hrho_ev ρ₁ (by simp [ρ₁])) (hkont_ev ρ₁ (by simp [ρ₁]))
    | app f e₁ =>
      cases f with
      | lam z body =>
        simp only [cekStep_app_lam,
          Option.some.injEq] at hstep; subst hstep
        have hfr_ty : (encFrame exprs tys (.exprFrame (.app (.lam z body) e₁))).HasType
            (tyRecord E Grd) := .inj_left (hasType_valFin _ _)
        have hpush_ev : EvalVal (eConsS (tyRecord E Grd)
              (.inj true (tyFin E) (.sum Grd .unit)
                (eValFinS E (idxOfExpr exprs (.app (.lam z body) e₁))))
              (.proj false (.proj false (.proj false (.var 0))))) ρ₁
            (encKont exprs tys (.exprFrame (.app (.lam z body) e₁) :: k)) :=
          evalVal_eConsS hfr_ty (fun u hu ↦ by
            obtain ⟨fr, hfr, rfl⟩ := List.mem_map.mp hu; exact hasType_encFrame hsub (hk_in fr hfr))
            (.inj (evalVal_eValFinS E _ ρ₁)) (hkont_ev ρ₁ (by simp [ρ₁]))
        exact hmk_state (.inj_left (hasType_valFin _ _)) hρ_ty (hasType_encKont hsub hs'_in.2.2)
          (.inj (evalVal_eValFinS E _ ρ₁)) (hrho_ev ρ₁ (by simp [ρ₁])) hpush_ev
      | _ => cases hstep
    | unit =>
      simp only [cekStep_unit,
        Option.some.injEq] at hstep; subst hstep
      have hu_mem : NormTy.unit ∈ tys := hsub .unit hs'_in.1.2
      rw [dite_eq_left hu_mem]
      obtain ⟨hu_lt, _⟩ := idxOfTy_spec hu_mem
      exact hmk_state (.inj_right (hasType_encVal hsub hs'_in.1)) hρ_ty hk_ty
        (.inj (evalVal_eInjSumListS tys _ hu_lt (evalVal_eUnitS ρ₁)))
        (hrho_ev ρ₁ (by simp [ρ₁])) (hkont_ev ρ₁ (by simp [ρ₁]))
    | pair e₁ e₂ =>
      simp only [cekStep_pair,
        Option.some.injEq] at hstep; subst hstep
      have hpush_ev := evalVal_eConsS (α := tyRecord E Grd) (ρ := ρ₁)
        (v := encFrame exprs tys (.exprFrame (.pair e₁ e₂))) (.inj_left (hasType_valFin _ _))
        (fun u hu ↦ by
          obtain ⟨fr, hfr, rfl⟩ := List.mem_map.mp hu; exact hasType_encFrame hsub (hk_in fr hfr))
        (.inj (evalVal_eValFinS E _ ρ₁)) (hkont_ev ρ₁ (by simp [ρ₁]))
      exact hmk_state (.inj_left (hasType_valFin _ _)) hρ_ty (hasType_encKont hsub hs'_in.2.2)
        (.inj (evalVal_eValFinS E _ ρ₁)) (hrho_ev ρ₁ (by simp [ρ₁])) hpush_ev
    | proj b e₁ =>
      simp only [cekStep_proj,
        Option.some.injEq] at hstep; subst hstep
      have hpush_ev := evalVal_eConsS (α := tyRecord E Grd) (ρ := ρ₁)
        (v := encFrame exprs tys (.exprFrame (.proj b e₁))) (.inj_left (hasType_valFin _ _))
        (fun u hu ↦ by
          obtain ⟨fr, hfr, rfl⟩ := List.mem_map.mp hu; exact hasType_encFrame hsub (hk_in fr hfr))
        (.inj (evalVal_eValFinS E _ ρ₁)) (hkont_ev ρ₁ (by simp [ρ₁]))
      exact hmk_state (.inj_left (hasType_valFin _ _)) hρ_ty (hasType_encKont hsub hs'_in.2.2)
        (.inj (evalVal_eValFinS E _ ρ₁)) (hrho_ev ρ₁ (by simp [ρ₁])) hpush_ev
    | inj b t₁ t₂ e₁ =>
      simp only [
        cekStep_inj,
        Option.some.injEq] at hstep; subst hstep
      have hpush_ev := evalVal_eConsS (α := tyRecord E Grd) (ρ := ρ₁)
        (v := encFrame exprs tys (.exprFrame (.inj b t₁ t₂ e₁))) (.inj_left (hasType_valFin _ _))
        (fun u hu ↦ by
          obtain ⟨fr, hfr, rfl⟩ := List.mem_map.mp hu; exact hasType_encFrame hsub (hk_in fr hfr))
        (.inj (evalVal_eValFinS E _ ρ₁)) (hkont_ev ρ₁ (by simp [ρ₁]))
      exact hmk_state (.inj_left (hasType_valFin _ _)) hρ_ty (hasType_encKont hsub hs'_in.2.2)
        (.inj (evalVal_eValFinS E _ ρ₁)) (hrho_ev ρ₁ (by simp [ρ₁])) hpush_ev
    | case e₀ x₁ e₁ x₂ e₂ =>
      simp only [
        cekStep_case,
        Option.some.injEq] at hstep; subst hstep
      have hpush_ev := evalVal_eConsS (α := tyRecord E Grd) (ρ := ρ₁)
        (v := encFrame exprs tys (.exprFrame (.case e₀ x₁ e₁ x₂ e₂)))
        (.inj_left (hasType_valFin _ _))
        (fun u hu ↦ by
          obtain ⟨fr, hfr, rfl⟩ := List.mem_map.mp hu; exact hasType_encFrame hsub (hk_in fr hfr))
        (.inj (evalVal_eValFinS E _ ρ₁)) (hkont_ev ρ₁ (by simp [ρ₁]))
      exact hmk_state (.inj_left (hasType_valFin _ _)) hρ_ty (hasType_encKont hsub hs'_in.2.2)
        (.inj (evalVal_eValFinS E _ ρ₁)) (hrho_ev ρ₁ (by simp [ρ₁])) hpush_ev
    | constr P e₁ =>
      simp only [
        cekStep_constr,
        Option.some.injEq] at hstep; subst hstep
      have hpush_ev := evalVal_eConsS (α := tyRecord E Grd) (ρ := ρ₁)
        (v := encFrame exprs tys (.exprFrame (.constr P e₁))) (.inj_left (hasType_valFin _ _))
        (fun u hu ↦ by
          obtain ⟨fr, hfr, rfl⟩ := List.mem_map.mp hu; exact hasType_encFrame hsub (hk_in fr hfr))
        (.inj (evalVal_eValFinS E _ ρ₁)) (hkont_ev ρ₁ (by simp [ρ₁]))
      exact hmk_state (.inj_left (hasType_valFin _ _)) hρ_ty (hasType_encKont hsub hs'_in.2.2)
        (.inj (evalVal_eValFinS E _ ρ₁)) (hrho_ev ρ₁ (by simp [ρ₁])) hpush_ev
    | destr P e₁ =>
      simp only [
        cekStep_destr,
        Option.some.injEq] at hstep; subst hstep
      have hpush_ev := evalVal_eConsS (α := tyRecord E Grd) (ρ := ρ₁)
        (v := encFrame exprs tys (.exprFrame (.destr P e₁))) (.inj_left (hasType_valFin _ _))
        (fun u hu ↦ by
          obtain ⟨fr, hfr, rfl⟩ := List.mem_map.mp hu; exact hasType_encFrame hsub (hk_in fr hfr))
        (.inj (evalVal_eValFinS E _ ρ₁)) (hkont_ev ρ₁ (by simp [ρ₁]))
      exact hmk_state (.inj_left (hasType_valFin _ _)) hρ_ty (hasType_encKont hsub hs'_in.2.2)
        (.inj (evalVal_eValFinS E _ ρ₁)) (hrho_ev ρ₁ (by simp [ρ₁])) hpush_ev
    | fold P γ f e₁ =>
      cases f with
      | lam z body =>
        simp only [
          cekStep_fold,
          Option.some.injEq] at hstep; subst hstep
        exact hmk_state (.inj_left (hasType_valFin _ _)) hρ_ty hk_ty
          (.inj (evalVal_eValFinS E _ ρ₁)) (hrho_ev ρ₁ (by simp [ρ₁])) (hkont_ev ρ₁ (by simp [ρ₁]))
      | _ => cases hstep
    | lam _ _ | constrS _ _ | destrS _ _ | toSafe _ | toNorm _ | prim _ _ =>
      cases hstep
  | val v =>
    cases k with
    | nil => cases hstep
    | cons fr k' =>
      have hk'_in : ∀ fr' ∈ k', match fr' with
          | .exprFrame e' => e' ∈ exprs | .pair₂ v' => ValInU U v' | .popEnv => True :=
        fun fr' hfr' ↦ hk_in fr' (List.mem_cons_of_mem _ hfr')
      have hk'_ty : (encKont exprs tys k').HasType (tyKont E Grd) := hasType_encKont hsub hk'_in
      have hv_ty : (encVal tys v).HasType Grd := hasType_encVal hsub hctrl_in
      let consV : ValTree := .pair (tyRecord E Grd) (tyKont E Grd)
        (encFrame exprs tys fr) (encKont exprs tys k')
      have hkont'_ev : ∀ ρ', ρ'.lookup 5 = some consV →
          EvalVal (.proj false (.var 5)) ρ' (encKont exprs tys k') :=
        fun _ h5 ↦ .proj (b := false) (.var h5)
      refine .case (b := false)
        (.proj (b := true) (.proj (b := false) (EvalVal.var (v := argV) (by simp [argV, stV])))) ?_
      refine .case (b := false) (.destrS (hkont_ev _ (by simp [argV, stV]))) ?_
      cases fr with
      | exprFrame ex =>
        have hex_mem : ex ∈ exprs := hk_in (.exprFrame ex) List.mem_cons_self
        obtain ⟨he_lt, he_eq⟩ := idxOfExpr_spec hex_mem
        have he_le : idxOfExpr exprs ex ≤ E := by omega
        have hget : exprs[idxOfExpr exprs ex]?.getD .unit = ex := by
          rw [List.getElem?_eq_getElem he_lt]; exact he_eq
        refine .case (b := true)
          (.proj (b := true)
            (EvalVal.var (v := consV) (by simp [consV, E, Grd, encKont, tyKont]))) ?_
        refine evalVal_eCaseFinS E 7 he_le
          (fun i ↦ (eCekStepFrameBranch_spec exprs vars tys hne hinh
            (Ctx.extend (Ctx.extend (Ctx.extend ([] : Ctx RTy) 0
              (.prod (.normMu polyNat) (safeTy (tyState E V Grd))))
              3 (safeTy Grd)) 5 (.prod (safeTy (tyRecord E Grd)) (safeTy (tyKont E Grd))))
            (by simp [E, V, Grd]) (by simp [Grd]) (by simp [E, Grd]) i).1)
          (EvalVal.var (v := valFin E (idxOfExpr exprs ex)) (by simp [E])) ?_
        let ρ₂ := (((ρ₀.extend 0 argV).extend 3 (encVal tys v)).extend 5 consV).extend 6
          (valFin E (idxOfExpr exprs ex))
        change EvalVal (eCekStepFrameBranch exprs vars tys ⟨idxOfExpr exprs ex, by omega⟩) ρ₂ _
        unfold eCekStepFrameBranch
        dsimp only
        rw [hget]
        cases ex with
        | app f e₁ =>
          cases f with
          | lam z body =>
            simp only [
              cekStep_val_app,
              Option.some.injEq] at hstep; subst hstep
            have hext_ev : EvalVal (eConsS (tyAlistEntry V Grd)
                  (.pair (eValFinS V (idxOfVar vars z)) (.var 3))
                  (.proj true (.proj false (.proj false (.var 0))))) ρ₂
                (encEnv vars tys (ρ.extend z v)) := by
              have hp : EvalVal (.pair (eValFinS V (idxOfVar vars z)) (.var 3)) ρ₂
                  (.pair (tyFin V) Grd (valFin V (idxOfVar vars z)) (encVal tys v)) := by
                have := EvalVal.pair (evalVal_eValFinS V (idxOfVar vars z) ρ₂)
                  (EvalVal.var (x := 3) (v := encVal tys v) (by simp [ρ₂]))
                rw [ValTree.tyOf_eq_of_hasType (hasType_valFin V _),
                  ValTree.tyOf_eq_of_hasType hv_ty] at this
                exact this
              exact evalVal_eConsS (.pair (hasType_valFin _ _) hv_ty)
                (fun u hu ↦ by
                  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
                  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hq
                  exact .pair (hasType_valFin _ _) (hasType_encVal hsub (hρ_in p hp').2))
                hp (hrho_ev ρ₂ (by simp [ρ₂]))
            have hpush_ev : EvalVal (eConsS (tyRecord E Grd)
                  (.inj false (tyFin E) (.sum Grd .unit) (.inj false Grd .unit eUnitS))
                  (.proj false (.var 5))) ρ₂ (encKont exprs tys (.popEnv :: k')) :=
              evalVal_eConsS (v := encFrame exprs tys .popEnv) (.inj_right (.inj_right .unit))
                (fun u hu ↦ by
                  obtain ⟨fr', hfr', rfl⟩ := List.mem_map.mp hu
                  exact hasType_encFrame hsub (hk'_in fr' hfr'))
                (.inj (.inj (evalVal_eUnitS ρ₂))) (hkont'_ev ρ₂ (by simp [ρ₂]))
            exact hmk_state (.inj_left (hasType_valFin _ _))
              (hasType_encEnv hsub hs'_in.2.1) (hasType_encKont hsub hs'_in.2.2)
              (.inj (evalVal_eValFinS E _ ρ₂)) hext_ev hpush_ev
          | _ => cases hstep
        | pair e₁ e₂ =>
          simp only [
            cekStep_val_pair,
            Option.some.injEq] at hstep; subst hstep
          have hpush_ev : EvalVal (eConsS (tyRecord E Grd)
                (.inj false (tyFin E) (.sum Grd .unit) (.inj true Grd .unit (.var 3)))
                (.proj false (.var 5))) ρ₂ (encKont exprs tys (.pair₂ v :: k')) :=
            evalVal_eConsS (v := encFrame exprs tys (.pair₂ v)) (.inj_right (.inj_left hv_ty))
              (fun u hu ↦ by
                obtain ⟨fr', hfr', rfl⟩ := List.mem_map.mp hu
                exact hasType_encFrame hsub (hk'_in fr' hfr'))
              (.inj (.inj (EvalVal.var (v := encVal tys v) (by simp [ρ₂]))))
              (hkont'_ev ρ₂ (by simp [ρ₂]))
          exact hmk_state (.inj_left (hasType_valFin _ _)) hρ_ty (hasType_encKont hsub hs'_in.2.2)
            (.inj (evalVal_eValFinS E _ ρ₂)) (hrho_ev ρ₂ (by simp [ρ₂])) hpush_ev
        | proj b e₁ =>
          cases v with
          | pair t₁ t₂ v₁ v₂ =>
            simp only [
              cekStep_val_proj,
              Option.some.injEq] at hstep; subst hstep
            cases hctrl_in.1 with
            | pair hv₁ hv₂ =>
              have hp_mem : NormTy.prod t₁ t₂ ∈ tys := hsub _ hctrl_in.2
              have hr_mem : (if b then t₁ else t₂) ∈ tys := by
                cases b
                · exact hsub_fin _ hctrl_in.2 t₂ (by
                    simp only [ValTree.tyOf_pair,
                      tyFinset, Finset.mem_insert, Finset.mem_union]
                    exact Or.inr (Or.inr (mem_tyFinset_self t₂)))
                · exact hsub_fin _ hctrl_in.2 t₁ (by
                    simp only [ValTree.tyOf_pair,
                      tyFinset, Finset.mem_insert, Finset.mem_union]
                    exact Or.inr (Or.inl (mem_tyFinset_self t₁)))
              have hpr := evalVal_eGrdProj tys hinh b hp_mem hr_mem hv₁ hv₂
                (EvalVal.var (x := 3) (ρ := ρ₂) (v := encVal tys (.pair t₁ t₂ v₁ v₂))
                  (by simp [ρ₂]))
              exact hmk_state (.inj_right (hasType_encVal hsub hs'_in.1)) hρ_ty hk'_ty
                (.inj hpr) (hrho_ev ρ₂ (by simp [ρ₂])) (hkont'_ev ρ₂ (by simp [ρ₂]))
          | _ => cases hstep
        | inj b t₁ t₂ e₁ =>
          simp only [
            cekStep_val_inj,
            Option.some.injEq] at hstep; subst hstep
          have hs_mem : NormTy.sum t₁ t₂ ∈ tys := hsub _ hs'_in.1.2
          have hs_inh : (NormTy.sum t₁ t₂).isInhabited = true := hinh _ hs_mem
          simp only [NormTy.isInhabited, Bool.and_eq_true] at hs_inh
          have hv_b : v.HasType (if b then t₁ else t₂) := by
            cases hs'_in.1.1 with
            | inj_left h => exact h
            | inj_right h => exact h
          have ha_mem : (if b then t₁ else t₂) ∈ tys :=
            hsub _ (by rw [← ValTree.tyOf_eq_of_hasType hv_b]; exact hctrl_in.2)
          have hinj := evalVal_eGrdInj tys hinh b hs_inh.1 hs_inh.2 hs_mem ha_mem hv_b
            (EvalVal.var (x := 3) (ρ := ρ₂) (v := encVal tys v) (by simp [ρ₂]))
          exact hmk_state (.inj_right (hasType_encVal hsub hs'_in.1)) hρ_ty hk'_ty
            (.inj hinj) (hrho_ev ρ₂ (by simp [ρ₂])) (hkont'_ev ρ₂ (by simp [ρ₂]))
        | case e₀ x₁ e₁ x₂ e₂ =>
          cases v with
          | inj b t₁ t₂ a =>
            simp only [
              cekStep_val_case,
              Option.some.injEq] at hstep; subst hstep
            have hs_mem : NormTy.sum t₁ t₂ ∈ tys := hsub _ hctrl_in.2
            have ht₁_mem : t₁ ∈ tys := hsub_fin _ hctrl_in.2 t₁ (by
              simp only [ValTree.tyOf_inj,
                tyFinset, Finset.mem_insert, Finset.mem_union]
              exact Or.inr (Or.inl (mem_tyFinset_self t₁)))
            have ht₂_mem : t₂ ∈ tys := hsub_fin _ hctrl_in.2 t₂ (by
              simp only [ValTree.tyOf_inj,
                tyFinset, Finset.mem_insert, Finset.mem_union]
              exact Or.inr (Or.inr (mem_tyFinset_self t₂)))
            have ha_ty : a.HasType (if b then t₁ else t₂) := by
              cases hctrl_in.1 with
              | inj_left h => exact h
              | inj_right h => exact h
            have hsp := evalVal_eGrdSplitSum tys hinh b hs_mem ht₁_mem ht₂_mem ha_ty
              (EvalVal.var (x := 3) (ρ := ρ₂) (v := encVal tys (.inj b t₁ t₂ a)) (by simp [ρ₂]))
            let spV : ValTree := .pair tyBool Grd (ValTree.ofBool b) (encVal tys a)
            have ha_enc_ty : (encVal tys a).HasType Grd :=
              hasType_encVal hsub (hs'_in.2.1 _ List.mem_cons_self).2
            refine .app hsp ?_
            cases b with
            | true =>
              refine .case (b := true) (by
                simpa [ValTree.ofBool_eq] using EvalVal.proj (b := true)
                  (EvalVal.var (x := 8) (v := spV) (by simp [spV, Grd, ValTree.ofBool_eq]))) ?_
              let ρ₃ := (ρ₂.extend 8 spV).extend 9 .unit
              change EvalVal _ ρ₃ _
              have hp : EvalVal (.pair (eValFinS V (idxOfVar vars x₁)) (.proj false (.var 8))) ρ₃
                  (.pair (tyFin V) Grd (valFin V (idxOfVar vars x₁)) (encVal tys a)) := by
                have := EvalVal.pair (evalVal_eValFinS V (idxOfVar vars x₁) ρ₃)
                  (.proj (b := false) (EvalVal.var (x := 8) (v := spV) (by simp [ρ₃])))
                simp only [Bool.false_eq_true, ↓reduceIte] at this
                rw [ValTree.tyOf_eq_of_hasType (hasType_valFin V _),
                  ValTree.tyOf_eq_of_hasType ha_enc_ty] at this
                exact this
              have hext := evalVal_eConsS (.pair (hasType_valFin _ _) ha_enc_ty)
                (fun u hu ↦ by
                  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
                  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hq
                  exact .pair (hasType_valFin _ _) (hasType_encVal hsub (hρ_in p hp').2))
                hp (hrho_ev ρ₃ (by simp [ρ₃, ρ₂]))
              have hpush := evalVal_eConsS (v := encFrame exprs tys .popEnv)
                (.inj_right (.inj_right .unit))
                (fun u hu ↦ by
                  obtain ⟨fr', hfr', rfl⟩ := List.mem_map.mp hu
                  exact hasType_encFrame hsub (hk'_in fr' hfr'))
                (.inj (.inj (evalVal_eUnitS ρ₃))) (hkont'_ev ρ₃ (by simp [ρ₃, ρ₂]))
              exact hmk_state (.inj_left (hasType_valFin _ _))
                (hasType_encEnv hsub hs'_in.2.1) (hasType_encKont hsub hs'_in.2.2)
                (.inj (evalVal_eValFinS E _ ρ₃)) hext hpush
            | false =>
              refine .case (b := false) (by
                simpa [ValTree.ofBool_eq] using EvalVal.proj (b := true)
                  (EvalVal.var (x := 8) (v := spV) (by simp [spV, Grd, ValTree.ofBool_eq]))) ?_
              let ρ₃ := (ρ₂.extend 8 spV).extend 10 .unit
              change EvalVal _ ρ₃ _
              have hp : EvalVal (.pair (eValFinS V (idxOfVar vars x₂)) (.proj false (.var 8))) ρ₃
                  (.pair (tyFin V) Grd (valFin V (idxOfVar vars x₂)) (encVal tys a)) := by
                have := EvalVal.pair (evalVal_eValFinS V (idxOfVar vars x₂) ρ₃)
                  (.proj (b := false) (EvalVal.var (x := 8) (v := spV) (by simp [ρ₃])))
                simp only [Bool.false_eq_true, ↓reduceIte] at this
                rw [ValTree.tyOf_eq_of_hasType (hasType_valFin V _),
                  ValTree.tyOf_eq_of_hasType ha_enc_ty] at this
                exact this
              have hext := evalVal_eConsS (.pair (hasType_valFin _ _) ha_enc_ty)
                (fun u hu ↦ by
                  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
                  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hq
                  exact .pair (hasType_valFin _ _) (hasType_encVal hsub (hρ_in p hp').2))
                hp (hrho_ev ρ₃ (by simp [ρ₃, ρ₂]))
              have hpush := evalVal_eConsS (v := encFrame exprs tys .popEnv)
                (.inj_right (.inj_right .unit))
                (fun u hu ↦ by
                  obtain ⟨fr', hfr', rfl⟩ := List.mem_map.mp hu
                  exact hasType_encFrame hsub (hk'_in fr' hfr'))
                (.inj (.inj (evalVal_eUnitS ρ₃))) (hkont'_ev ρ₃ (by simp [ρ₃, ρ₂]))
              exact hmk_state (.inj_left (hasType_valFin _ _))
                (hasType_encEnv hsub hs'_in.2.1) (hasType_encKont hsub hs'_in.2.2)
                (.inj (evalVal_eValFinS E _ ρ₃)) hext hpush
          | _ => cases hstep
        | constr P e₁ =>
          simp only [
            cekStep_val_constr,
            Option.some.injEq] at hstep; subst hstep
          have hm_mem : NormTy.mu P ∈ tys := hsub _ hs'_in.1.2
          have hP_inh : (NormTy.mu P).isInhabited = true := hinh _ hm_mem
          have hu_mem : P.applyNorm (.mu P) ∈ tys := hsub_fin _ hs'_in.1.2 _ (by
            simp only [ValTree.tyOf_constr,
              tyFinset, Finset.mem_insert]
            exact Or.inr (applyNorm_mem_polyFinset P (.mu P)))
          have hv_u : v.HasType (P.applyNorm (.mu P)) := by
            cases hs'_in.1.1 with | constr h => exact h
          have hc := evalVal_eGrdConstr tys hinh P hP_inh hm_mem hu_mem hv_u
            (EvalVal.var (x := 3) (ρ := ρ₂) (v := encVal tys v) (by simp [ρ₂]))
          exact hmk_state (.inj_right (hasType_encVal hsub hs'_in.1)) hρ_ty hk'_ty
            (.inj hc) (hrho_ev ρ₂ (by simp [ρ₂])) (hkont'_ev ρ₂ (by simp [ρ₂]))
        | destr P e₁ =>
          cases v with
          | constr Q a =>
            simp only [
              cekStep_val_destr,
              Option.some.injEq] at hstep; subst hstep
            have hm_mem : NormTy.mu Q ∈ tys := hsub _ hctrl_in.2
            have hu_mem : Q.applyNorm (.mu Q) ∈ tys := hsub_fin _ hctrl_in.2 _ (by
              simp only [
                ValTree.tyOf_constr,
                tyFinset, Finset.mem_insert]
              exact Or.inr (applyNorm_mem_polyFinset Q (.mu Q)))
            have ha_u : a.HasType (Q.applyNorm (.mu Q)) := by
              cases hctrl_in.1 with | constr h => exact h
            have hd := evalVal_eGrdDestrAny tys hinh hm_mem hu_mem ha_u
              (EvalVal.var (x := 3) (ρ := ρ₂) (v := encVal tys (.constr Q a)) (by simp [ρ₂]))
            exact hmk_state (.inj_right (hasType_encVal hsub hs'_in.1)) hρ_ty hk'_ty
              (.inj hd) (hrho_ev ρ₂ (by simp [ρ₂])) (hkont'_ev ρ₂ (by simp [ρ₂]))
          | _ => cases hstep
        | var _ | lam _ _ | unit | fold _ _ _ _ | constrS _ _ | destrS _ _ | toSafe _
        | toNorm _ | prim _ _ => cases hstep
      | pair₂ v₁ =>
        simp only [
          cekStep_val_pair2,
          Option.some.injEq] at hstep; subst hstep
        have hv₁_in : ValInU U v₁ := hk_in (.pair₂ v₁) List.mem_cons_self
        have hv₁_ty : (encVal tys v₁).HasType Grd := hasType_encVal hsub hv₁_in
        refine .case (b := false)
          (.proj (b := true)
            (EvalVal.var (v := consV) (by simp [consV, E, Grd, encKont, tyKont]))) ?_
        refine .case (b := true)
          (EvalVal.var (v := .inj true Grd .unit (encVal tys v₁)) (by simp [Grd])) ?_
        let ρ₂ := ((((ρ₀.extend 0 argV).extend 3 (encVal tys v)).extend 5 consV).extend 11
          (.inj true Grd .unit (encVal tys v₁))).extend 12 (encVal tys v₁)
        change EvalVal _ ρ₂ _
        have hpair_ev : EvalVal (.pair (.var 12) (.var 3)) ρ₂
            (.pair Grd Grd (encVal tys v₁) (encVal tys v)) := by
          have := EvalVal.pair (EvalVal.var (x := 12) (ρ := ρ₂) (v := encVal tys v₁) (by simp [ρ₂]))
            (EvalVal.var (x := 3) (ρ := ρ₂) (v := encVal tys v) (by simp [ρ₂]))
          rw [ValTree.tyOf_eq_of_hasType hv₁_ty, ValTree.tyOf_eq_of_hasType hv_ty] at this
          exact this
        have hgp := evalVal_eGrdPair tys hinh (hsub _ hv₁_in.2) (hsub _ hctrl_in.2)
          (hsub _ hs'_in.1.2) hpair_ev
        exact hmk_state (.inj_right (hasType_encVal hsub hs'_in.1)) hρ_ty hk'_ty
          (.inj hgp) (hrho_ev ρ₂ (by simp [ρ₂])) (hkont'_ev ρ₂ (by simp [ρ₂]))
      | popEnv =>
        cases ρ with
        | nil => cases hstep
        | cons p rest =>
          simp only [
            cekStep_val_popEnv,
            Option.some.injEq] at hstep; subst hstep
          refine .case (b := false)
            (.proj (b := true)
              (EvalVal.var (v := consV) (by simp [consV, E, Grd, encKont, tyKont]))) ?_
          refine .case (b := false)
            (EvalVal.var (v := .inj false Grd .unit .unit) (by simp [Grd])) ?_
          let ρ₂ := ((((ρ₀.extend 0 argV).extend 3 (encVal tys v)).extend 5 consV).extend 11
            (.inj false Grd .unit .unit)).extend 13 .unit
          change EvalVal _ ρ₂ _
          have htl := evalVal_eTailS_cons (α := tyAlistEntry V Grd) (ρ := ρ₂)
            (v := .pair (tyFin V) Grd (valFin V (idxOfVar vars p.1)) (encVal tys p.2))
            (hrho_ev ρ₂ (by simp [ρ₂]))
          exact hmk_state (.inj_right hv_ty) (hasType_encEnv hsub hs'_in.2.1) hk'_ty
            (.inj (EvalVal.var (ρ := ρ₂) (v := encVal tys v) (by simp [ρ₂]))) htl
            (hkont'_ev ρ₂ (by simp [ρ₂]))

/-! ### Encoding API Lemmas -/

/-- Semantic equation for `idxOfExpr`. -/
theorem idxOfExpr_eq (exprs : List Expr) (e : Expr) :
    idxOfExpr exprs e = (exprs.idxOf? e).getD 0 := rfl
/-- Semantic equation for `idxOfVar`. -/
theorem idxOfVar_eq (vars : List ℕ) (x : ℕ) :
    idxOfVar vars x = (vars.idxOf? x).getD 0 := rfl
/-- Semantic equation for `encEnvPairs`. -/
theorem encEnvPairs_eq (vars : List ℕ) (tys : List NormTy) (ρ : ValEnv) :
    encEnvPairs vars tys ρ = ρ.map fun p ↦ (idxOfVar vars p.1, encVal tys p.2) := rfl
/-- Semantic equation for `encEnv`. -/
theorem encEnv_eq (vars : List ℕ) (tys : List NormTy) (ρ : ValEnv) :
    encEnv vars tys ρ = encAlist (vars.length - 1) (tySumList tys) (encEnvPairs vars tys ρ) := rfl
/-- `encCtrl` on `.expr e`. -/
theorem encCtrl_expr (exprs : List Expr) (tys : List NormTy) (e : Expr) :
    encCtrl exprs tys (.expr e) =
      .inj true (tyFin (exprs.length - 1)) (tySumList tys)
        (valFin (exprs.length - 1) (idxOfExpr exprs e)) := rfl
/-- `encCtrl` on `.val v`. -/
theorem encCtrl_val (exprs : List Expr) (tys : List NormTy) (v : ValTree) :
    encCtrl exprs tys (.val v) =
      .inj false (tyFin (exprs.length - 1)) (tySumList tys) (encVal tys v) := rfl
/-- Semantic equation for `encState`. -/
theorem encState_eq (exprs : List Expr) (vars : List ℕ) (tys : List NormTy) (s : CekState) :
    encState exprs vars tys s =
      let E := exprs.length - 1
      let V := vars.length - 1
      let Grd := tySumList tys
      .pair (tyCtrl E Grd) (.prod (tyAlist V Grd) (tyKont E Grd))
        (encCtrl exprs tys s.ctrl)
        (.pair (tyAlist V Grd) (tyKont E Grd) (encEnv vars tys s.env)
          (encKont exprs tys s.kont)) := rfl

end Papers.arxiv_2205_10348
