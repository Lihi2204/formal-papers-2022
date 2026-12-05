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

public import Papers.arxiv_2205_10348.Vtg

/-!
# Syntax, Typing Rules, and Polynomial Functor Lifting for `S₁⁻`, `RS₁⁻`, and `RS₁.₁⁻`

This module formalizes Sections 3.2, 4.2, and 7 (typing rules) of Danner and Royer
(`arXiv:2205.10348`, Figures `fig:Smi:typing:eval`, `f:Rsmi:rev`, `f:Rsmii:rev`, `f:RSmi:ex`).

## Main definitions

- `PrimOp`: initial-function extensions (`cs_{μP}` for `RS₁.₁⁻`, `exp` for `K`).
- `Expr`: raw expression syntax for `S₁⁻`, `RS₁⁻`, and `RS₁.₁⁻`.
- `Ctx`: stack-ordered typing contexts `List (ℕ × α)` with shadowing `lookup`.
- `HasTypeS1`: typing judgment `Γ ⊢_{S₁⁻} e : τ` (Figure `fig:Smi:typing:eval`).
- `HasTypeRSExt`, `HasTypeRS1`, `HasTypeRS11`, `HasTypeK`: ramified typing judgments
  `Γ ⊢_{RS₁⁻} e : τ`, `Γ ⊢_{RS₁.₁⁻} e : τ`, and `Γ ⊢_{RS₁⁻ + I} e : τ`.
- `liftPTyped`: off-stage polynomial functor reduction `P(fold_{μQ} f) ⇝ g` (`ms.tex:1091-1101`).
- Standard `RS₁⁻` arithmetic programs (`ePlus'`, `ePlus`, `eTimes'`, `eTimes`, Figure `f:RSmi:ex`).
-/

public section

namespace Papers.arxiv_2205_10348

/-- Initial-function primitive extensions of `RS₁⁻` (`§7` Figure `f:Rsmii:rev`, `§A.2` Scholium). -/
inductive PrimOp : Type
  /-- Compressed size primitive `cs_{μP} : μP → nat` of `RS₁.₁⁻` (Figure `f:Rsmii:rev`). -/
  | cs (P : PolyF) : PrimOp
  /-- Exponential primitive `exp : nat → nat` of system `K` (`ms.tex:3588`). -/
  | exp : PrimOp
  deriving DecidableEq, Repr

/-- Input normal ground type of a primitive operator. -/
@[expose] def PrimOp.domTy : PrimOp → NormTy
  | .cs P => .mu P
  | .exp => tyNat

/-- Output normal ground type of a primitive operator. -/
@[expose] def PrimOp.codTy : PrimOp → NormTy
  | .cs _ => tyNat
  | .exp => tyNat

/-- Denotation of a primitive operator on unfolded value trees. -/
@[expose] def PrimOp.evalTree : PrimOp → ValTree → ValTree
  | .cs _, v => ValTree.ofNat v.compressedSize
  | .exp, v => ValTree.ofNat (2 ^ (v.toNat.getD 0))

/-- Output tree has type `op.codTy`. -/
theorem PrimOp.hasType_evalTree (op : PrimOp) (v : ValTree) :
    (op.evalTree v).HasType op.codTy := by
  cases op <;> exact ValTree.hasType_ofNat _

/-- Empty primitive set (defines `RS₁⁻`). -/
@[expose] def primNone : PrimOp → Prop := fun _ ↦ False

/-- Compressed-size primitive set (defines `RS₁.₁⁻`, `ms.tex:2695-2701`). -/
@[expose] def primCS : PrimOp → Prop := fun op ↦ ∃ P, op = .cs P

/-- Exponential primitive set (defines `K = RS₁⁻ + {exp}`, `ms.tex:3588`). -/
@[expose] def primExp : PrimOp → Prop := fun op ↦ op = .exp

/-- Raw syntax of `S₁⁻`, `RS₁⁻`, and `RS₁.₁⁻` (`ms.tex:985-1017`, `1419-1440`, `2678-2679`). -/
inductive Expr : Type
  /-- Ground-type variable `x`. -/
  | var (x : ℕ) : Expr
  /-- First-order lambda abstraction `λ x. e`. -/
  | lam (x : ℕ) (body : Expr) : Expr
  /-- Function application `e₀ e₁`. -/
  | app (fn arg : Expr) : Expr
  /-- Unit constant `()`. -/
  | unit : Expr
  /-- Product pairing `(e₁, e₂)`. -/
  | pair (e₁ e₂ : Expr) : Expr
  /-- Product projection (`fst = true` for `π₁`, `false` for `π₂`). -/
  | proj (fst : Bool) (e : Expr) : Expr
  /-- Coproduct injection `ι_j^{t₁ + t₂} e` (`left = true` for `ι₁`, `false` for `ι₂`). -/
  | inj (left : Bool) (t₁ t₂ : NormTy) (e : Expr) : Expr
  /-- Coproduct case analysis `case e₀ of (ι₁ x₁) ⇒ e₁ ; (ι₂ x₂) ⇒ e₂`. -/
  | case (scrut : Expr) (x₁ : ℕ) (e₁ : Expr) (x₂ : ℕ) (e₂ : Expr) : Expr
  /-- Normal data-type constructor `c_{μP} e`. -/
  | constr (P : PolyF) (e : Expr) : Expr
  /-- Normal data-type destructor `d_{μP} e`. -/
  | destr (P : PolyF) (e : Expr) : Expr
  /-- Structural recursion `fold_{μP}^γ e₀ e₁` returning type `γ`. -/
  | fold (P : PolyF) (γ : NormTy) (step arg : Expr) : Expr
  /-- Safe data-type constructor `c_{(μP)^S} e` (`RS₁⁻`). -/
  | constrS (P : PolyF) (e : Expr) : Expr
  /-- Safe data-type destructor `d_{(μP)^S} e` (`RS₁⁻`). -/
  | destrS (P : PolyF) (e : Expr) : Expr
  /-- Normal-to-safe coercion `toSafe e` (`RS₁⁻`). -/
  | toSafe (e : Expr) : Expr
  /-- Safe-to-normal coercion `toNorm e` (`RS₁⁻`). -/
  | toNorm (e : Expr) : Expr
  /-- Primitive initial-function application (`cs_{μP}` in `RS₁.₁⁻`, `exp` in `K`). -/
  | prim (op : PrimOp) (e : Expr) : Expr
  deriving DecidableEq, Repr

/-- Shorthand for compressed-size primitive `(cs_{μP} e)` in `RS₁.₁⁻`. -/
@[expose] def Expr.csOp (P : PolyF) (e : Expr) : Expr := .prim (.cs P) e

/-- Shorthand for `let x = e₁ in e₀` as `((λ x. e₀) e₁)`. -/
@[expose] def Expr.eLet (x : ℕ) (e₁ e₀ : Expr) : Expr := .app (.lam x e₀) e₁

/-- Free variables `fv(e)` of an expression (`ms.tex:1487`, `3111`). -/
@[expose] def Expr.fv : Expr → Finset ℕ
  | .var x => {x}
  | .lam x body => body.fv.erase x
  | .app e₀ e₁ => e₀.fv ∪ e₁.fv
  | .unit => ∅
  | .pair e₁ e₂ => e₁.fv ∪ e₂.fv
  | .proj _ e => e.fv
  | .inj _ _ _ e => e.fv
  | .case e₀ x₁ e₁ x₂ e₂ => e₀.fv ∪ e₁.fv.erase x₁ ∪ e₂.fv.erase x₂
  | .constr _ e => e.fv
  | .destr _ e => e.fv
  | .fold _ _ e₀ e₁ => e₀.fv ∪ e₁.fv
  | .constrS _ e => e.fv
  | .destrS _ e => e.fv
  | .toSafe e => e.fv
  | .toNorm e => e.fv
  | .prim _ e => e.fv

/-- Strict upper bound on all variable identifiers (free or bound) occurring in `e`. -/
@[expose] def Expr.varBound : Expr → ℕ
  | .var x => x + 1
  | .lam x body => max (x + 1) body.varBound
  | .app e₀ e₁ => max e₀.varBound e₁.varBound
  | .unit => 0
  | .pair e₁ e₂ => max e₁.varBound e₂.varBound
  | .proj _ e => e.varBound
  | .inj _ _ _ e => e.varBound
  | .case e₀ x₁ e₁ x₂ e₂ =>
    max e₀.varBound (max (max (x₁ + 1) e₁.varBound) (max (x₂ + 1) e₂.varBound))
  | .constr _ e => e.varBound
  | .destr _ e => e.varBound
  | .fold _ _ e₀ e₁ => max e₀.varBound e₁.varBound
  | .constrS _ e => e.varBound
  | .destrS _ e => e.varBound
  | .toSafe e => e.varBound
  | .toNorm e => e.varBound
  | .prim _ e => e.varBound

/-- Every free variable of `e` is strictly smaller than `e.varBound`. -/
theorem Expr.lt_varBound_of_mem_fv {e : Expr} {x : ℕ} (hx : x ∈ e.fv) : x < e.varBound := by
  induction e with
  | var y =>
    simp only [fv, Finset.mem_singleton] at hx
    subst hx; simp [varBound]
  | lam y body ih =>
    simp only [fv, Finset.mem_erase] at hx
    exact lt_of_lt_of_le (ih hx.2) (le_max_right _ _)
  | app e₀ e₁ ih₀ ih₁ =>
    simp only [fv, Finset.mem_union] at hx
    rcases hx with h₀ | h₁
    · exact lt_of_lt_of_le (ih₀ h₀) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih₁ h₁) (le_max_right _ _)
  | unit => simp [fv] at hx
  | pair e₁ e₂ ih₁ ih₂ =>
    simp only [fv, Finset.mem_union] at hx
    rcases hx with h₁ | h₂
    · exact lt_of_lt_of_le (ih₁ h₁) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih₂ h₂) (le_max_right _ _)
  | proj _ e ih | inj _ _ _ e ih | constr _ e ih | destr _ e ih
  | constrS _ e ih | destrS _ e ih | toSafe e ih | toNorm e ih | prim _ e ih =>
    exact ih hx
  | case e₀ x₁ e₁ x₂ e₂ ih₀ ih₁ ih₂ =>
    simp only [fv, Finset.mem_union, Finset.mem_erase] at hx
    rcases hx with (h₀ | h₁) | h₂
    · exact lt_of_lt_of_le (ih₀ h₀) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih₁ h₁.2)
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    · exact lt_of_lt_of_le (ih₂ h₂.2)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  | fold _ _ e₀ e₁ ih₀ ih₁ =>
    simp only [fv, Finset.mem_union] at hx
    rcases hx with h₀ | h₁
    · exact lt_of_lt_of_le (ih₀ h₀) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih₁ h₁) (le_max_right _ _)

/-- Whether every `fold_{μP}` subexpression in `e` has `μP` sequential (`P.degree ≤ 1`),
as in Lemma `l:costs`(c) (`ms.tex:1384-1388`). -/
@[expose] def Expr.allFoldsSequential : Expr → Bool
  | .var _ | .unit => true
  | .lam _ body => body.allFoldsSequential
  | .app e₀ e₁ => e₀.allFoldsSequential && e₁.allFoldsSequential
  | .pair e₁ e₂ => e₁.allFoldsSequential && e₂.allFoldsSequential
  | .proj _ e | .inj _ _ _ e | .constr _ e | .destr _ e
  | .constrS _ e | .destrS _ e | .toSafe e | .toNorm e | .prim _ e => e.allFoldsSequential
  | .case e₀ _ e₁ _ e₂ =>
    e₀.allFoldsSequential && e₁.allFoldsSequential && e₂.allFoldsSequential
  | .fold P _ e₀ e₁ =>
    decide (P.degree ≤ 1) && e₀.allFoldsSequential && e₁.allFoldsSequential

/-- Erase `RS₁⁻` annotations (`constrS`, `destrS`, `toSafe`, `toNorm`) to pure `S₁⁻` syntax. -/
@[expose] def Expr.eraseRS1 : Expr → Expr
  | .var x => .var x
  | .lam x body => .lam x body.eraseRS1
  | .app e₀ e₁ => .app e₀.eraseRS1 e₁.eraseRS1
  | .unit => .unit
  | .pair e₁ e₂ => .pair e₁.eraseRS1 e₂.eraseRS1
  | .proj b e => .proj b e.eraseRS1
  | .inj b t₁ t₂ e => .inj b t₁ t₂ e.eraseRS1
  | .case e₀ x₁ e₁ x₂ e₂ => .case e₀.eraseRS1 x₁ e₁.eraseRS1 x₂ e₂.eraseRS1
  | .constr P e => .constr P e.eraseRS1
  | .destr P e => .destr P e.eraseRS1
  | .fold P γ e₀ e₁ => .fold P γ e₀.eraseRS1 e₁.eraseRS1
  | .constrS P e => .constr P e.eraseRS1
  | .destrS P e => .destr P e.eraseRS1
  | .toSafe e => e.eraseRS1
  | .toNorm e => e.eraseRS1
  | .prim op e => .prim op e.eraseRS1

/-- Erasing `RS₁⁻` annotations preserves free variables. -/
@[simp] theorem Expr.fv_eraseRS1 (e : Expr) : e.eraseRS1.fv = e.fv := by
  induction e with
  | var _ | unit => rfl
  | lam _ _ ih => simp [eraseRS1, fv, ih]
  | app _ _ ih₀ ih₁ | pair _ _ ih₀ ih₁ | fold _ _ _ _ ih₀ ih₁ =>
    simp [eraseRS1, fv, ih₀, ih₁]
  | proj _ _ ih | inj _ _ _ _ ih | constr _ _ ih | destr _ _ ih
  | constrS _ _ ih | destrS _ _ ih | toSafe _ ih | toNorm _ ih | prim _ _ ih =>
    exact ih
  | case _ _ _ _ _ ih₀ ih₁ ih₂ => simp [eraseRS1, fv, ih₀, ih₁, ih₂]

/-! ### Typing Contexts -/

/-- Stack-ordered typing context `Γ = x_n : τ_n, ..., x_1 : τ_1`. -/
abbrev Ctx (α : Type) := List (ℕ × α)

/-- Look up the most recent binding of variable `x` in context `Γ`. -/
@[expose] def Ctx.lookup {α : Type} : Ctx α → ℕ → Option α
  | [], _ => none
  | (y, t) :: rest, x => if x = y then some t else Ctx.lookup rest x

/-- Extend context `Γ` with a new binding `x : t`. -/
@[expose] def Ctx.extend {α : Type} (Γ : Ctx α) (x : ℕ) (t : α) : Ctx α :=
  (x, t) :: Γ

@[simp] theorem Ctx.lookup_extend_self {α : Type} (Γ : Ctx α) (x : ℕ) (t : α) :
    (Γ.extend x t).lookup x = some t := by
  simp [Ctx.extend, Ctx.lookup]

@[simp] theorem Ctx.lookup_extend_ne {α : Type} (Γ : Ctx α) {x y : ℕ} (h : y ≠ x) (t : α) :
    (Γ.extend x t).lookup y = Γ.lookup y := by
  simp [Ctx.extend, Ctx.lookup, h]

/-- Strip safe superscripts from every type in an `RS₁⁻` context. -/
@[expose] def Ctx.toNorm (Γ : Ctx RTy) : Ctx NormTy :=
  Γ.map (fun p ↦ (p.1, p.2.toNorm))

theorem Ctx.lookup_toNorm (Γ : Ctx RTy) (x : ℕ) :
    Γ.toNorm.lookup x = (Γ.lookup x).map RTy.toNorm := by
  induction Γ with
  | nil => rfl
  | cons p rest ih =>
    simp only [Ctx.toNorm, List.map_cons, Ctx.lookup]
    split_ifs with h
    · rfl
    · exact ih

/-- All types in a normal context are inhabited. -/
@[expose] def Ctx.AllInhabited (Γ : Ctx NormTy) : Prop :=
  ∀ x τ, Γ.lookup x = some τ → τ.isInhabited = true

/-- All types in a ramified context are inhabited. -/
@[expose] def Ctx.AllInhabitedR (Γ : Ctx RTy) : Prop :=
  ∀ x γ, Γ.lookup x = some γ → γ.isInhabited = true

/-! ### `S₁⁻` Typing Rules (Figure `fig:Smi:typing:eval`, `ms.tex:829-902`) -/

/-- Typing judgment `Γ ⊢_{S₁⁻} e : τ` (Figure `fig:Smi:typing:eval`). All ground types are
required to be inhabited (`ms.tex:754`, `980`). -/
inductive HasTypeS1 : Ctx NormTy → Expr → S1Ty → Prop
  | var {Γ x γ} :
      Γ.lookup x = some γ → γ.isInhabited = true →
      HasTypeS1 Γ (.var x) (.ground γ)
  | lam {Γ x γ₁ γ₀ e} :
      γ₁.isInhabited = true →
      HasTypeS1 (Γ.extend x γ₁) e (.ground γ₀) →
      HasTypeS1 Γ (.lam x e) (.arrow γ₁ γ₀)
  | app {Γ e₀ e₁ γ₁ γ₀} :
      HasTypeS1 Γ e₀ (.arrow γ₁ γ₀) →
      HasTypeS1 Γ e₁ (.ground γ₁) →
      HasTypeS1 Γ (.app e₀ e₁) (.ground γ₀)
  | unit {Γ} :
      HasTypeS1 Γ .unit (.ground .unit)
  | pair {Γ e₁ e₂ γ₁ γ₂} :
      HasTypeS1 Γ e₁ (.ground γ₁) →
      HasTypeS1 Γ e₂ (.ground γ₂) →
      HasTypeS1 Γ (.pair e₁ e₂) (.ground (.prod γ₁ γ₂))
  | proj {Γ b e γ₁ γ₂} :
      HasTypeS1 Γ e (.ground (.prod γ₁ γ₂)) →
      HasTypeS1 Γ (.proj b e) (.ground (if b then γ₁ else γ₂))
  | inj {Γ b e γ₁ γ₂} :
      γ₁.isInhabited = true → γ₂.isInhabited = true →
      HasTypeS1 Γ e (.ground (if b then γ₁ else γ₂)) →
      HasTypeS1 Γ (.inj b γ₁ γ₂ e) (.ground (.sum γ₁ γ₂))
  | case {Γ e₀ x₁ e₁ x₂ e₂ γ₁ γ₂ γ} :
      HasTypeS1 Γ e₀ (.ground (.sum γ₁ γ₂)) →
      HasTypeS1 (Γ.extend x₁ γ₁) e₁ (.ground γ) →
      HasTypeS1 (Γ.extend x₂ γ₂) e₂ (.ground γ) →
      HasTypeS1 Γ (.case e₀ x₁ e₁ x₂ e₂) (.ground γ)
  | constr {Γ P e} :
      (NormTy.mu P).isInhabited = true →
      HasTypeS1 Γ e (.ground (P.applyNorm (.mu P))) →
      HasTypeS1 Γ (.constr P e) (.ground (.mu P))
  | destr {Γ P e} :
      HasTypeS1 Γ e (.ground (.mu P)) →
      HasTypeS1 Γ (.destr P e) (.ground (P.applyNorm (.mu P)))
  | fold {Γ P z e₀ e₁ γ} :
      (NormTy.mu P).isInhabited = true →
      HasTypeS1 Γ (.lam z e₀) (.arrow (P.applyNorm γ) γ) →
      HasTypeS1 Γ e₁ (.ground (.mu P)) →
      HasTypeS1 Γ (.fold P γ (.lam z e₀) e₁) (.ground γ)

/-- Every ground type derivable in `S₁⁻` is inhabited. -/
theorem HasTypeS1.inhabited {Γ : Ctx NormTy} {e : Expr} {τ : S1Ty}
    (h : HasTypeS1 Γ e τ) :
    match τ with
    | .ground γ => γ.isInhabited = true
    | .arrow γ₁ γ₀ => γ₁.isInhabited = true ∧ γ₀.isInhabited = true := by
  induction h with
  | var _ hi => exact hi
  | lam hi _ ih => exact ⟨hi, ih⟩
  | app _ _ ih₀ _ => exact ih₀.2
  | unit => rfl
  | pair _ _ ih₁ ih₂ => simp [NormTy.isInhabited, ih₁, ih₂]
  | proj _ ih =>
    simp only [NormTy.isInhabited, Bool.and_eq_true] at ih
    cases ‹Bool› <;> simp [ih]
  | inj hi₁ hi₂ _ _ => simp [NormTy.isInhabited, hi₁, hi₂]
  | case _ _ _ _ ih₁ _ => exact ih₁
  | constr hi _ _ => exact hi
  | destr _ ih =>
    simp only [NormTy.isInhabited, Bool.and_eq_true] at ih
    exact PolyF.isInhabited_applyNorm ih.2 (by simp [NormTy.isInhabited, ih])
  | fold _ _ _ ih₀ _ => exact ih₀.2

/-- Context agreement / weakening for `HasTypeS1`. -/
theorem HasTypeS1.ctx_congr {Γ₁ Γ₂ : Ctx NormTy} {e : Expr} {τ : S1Ty}
    (h : HasTypeS1 Γ₁ e τ) (heq : ∀ x ∈ e.fv, Γ₁.lookup x = Γ₂.lookup x) :
    HasTypeS1 Γ₂ e τ := by
  induction h generalizing Γ₂ with
  | var hlu hi =>
    rw [heq _ (by simp [Expr.fv])] at hlu
    exact .var hlu hi
  | @lam _ x _ _ _ hi _ ih =>
    refine .lam hi (ih ?_)
    intro y hy
    by_cases hxy : y = x
    · subst hxy; simp
    · simp only [Ctx.lookup_extend_ne _ hxy]
      exact heq y (by simp [Expr.fv, hxy, hy])
  | app _ _ ih₀ ih₁ =>
    exact .app (ih₀ fun x hx ↦ heq x (by simp [Expr.fv, hx]))
      (ih₁ fun x hx ↦ heq x (by simp [Expr.fv, hx]))
  | unit => exact .unit
  | pair _ _ ih₁ ih₂ =>
    exact .pair (ih₁ fun x hx ↦ heq x (by simp [Expr.fv, hx]))
      (ih₂ fun x hx ↦ heq x (by simp [Expr.fv, hx]))
  | proj _ ih => exact .proj (ih heq)
  | inj hi₁ hi₂ _ ih => exact .inj hi₁ hi₂ (ih heq)
  | @case _ _ x₁ _ x₂ _ _ _ _ _ _ _ ih₀ ih₁ ih₂ =>
    refine .case (ih₀ fun x hx ↦ heq x (by simp [Expr.fv, hx])) (ih₁ ?_) (ih₂ ?_)
    · intro y hy
      by_cases hxy : y = x₁
      · subst hxy; simp
      · simp only [Ctx.lookup_extend_ne _ hxy]
        exact heq y (by simp [Expr.fv, hxy, hy])
    · intro y hy
      by_cases hxy : y = x₂
      · subst hxy; simp
      · simp only [Ctx.lookup_extend_ne _ hxy]
        exact heq y (by simp [Expr.fv, hxy, hy])
  | constr hi _ ih => exact .constr hi (ih heq)
  | destr _ ih => exact .destr (ih heq)
  | fold hi _ _ ih₀ ih₁ =>
    refine .fold hi (ih₀ fun x hx ↦ heq x ?_) (ih₁ fun x hx ↦ heq x ?_)
    · simp only [Expr.fv, Finset.mem_union]; exact Or.inl hx
    · simp only [Expr.fv, Finset.mem_union]; exact Or.inr hx

/-- Inversion: any `S₁⁻` expression of arrow type is a lambda abstraction. -/
theorem HasTypeS1.arrow_eq_lam {Γ : Ctx NormTy} {e : Expr} {γ₁ γ₀ : NormTy}
    (h : HasTypeS1 Γ e (.arrow γ₁ γ₀)) :
    ∃ x body, e = .lam x body ∧ HasTypeS1 (Γ.extend x γ₁) body (.ground γ₀) := by
  cases h with
  | lam _ hb => exact ⟨_, _, rfl, hb⟩

/-! ### `RS₁⁻`, `RS₁.₁⁻`, and `RS₁⁻ + I` Typing Rules (Figures `f:Rsmi:rev`, `f:Rsmii:rev`) -/

/-- Ramified typing judgment `Γ ⊢_{RS₁⁻ + I} e : τ` parameterized by initial-function set `I`
(Figures `f:Rsmi:rev`, `f:Rsmii:rev`, and Scholium `ms.tex:3570-3610`). -/
inductive HasTypeRSExt (I : PrimOp → Prop) : Ctx RTy → Expr → RS1Ty → Prop
  | var {Γ x γ} :
      Γ.lookup x = some γ → γ.isInhabited = true →
      HasTypeRSExt I Γ (.var x) (.ground γ)
  | lam {Γ x γ₁ γ₀ e} :
      γ₁.isInhabited = true →
      HasTypeRSExt I (Γ.extend x γ₁) e (.ground γ₀) →
      HasTypeRSExt I Γ (.lam x e) (.arrow γ₁ γ₀)
  | app {Γ e₀ e₁ γ₁ γ₀} :
      HasTypeRSExt I Γ e₀ (.arrow γ₁ γ₀) →
      HasTypeRSExt I Γ e₁ (.ground γ₁) →
      HasTypeRSExt I Γ (.app e₀ e₁) (.ground γ₀)
  | unit {Γ} :
      HasTypeRSExt I Γ .unit (.ground .normUnit)
  | pair {Γ e₁ e₂ γ₁ γ₂} :
      HasTypeRSExt I Γ e₁ (.ground γ₁) →
      HasTypeRSExt I Γ e₂ (.ground γ₂) →
      HasTypeRSExt I Γ (.pair e₁ e₂) (.ground (.prod γ₁ γ₂))
  | proj {Γ b e γ₁ γ₂} :
      HasTypeRSExt I Γ e (.ground (.prod γ₁ γ₂)) →
      HasTypeRSExt I Γ (.proj b e) (.ground (if b then γ₁ else γ₂))
  | inj {Γ b e γ₁ γ₂} :
      γ₁.isInhabited = true → γ₂.isInhabited = true →
      HasTypeRSExt I Γ e (.ground (if b then γ₁ else γ₂)) →
      HasTypeRSExt I Γ (.inj b γ₁.toNorm γ₂.toNorm e) (.ground (.sum γ₁ γ₂))
  | case {Γ e₀ x₁ e₁ x₂ e₂ γ₁ γ₂ γ} :
      ((RTy.sum γ₁ γ₂).isNormal = true ∨ γ.isSafe = true) →
      HasTypeRSExt I Γ e₀ (.ground (.sum γ₁ γ₂)) →
      HasTypeRSExt I (Γ.extend x₁ γ₁) e₁ (.ground γ) →
      HasTypeRSExt I (Γ.extend x₂ γ₂) e₂ (.ground γ) →
      HasTypeRSExt I Γ (.case e₀ x₁ e₁ x₂ e₂) (.ground γ)
  | constr {Γ P e} :
      (NormTy.mu P).isInhabited = true →
      HasTypeRSExt I Γ e (.ground (RTy.ofNorm (P.applyNorm (.mu P)))) →
      HasTypeRSExt I Γ (.constr P e) (.ground (.normMu P))
  | destr {Γ P e} :
      HasTypeRSExt I Γ e (.ground (.normMu P)) →
      HasTypeRSExt I Γ (.destr P e) (.ground (RTy.ofNorm (P.applyNorm (.mu P))))
  | constrS {Γ P e} :
      (NormTy.mu P).isInhabited = true →
      HasTypeRSExt I Γ e (.ground (RTy.ofNorm (P.applyNorm (.mu P))).toSafe) →
      HasTypeRSExt I Γ (.constrS P e) (.ground (.safeMu P))
  | destrS {Γ P e} :
      HasTypeRSExt I Γ e (.ground (.safeMu P)) →
      HasTypeRSExt I Γ (.destrS P e) (.ground (RTy.ofNorm (P.applyNorm (.mu P))).toSafe)
  | fold {Γ P z e₀ e₁} {γ : RTy} :
      (NormTy.mu P).isInhabited = true →
      HasTypeRSExt I Γ (.lam z e₀) (.arrow (P.applyRTy γ.toSafe) γ.toSafe) →
      HasTypeRSExt I Γ e₁ (.ground (.normMu P)) →
      HasTypeRSExt I Γ (.fold P γ.toNorm (.lam z e₀) e₁) (.ground γ.toSafe)
  | toSafe {Γ e γ} :
      HasTypeRSExt I Γ e (.ground γ) →
      HasTypeRSExt I Γ (.toSafe e) (.ground γ.toSafe)
  | toNorm {Γ e γ} :
      (∀ x ∈ e.fv, ∃ σ, Γ.lookup x = some σ ∧ σ.isNormal = true) →
      HasTypeRSExt I Γ e (.ground γ) →
      HasTypeRSExt I Γ (.toNorm e) (.ground γ.toNormRTy)
  | prim {Γ op e} :
      I op →
      op.domTy.isInhabited = true →
      HasTypeRSExt I Γ e (.ground (RTy.ofNorm op.domTy)) →
      HasTypeRSExt I Γ (.prim op e) (.ground (RTy.ofNorm op.codTy))

/-- `RS₁⁻` typing judgment `Γ ⊢_{RS₁⁻} e : τ` (Figure `f:Rsmi:rev`). -/
abbrev HasTypeRS1 := HasTypeRSExt primNone

/-- `RS₁.₁⁻` typing judgment `Γ ⊢_{RS₁.₁⁻} e : τ` (Figure `f:Rsmii:rev`). -/
abbrev HasTypeRS11 := HasTypeRSExt primCS

/-- `K = RS₁⁻ + {exp}` typing judgment (`ms.tex:3588`). -/
abbrev HasTypeK := HasTypeRSExt primExp

/-- Monotonicity of `HasTypeRSExt` in the primitive set `I`. -/
theorem HasTypeRSExt.mono {I₁ I₂ : PrimOp → Prop} (hsub : ∀ op, I₁ op → I₂ op)
    {Γ : Ctx RTy} {e : Expr} {τ : RS1Ty} (h : HasTypeRSExt I₁ Γ e τ) :
    HasTypeRSExt I₂ Γ e τ := by
  induction h with
  | var hlu hi => exact .var hlu hi
  | lam hi _ ih => exact .lam hi ih
  | app _ _ ih₀ ih₁ => exact .app ih₀ ih₁
  | unit => exact .unit
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | proj _ ih => exact .proj ih
  | inj hi₁ hi₂ _ ih => exact .inj hi₁ hi₂ ih
  | case hsc _ _ _ ih₀ ih₁ ih₂ => exact .case hsc ih₀ ih₁ ih₂
  | constr hi _ ih => exact .constr hi ih
  | destr _ ih => exact .destr ih
  | constrS hi _ ih => exact .constrS hi ih
  | destrS _ ih => exact .destrS ih
  | fold hi _ _ ih₀ ih₁ => exact .fold hi ih₀ ih₁
  | toSafe _ ih => exact .toSafe ih
  | toNorm hfv _ ih => exact .toNorm hfv ih
  | prim hop hi _ ih => exact .prim (hsub _ hop) hi ih

/-- Every `RS₁⁻` typing derivation is also an `RS₁.₁⁻` typing derivation. -/
theorem HasTypeRS1.toRS11 {Γ : Ctx RTy} {e : Expr} {τ : RS1Ty} (h : HasTypeRS1 Γ e τ) :
    HasTypeRS11 Γ e τ :=
  h.mono (fun _ hf ↦ False.elim hf)

/-- Every ground type derivable in `RS₁⁻ + I` is inhabited. -/
theorem HasTypeRSExt.inhabited {I : PrimOp → Prop} {Γ : Ctx RTy} {e : Expr} {τ : RS1Ty}
    (h : HasTypeRSExt I Γ e τ) :
    match τ with
    | .ground γ => γ.isInhabited = true
    | .arrow γ₁ γ₀ => γ₁.isInhabited = true ∧ γ₀.isInhabited = true := by
  induction h with
  | var _ hi => exact hi
  | lam hi _ ih => exact ⟨hi, ih⟩
  | app _ _ ih₀ _ => exact ih₀.2
  | unit => rfl
  | pair _ _ ih₁ ih₂ =>
    simp only [RTy.isInhabited_prod] at ih₁ ih₂ ⊢
    simp [ih₁, ih₂]
  | proj _ ih =>
    simp only [RTy.isInhabited_prod,
      Bool.and_eq_true] at ih
    cases ‹Bool› <;> simp [ih]
  | inj hi₁ hi₂ _ _ =>
    simp only [RTy.isInhabited_sum] at hi₁ hi₂ ⊢
    simp [hi₁, hi₂]
  | case _ _ _ _ _ ih₁ _ => exact ih₁
  | constr hi _ _ => exact hi
  | destr _ ih =>
    simp only [RTy.isInhabited_normMu,
      NormTy.isInhabited, Bool.and_eq_true] at ih
    simp only [RTy.isInhabited_ofNorm]
    exact PolyF.isInhabited_applyNorm ih.2 (by simp [NormTy.isInhabited, ih])
  | constrS hi _ _ => exact hi
  | destrS _ ih =>
    simp only [RTy.isInhabited_safeMu,
      NormTy.isInhabited, Bool.and_eq_true] at ih
    simp only [RTy.isInhabited_ofNorm,
      RTy.isInhabited_toSafe]
    exact PolyF.isInhabited_applyNorm ih.2 (by simp [NormTy.isInhabited, ih])
  | fold _ _ _ ih₀ _ => exact ih₀.2
  | toSafe _ ih =>
    simp only [RTy.isInhabited_toSafe] at ih ⊢
    simp [ih]
  | toNorm _ _ ih =>
    simp only [RTy.isInhabited_eq_toNorm, RTy.toNormRTy_eq_ofNorm, RTy.toNorm_ofNorm] at ih ⊢
    exact ih
  | @prim _ op _ _ _ _ _ =>
    cases op <;> exact isInhabited_tyNat

/-- Context agreement / weakening for `HasTypeRSExt`. -/
theorem HasTypeRSExt.ctx_congr {I : PrimOp → Prop} {Γ₁ Γ₂ : Ctx RTy} {e : Expr} {τ : RS1Ty}
    (h : HasTypeRSExt I Γ₁ e τ) (heq : ∀ x ∈ e.fv, Γ₁.lookup x = Γ₂.lookup x) :
    HasTypeRSExt I Γ₂ e τ := by
  induction h generalizing Γ₂ with
  | var hlu hi =>
    rw [heq _ (by simp [Expr.fv])] at hlu
    exact .var hlu hi
  | @lam _ x _ _ _ hi _ ih =>
    refine .lam hi (ih ?_)
    intro y hy
    by_cases hxy : y = x
    · subst hxy; simp
    · simp only [Ctx.lookup_extend_ne _ hxy]
      exact heq y (by simp [Expr.fv, hxy, hy])
  | app _ _ ih₀ ih₁ =>
    exact .app (ih₀ fun x hx ↦ heq x (by simp [Expr.fv, hx]))
      (ih₁ fun x hx ↦ heq x (by simp [Expr.fv, hx]))
  | unit => exact .unit
  | pair _ _ ih₁ ih₂ =>
    exact .pair (ih₁ fun x hx ↦ heq x (by simp [Expr.fv, hx]))
      (ih₂ fun x hx ↦ heq x (by simp [Expr.fv, hx]))
  | proj _ ih => exact .proj (ih heq)
  | inj hi₁ hi₂ _ ih => exact .inj hi₁ hi₂ (ih heq)
  | @case _ _ x₁ _ x₂ _ _ _ _ hsc _ _ _ ih₀ ih₁ ih₂ =>
    refine .case hsc (ih₀ fun x hx ↦ heq x (by simp [Expr.fv, hx])) (ih₁ ?_) (ih₂ ?_)
    · intro y hy
      by_cases hxy : y = x₁
      · subst hxy; simp
      · simp only [Ctx.lookup_extend_ne _ hxy]
        exact heq y (by simp [Expr.fv, hxy, hy])
    · intro y hy
      by_cases hxy : y = x₂
      · subst hxy; simp
      · simp only [Ctx.lookup_extend_ne _ hxy]
        exact heq y (by simp [Expr.fv, hxy, hy])
  | constr hi _ ih => exact .constr hi (ih heq)
  | destr _ ih => exact .destr (ih heq)
  | constrS hi _ ih => exact .constrS hi (ih heq)
  | destrS _ ih => exact .destrS (ih heq)
  | fold hi _ _ ih₀ ih₁ =>
    refine .fold hi (ih₀ fun x hx ↦ heq x ?_) (ih₁ fun x hx ↦ heq x ?_)
    · simp only [Expr.fv, Finset.mem_union]; exact Or.inl hx
    · simp only [Expr.fv, Finset.mem_union]; exact Or.inr hx
  | toSafe _ ih => exact .toSafe (ih heq)
  | toNorm hfv _ ih =>
    refine .toNorm ?_ (ih heq)
    intro x hx
    rw [← heq x hx]
    exact hfv x hx
  | prim hop hi _ ih => exact .prim hop hi (ih heq)

/-- Erasure of `RS₁⁻` typing to `S₁⁻` typing (`ms.tex:1712-1724`). -/
theorem HasTypeRS1.erase_hasTypeS1 {Γ : Ctx RTy} {e : Expr} {τ : RS1Ty}
    (h : HasTypeRS1 Γ e τ) :
    HasTypeS1 Γ.toNorm e.eraseRS1
      (match τ with
      | .ground γ => .ground γ.toNorm
      | .arrow γ₁ γ₀ => .arrow γ₁.toNorm γ₀.toNorm) := by
  induction h with
  | var hlu hi =>
    exact .var (by rw [Ctx.lookup_toNorm, hlu]; rfl) hi
  | lam hi _ ih => exact .lam hi ih
  | app _ _ ih₀ ih₁ => exact .app ih₀ ih₁
  | unit => exact .unit
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | proj _ ih =>
    cases ‹Bool› <;> exact .proj ih
  | inj hi₁ hi₂ _ ih =>
    cases ‹Bool› <;> exact .inj hi₁ hi₂ ih
  | case _ _ _ _ ih₀ ih₁ ih₂ => exact .case ih₀ ih₁ ih₂
  | constr hi _ ih =>
    simp only [RTy.toNorm_ofNorm] at ih
    exact .constr hi ih
  | destr _ ih =>
    simp only [RTy.toNorm_ofNorm]
    exact .destr ih
  | constrS hi _ ih =>
    simp only [RTy.toNorm_toSafe, RTy.toNorm_ofNorm] at ih
    exact .constr hi ih
  | destrS _ ih =>
    simp only [RTy.toNorm_toSafe, RTy.toNorm_ofNorm]
    exact .destr ih
  | fold hi _ _ ih₀ ih₁ =>
    simp only [PolyF.toNorm_applyRTy, RTy.toNorm_toSafe] at ih₀
    simp only [RTy.toNorm_toSafe]
    exact .fold hi ih₀ ih₁
  | toSafe _ ih =>
    simp only [RTy.toNorm_toSafe]
    exact ih
  | toNorm _ _ ih =>
    simp only [RTy.toNormRTy_eq_ofNorm, RTy.toNorm_ofNorm]
    exact ih
  | prim hop _ _ _ => exact False.elim hop

/-- Inversion: any `RS₁⁻ + I` expression of arrow type is a lambda abstraction. -/
theorem HasTypeRSExt.arrow_eq_lam {I : PrimOp → Prop} {Γ : Ctx RTy} {e : Expr} {γ₁ γ₀ : RTy}
    (h : HasTypeRSExt I Γ e (.arrow γ₁ γ₀)) :
    ∃ x body, e = .lam x body ∧ HasTypeRSExt I (Γ.extend x γ₁) body (.ground γ₀) := by
  cases h with
  | lam _ hb => exact ⟨_, _, rfl, hb⟩

/-! ### Off-Stage Polynomial Functor Reduction `P(fold_{μQ} f) ⇝ g` (`ms.tex:1091-1101`) -/

/-- Number of fresh binder slots consumed by `liftP` for a polynomial functor `P`. -/
@[expose] def PolyF.binderSpan : PolyF → ℕ
  | .id => 1
  | .const _ => 1
  | .sum P₁ P₂ => 3 + P₁.binderSpan + P₂.binderSpan
  | .prod P₁ P₂ => 1 + P₁.binderSpan + P₂.binderSpan

/-- Recasting of Figure `fig:poly` as an `S₁⁻` lambda term `(P (fold_{μQ} step)) ⇝ g`
(`ms.tex:1091-1101`), carrying target codomain `γ` and fresh bound variables `≥ base`. -/
@[expose] def liftPTyped (P Q : PolyF) (γ : NormTy) (step : Expr) (base : ℕ) : Expr :=
  match P with
  | .id => .lam base (.fold Q γ step (.var base))
  | .const _ => .lam base (.var base)
  | .prod P₁ P₂ =>
    let g₁ := liftPTyped P₁ Q γ step (base + 1)
    let g₂ := liftPTyped P₂ Q γ step (base + 1 + P₁.binderSpan)
    .lam base (.pair (.app g₁ (.proj true (.var base))) (.app g₂ (.proj false (.var base))))
  | .sum P₁ P₂ =>
    let x := base
    let x₁ := base + 1
    let x₂ := base + 2
    let g₁ := liftPTyped P₁ Q γ step (base + 3)
    let g₂ := liftPTyped P₂ Q γ step (base + 3 + P₁.binderSpan)
    .lam x (.case (.var x)
      x₁ (.inj true (P₁.applyNorm γ) (P₂.applyNorm γ) (.app g₁ (.var x₁)))
      x₂ (.inj false (P₁.applyNorm γ) (P₂.applyNorm γ) (.app g₂ (.var x₂))))

/-- Every free variable of `liftPTyped P Q γ step base` is a free variable of `step`. -/
theorem fv_liftPTyped_subset : ∀ (P Q : PolyF) (γ : NormTy) (step : Expr) (base : ℕ),
    (liftPTyped P Q γ step base).fv ⊆ step.fv
  | .id, _, _, step, base => by
    intro x hx
    simp only [liftPTyped, Expr.fv, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with ⟨hne, hs | rfl⟩
    · exact hs
    · exact absurd rfl hne
  | .const _, _, _, _, _ => by
    intro x hx
    simp [liftPTyped, Expr.fv] at hx
  | .prod P₁ P₂, Q, γ, step, base => by
    intro x hx
    simp only [liftPTyped, Expr.fv, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with ⟨hne, (h₁ | rfl) | (h₂ | rfl)⟩
    · exact fv_liftPTyped_subset P₁ Q γ step (base + 1) h₁
    · exact absurd rfl hne
    · exact fv_liftPTyped_subset P₂ Q γ step (base + 1 + P₁.binderSpan) h₂
    · exact absurd rfl hne
  | .sum P₁ P₂, Q, γ, step, base => by
    intro x hx
    simp only [liftPTyped, Expr.fv, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with ⟨hne, (rfl | ⟨hne1, h₁ | rfl⟩) | ⟨hne2, h₂ | rfl⟩⟩
    · exact absurd rfl hne
    · exact fv_liftPTyped_subset P₁ Q γ step (base + 3) h₁
    · exact absurd rfl hne1
    · exact fv_liftPTyped_subset P₂ Q γ step (base + 3 + P₁.binderSpan) h₂
    · exact absurd rfl hne2

/-- `liftPTyped P Q γ (.lam z e₀) base` has type `P(μQ) → P(γ)` whenever `base ≥ varBound`. -/
theorem hasTypeS1_liftPTyped : ∀ (P : PolyF) {Q : PolyF} {Γ : Ctx NormTy} {z : ℕ} {e₀ : Expr}
    {γ : NormTy} {base : ℕ},
    P.constsInhabited = true →
    (NormTy.mu Q).isInhabited = true →
    HasTypeS1 Γ (.lam z e₀) (.arrow (Q.applyNorm γ) γ) →
    (Expr.lam z e₀).varBound ≤ base →
    HasTypeS1 Γ (liftPTyped P Q γ (.lam z e₀) base) (.arrow (P.applyNorm (.mu Q)) (P.applyNorm γ))
  | .id, Q, Γ, z, e₀, γ, base, _, hQ, hstep, hbase => by
    dsimp only [liftPTyped, PolyF.applyNorm]
    refine .lam hQ (.fold hQ ?_ (.var (by simp) hQ))
    exact hstep.ctx_congr fun x hx ↦ by
      have hlt : x < base := lt_of_lt_of_le (Expr.lt_varBound_of_mem_fv hx) hbase
      simp [Nat.ne_of_lt hlt]
  | .const c, _, _, _, _, _, _, hP, _, _, _ => by
    dsimp only [liftPTyped, PolyF.applyNorm_id, PolyF.applyNorm_const, PolyF.applyNorm_sum,
      PolyF.applyNorm_prod]
    exact .lam hP (.var (by simp) hP)
  | .prod P₁ P₂, Q, Γ, z, e₀, γ, base, hP, hQ, hstep, hbase => by
    dsimp only [liftPTyped, PolyF.applyNorm_id, PolyF.applyNorm_const, PolyF.applyNorm_sum,
      PolyF.applyNorm_prod]
    simp only [PolyF.constsInhabited, Bool.and_eq_true] at hP
    have hdom₁ := PolyF.isInhabited_applyNorm hP.1 hQ
    have hdom₂ := PolyF.isInhabited_applyNorm hP.2 hQ
    have hdom : (NormTy.prod (P₁.applyNorm (.mu Q)) (P₂.applyNorm (.mu Q))).isInhabited = true := by
      simp [NormTy.isInhabited, hdom₁, hdom₂]
    refine .lam hdom ?_
    have hstep' : HasTypeS1 (Γ.extend base (.prod (P₁.applyNorm (.mu Q)) (P₂.applyNorm (.mu Q))))
        (.lam z e₀) (.arrow (Q.applyNorm γ) γ) :=
      hstep.ctx_congr fun x hx ↦ by
        have hlt : x < base := lt_of_lt_of_le (Expr.lt_varBound_of_mem_fv hx) hbase
        simp [Nat.ne_of_lt hlt]
    have hg₁ := hasTypeS1_liftPTyped P₁ (base := base + 1) hP.1 hQ hstep' (by omega)
    have hg₂ := hasTypeS1_liftPTyped P₂ (base := base + 1 + P₁.binderSpan) hP.2 hQ hstep' (by omega)
    exact .pair (.app hg₁ (.proj (b := true) (.var (by simp) hdom)))
      (.app hg₂ (.proj (b := false) (.var (by simp) hdom)))
  | .sum P₁ P₂, Q, Γ, z, e₀, γ, base, hP, hQ, hstep, hbase => by
    dsimp only [liftPTyped, PolyF.applyNorm_id, PolyF.applyNorm_const, PolyF.applyNorm_sum,
      PolyF.applyNorm_prod]
    simp only [PolyF.constsInhabited, Bool.and_eq_true] at hP
    have hγ : γ.isInhabited = true := hstep.inhabited.2
    have hdom₁ := PolyF.isInhabited_applyNorm hP.1 hQ
    have hdom₂ := PolyF.isInhabited_applyNorm hP.2 hQ
    have hcod₁ := PolyF.isInhabited_applyNorm hP.1 hγ
    have hcod₂ := PolyF.isInhabited_applyNorm hP.2 hγ
    have hdom : (NormTy.sum (P₁.applyNorm (.mu Q)) (P₂.applyNorm (.mu Q))).isInhabited = true := by
      simp [NormTy.isInhabited, hdom₁, hdom₂]
    refine .lam hdom (.case (.var (by simp) hdom) ?_ ?_)
    · let sDom := NormTy.sum (P₁.applyNorm (.mu Q)) (P₂.applyNorm (.mu Q))
      have hstep₁ : HasTypeS1 ((Γ.extend base sDom).extend (base + 1) (P₁.applyNorm (.mu Q)))
          (.lam z e₀) (.arrow (Q.applyNorm γ) γ) :=
        hstep.ctx_congr fun x hx ↦ by
          have hlt : x < base := lt_of_lt_of_le (Expr.lt_varBound_of_mem_fv hx) hbase
          simp [Nat.ne_of_lt hlt, show x ≠ base + 1 by omega]
      have hg₁ := hasTypeS1_liftPTyped P₁ (base := base + 3) hP.1 hQ hstep₁ (by omega)
      exact .inj (b := true) hcod₁ hcod₂ (.app hg₁ (.var (by simp) hdom₁))
    · let sDom := NormTy.sum (P₁.applyNorm (.mu Q)) (P₂.applyNorm (.mu Q))
      have hstep₂ : HasTypeS1 ((Γ.extend base sDom).extend (base + 2) (P₂.applyNorm (.mu Q)))
          (.lam z e₀) (.arrow (Q.applyNorm γ) γ) :=
        hstep.ctx_congr fun x hx ↦ by
          have hlt : x < base := lt_of_lt_of_le (Expr.lt_varBound_of_mem_fv hx) hbase
          simp [Nat.ne_of_lt hlt, show x ≠ base + 2 by omega]
      have hg₂ := hasTypeS1_liftPTyped P₂ (base := base + 3 + P₁.binderSpan)
        hP.2 hQ hstep₂ (by omega)
      exact .inj (b := false) hcod₁ hcod₂ (.app hg₂ (.var (by simp) hdom₂))

/-! ### Standard Expressions and `RS₁⁻` Arithmetic Combinators (Figure `f:RSmi:ex`) -/

/-- Normal zero numeral `0̄ : nat`. -/
@[expose] def eZero : Expr := .constr polyNat (.inj true .unit tyNat .unit)

/-- Normal successor `Succ(e) : nat`. -/
@[expose] def eSucc (e : Expr) : Expr := .constr polyNat (.inj false .unit tyNat e)

/-- Safe zero numeral `0̄^S : nat^S`. -/
@[expose] def eZeroS : Expr := .constrS polyNat (.inj true .unit tyNat (.toSafe .unit))

/-- Safe successor `Succ^S(e) : nat^S`. -/
@[expose] def eSuccS (e : Expr) : Expr := .constrS polyNat (.inj false .unit tyNat e)

/-- Unary numeral expression `m̄ : nat`. -/
@[expose] def eNumeral : ℕ → Expr
  | 0 => eZero
  | n + 1 => eSucc (eNumeral n)

/-- Safe-plus `plus' : nat^S × nat → nat^S` (Figure `f:RSmi:ex`, `ms.tex:1602-1611`). -/
@[expose] def ePlus' : Expr :=
  .lam 0
    (.fold polyNat tyNat
      (.lam 1 (.case (.var 1) 2 (.proj true (.var 0)) 3 (eSuccS (.var 3))))
      (.proj false (.var 0)))

/-- Normal addition `plus : nat × nat → nat` (Figure `f:RSmi:ex`, `ms.tex:1632-1634`). -/
@[expose] def ePlus : Expr :=
  .lam 0 (.toNorm (.app ePlus' (.pair (.toSafe (.proj true (.var 0))) (.proj false (.var 0)))))

/-- Safe multiplication `times' : nat × nat → nat^S` (Figure `f:RSmi:ex`, `ms.tex:1622-1630`). -/
@[expose] def eTimes' : Expr :=
  .lam 0
    (.fold polyNat tyNat
      (.lam 1 (.case (.var 1) 2 eZeroS 3 (.app ePlus' (.pair (.var 3) (.proj true (.var 0))))))
      (.proj false (.var 0)))

/-- Normal multiplication `times : nat × nat → nat` (Figure `f:RSmi:ex`, `ms.tex:1632-1636`). -/
@[expose] def eTimes : Expr :=
  .lam 0 (.toNorm (.app eTimes' (.var 0)))

private theorem isInhabited_normUnit : RTy.normUnit.isInhabited = true := rfl
private theorem isInhabited_safeUnit : RTy.safeUnit.isInhabited = true := rfl
private theorem isInhabited_normNat : (RTy.normMu polyNat).isInhabited = true := isInhabited_tyNat
private theorem isInhabited_safeNat : (RTy.safeMu polyNat).isInhabited = true := isInhabited_tyNat

/-- Typing of `eZero` in `RS₁⁻`. -/
theorem hasTypeRS1_eZero (Γ : Ctx RTy) : HasTypeRS1 Γ eZero (.ground (.normMu polyNat)) :=
  .constr isInhabited_tyNat
    (.inj (b := true) (γ₁ := .normUnit) (γ₂ := .normMu polyNat)
      isInhabited_normUnit isInhabited_normNat .unit)

/-- Typing of `eSucc` in `RS₁⁻`. -/
theorem hasTypeRS1_eSucc {Γ : Ctx RTy} {e : Expr}
    (he : HasTypeRS1 Γ e (.ground (.normMu polyNat))) :
    HasTypeRS1 Γ (eSucc e) (.ground (.normMu polyNat)) :=
  .constr isInhabited_tyNat
    (.inj (b := false) (γ₁ := .normUnit) (γ₂ := .normMu polyNat)
      isInhabited_normUnit isInhabited_normNat he)

/-- Typing of `eZeroS` in `RS₁⁻`. -/
theorem hasTypeRS1_eZeroS (Γ : Ctx RTy) : HasTypeRS1 Γ eZeroS (.ground (.safeMu polyNat)) :=
  .constrS isInhabited_tyNat
    (.inj (b := true) (γ₁ := .safeUnit) (γ₂ := .safeMu polyNat)
      isInhabited_safeUnit isInhabited_safeNat (.toSafe .unit))

/-- Typing of `eSuccS` in `RS₁⁻`. -/
theorem hasTypeRS1_eSuccS {Γ : Ctx RTy} {e : Expr}
    (he : HasTypeRS1 Γ e (.ground (.safeMu polyNat))) :
    HasTypeRS1 Γ (eSuccS e) (.ground (.safeMu polyNat)) :=
  .constrS isInhabited_tyNat
    (.inj (b := false) (γ₁ := .safeUnit) (γ₂ := .safeMu polyNat)
      isInhabited_safeUnit isInhabited_safeNat he)

/-- Typing of `eNumeral n` in `RS₁⁻`. -/
theorem hasTypeRS1_eNumeral (Γ : Ctx RTy) (n : ℕ) :
    HasTypeRS1 Γ (eNumeral n) (.ground (.normMu polyNat)) := by
  induction n with
  | zero => exact hasTypeRS1_eZero Γ
  | succ n ih => exact hasTypeRS1_eSucc ih

private theorem isInhabited_rtyProd {a b : RTy}
    (ha : a.isInhabited = true) (hb : b.isInhabited = true) :
    (RTy.prod a b).isInhabited = true := by
  simp only [RTy.isInhabited_prod] at ha hb ⊢
  simp [ha, hb]

private theorem isInhabited_rtySum {a b : RTy}
    (ha : a.isInhabited = true) (hb : b.isInhabited = true) :
    (RTy.sum a b).isInhabited = true := by
  simp only [RTy.isInhabited_sum] at ha hb ⊢
  simp [ha, hb]

/-- Typing of `ePlus' : nat^S × nat → nat^S` in `RS₁⁻` (Figure `f:RSmi:ex`). -/
theorem hasTypeRS1_ePlus' (Γ : Ctx RTy) :
    HasTypeRS1 Γ ePlus' (.arrow (.prod (.safeMu polyNat) (.normMu polyNat)) (.safeMu polyNat)) := by
  have hdom : (RTy.prod (.safeMu polyNat) (.normMu polyNat)).isInhabited = true :=
    isInhabited_rtyProd isInhabited_safeNat isInhabited_normNat
  have hstep_eq : polyNat.applyRTy (RTy.normMu polyNat).toSafe =
      .sum .normUnit (.safeMu polyNat) := rfl
  have hstep_dom : (RTy.sum .normUnit (.safeMu polyNat)).isInhabited = true :=
    isInhabited_rtySum isInhabited_normUnit isInhabited_safeNat
  refine .lam hdom ?_
  have hstep : HasTypeRS1 (Γ.extend 0 (.prod (.safeMu polyNat) (.normMu polyNat)))
      (.lam 1 (.case (.var 1) 2 (.proj true (.var 0)) 3 (eSuccS (.var 3))))
      (.arrow (polyNat.applyRTy (RTy.normMu polyNat).toSafe) (RTy.normMu polyNat).toSafe) := by
    rw [hstep_eq]
    refine .lam hstep_dom ?_
    refine .case (Or.inr rfl)
      (.var (by simp) hstep_dom)
      (.proj (b := true) (.var (by simp) hdom))
      (hasTypeRS1_eSuccS (.var (by simp) isInhabited_safeNat))
  exact .fold isInhabited_tyNat hstep (.proj (b := false) (.var (by simp) hdom))

/-- Typing of `ePlus : nat × nat → nat` in `RS₁⁻` (Figure `f:RSmi:ex`). -/
theorem hasTypeRS1_ePlus (Γ : Ctx RTy) :
    HasTypeRS1 Γ ePlus (.arrow (.prod (.normMu polyNat) (.normMu polyNat)) (.normMu polyNat)) := by
  have hdom : (RTy.prod (.normMu polyNat) (.normMu polyNat)).isInhabited = true :=
    isInhabited_rtyProd isInhabited_normNat isInhabited_normNat
  refine .lam hdom (.toNorm (γ := .safeMu polyNat) ?_ ?_)
  · intro x hx
    have hx0 : x = 0 := by
      have h : x ∈ ({0} : Finset ℕ) := by
        simpa [ePlus', eSuccS, Expr.fv] using hx
      exact Finset.mem_singleton.mp h
    subst hx0
    exact ⟨.prod (.normMu polyNat) (.normMu polyNat), by simp, rfl⟩
  · exact .app (hasTypeRS1_ePlus' _)
      (.pair (.toSafe (.proj (b := true) (.var (by simp) hdom)))
        (.proj (b := false) (.var (by simp) hdom)))

/-- Typing of `eTimes' : nat × nat → nat^S` in `RS₁⁻` (Figure `f:RSmi:ex`). -/
theorem hasTypeRS1_eTimes' (Γ : Ctx RTy) :
    HasTypeRS1 Γ eTimes'
      (.arrow (.prod (.normMu polyNat) (.normMu polyNat)) (.safeMu polyNat)) := by
  have hdom : (RTy.prod (.normMu polyNat) (.normMu polyNat)).isInhabited = true :=
    isInhabited_rtyProd isInhabited_normNat isInhabited_normNat
  have hstep_eq : polyNat.applyRTy (RTy.normMu polyNat).toSafe =
      .sum .normUnit (.safeMu polyNat) := rfl
  have hstep_dom : (RTy.sum .normUnit (.safeMu polyNat)).isInhabited = true :=
    isInhabited_rtySum isInhabited_normUnit isInhabited_safeNat
  refine .lam hdom ?_
  have hstep : HasTypeRS1 (Γ.extend 0 (.prod (.normMu polyNat) (.normMu polyNat)))
      (.lam 1 (.case (.var 1) 2 eZeroS 3 (.app ePlus' (.pair (.var 3) (.proj true (.var 0))))))
      (.arrow (polyNat.applyRTy (RTy.normMu polyNat).toSafe) (RTy.normMu polyNat).toSafe) := by
    rw [hstep_eq]
    refine .lam hstep_dom ?_
    refine .case (Or.inr rfl)
      (.var (by simp) hstep_dom)
      (hasTypeRS1_eZeroS _)
      (.app (hasTypeRS1_ePlus' _)
        (.pair (.var (by simp) isInhabited_safeNat) (.proj (b := true) (.var (by simp) hdom))))
  exact .fold isInhabited_tyNat hstep (.proj (b := false) (.var (by simp) hdom))

/-- Typing of `eTimes : nat × nat → nat` in `RS₁⁻` (Figure `f:RSmi:ex`). -/
theorem hasTypeRS1_eTimes (Γ : Ctx RTy) :
    HasTypeRS1 Γ eTimes (.arrow (.prod (.normMu polyNat) (.normMu polyNat)) (.normMu polyNat)) := by
  have hdom : (RTy.prod (.normMu polyNat) (.normMu polyNat)).isInhabited = true :=
    isInhabited_rtyProd isInhabited_normNat isInhabited_normNat
  refine .lam hdom (.toNorm (γ := .safeMu polyNat) ?_
    (.app (hasTypeRS1_eTimes' _) (.var (by simp) hdom)))
  intro x hx
  have hx0 : x = 0 := by
    have h : x ∈ ({0} : Finset ℕ) := by
      simpa [eTimes', ePlus', eZeroS, eSuccS, Expr.fv] using hx
    exact Finset.mem_singleton.mp h
  subst hx0
  exact ⟨.prod (.normMu polyNat) (.normMu polyNat), by simp, rfl⟩

/-! ### Constructor Equations and Semantic API -/

/-- `PrimOp.domTy` on `.cs P`. -/
@[simp] theorem PrimOp.domTy_cs (P : PolyF) : (PrimOp.cs P).domTy = .mu P := rfl
/-- `PrimOp.domTy` on `.exp`. -/
@[simp] theorem PrimOp.domTy_exp : PrimOp.exp.domTy = tyNat := rfl
/-- `PrimOp.evalTree` on `.cs P`. -/
@[simp] theorem PrimOp.evalTree_cs (P : PolyF) (t : ValTree) :
    (PrimOp.cs P).evalTree t = ValTree.ofNat t.compressedSize := rfl
/-- `PrimOp.evalTree` on `.exp`. -/
@[simp] theorem PrimOp.evalTree_exp (t : ValTree) :
    PrimOp.exp.evalTree t = ValTree.ofNat (2 ^ t.toNat.getD 0) := rfl

/-- `Expr.fv` on `.var`. -/
@[simp] theorem Expr.fv_var (x : ℕ) : (Expr.var x).fv = {x} := rfl
/-- `Expr.fv` on `.lam`. -/
@[simp] theorem Expr.fv_lam (x : ℕ) (body : Expr) : (Expr.lam x body).fv = body.fv.erase x := rfl
/-- `Expr.fv` on `.app`. -/
@[simp] theorem Expr.fv_app (e₀ e₁ : Expr) : (Expr.app e₀ e₁).fv = e₀.fv ∪ e₁.fv := rfl
/-- `Expr.fv` on `.unit`. -/
@[simp] theorem Expr.fv_unit : Expr.unit.fv = ∅ := rfl
/-- `Expr.fv` on `.pair`. -/
@[simp] theorem Expr.fv_pair (e₁ e₂ : Expr) : (Expr.pair e₁ e₂).fv = e₁.fv ∪ e₂.fv := rfl
/-- `Expr.fv` on `.proj`. -/
@[simp] theorem Expr.fv_proj (b : Bool) (e : Expr) : (Expr.proj b e).fv = e.fv := rfl
/-- `Expr.fv` on `.inj`. -/
@[simp] theorem Expr.fv_inj (b : Bool) (t₁ t₂ : NormTy) (e : Expr) :
    (Expr.inj b t₁ t₂ e).fv = e.fv := rfl
/-- `Expr.fv` on `.case`. -/
@[simp] theorem Expr.fv_case (e₀ : Expr) (x₁ : ℕ) (e₁ : Expr) (x₂ : ℕ) (e₂ : Expr) :
    (Expr.case e₀ x₁ e₁ x₂ e₂).fv = e₀.fv ∪ e₁.fv.erase x₁ ∪ e₂.fv.erase x₂ := rfl
/-- `Expr.fv` on `.constr`. -/
@[simp] theorem Expr.fv_constr (P : PolyF) (e : Expr) : (Expr.constr P e).fv = e.fv := rfl
/-- `Expr.fv` on `.destr`. -/
@[simp] theorem Expr.fv_destr (P : PolyF) (e : Expr) : (Expr.destr P e).fv = e.fv := rfl
/-- `Expr.fv` on `.fold`. -/
@[simp] theorem Expr.fv_fold (P : PolyF) (γ : NormTy) (e₀ e₁ : Expr) :
    (Expr.fold P γ e₀ e₁).fv = e₀.fv ∪ e₁.fv := rfl
/-- `Expr.fv` on `.constrS`. -/
@[simp] theorem Expr.fv_constrS (P : PolyF) (e : Expr) : (Expr.constrS P e).fv = e.fv := rfl
/-- `Expr.fv` on `.destrS`. -/
@[simp] theorem Expr.fv_destrS (P : PolyF) (e : Expr) : (Expr.destrS P e).fv = e.fv := rfl
/-- `Expr.fv` on `.toSafe`. -/
@[simp] theorem Expr.fv_toSafe (e : Expr) : (Expr.toSafe e).fv = e.fv := rfl
/-- `Expr.fv` on `.toNorm`. -/
@[simp] theorem Expr.fv_toNorm (e : Expr) : (Expr.toNorm e).fv = e.fv := rfl
/-- `Expr.fv` on `.prim`. -/
@[simp] theorem Expr.fv_prim (op : PrimOp) (e : Expr) : (Expr.prim op e).fv = e.fv := rfl

/-- `Expr.allFoldsSequential` on `.var`. -/
@[simp] theorem Expr.allFoldsSequential_var (x : ℕ) :
    (Expr.var x).allFoldsSequential = true := rfl
/-- `Expr.allFoldsSequential` on `.lam`. -/
@[simp] theorem Expr.allFoldsSequential_lam (x : ℕ) (body : Expr) :
    (Expr.lam x body).allFoldsSequential = body.allFoldsSequential := rfl
/-- `Expr.allFoldsSequential` on `.app`. -/
@[simp] theorem Expr.allFoldsSequential_app (e₀ e₁ : Expr) :
    (Expr.app e₀ e₁).allFoldsSequential = (e₀.allFoldsSequential && e₁.allFoldsSequential) := rfl
/-- `Expr.allFoldsSequential` on `.unit`. -/
@[simp] theorem Expr.allFoldsSequential_unit : Expr.unit.allFoldsSequential = true := rfl
/-- `Expr.allFoldsSequential` on `.pair`. -/
@[simp] theorem Expr.allFoldsSequential_pair (e₁ e₂ : Expr) :
    (Expr.pair e₁ e₂).allFoldsSequential = (e₁.allFoldsSequential && e₂.allFoldsSequential) := rfl
/-- `Expr.allFoldsSequential` on `.proj`. -/
@[simp] theorem Expr.allFoldsSequential_proj (b : Bool) (e : Expr) :
    (Expr.proj b e).allFoldsSequential = e.allFoldsSequential := rfl
/-- `Expr.allFoldsSequential` on `.inj`. -/
@[simp] theorem Expr.allFoldsSequential_inj (b : Bool) (t₁ t₂ : NormTy) (e : Expr) :
    (Expr.inj b t₁ t₂ e).allFoldsSequential = e.allFoldsSequential := rfl
/-- `Expr.allFoldsSequential` on `.case`. -/
@[simp] theorem Expr.allFoldsSequential_case (e₀ : Expr) (x₁ : ℕ) (e₁ : Expr) (x₂ : ℕ)
    (e₂ : Expr) :
    (Expr.case e₀ x₁ e₁ x₂ e₂).allFoldsSequential =
      (e₀.allFoldsSequential && e₁.allFoldsSequential && e₂.allFoldsSequential) := rfl
/-- `Expr.allFoldsSequential` on `.constr`. -/
@[simp] theorem Expr.allFoldsSequential_constr (P : PolyF) (e : Expr) :
    (Expr.constr P e).allFoldsSequential = e.allFoldsSequential := rfl
/-- `Expr.allFoldsSequential` on `.destr`. -/
@[simp] theorem Expr.allFoldsSequential_destr (P : PolyF) (e : Expr) :
    (Expr.destr P e).allFoldsSequential = e.allFoldsSequential := rfl
/-- `Expr.allFoldsSequential` on `.fold`. -/
@[simp] theorem Expr.allFoldsSequential_fold (P : PolyF) (γ : NormTy) (e₀ e₁ : Expr) :
    (Expr.fold P γ e₀ e₁).allFoldsSequential =
      (decide (P.degree ≤ 1) && e₀.allFoldsSequential && e₁.allFoldsSequential) := rfl
/-- `Expr.allFoldsSequential` on `.constrS`. -/
@[simp] theorem Expr.allFoldsSequential_constrS (P : PolyF) (e : Expr) :
    (Expr.constrS P e).allFoldsSequential = e.allFoldsSequential := rfl
/-- `Expr.allFoldsSequential` on `.destrS`. -/
@[simp] theorem Expr.allFoldsSequential_destrS (P : PolyF) (e : Expr) :
    (Expr.destrS P e).allFoldsSequential = e.allFoldsSequential := rfl
/-- `Expr.allFoldsSequential` on `.toSafe`. -/
@[simp] theorem Expr.allFoldsSequential_toSafe (e : Expr) :
    (Expr.toSafe e).allFoldsSequential = e.allFoldsSequential := rfl
/-- `Expr.allFoldsSequential` on `.toNorm`. -/
@[simp] theorem Expr.allFoldsSequential_toNorm (e : Expr) :
    (Expr.toNorm e).allFoldsSequential = e.allFoldsSequential := rfl
/-- `Expr.allFoldsSequential` on `.prim`. -/
@[simp] theorem Expr.allFoldsSequential_prim (op : PrimOp) (e : Expr) :
    (Expr.prim op e).allFoldsSequential = e.allFoldsSequential := rfl

/-- `Expr.eraseRS1` on `.var`. -/
@[simp] theorem Expr.eraseRS1_var (x : ℕ) : (Expr.var x).eraseRS1 = .var x := rfl
/-- `Expr.eraseRS1` on `.lam`. -/
@[simp] theorem Expr.eraseRS1_lam (x : ℕ) (body : Expr) :
    (Expr.lam x body).eraseRS1 = .lam x body.eraseRS1 := rfl
/-- `Expr.eraseRS1` on `.app`. -/
@[simp] theorem Expr.eraseRS1_app (e₀ e₁ : Expr) :
    (Expr.app e₀ e₁).eraseRS1 = .app e₀.eraseRS1 e₁.eraseRS1 := rfl
/-- `Expr.eraseRS1` on `.unit`. -/
@[simp] theorem Expr.eraseRS1_unit : Expr.unit.eraseRS1 = .unit := rfl
/-- `Expr.eraseRS1` on `.pair`. -/
@[simp] theorem Expr.eraseRS1_pair (e₁ e₂ : Expr) :
    (Expr.pair e₁ e₂).eraseRS1 = .pair e₁.eraseRS1 e₂.eraseRS1 := rfl
/-- `Expr.eraseRS1` on `.proj`. -/
@[simp] theorem Expr.eraseRS1_proj (b : Bool) (e : Expr) :
    (Expr.proj b e).eraseRS1 = .proj b e.eraseRS1 := rfl
/-- `Expr.eraseRS1` on `.inj`. -/
@[simp] theorem Expr.eraseRS1_inj (b : Bool) (t₁ t₂ : NormTy) (e : Expr) :
    (Expr.inj b t₁ t₂ e).eraseRS1 = .inj b t₁ t₂ e.eraseRS1 := rfl
/-- `Expr.eraseRS1` on `.case`. -/
@[simp] theorem Expr.eraseRS1_case (e₀ : Expr) (x₁ : ℕ) (e₁ : Expr) (x₂ : ℕ) (e₂ : Expr) :
    (Expr.case e₀ x₁ e₁ x₂ e₂).eraseRS1 =
      .case e₀.eraseRS1 x₁ e₁.eraseRS1 x₂ e₂.eraseRS1 := rfl
/-- `Expr.eraseRS1` on `.constr`. -/
@[simp] theorem Expr.eraseRS1_constr (P : PolyF) (e : Expr) :
    (Expr.constr P e).eraseRS1 = .constr P e.eraseRS1 := rfl
/-- `Expr.eraseRS1` on `.destr`. -/
@[simp] theorem Expr.eraseRS1_destr (P : PolyF) (e : Expr) :
    (Expr.destr P e).eraseRS1 = .destr P e.eraseRS1 := rfl
/-- `Expr.eraseRS1` on `.fold`. -/
@[simp] theorem Expr.eraseRS1_fold (P : PolyF) (γ : NormTy) (e₀ e₁ : Expr) :
    (Expr.fold P γ e₀ e₁).eraseRS1 = .fold P γ e₀.eraseRS1 e₁.eraseRS1 := rfl
/-- `Expr.eraseRS1` on `.constrS`. -/
@[simp] theorem Expr.eraseRS1_constrS (P : PolyF) (e : Expr) :
    (Expr.constrS P e).eraseRS1 = .constr P e.eraseRS1 := rfl
/-- `Expr.eraseRS1` on `.destrS`. -/
@[simp] theorem Expr.eraseRS1_destrS (P : PolyF) (e : Expr) :
    (Expr.destrS P e).eraseRS1 = .destr P e.eraseRS1 := rfl
/-- `Expr.eraseRS1` on `.toSafe`. -/
@[simp] theorem Expr.eraseRS1_toSafe (e : Expr) : (Expr.toSafe e).eraseRS1 = e.eraseRS1 := rfl
/-- `Expr.eraseRS1` on `.toNorm`. -/
@[simp] theorem Expr.eraseRS1_toNorm (e : Expr) : (Expr.toNorm e).eraseRS1 = e.eraseRS1 := rfl
/-- `Expr.eraseRS1` on `.prim`. -/
@[simp] theorem Expr.eraseRS1_prim (op : PrimOp) (e : Expr) :
    (Expr.prim op e).eraseRS1 = .prim op e.eraseRS1 := rfl

/-- `Ctx.lookup` on the empty context. -/
@[simp] theorem Ctx.lookup_nil {α : Type} (x : ℕ) : Ctx.lookup ([] : Ctx α) x = none := rfl
/-- `Ctx.lookup` on a cons context. -/
@[simp] theorem Ctx.lookup_cons {α : Type} (y : ℕ) (t : α) (rest : Ctx α) (x : ℕ) :
    Ctx.lookup ((y, t) :: rest) x = if x = y then some t else Ctx.lookup rest x := rfl
/-- `Ctx.lookup` after `Ctx.extend`. -/
theorem Ctx.lookup_extend {α : Type} (Γ : Ctx α) (x y : ℕ) (t : α) :
    (Γ.extend x t).lookup y = if y = x then some t else Γ.lookup y := rfl
/-- `Ctx.toNorm` on empty context. -/
@[simp] theorem Ctx.toNorm_nil : Ctx.toNorm [] = [] := rfl
/-- `Ctx.toNorm` on cons context. -/
@[simp] theorem Ctx.toNorm_cons (x : ℕ) (t : RTy) (rest : Ctx RTy) :
    Ctx.toNorm ((x, t) :: rest) = (x, t.toNorm) :: rest.toNorm := rfl
/-- `Ctx.toNorm` commutes with `Ctx.extend`. -/
@[simp] theorem Ctx.toNorm_extend (Γ : Ctx RTy) (x : ℕ) (t : RTy) :
    (Γ.extend x t).toNorm = Γ.toNorm.extend x t.toNorm := rfl

/-- `Expr.varBound` on `.var`. -/
@[simp] theorem Expr.varBound_var (x : ℕ) : (Expr.var x).varBound = x + 1 := rfl
/-- `Expr.varBound` on `.lam`. -/
@[simp] theorem Expr.varBound_lam (x : ℕ) (body : Expr) :
    (Expr.lam x body).varBound = max (x + 1) body.varBound := rfl
/-- `Expr.varBound` on `.app`. -/
@[simp] theorem Expr.varBound_app (e₀ e₁ : Expr) :
    (Expr.app e₀ e₁).varBound = max e₀.varBound e₁.varBound := rfl
/-- `Expr.varBound` on `.unit`. -/
@[simp] theorem Expr.varBound_unit : Expr.unit.varBound = 0 := rfl
/-- `Expr.varBound` on `.pair`. -/
@[simp] theorem Expr.varBound_pair (e₁ e₂ : Expr) :
    (Expr.pair e₁ e₂).varBound = max e₁.varBound e₂.varBound := rfl
/-- `Expr.varBound` on `.proj`. -/
@[simp] theorem Expr.varBound_proj (b : Bool) (e : Expr) : (Expr.proj b e).varBound = e.varBound :=
  rfl
/-- `Expr.varBound` on `.inj`. -/
@[simp] theorem Expr.varBound_inj (b : Bool) (t₁ t₂ : NormTy) (e : Expr) :
    (Expr.inj b t₁ t₂ e).varBound = e.varBound := rfl
/-- `Expr.varBound` on `.case`. -/
@[simp] theorem Expr.varBound_case (e₀ : Expr) (x₁ : ℕ) (e₁ : Expr) (x₂ : ℕ) (e₂ : Expr) :
    (Expr.case e₀ x₁ e₁ x₂ e₂).varBound =
      max e₀.varBound (max (max (x₁ + 1) e₁.varBound) (max (x₂ + 1) e₂.varBound)) := rfl
/-- `Expr.varBound` on `.constr`. -/
@[simp] theorem Expr.varBound_constr (P : PolyF) (e : Expr) :
    (Expr.constr P e).varBound = e.varBound := rfl
/-- `Expr.varBound` on `.destr`. -/
@[simp] theorem Expr.varBound_destr (P : PolyF) (e : Expr) :
    (Expr.destr P e).varBound = e.varBound := rfl
/-- `Expr.varBound` on `.fold`. -/
@[simp] theorem Expr.varBound_fold (P : PolyF) (γ : NormTy) (e₀ e₁ : Expr) :
    (Expr.fold P γ e₀ e₁).varBound = max e₀.varBound e₁.varBound := rfl
/-- `Expr.varBound` on `.constrS`. -/
@[simp] theorem Expr.varBound_constrS (P : PolyF) (e : Expr) :
    (Expr.constrS P e).varBound = e.varBound := rfl
/-- `Expr.varBound` on `.destrS`. -/
@[simp] theorem Expr.varBound_destrS (P : PolyF) (e : Expr) :
    (Expr.destrS P e).varBound = e.varBound := rfl
/-- `Expr.varBound` on `.toSafe`. -/
@[simp] theorem Expr.varBound_toSafe (e : Expr) : (Expr.toSafe e).varBound = e.varBound := rfl
/-- `Expr.varBound` on `.toNorm`. -/
@[simp] theorem Expr.varBound_toNorm (e : Expr) : (Expr.toNorm e).varBound = e.varBound := rfl
/-- `Expr.varBound` on `.prim`. -/
@[simp] theorem Expr.varBound_prim (op : PrimOp) (e : Expr) :
    (Expr.prim op e).varBound = e.varBound := rfl

/-- `eZeroS` is closed. -/
@[simp] theorem fv_eZeroS : eZeroS.fv = ∅ := rfl
/-- Free variables of `eSuccS e`. -/
@[simp] theorem fv_eSuccS (e : Expr) : (eSuccS e).fv = e.fv := rfl
/-- `eZeroS` has sequential folds after erasure. -/
@[simp] theorem seq_eZeroS : eZeroS.eraseRS1.allFoldsSequential = true := rfl
/-- Sequentiality of `(eSuccS e).eraseRS1`. -/
@[simp] theorem seq_eSuccS_eq (e : Expr) :
    (eSuccS e).eraseRS1.allFoldsSequential = e.eraseRS1.allFoldsSequential := rfl
/-- `ePlus'` is closed. -/
@[simp] theorem fv_ePlus' : ePlus'.fv = ∅ := rfl
/-- `ePlus` is closed. -/
@[simp] theorem fv_ePlus : ePlus.fv = ∅ := rfl
/-- `eTimes'` is closed. -/
@[simp] theorem fv_eTimes' : eTimes'.fv = ∅ := rfl
/-- `eTimes` is closed. -/
@[simp] theorem fv_eTimes : eTimes.fv = ∅ := rfl
/-- `ePlus'` has sequential folds after erasure. -/
@[simp] theorem seq_ePlus' : ePlus'.eraseRS1.allFoldsSequential = true := rfl
/-- `ePlus` has sequential folds after erasure. -/
@[simp] theorem seq_ePlus : ePlus.eraseRS1.allFoldsSequential = true := rfl
/-- `eTimes'` has sequential folds after erasure. -/
@[simp] theorem seq_eTimes' : eTimes'.eraseRS1.allFoldsSequential = true := rfl
/-- `eTimes` has sequential folds after erasure. -/
@[simp] theorem seq_eTimes : eTimes.eraseRS1.allFoldsSequential = true := rfl
/-- Semantic equation for `eZeroS`. -/
theorem eZeroS_eq : eZeroS = .constrS polyNat (.inj true .unit tyNat (.toSafe .unit)) := rfl
/-- Semantic equation for `eSuccS`. -/
theorem eSuccS_eq (e : Expr) : eSuccS e = .constrS polyNat (.inj false .unit tyNat e) := rfl
/-- `liftPTyped` on `.id`. -/
@[simp] theorem liftPTyped_id (Q : PolyF) (γ : NormTy) (step : Expr) (base : ℕ) :
    liftPTyped .id Q γ step base = .lam base (.fold Q γ step (.var base)) := rfl
/-- `liftPTyped` on `.const A`. -/
@[simp] theorem liftPTyped_const (A : NormTy) (Q : PolyF) (γ : NormTy) (step : Expr) (base : ℕ) :
    liftPTyped (.const A) Q γ step base = .lam base (.var base) := rfl
/-- `liftPTyped` on `.prod P₁ P₂`. -/
@[simp] theorem liftPTyped_prod (P₁ P₂ Q : PolyF) (γ : NormTy) (step : Expr) (base : ℕ) :
    liftPTyped (.prod P₁ P₂) Q γ step base =
      .lam base (.pair (.app (liftPTyped P₁ Q γ step (base + 1)) (.proj true (.var base)))
        (.app (liftPTyped P₂ Q γ step (base + 1 + P₁.binderSpan)) (.proj false (.var base)))) := rfl
/-- `liftPTyped` on `.sum P₁ P₂`. -/
@[simp] theorem liftPTyped_sum (P₁ P₂ Q : PolyF) (γ : NormTy) (step : Expr) (base : ℕ) :
    liftPTyped (.sum P₁ P₂) Q γ step base =
      .lam base (.case (.var base)
        (base + 1) (.inj true (P₁.applyNorm γ) (P₂.applyNorm γ)
          (.app (liftPTyped P₁ Q γ step (base + 3)) (.var (base + 1))))
        (base + 2) (.inj false (P₁.applyNorm γ) (P₂.applyNorm γ)
          (.app (liftPTyped P₂ Q γ step (base + 3 + P₁.binderSpan)) (.var (base + 2))))) := rfl

end Papers.arxiv_2205_10348
