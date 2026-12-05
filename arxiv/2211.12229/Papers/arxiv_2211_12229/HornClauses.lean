module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hossein Hojjat, Philipp Rümmer, "OptiRica: Towards an Efficient Optimizing Horn Solver",
arXiv:2211.12229 (EPTCS 373, 2022, pp. 35-43, DOI 10.4204/EPTCS.373.4),
https://arxiv.org/abs/2211.12229. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2211_12229.OptLattice

/-!
# Constrained Horn Clauses, Parameterized Clauses, and MaxCHC / MUS Optimization Lattices

Formalization of Section 3 of Hossein Hojjat and Philipp Rümmer,
*OptiRica: Towards an Efficient Optimizing Horn Solver* (`arXiv:2211.12229`, EPTCS 373, 2022,
pp. 35–43):

- **Constrained Horn Clauses (CHCs)** over a background domain `U`, relation signature
  `arity : Sym → ℕ`, and variable-assignment type `Env`:
  - `RelAtom Sym arity Env U`: a relational atom `R(t₁, ..., tₙ)` where `tᵢ : Env → U`.
  - `HornClause Sym arity Env U`: a constrained Horn clause `head ← body ∧ constraint`, where
    `head : Option (RelAtom Sym arity Env U)` (`none` represents the `false` / query head),
    `body : List (RelAtom Sym arity Env U)`, and `constraint : Env → Prop`.
  - `HornClause.Satisfies` and `IsSatisfiable`: semantic satisfaction by an interpretation
    `I : ∀ r : Sym, (Fin (arity r) → U) → Prop`.
- **Existence of least models (Knaster–Tarski)** (Section 1, line 62):
  Every set of definite (head-present) Horn clauses has a unique least model `leastModel` obtained
  as the least fixed point of the immediate consequence operator `consequenceOp`; a general CHC set
  (definite clauses plus query clauses with head `false`) is satisfiable if and only if its
  definite part's least model satisfies all query clauses (`isSatisfiable_iff_leastModel_queries`).
- **MaxCHC and MUS optimization lattices** (Section 3.1, lines 233–240):
  - Satisfiability of clause sets is downward closed (`isLowerSet_isSatisfiable`), yielding the
    MaxCHC optimization lattice `maxCHCLattice`.
  - Unsatisfiability of clause sets is upward closed (`isUpperSet_isUnsatisfiable`), yielding the
    dual/inverted powerset MUS optimization lattice `musLattice`, whose maximal feasible elements
    are precisely minimally unsatisfiable subsets (`isMaximalFeasible_musLattice_iff`).
- **Parameterized Horn Clauses** (Section 3.1, Definition 3, lines 242–244):
  - `ParamHornClause Sym Par arity parArity Env U`: a constrained Horn clause over relation
    symbols `R_sym` and body parameter symbols `R_par`, together with parameter substitution
    `ParamSubst Par parArity U` (mapping each `n`-ary parameter to a constraint over `n`
    arguments `(Fin (parArity p) → U) → Prop`) and clause instantiation
    `ParamHornClause.instantiate`.
- **Downward-closedness theorem for monotonic parameter substitutions** (Section 3.1,
  lines 253–267):
  - When parameters appear only in clause bodies and the labeling `m : L → ParamSubst` is
    pointwise monotone (`l₁ ≤ l₂ → m l₁ p v → m l₂ p v`), satisfiability of the instantiated clause
    set `HC[m l]` is downward closed (`isLowerSet_paramSat`), yielding `clauseSatLattice`
    (`ClauseSatLattice` in Section 3.2) and matching the direct `filter` semantics of line 332.
  - Dually, when `m` is antitone (e.g., on an inverted lattice), unsatisfiability is downward
    closed (`isLowerSet_paramUnsat`), yielding `clauseUnsatLattice` (`ClauseUnsatLattice` in
    Section 3.2).

## Main declarations

- `Papers.arxiv_2211_12229.CHC.RelAtom`, `Papers.arxiv_2211_12229.CHC.HornClause`,
  `Papers.arxiv_2211_12229.CHC.HornClause.Satisfies`,
  `Papers.arxiv_2211_12229.CHC.IsSatisfiable`
- `Papers.arxiv_2211_12229.CHC.consequenceOp`, `Papers.arxiv_2211_12229.CHC.leastModel`,
  `Papers.arxiv_2211_12229.CHC.isSatisfiable_iff_leastModel_queries`
- `Papers.arxiv_2211_12229.CHC.isLowerSet_isSatisfiable`,
  `Papers.arxiv_2211_12229.CHC.maxCHCLattice`,
  `Papers.arxiv_2211_12229.CHC.isUpperSet_isUnsatisfiable`,
  `Papers.arxiv_2211_12229.CHC.musLattice`,
  `Papers.arxiv_2211_12229.CHC.isMaximalFeasible_musLattice_iff`
- `Papers.arxiv_2211_12229.CHC.ParamSubst`, `Papers.arxiv_2211_12229.CHC.ParamHornClause`,
  `Papers.arxiv_2211_12229.CHC.ParamHornClause.instantiate`,
  `Papers.arxiv_2211_12229.CHC.instantiateSet`
- `Papers.arxiv_2211_12229.CHC.isLowerSet_paramSat`,
  `Papers.arxiv_2211_12229.CHC.clauseSatLattice`,
  `Papers.arxiv_2211_12229.CHC.clauseSatLattice_def`,
  `Papers.arxiv_2211_12229.CHC.clauseSatLattice_feasible`,
  `Papers.arxiv_2211_12229.CHC.isLowerSet_paramUnsat`,
  `Papers.arxiv_2211_12229.CHC.clauseUnsatLattice`,
  `Papers.arxiv_2211_12229.CHC.clauseUnsatLattice_def`,
  `Papers.arxiv_2211_12229.CHC.clauseUnsatLattice_feasible`,
  `Papers.arxiv_2211_12229.CHC.flagSubst`

## Source correspondence

- `main.tex` (arXiv:2211.12229 / EPTCS 373):
  - Section 1 (line 62, least models of Horn clauses): `consequenceOp`, `leastModel`,
    `isSatisfiable_iff_leastModel_queries`.
  - Section 3.1 (lines 233–240, MaxCHC & MUSes): `maxCHCLattice`, `musLattice`,
    `isMaximalFeasible_musLattice_iff`.
  - Section 3.1, Definition 3 (lines 242–244, Parameterized Clause Set):
    `ParamSubst`, `ParamHornClause`, `ParamHornClause.instantiate`, `instantiateSet`.
  - Section 3.1 (lines 253–267) & Section 3.2 (lines 322–346):
    `isLowerSet_paramSat`, `clauseSatLattice`, `clauseSatLattice_def`,
    `clauseSatLattice_feasible`, `isLowerSet_paramUnsat`, `clauseUnsatLattice`,
    `clauseUnsatLattice_def`, `clauseUnsatLattice_feasible`, `flagSubst`.

## Formalization Notes

None. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2211_12229.CHC

/-! ### Constrained Horn Clauses and least-model semantics -/

/-- An interpretation of relation symbols `Sym` of arities `arity : Sym → ℕ` over domain `U`. -/
abbrev Interp (Sym : Type*) (arity : Sym → ℕ) (U : Type*) : Type _ :=
  ∀ r : Sym, (Fin (arity r) → U) → Prop

/-- A relational atom `rel(args₁, …, argsₙ)` whose arguments are terms evaluated in `Env`. -/
structure RelAtom (Sym : Type*) (arity : Sym → ℕ) (Env U : Type*) where
  /-- The relation symbol. -/
  rel : Sym
  /-- Argument terms evaluated in a variable assignment `Env`. -/
  args : Env → Fin (arity rel) → U

namespace RelAtom

variable {Sym : Type*} {arity : Sym → ℕ} {Env U : Type*}

/-- Extensionality for relational atoms sharing the same relation symbol and argument terms. -/
@[ext]
theorem ext {a b : RelAtom Sym arity Env U} (hrel : a.rel = b.rel)
    (hargs : HEq a.args b.args) : a = b := by
  cases a; cases b; cases hrel; cases hargs; rfl

/-- Evaluate a relational atom under an interpretation `I` and variable assignment `ρ`. -/
def eval (a : RelAtom Sym arity Env U) (I : Interp Sym arity U) (ρ : Env) : Prop :=
  I a.rel (a.args ρ)

/-- Definitional equality for `RelAtom.eval`. -/
theorem eval_def (a : RelAtom Sym arity Env U) (I : Interp Sym arity U) (ρ : Env) :
    a.eval I ρ = I a.rel (a.args ρ) := rfl

@[simp, grind =]
lemma eval_iff (a : RelAtom Sym arity Env U) (I : Interp Sym arity U) (ρ : Env) :
    a.eval I ρ ↔ I a.rel (a.args ρ) := Iff.rfl

/-- Atom evaluation is monotone in the interpretation `I`. -/
theorem eval_mono (a : RelAtom Sym arity Env U) {I J : Interp Sym arity U}
    (hIJ : I ≤ J) {ρ : Env} (h : a.eval I ρ) : a.eval J ρ :=
  hIJ a.rel (a.args ρ) h

end RelAtom

/-- A Constrained Horn Clause `head ← (⋀ body) ∧ constraint`.
When `head = none`, the clause is a query (goal) clause `false ← (⋀ body) ∧ constraint`;
when `head = some h`, the clause is a definite clause `h ← (⋀ body) ∧ constraint`. -/
@[ext]
structure HornClause (Sym : Type*) (arity : Sym → ℕ) (Env U : Type*) where
  /-- Optional head atom (`none` denotes `false`). -/
  head : Option (RelAtom Sym arity Env U)
  /-- List of body relational atoms. -/
  body : List (RelAtom Sym arity Env U)
  /-- Side constraint over the background theory in environment `Env`. -/
  constraint : Env → Prop

namespace HornClause

variable {Sym : Type*} {arity : Sym → ℕ} {Env U : Type*}

/-- An interpretation `I` satisfies a constrained Horn clause `c` if for every variable assignment
`ρ`, whenever all body atoms and the side constraint hold, the head holds (`False` when
`head = none`). -/
def Satisfies (I : Interp Sym arity U) (c : HornClause Sym arity Env U) : Prop :=
  ∀ ρ : Env, (∀ a ∈ c.body, a.eval I ρ) → c.constraint ρ →
    match c.head with
    | none => False
    | some h => h.eval I ρ

/-- Definitional equality for `HornClause.Satisfies`. -/
theorem satisfies_def (I : Interp Sym arity U) (c : HornClause Sym arity Env U) :
    c.Satisfies I = (∀ ρ : Env, (∀ a ∈ c.body, a.eval I ρ) → c.constraint ρ →
      match c.head with
      | none => False
      | some h => h.eval I ρ) := rfl

/-- Satisfaction of a definite clause `some h ← body ∧ constraint`. -/
@[simp]
lemma satisfies_some_iff (I : Interp Sym arity U) (h : RelAtom Sym arity Env U)
    (body : List (RelAtom Sym arity Env U)) (constr : Env → Prop) :
    (HornClause.mk (some h) body constr).Satisfies I ↔
      ∀ ρ : Env, (∀ a ∈ body, a.eval I ρ) → constr ρ → h.eval I ρ := Iff.rfl

/-- Satisfaction of a query clause `false ← body ∧ constraint`. -/
@[simp]
lemma satisfies_none_iff (I : Interp Sym arity U)
    (body : List (RelAtom Sym arity Env U)) (constr : Env → Prop) :
    (HornClause.mk none body constr).Satisfies I ↔
      ∀ ρ : Env, (∀ a ∈ body, a.eval I ρ) → constr ρ → False := Iff.rfl

/-- Strengthening a clause's constraint (weakening the clause) preserves satisfaction. -/
theorem satisfies_of_imp_constraint {I : Interp Sym arity U}
    {c₁ c₂ : HornClause Sym arity Env U}
    (hhead : c₁.head = c₂.head) (hbody : c₁.body = c₂.body)
    (himp : ∀ ρ, c₁.constraint ρ → c₂.constraint ρ)
    (hsat : c₂.Satisfies I) : c₁.Satisfies I := by
  intro ρ hB hC
  have hB' : ∀ a ∈ c₂.body, a.eval I ρ := hbody ▸ hB
  have hres := hsat ρ hB' (himp ρ hC)
  rw [hhead]
  exact hres

end HornClause

section Semantics

variable {Sym : Type*} {arity : Sym → ℕ} {Env U : Type*}

/-- An interpretation `I` is a model of a set of constrained Horn clauses `S`. -/
def IsModel (I : Interp Sym arity U) (S : Set (HornClause Sym arity Env U)) : Prop :=
  ∀ c ∈ S, c.Satisfies I

/-- Definitional equality for `IsModel`. -/
theorem isModel_def (I : Interp Sym arity U) (S : Set (HornClause Sym arity Env U)) :
    IsModel I S = (∀ c ∈ S, c.Satisfies I) := rfl

@[simp, grind =]
lemma isModel_iff (I : Interp Sym arity U) (S : Set (HornClause Sym arity Env U)) :
    IsModel I S ↔ ∀ c ∈ S, c.Satisfies I := Iff.rfl

/-- A set of constrained Horn clauses `S` is satisfiable if it admits a model `I`. -/
def IsSatisfiable (S : Set (HornClause Sym arity Env U)) : Prop :=
  ∃ I : Interp Sym arity U, IsModel I S

/-- Definitional equality for `IsSatisfiable`. -/
theorem isSatisfiable_def (S : Set (HornClause Sym arity Env U)) :
    IsSatisfiable S = (∃ I : Interp Sym arity U, IsModel I S) := rfl

@[simp, grind =]
lemma isSatisfiable_iff (S : Set (HornClause Sym arity Env U)) :
    IsSatisfiable S ↔ ∃ I : Interp Sym arity U, IsModel I S := Iff.rfl

/-- Monotonicity of modelhood under subset inclusion: every model of `S₂` is a model of
`S₁ ⊆ S₂`. -/
theorem isModel_of_subset {I : Interp Sym arity U}
    {S₁ S₂ : Set (HornClause Sym arity Env U)} (hsub : S₁ ⊆ S₂) (h : IsModel I S₂) :
    IsModel I S₁ :=
  fun c hc ↦ h c (hsub hc)

/-- Satisfiability of clause sets is downward closed under inclusion. -/
theorem isSatisfiable_of_subset {S₁ S₂ : Set (HornClause Sym arity Env U)}
    (hsub : S₁ ⊆ S₂) (h : IsSatisfiable S₂) : IsSatisfiable S₁ :=
  let ⟨I, hI⟩ := h; ⟨I, isModel_of_subset hsub hI⟩

/-- The immediate consequence operator `T_S` associated with the definite clauses in `S`. -/
def consequenceOp (S : Set (HornClause Sym arity Env U)) :
    Interp Sym arity U →o Interp Sym arity U where
  toFun I r v :=
    ∃ c ∈ S, ∃ h : RelAtom Sym arity Env U, c.head = some h ∧
      ∃ (heq : h.rel = r) (ρ : Env),
        (∀ a ∈ c.body, a.eval I ρ) ∧ c.constraint ρ ∧ heq ▸ h.args ρ = v
  monotone' I J hIJ r v := by
    rintro ⟨c, hc, h, hhead, heq, ρ, hbody, hconstr, hargs⟩
    exact ⟨c, hc, h, hhead, heq, ρ, fun a ha ↦ a.eval_mono hIJ (hbody a ha), hconstr, hargs⟩

@[simp, grind =]
lemma consequenceOp_apply (S : Set (HornClause Sym arity Env U))
    (I : Interp Sym arity U) (r : Sym) (v : Fin (arity r) → U) :
    consequenceOp S I r v ↔
      ∃ c ∈ S, ∃ h : RelAtom Sym arity Env U, c.head = some h ∧
        ∃ (heq : h.rel = r) (ρ : Env),
          (∀ a ∈ c.body, a.eval I ρ) ∧ c.constraint ρ ∧ heq ▸ h.args ρ = v := Iff.rfl

/-- An interpretation `I` satisfies every definite clause in `S` if and only if `T_S(I) ≤ I`. -/
theorem consequenceOp_le_iff (S : Set (HornClause Sym arity Env U)) (I : Interp Sym arity U) :
    consequenceOp S I ≤ I ↔ ∀ c ∈ S, c.head.isSome → c.Satisfies I := by
  constructor
  · intro hle c hc hsome ρ hbody hconstr
    cases hhead : c.head with
    | none => simp [hhead] at hsome
    | some h =>
      exact hle h.rel (h.args ρ) ⟨c, hc, h, hhead, rfl, ρ, hbody, hconstr, rfl⟩
  · intro hsat r v
    rintro ⟨c, hc, h, hhead, rfl, ρ, hbody, hconstr, rfl⟩
    have hres := hsat c hc (by simp [hhead]) ρ hbody hconstr
    simpa [hhead] using hres

/-- The least model of the definite clauses in `S`, constructed via Knaster–Tarski's least
fixed-point theorem on the complete lattice `Interp Sym arity U`. -/
def leastModel (S : Set (HornClause Sym arity Env U)) : Interp Sym arity U :=
  OrderHom.lfp (consequenceOp S)

/-- `leastModel S` satisfies every definite clause in `S`. -/
theorem leastModel_satisfies_definite (S : Set (HornClause Sym arity Env U))
    {c : HornClause Sym arity Env U} (hc : c ∈ S) (hsome : c.head.isSome) :
    c.Satisfies (leastModel S) :=
  (consequenceOp_le_iff S (leastModel S)).mp (OrderHom.map_lfp (consequenceOp S)).le c hc hsome

/-- `leastModel S` is below every interpretation satisfying all definite clauses of `S`. -/
theorem leastModel_le_of_definite {S : Set (HornClause Sym arity Env U)}
    {I : Interp Sym arity U} (hI : ∀ c ∈ S, c.head.isSome → c.Satisfies I) :
    leastModel S ≤ I :=
  OrderHom.lfp_le (consequenceOp S) ((consequenceOp_le_iff S I).mpr hI)

/-- A set of constrained Horn clauses `S` is satisfiable if and only if the least model of its
definite clauses satisfies all its query (`head = none`) clauses. -/
theorem isSatisfiable_iff_leastModel_queries (S : Set (HornClause Sym arity Env U)) :
    IsSatisfiable S ↔ ∀ c ∈ S, c.head = none → c.Satisfies (leastModel S) := by
  constructor
  · rintro ⟨I, hI⟩ c hc hnone ρ hbody hconstr
    have hle : leastModel S ≤ I := leastModel_le_of_definite (fun d hd _ ↦ hI d hd)
    have hres := hI c hc ρ (fun a ha ↦ a.eval_mono hle (hbody a ha)) hconstr
    simp [hnone] at hres
  · intro hq
    refine ⟨leastModel S, fun c hc ↦ ?_⟩
    cases hhead : c.head with
    | none => exact hq c hc hhead
    | some h => exact leastModel_satisfies_definite S hc (by simp [hhead])

end Semantics

/-! ### MaxCHC and MUS optimization lattices -/

section MaxCHCAndMUS

variable {Sym : Type*} {arity : Sym → ℕ} {Env U : Type*}
variable {ι : Type*}

/-- Satisfiability of indexed subsets of a clause family `HC : ι → HornClause` is downward
closed on `Set ι`. -/
theorem isLowerSet_isSatisfiable (HC : ι → HornClause Sym arity Env U) :
    IsLowerSet {S : Set ι | IsSatisfiable (HC '' S)} := by
  intro S₁ S₂ hsub hsat
  exact isSatisfiable_of_subset (Set.image_mono hsub) hsat

/-- Unsatisfiability of indexed subsets of a clause family `HC : ι → HornClause` is upward
closed on `Set ι`. -/
theorem isUpperSet_isUnsatisfiable (HC : ι → HornClause Sym arity Env U) :
    IsUpperSet {S : Set ι | ¬ IsSatisfiable (HC '' S)} := by
  intro S₁ S₂ hsub hunsat hsat
  exact hunsat (isSatisfiable_of_subset (Set.image_mono hsub) hsat)

/-- The weighted MaxCHC optimization lattice over a finite clause family `HC : ι → HornClause`
with monotone objective `score : Set ι → D`. -/
noncomputable def maxCHCLattice [Fintype ι] {D : Type*} [LinearOrder D]
    (HC : ι → HornClause Sym arity Env U) (score : Set ι → D) (hscore : Monotone score) :
    OptLattice (Set ι) D :=
  (OptLattice.powerset (α := ι)).withScore score hscore
    |>.filter {S | IsSatisfiable (HC '' S)} (isLowerSet_isSatisfiable HC)

@[simp, grind =]
lemma mem_maxCHCLattice_feasible_iff [Fintype ι] {D : Type*} [LinearOrder D]
    (HC : ι → HornClause Sym arity Env U) (score : Set ι → D) (hscore : Monotone score)
    (S : Set ι) :
    S ∈ (maxCHCLattice HC score hscore).feasible ↔ IsSatisfiable (HC '' S) := by
  simp [maxCHCLattice]

/-- The MUS (minimally unsatisfiable subset) optimization lattice over a finite clause family
`HC : ι → HornClause`, built on the inverted powerset lattice `(Set ι)ᵒᵈ`. -/
noncomputable def musLattice [Fintype ι] (HC : ι → HornClause Sym arity Env U) :
    OptLattice (Set ι)ᵒᵈ ℕ :=
  (OptLattice.invertedPowerset (α := ι)).filter
    (OrderDual.ofDual ⁻¹' {S : Set ι | ¬ IsSatisfiable (HC '' S)})
    (fun _ _ hle hy ↦ isUpperSet_isUnsatisfiable HC hle hy)

@[simp, grind =]
lemma mem_musLattice_feasible_iff [Fintype ι] (HC : ι → HornClause Sym arity Env U)
    (S : (Set ι)ᵒᵈ) :
    S ∈ (musLattice HC).feasible ↔ ¬ IsSatisfiable (HC '' (OrderDual.ofDual S : Set ι)) := by
  simp [musLattice]

/-- Maximal feasible elements of `musLattice HC` are precisely the inclusion-minimal
unsatisfiable subsets (MUSes) of `HC`. -/
theorem isMaximalFeasible_musLattice_iff [Fintype ι] (HC : ι → HornClause Sym arity Env U)
    (S : Set ι) :
    (musLattice HC).IsMaximalFeasible (OrderDual.toDual S) ↔
      Minimal (fun T : Set ι ↦ ¬ IsSatisfiable (HC '' T)) S :=
  OptLattice.isMaximalFeasible_invertedPowerset_filter_iff
    {T : Set ι | ¬ IsSatisfiable (HC '' T)}
    (isUpperSet_isUnsatisfiable HC) S

end MaxCHCAndMUS

/-! ### Parameterized Horn Clauses and ClauseSat / ClauseUnsat lattices -/

section Parameterized

variable {Sym Par : Type*} {arity : Sym → ℕ} {parArity : Par → ℕ} {Env U : Type*}

/-- A parameter substitution mapping every `n`-ary parameter symbol `p ∈ Par` to a constraint over
`n` domain values `(Fin (parArity p) → U) → Prop`. -/
abbrev ParamSubst (Par : Type*) (parArity : Par → ℕ) (U : Type*) : Type _ :=
  ∀ p : Par, (Fin (parArity p) → U) → Prop

/-- A *parameterized constrained Horn clause* with relation symbols `Sym` and body parameter
symbols `Par` restricted to clause bodies. -/
@[ext]
structure ParamHornClause (Sym Par : Type*) (arity : Sym → ℕ) (parArity : Par → ℕ)
    (Env U : Type*) where
  /-- Optional head relational atom (`none` denotes `false`). -/
  head : Option (RelAtom Sym arity Env U)
  /-- List of body relational atoms over `Sym`. -/
  body : List (RelAtom Sym arity Env U)
  /-- List of body parameter atoms over `Par`. -/
  params : List (RelAtom Par parArity Env U)
  /-- Background constraint in environment `Env`. -/
  constraint : Env → Prop

namespace ParamHornClause

/-- Instantiate a parameterized Horn clause `c` under parameter substitution `m : ParamSubst`,
replacing every parameter atom `p(t₁, …, tₙ)` in `c.params` with the constraint
`m p (t₁, …, tₙ)` conjoined to `c.constraint`. -/
def instantiate (c : ParamHornClause Sym Par arity parArity Env U)
    (m : ParamSubst Par parArity U) : HornClause Sym arity Env U where
  head := c.head
  body := c.body
  constraint := fun ρ ↦ c.constraint ρ ∧ ∀ a ∈ c.params, a.eval m ρ

@[simp, grind =]
lemma instantiate_head (c : ParamHornClause Sym Par arity parArity Env U)
    (m : ParamSubst Par parArity U) : (c.instantiate m).head = c.head := rfl

@[simp, grind =]
lemma instantiate_body (c : ParamHornClause Sym Par arity parArity Env U)
    (m : ParamSubst Par parArity U) : (c.instantiate m).body = c.body := rfl

@[simp, grind =]
lemma instantiate_constraint (c : ParamHornClause Sym Par arity parArity Env U)
    (m : ParamSubst Par parArity U) (ρ : Env) :
    (c.instantiate m).constraint ρ ↔ c.constraint ρ ∧ ∀ a ∈ c.params, a.eval m ρ := Iff.rfl

/-- Weakening parameter substitutions (from `m₂` down to `m₁ ≤ m₂`) strengthens the clause body
antecedent and therefore preserves clause satisfaction. -/
theorem satisfies_instantiate_of_le (c : ParamHornClause Sym Par arity parArity Env U)
    {m₁ m₂ : ParamSubst Par parArity U} (hm : m₁ ≤ m₂) {I : Interp Sym arity U}
    (hsat : (c.instantiate m₂).Satisfies I) : (c.instantiate m₁).Satisfies I :=
  HornClause.satisfies_of_imp_constraint (c₁ := c.instantiate m₁) (c₂ := c.instantiate m₂) rfl rfl
    (fun _ ⟨hC, hP⟩ ↦ ⟨hC, fun a ha ↦ a.eval_mono hm (hP a ha)⟩) hsat

end ParamHornClause

/-- Instantiate a set of parameterized Horn clauses `HC` under parameter substitution `m`. -/
def instantiateSet (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (m : ParamSubst Par parArity U) : Set (HornClause Sym arity Env U) :=
  (fun c ↦ c.instantiate m) '' HC

/-- Definitional equality for `instantiateSet`. -/
theorem instantiateSet_def (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (m : ParamSubst Par parArity U) :
    instantiateSet HC m = (fun c ↦ c.instantiate m) '' HC := rfl

@[simp, grind =]
lemma mem_instantiateSet_iff {HC : Set (ParamHornClause Sym Par arity parArity Env U)}
    {m : ParamSubst Par parArity U} {d : HornClause Sym arity Env U} :
    d ∈ instantiateSet HC m ↔ ∃ c ∈ HC, c.instantiate m = d := Iff.rfl

/-- Pointwise monotonicity of parameter substitutions implies antitonicity of satisfiability:
if `m₁ ≤ m₂` and `HC[m₂]` is satisfiable, then `HC[m₁]` is satisfiable. -/
theorem isSatisfiable_instantiateSet_of_le
    {HC : Set (ParamHornClause Sym Par arity parArity Env U)}
    {m₁ m₂ : ParamSubst Par parArity U} (hm : m₁ ≤ m₂)
    (hsat : IsSatisfiable (instantiateSet HC m₂)) :
    IsSatisfiable (instantiateSet HC m₁) := by
  obtain ⟨I, hI⟩ := hsat
  refine ⟨I, fun d hd ↦ ?_⟩
  obtain ⟨c, hc, rfl⟩ := hd
  exact c.satisfies_instantiate_of_le hm (hI (c.instantiate m₂) ⟨c, hc, rfl⟩)

/-- Syntactic downward-closedness of satisfiability: for any monotone labeling
`m : L → ParamSubst` on a preorder `L` and any set `HC` of body-parameterized Horn clauses,
`{o ∈ L | IsSatisfiable (instantiateSet HC (m o))}` is a lower set. -/
theorem isLowerSet_paramSat {L : Type*} [Preorder L]
    (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (m : L → ParamSubst Par parArity U) (hm : Monotone m) :
    IsLowerSet {o : L | IsSatisfiable (instantiateSet HC (m o))} :=
  fun _ _ hle hsat ↦ isSatisfiable_instantiateSet_of_le (hm hle) hsat

/-- Syntactic downward-closedness of unsatisfiability: for any antitone labeling
`m : L → ParamSubst` on a preorder `L` and any set `HC` of body-parameterized Horn clauses,
`{o ∈ L | ¬ IsSatisfiable (instantiateSet HC (m o))}` is a lower set. -/
theorem isLowerSet_paramUnsat {L : Type*} [Preorder L]
    (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (m : L → ParamSubst Par parArity U) (hm : Antitone m) :
    IsLowerSet {o : L | ¬ IsSatisfiable (instantiateSet HC (m o))} :=
  fun _ _ hle hunsat hsat ↦ hunsat (isSatisfiable_instantiateSet_of_le (hm hle) hsat)

/-- Filters a labeled optimization lattice `O` whose labels are monotone parameter substitutions
by satisfiability of the instantiated clause set `HC[O.getLabel o]`. -/
def clauseSatLattice {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Monotone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U)) :
    LabeledOptLattice L D (ParamSubst Par parArity U) :=
  O.filter (fun m ↦ IsSatisfiable (instantiateSet HC m)) (isLowerSet_paramSat HC O.getLabel hm)

/-- Definitional equality showing `clauseSatLattice` equals direct filtering by clause-set
satisfiability. -/
theorem clauseSatLattice_def {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Monotone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U)) :
    clauseSatLattice O hm HC =
      O.filter (fun m ↦ IsSatisfiable (instantiateSet HC m))
        (isLowerSet_paramSat HC O.getLabel hm) := rfl

/-- Feasibility set of `clauseSatLattice`: nodes feasible in `O` whose instantiated clause set is
satisfiable. -/
@[simp, grind =]
theorem clauseSatLattice_feasible {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Monotone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U)) :
    (clauseSatLattice O hm HC).toOptLattice.feasible =
      O.toOptLattice.feasible ∩ {o : L | IsSatisfiable (instantiateSet HC (O.getLabel o))} := rfl

/-- Objective function of `clauseSatLattice` agrees with the underlying objective of `O`. -/
@[simp, grind =]
theorem clauseSatLattice_obj {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Monotone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U)) :
    (clauseSatLattice O hm HC).toOptLattice.obj = O.toOptLattice.obj := rfl

/-- Labeling function of `clauseSatLattice` agrees with `O.getLabel`. -/
@[simp, grind =]
theorem clauseSatLattice_getLabel {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Monotone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U)) :
    (clauseSatLattice O hm HC).getLabel = O.getLabel := rfl

/-- Filters a labeled optimization lattice `O` with antitone parameter substitutions by
unsatisfiability of `HC[O.getLabel o]`. -/
def clauseUnsatLattice {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Antitone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U)) :
    LabeledOptLattice L D (ParamSubst Par parArity U) :=
  O.filter (fun m ↦ ¬ IsSatisfiable (instantiateSet HC m)) (isLowerSet_paramUnsat HC O.getLabel hm)

/-- Definitional equality showing `clauseUnsatLattice` equals direct filtering by clause-set
unsatisfiability. -/
theorem clauseUnsatLattice_def {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Antitone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U)) :
    clauseUnsatLattice O hm HC =
      O.filter (fun m ↦ ¬ IsSatisfiable (instantiateSet HC m))
        (isLowerSet_paramUnsat HC O.getLabel hm) := rfl

/-- Feasibility set of `clauseUnsatLattice`: nodes feasible in `O` whose instantiated clause set is
unsatisfiable. -/
@[simp, grind =]
theorem clauseUnsatLattice_feasible {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Antitone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U)) :
    (clauseUnsatLattice O hm HC).toOptLattice.feasible =
      O.toOptLattice.feasible ∩ {o : L | ¬ IsSatisfiable (instantiateSet HC (O.getLabel o))} := rfl

/-- Objective function of `clauseUnsatLattice` agrees with the underlying objective of `O`. -/
@[simp, grind =]
theorem clauseUnsatLattice_obj {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Antitone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U)) :
    (clauseUnsatLattice O hm HC).toOptLattice.obj = O.toOptLattice.obj := rfl

/-- Labeling function of `clauseUnsatLattice` agrees with `O.getLabel`. -/
@[simp, grind =]
theorem clauseUnsatLattice_getLabel {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Antitone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U)) :
    (clauseUnsatLattice O hm HC).getLabel = O.getLabel := rfl

/-- Flag-encoding map sending a subset `s` of nullary flag parameters to the substitution setting
`f ↦ True` for `f ∈ s` and `f ↦ False` for `f ∉ s`. -/
def flagSubst (s : Set Par) : ParamSubst Par (fun _ ↦ 0) U :=
  fun f _ ↦ f ∈ s

/-- Definitional equality for `flagSubst`. -/
theorem flagSubst_def (s : Set Par) :
    flagSubst (Par := Par) (U := U) s = fun f _ ↦ f ∈ s := rfl

@[simp, grind =]
lemma flagSubst_apply (s : Set Par) (f : Par) (v : Fin 0 → U) :
    flagSubst (Par := Par) (U := U) s f v ↔ f ∈ s := Iff.rfl

/-- `flagSubst` is monotone with respect to subset inclusion. -/
theorem monotone_flagSubst : Monotone (flagSubst (Par := Par) (U := U)) :=
  fun _ _ hsub _ _ hf ↦ hsub hf

/-- `flagSubst` on the dual powerset `(Set Par)ᵒᵈ` is antitone. -/
theorem antitone_flagSubst_dual :
    Antitone (fun s : (Set Par)ᵒᵈ ↦ flagSubst (Par := Par) (U := U) (OrderDual.ofDual s)) :=
  fun _ _ hle ↦ monotone_flagSubst hle

end Parameterized

end Papers.arxiv_2211_12229.CHC
