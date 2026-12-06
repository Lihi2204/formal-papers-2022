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
    `body : List (RelAtom Sym arity Env U)`, and `constraint : Set Env`.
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
  - `ParamHornClause Sym Par arity parArity Env U`: a constrained Horn clause over the combined
    signature `Sym ⊕ Par` (`R = R_sym ∪ R_par`), permitting parameters in both clause bodies and
    clause heads, together with parameter substitution `ParamSubst Par parArity U` and clause
    instantiation `ParamHornClause.instantiate` (proved equivalent to `combineInterp` satisfaction
    in `satisfies_instantiate_iff`).
- **Downward-closedness theorem for monotonic parameter substitutions** (Section 3.1,
  lines 253–267):
  - Under the syntactic hypothesis `IsBodyParameterized` (parameters appear only in clause bodies)
    and pointwise monotone labeling `m : L → ParamSubst`, satisfiability of `HC[m l]` is downward
    closed (`isLowerSet_paramSat`), yielding `clauseSatLattice` (`ClauseSatLattice` in
    Section 3.2). We also prove `not_isLowerSet_paramSat_of_headParam` showing that head
    parameters break downward-closedness.
  - Dually, when parameters are body-only and `m` is antitone (e.g., on an inverted lattice),
    unsatisfiability is downward closed (`isLowerSet_paramUnsat`), yielding `clauseUnsatLattice`
    (`ClauseUnsatLattice` in Section 3.2).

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
  `Papers.arxiv_2211_12229.CHC.ParamHornClause.IsBodyParameterized`,
  `Papers.arxiv_2211_12229.CHC.ParamHornClause.instantiate`,
  `Papers.arxiv_2211_12229.CHC.ParamHornClause.satisfies_instantiate_iff`,
  `Papers.arxiv_2211_12229.CHC.instantiateSet`
- `Papers.arxiv_2211_12229.CHC.isLowerSet_paramSat`,
  `Papers.arxiv_2211_12229.CHC.not_isLowerSet_paramSat_of_headParam`,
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
    `ParamHornClause.IsBodyParameterized`, `isLowerSet_paramSat`,
    `not_isLowerSet_paramSat_of_headParam`, `clauseSatLattice`, `clauseSatLattice_def`,
    `clauseSatLattice_feasible`, `isLowerSet_paramUnsat`, `clauseUnsatLattice`,
    `clauseUnsatLattice_def`, `clauseUnsatLattice_feasible`, `flagSubst`.

## Formalization Notes

None. See `README.md#formalization-notes`.
-/

public section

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
@[expose] def eval (a : RelAtom Sym arity Env U) (I : Interp Sym arity U) (ρ : Env) : Prop :=
  I a.rel (a.args ρ)

/-- Definitional equality for `RelAtom.eval`. -/
theorem eval_def (a : RelAtom Sym arity Env U) (I : Interp Sym arity U) (ρ : Env) :
    a.eval I ρ = I a.rel (a.args ρ) := rfl

@[simp, grind =]
lemma eval_iff (a : RelAtom Sym arity Env U) (I : Interp Sym arity U) (ρ : Env) :
    a.eval I ρ ↔ I a.rel (a.args ρ) := by rfl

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
  constraint : Set Env

namespace HornClause

variable {Sym : Type*} {arity : Sym → ℕ} {Env U : Type*}

/-- An interpretation `I` satisfies a constrained Horn clause `c` if for every variable assignment
`ρ`, whenever all body atoms and the side constraint hold, the head holds (`False` when
`head = none`). -/
@[expose] def Satisfies (I : Interp Sym arity U) (c : HornClause Sym arity Env U) : Prop :=
  ∀ ρ : Env, (∀ a ∈ c.body, a.eval I ρ) → ρ ∈ c.constraint →
    match c.head with
    | none => False
    | some h => h.eval I ρ

/-- Definitional equality for `HornClause.Satisfies`. -/
theorem satisfies_def (I : Interp Sym arity U) (c : HornClause Sym arity Env U) :
    c.Satisfies I = (∀ ρ : Env, (∀ a ∈ c.body, a.eval I ρ) → ρ ∈ c.constraint →
      match c.head with
      | none => False
      | some h => h.eval I ρ) := rfl

/-- Satisfaction of a definite clause `some h ← body ∧ constraint`. -/
@[simp]
lemma satisfies_some_iff (I : Interp Sym arity U) (h : RelAtom Sym arity Env U)
    (body : List (RelAtom Sym arity Env U)) (constr : Set Env) :
    (HornClause.mk (some h) body constr).Satisfies I ↔
      ∀ ρ : Env, (∀ a ∈ body, a.eval I ρ) → ρ ∈ constr → h.eval I ρ := by rfl

/-- Satisfaction of a query clause `false ← body ∧ constraint`. -/
@[simp]
lemma satisfies_none_iff (I : Interp Sym arity U)
    (body : List (RelAtom Sym arity Env U)) (constr : Set Env) :
    (HornClause.mk none body constr).Satisfies I ↔
      ∀ ρ : Env, (∀ a ∈ body, a.eval I ρ) → ρ ∈ constr → False := Iff.rfl

/-- Strengthening a clause's constraint (weakening the clause) preserves satisfaction. -/
theorem satisfies_of_imp_constraint {I : Interp Sym arity U}
    {c₁ c₂ : HornClause Sym arity Env U}
    (hhead : c₁.head = c₂.head) (hbody : c₁.body = c₂.body)
    (himp : ∀ ρ, ρ ∈ c₁.constraint → ρ ∈ c₂.constraint)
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
@[expose] def IsModel (I : Interp Sym arity U) (S : Set (HornClause Sym arity Env U)) : Prop :=
  ∀ c ∈ S, c.Satisfies I

/-- Definitional equality for `IsModel`. -/
theorem isModel_def (I : Interp Sym arity U) (S : Set (HornClause Sym arity Env U)) :
    IsModel I S = (∀ c ∈ S, c.Satisfies I) := rfl

@[simp, grind =]
lemma isModel_iff (I : Interp Sym arity U) (S : Set (HornClause Sym arity Env U)) :
    IsModel I S ↔ ∀ c ∈ S, c.Satisfies I := Iff.rfl

/-- A set of constrained Horn clauses `S` is satisfiable if it admits a model `I`. -/
@[expose] def IsSatisfiable (S : Set (HornClause Sym arity Env U)) : Prop :=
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
@[expose] def consequenceOp (S : Set (HornClause Sym arity Env U)) :
    Interp Sym arity U →o Interp Sym arity U where
  toFun I r v :=
    ∃ c ∈ S, ∃ h : RelAtom Sym arity Env U, c.head = some h ∧
      ∃ (heq : h.rel = r) (ρ : Env),
        (∀ a ∈ c.body, a.eval I ρ) ∧ ρ ∈ c.constraint ∧ heq ▸ h.args ρ = v
  monotone' I J hIJ r v := by
    rintro ⟨c, hc, h, hhead, heq, ρ, hbody, hconstr, hargs⟩
    exact ⟨c, hc, h, hhead, heq, ρ, fun a ha ↦ a.eval_mono hIJ (hbody a ha), hconstr, hargs⟩

@[simp, grind =]
lemma consequenceOp_apply (S : Set (HornClause Sym arity Env U))
    (I : Interp Sym arity U) (r : Sym) (v : Fin (arity r) → U) :
    consequenceOp S I r v ↔
      ∃ c ∈ S, ∃ h : RelAtom Sym arity Env U, c.head = some h ∧
        ∃ (heq : h.rel = r) (ρ : Env),
          (∀ a ∈ c.body, a.eval I ρ) ∧ ρ ∈ c.constraint ∧ heq ▸ h.args ρ = v := Iff.rfl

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

/-- Lift a relational atom over `Sym` into the combined signature `Sym ⊕ Par`. -/
@[expose] def RelAtom.ofSym (a : RelAtom Sym arity Env U) :
    RelAtom (Sym ⊕ Par) (Sum.elim arity parArity) Env U where
  rel := .inl a.rel
  args := a.args

/-- Lift a parameter atom over `Par` into the combined signature `Sym ⊕ Par`. -/
@[expose] def RelAtom.ofPar (a : RelAtom Par parArity Env U) :
    RelAtom (Sym ⊕ Par) (Sum.elim arity parArity) Env U where
  rel := .inr a.rel
  args := a.args

@[simp, grind =]
lemma RelAtom.ofSym_rel (a : RelAtom Sym arity Env U) :
    (RelAtom.ofSym (Par := Par) (parArity := parArity) a).rel = .inl a.rel := rfl

@[simp, grind =]
lemma RelAtom.ofPar_rel (a : RelAtom Par parArity Env U) :
    (RelAtom.ofPar (Sym := Sym) (arity := arity) a).rel = .inr a.rel := rfl

/-- Combine an interpretation `I` for `Sym` and a parameter substitution `m` for `Par` into an
interpretation over the combined signature `Sym ⊕ Par`. -/
@[expose] def combineInterp (I : Interp Sym arity U) (m : ParamSubst Par parArity U) :
    Interp (Sym ⊕ Par) (Sum.elim arity parArity) U
  | .inl r => I r
  | .inr p => m p

@[simp, grind =]
lemma combineInterp_inl (I : Interp Sym arity U) (m : ParamSubst Par parArity U) (r : Sym) :
    combineInterp I m (.inl r) = I r := rfl

@[simp, grind =]
lemma combineInterp_inr (I : Interp Sym arity U) (m : ParamSubst Par parArity U) (p : Par) :
    combineInterp I m (.inr p) = m p := rfl

@[simp, grind =]
lemma eval_ofSym_combineInterp (a : RelAtom Sym arity Env U)
    (I : Interp Sym arity U) (m : ParamSubst Par parArity U) (ρ : Env) :
    (RelAtom.ofSym (Par := Par) (parArity := parArity) a).eval (combineInterp I m) ρ =
      a.eval I ρ := rfl

@[simp, grind =]
lemma eval_ofPar_combineInterp (a : RelAtom Par parArity Env U)
    (I : Interp Sym arity U) (m : ParamSubst Par parArity U) (ρ : Env) :
    (RelAtom.ofPar (Sym := Sym) (arity := arity) a).eval (combineInterp I m) ρ =
      a.eval m ρ := rfl

/-- A *parameterized constrained Horn clause* over relation symbols `Sym` and parameter symbols
`Par` is a constrained Horn clause over the combined signature `Sym ⊕ Par` (`R = R_sym ∪ R_par`,
Definition 3), allowing parameters in both clause bodies and clause heads. -/
abbrev ParamHornClause (Sym Par : Type*) (arity : Sym → ℕ) (parArity : Par → ℕ)
    (Env U : Type*) : Type _ :=
  HornClause (Sym ⊕ Par) (Sum.elim arity parArity) Env U

namespace ParamHornClause

/-- Extract all relation-symbol atoms (`Sym`) from the body of a parameterized clause. -/
@[expose] def symBody (c : ParamHornClause Sym Par arity parArity Env U) :
    List (RelAtom Sym arity Env U) :=
  c.body.filterMap fun a ↦ match a with
    | ⟨.inl r, args⟩ => some ⟨r, args⟩
    | ⟨.inr _, _⟩ => none

/-- Extract all parameter atoms (`Par`) from the body of a parameterized clause. -/
def parBody (c : ParamHornClause Sym Par arity parArity Env U) :
    List (RelAtom Par parArity Env U) :=
  c.body.filterMap fun a ↦ match a with
    | ⟨.inl _, _⟩ => none
    | ⟨.inr p, args⟩ => some ⟨p, args⟩

/-- Syntactic restriction that parameters occur only in the clause body (not in the head),
ensuring downward-closedness of satisfiability (`main.tex:266-267`). -/
@[expose] def IsBodyParameterized (c : ParamHornClause Sym Par arity parArity Env U) : Prop :=
  match c.head with
  | none => True
  | some a => a.rel.isLeft = true

/-- Definitional equality for `ParamHornClause.IsBodyParameterized`. -/
theorem isBodyParameterized_def (c : ParamHornClause Sym Par arity parArity Env U) :
    c.IsBodyParameterized = (match c.head with
      | none => True
      | some a => a.rel.isLeft = true) := rfl

@[simp]
lemma isBodyParameterized_none (body : List (RelAtom (Sym ⊕ Par) (Sum.elim arity parArity) Env U))
    (constr : Set Env) :
    IsBodyParameterized (HornClause.mk none body constr) := trivial

lemma isBodyParameterized_ofSym (h : RelAtom Sym arity Env U)
    (body : List (RelAtom (Sym ⊕ Par) (Sum.elim arity parArity) Env U))
    (constr : Set Env) :
    IsBodyParameterized (HornClause.mk (some (RelAtom.ofSym h)) body constr) := rfl

private lemma mem_symBody_of_mem_inl {c : ParamHornClause Sym Par arity parArity Env U}
    {r : Sym} {args : Env → Fin (arity r) → U}
    (hmem : (⟨.inl r, args⟩ :
        RelAtom (Sym ⊕ Par) (Sum.elim arity parArity) Env U) ∈ c.body) :
    (⟨r, args⟩ : RelAtom Sym arity Env U) ∈ c.symBody :=
  List.mem_filterMap.mpr ⟨⟨.inl r, args⟩, hmem, rfl⟩

private lemma mem_parBody_of_mem_inr {c : ParamHornClause Sym Par arity parArity Env U}
    {p : Par} {args : Env → Fin (parArity p) → U}
    (hmem : (⟨.inr p, args⟩ :
        RelAtom (Sym ⊕ Par) (Sum.elim arity parArity) Env U) ∈ c.body) :
    (⟨p, args⟩ : RelAtom Par parArity Env U) ∈ c.parBody :=
  List.mem_filterMap.mpr ⟨⟨.inr p, args⟩, hmem, rfl⟩

private lemma forall_mem_body_combineInterp_iff
    (c : ParamHornClause Sym Par arity parArity Env U)
    (I : Interp Sym arity U) (m : ParamSubst Par parArity U) (ρ : Env) :
    (∀ a ∈ c.body, a.eval (combineInterp I m) ρ) ↔
      (∀ a ∈ c.symBody, a.eval I ρ) ∧ (∀ a ∈ c.parBody, a.eval m ρ) := by
  constructor
  · intro h
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨b, hb, hmap⟩ := List.mem_filterMap.mp ha
      rcases b with ⟨r | p, args⟩
      · simp only [Option.some.injEq] at hmap
        subst hmap
        exact h ⟨.inl r, args⟩ hb
      · simp at hmap
    · obtain ⟨b, hb, hmap⟩ := List.mem_filterMap.mp ha
      rcases b with ⟨r | p, args⟩
      · simp at hmap
      · simp only [Option.some.injEq] at hmap
        subst hmap
        exact h ⟨.inr p, args⟩ hb
  · rintro ⟨hsym, hpar⟩ ⟨r | p, args⟩ hb
    · exact hsym ⟨r, args⟩ (mem_symBody_of_mem_inl hb)
    · exact hpar ⟨p, args⟩ (mem_parBody_of_mem_inr hb)

/-- Instantiate a parameterized Horn clause `c` under parameter substitution `m : ParamSubst`,
substituting every parameter `p(t₁, …, tₙ)` with `m p (t₁, …, tₙ)`: body parameters are
conjoined to the side constraint, and a head parameter `p(t₁, …, tₙ) ← body ∧ φ` is encoded
equivalently as the query clause `false ← body ∧ φ ∧ ¬ m p (t₁, …, tₙ)`. -/
@[expose] def instantiate (c : ParamHornClause Sym Par arity parArity Env U)
    (m : ParamSubst Par parArity U) : HornClause Sym arity Env U where
  head := match c.head with
    | none => none
    | some ⟨.inl r, args⟩ => some ⟨r, args⟩
    | some ⟨.inr _, _⟩ => none
  body := c.symBody
  constraint := {ρ |
    ρ ∈ c.constraint ∧ (∀ a ∈ c.parBody, a.eval m ρ) ∧
      match c.head with
      | some ⟨.inr p, args⟩ => ¬ m p (args ρ)
      | _ => True}

@[simp, grind =]
lemma instantiate_body (c : ParamHornClause Sym Par arity parArity Env U)
    (m : ParamSubst Par parArity U) : (instantiate c m).body = c.symBody := rfl

lemma instantiate_head_none {c : ParamHornClause Sym Par arity parArity Env U}
    (h : c.head = none) (m : ParamSubst Par parArity U) :
    (instantiate c m).head = none := by
  simp [instantiate, h]

lemma instantiate_head_inl {c : ParamHornClause Sym Par arity parArity Env U}
    {a : RelAtom Sym arity Env U} (h : c.head = some (RelAtom.ofSym a))
    (m : ParamSubst Par parArity U) :
    (instantiate c m).head = some a := by
  simp [instantiate, h, RelAtom.ofSym]

lemma instantiate_head_inr {c : ParamHornClause Sym Par arity parArity Env U}
    {a : RelAtom Par parArity Env U} (h : c.head = some (RelAtom.ofPar a))
    (m : ParamSubst Par parArity U) :
    (instantiate c m).head = none := by
  simp [instantiate, h, RelAtom.ofPar]

/-- Semantic equivalence of instantiation: an interpretation `I` satisfies `c.instantiate m`
if and only if `combineInterp I m` satisfies `c`. -/
theorem satisfies_instantiate_iff (c : ParamHornClause Sym Par arity parArity Env U)
    (m : ParamSubst Par parArity U) (I : Interp Sym arity U) :
    (instantiate c m).Satisfies I ↔ c.Satisfies (combineInterp I m) := by
  constructor
  · intro hsat ρ hbody hC
    rw [forall_mem_body_combineInterp_iff] at hbody
    cases hhead : c.head with
    | none =>
      have hres := hsat ρ hbody.1 ⟨hC, hbody.2, by simp [hhead]⟩
      simp [instantiate, hhead] at hres
    | some a =>
      rcases a with ⟨r | p, args⟩
      · have hres := hsat ρ hbody.1 ⟨hC, hbody.2, by simp [hhead]⟩
        simpa [instantiate, hhead] using hres
      · by_contra hnot
        have hnot' : ¬ m p (args ρ) := by simpa [RelAtom.eval, combineInterp] using hnot
        have hres := hsat ρ hbody.1 ⟨hC, hbody.2, by simp [hhead, hnot']⟩
        simp [instantiate, hhead] at hres
  · intro hsat ρ hsym ⟨hC, hpar, hheadpar⟩
    have hbody : ∀ a ∈ c.body, a.eval (combineInterp I m) ρ :=
      (forall_mem_body_combineInterp_iff c I m ρ).mpr ⟨hsym, hpar⟩
    have hres := hsat ρ hbody hC
    cases hhead : c.head with
    | none => simp [hhead] at hres
    | some a =>
      rcases a with ⟨r | p, args⟩
      · simpa [instantiate, hhead] using hres
      · simp only [hhead] at hheadpar hres
        exact False.elim (hheadpar hres)

/-- When parameters occur only in the clause body (`c.IsBodyParameterized`), weakening parameter
substitutions from `m₂` down to `m₁ ≤ m₂` preserves clause satisfaction. -/
theorem satisfies_instantiate_of_le (c : ParamHornClause Sym Par arity parArity Env U)
    (hbody : IsBodyParameterized c)
    {m₁ m₂ : ParamSubst Par parArity U} (hm : m₁ ≤ m₂) {I : Interp Sym arity U}
    (hsat : (instantiate c m₂).Satisfies I) : (instantiate c m₁).Satisfies I := by
  rw [satisfies_instantiate_iff] at hsat ⊢
  intro ρ hB hC
  have hB' : ∀ a ∈ c.body, a.eval (combineInterp I m₂) ρ := by
    rintro ⟨r | p, args⟩ ha
    · exact hB ⟨.inl r, args⟩ ha
    · exact hm p (args ρ) (hB ⟨.inr p, args⟩ ha)
  have hres := hsat ρ hB' hC
  cases hhead : c.head with
  | none => simp [hhead] at hres
  | some a =>
    rcases a with ⟨r | p, args⟩
    · simpa [hhead] using hres
    · simp [IsBodyParameterized, hhead] at hbody

end ParamHornClause

/-- Instantiate a set of parameterized Horn clauses `HC` under parameter substitution `m`. -/
@[expose] def instantiateSet (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (m : ParamSubst Par parArity U) : Set (HornClause Sym arity Env U) :=
  (fun c ↦ ParamHornClause.instantiate c m) '' HC

/-- Definitional equality for `instantiateSet`. -/
theorem instantiateSet_def (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (m : ParamSubst Par parArity U) :
    instantiateSet HC m = (fun c ↦ ParamHornClause.instantiate c m) '' HC := rfl

@[simp, grind =]
lemma mem_instantiateSet_iff {HC : Set (ParamHornClause Sym Par arity parArity Env U)}
    {m : ParamSubst Par parArity U} {d : HornClause Sym arity Env U} :
    d ∈ instantiateSet HC m ↔ ∃ c ∈ HC, ParamHornClause.instantiate c m = d := Iff.rfl

/-- Pointwise monotonicity of parameter substitutions implies antitonicity of satisfiability for
body-parameterized clause sets: if `m₁ ≤ m₂` and `HC[m₂]` is satisfiable, then `HC[m₁]` is
satisfiable. -/
theorem isSatisfiable_instantiateSet_of_le
    {HC : Set (ParamHornClause Sym Par arity parArity Env U)}
    (hbody : ∀ c ∈ HC, ParamHornClause.IsBodyParameterized c)
    {m₁ m₂ : ParamSubst Par parArity U} (hm : m₁ ≤ m₂)
    (hsat : IsSatisfiable (instantiateSet HC m₂)) :
    IsSatisfiable (instantiateSet HC m₁) := by
  obtain ⟨I, hI⟩ := hsat
  refine ⟨I, fun d hd ↦ ?_⟩
  obtain ⟨c, hc, rfl⟩ := hd
  exact ParamHornClause.satisfies_instantiate_of_le c (hbody c hc) hm
    (hI (ParamHornClause.instantiate c m₂) ⟨c, hc, rfl⟩)

/-- Syntactic downward-closedness of satisfiability: for any monotone labeling
`m : L → ParamSubst` on a preorder `L` and any set `HC` of body-parameterized Horn clauses,
`{o ∈ L | IsSatisfiable (instantiateSet HC (m o))}` is a lower set. -/
theorem isLowerSet_paramSat {L : Type*} [Preorder L]
    (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (hbody : ∀ c ∈ HC, ParamHornClause.IsBodyParameterized c)
    (m : L → ParamSubst Par parArity U) (hm : Monotone m) :
    IsLowerSet {o : L | IsSatisfiable (instantiateSet HC (m o))} :=
  fun _ _ hle hsat ↦ isSatisfiable_instantiateSet_of_le hbody (hm hle) hsat

/-- Counterexample showing that the body-only parameter restriction `IsBodyParameterized` is
necessary for `isLowerSet_paramSat`: if a parameter symbol `p` appears in a clause head
`p() ← True`, a monotone substitution `m : Bool → ParamSubst` makes `{c}[m true]` satisfiable
while `{c}[m false]` is unsatisfiable, violating downward closure. -/
theorem not_isLowerSet_paramSat_of_headParam :
    let c : ParamHornClause Empty Unit Empty.elim (fun _ ↦ 0) Unit Unit :=
      { head := some (RelAtom.ofPar ⟨(), fun _ ↦ Fin.elim0⟩)
        body := []
        constraint := Set.univ }
    let m : Bool → ParamSubst Unit (fun _ ↦ 0) Unit := fun b _ _ ↦ b = true
    Monotone m ∧ ¬ IsLowerSet {b : Bool | IsSatisfiable (instantiateSet {c} (m b))} := by
  intro c m
  refine ⟨fun b₁ b₂ hle _ _ hb ↦ ?_, fun hlow ↦ ?_⟩
  · dsimp [m] at hb ⊢
    cases b₁ <;> cases b₂ <;>
      first | exact hb | exact absurd hb (by decide) | exact absurd hle (by decide)
  · have htrue : IsSatisfiable (instantiateSet {c} (m true)) := by
      refine ⟨fun e ↦ Empty.elim e, ?_⟩
      rintro d ⟨c', hc', rfl⟩
      simp only [Set.mem_singleton_iff] at hc'
      subst hc'
      rw [ParamHornClause.satisfies_instantiate_iff]
      intro _ _ _
      exact rfl
    have hfalse : IsSatisfiable (instantiateSet {c} (m false)) :=
      hlow (by decide : false ≤ true) htrue
    obtain ⟨I, hI⟩ := hfalse
    have hsat := hI (ParamHornClause.instantiate c (m false)) ⟨c, rfl, rfl⟩
    rw [ParamHornClause.satisfies_instantiate_iff] at hsat
    have hres := hsat () (fun _ h ↦ by simp [c] at h) trivial
    simp [c, m] at hres

/-- Syntactic downward-closedness of unsatisfiability: for any antitone labeling
`m : L → ParamSubst` on a preorder `L` and any set `HC` of body-parameterized Horn clauses,
`{o ∈ L | ¬ IsSatisfiable (instantiateSet HC (m o))}` is a lower set. -/
theorem isLowerSet_paramUnsat {L : Type*} [Preorder L]
    (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (hbody : ∀ c ∈ HC, ParamHornClause.IsBodyParameterized c)
    (m : L → ParamSubst Par parArity U) (hm : Antitone m) :
    IsLowerSet {o : L | ¬ IsSatisfiable (instantiateSet HC (m o))} :=
  fun _ _ hle hunsat hsat ↦ hunsat (isSatisfiable_instantiateSet_of_le hbody (hm hle) hsat)

/-- Filters a labeled optimization lattice `O` whose labels are monotone parameter substitutions
by satisfiability of the instantiated body-parameterized clause set `HC[O.getLabel o]`. -/
@[expose] def clauseSatLattice {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Monotone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (hbody : ∀ c ∈ HC, ParamHornClause.IsBodyParameterized c) :
    LabeledOptLattice L D (ParamSubst Par parArity U) :=
  O.filter (fun m ↦ IsSatisfiable (instantiateSet HC m))
    (isLowerSet_paramSat HC hbody O.getLabel hm)

/-- Definitional equality showing `clauseSatLattice` equals direct filtering by clause-set
satisfiability. -/
theorem clauseSatLattice_def {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Monotone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (hbody : ∀ c ∈ HC, ParamHornClause.IsBodyParameterized c) :
    clauseSatLattice O hm HC hbody =
      O.filter (fun m ↦ IsSatisfiable (instantiateSet HC m))
        (isLowerSet_paramSat HC hbody O.getLabel hm) := rfl

/-- Feasibility set of `clauseSatLattice`: nodes feasible in `O` whose instantiated clause set is
satisfiable. -/
@[simp, grind =]
theorem clauseSatLattice_feasible {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Monotone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (hbody : ∀ c ∈ HC, ParamHornClause.IsBodyParameterized c) :
    (clauseSatLattice O hm HC hbody).toOptLattice.feasible =
      O.toOptLattice.feasible ∩ {o : L | IsSatisfiable (instantiateSet HC (O.getLabel o))} := rfl

/-- Objective function of `clauseSatLattice` agrees with the underlying objective of `O`. -/
@[simp, grind =]
theorem clauseSatLattice_obj {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Monotone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (hbody : ∀ c ∈ HC, ParamHornClause.IsBodyParameterized c) :
    (clauseSatLattice O hm HC hbody).toOptLattice.obj = O.toOptLattice.obj := rfl

/-- Labeling function of `clauseSatLattice` agrees with `O.getLabel`. -/
@[simp, grind =]
theorem clauseSatLattice_getLabel {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Monotone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (hbody : ∀ c ∈ HC, ParamHornClause.IsBodyParameterized c) :
    (clauseSatLattice O hm HC hbody).getLabel = O.getLabel := rfl

/-- Filters a labeled optimization lattice `O` with antitone parameter substitutions by
unsatisfiability of the body-parameterized clause set `HC[O.getLabel o]`. -/
@[expose] def clauseUnsatLattice {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Antitone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (hbody : ∀ c ∈ HC, ParamHornClause.IsBodyParameterized c) :
    LabeledOptLattice L D (ParamSubst Par parArity U) :=
  O.filter (fun m ↦ ¬ IsSatisfiable (instantiateSet HC m))
    (isLowerSet_paramUnsat HC hbody O.getLabel hm)

/-- Definitional equality showing `clauseUnsatLattice` equals direct filtering by clause-set
unsatisfiability. -/
theorem clauseUnsatLattice_def {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Antitone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (hbody : ∀ c ∈ HC, ParamHornClause.IsBodyParameterized c) :
    clauseUnsatLattice O hm HC hbody =
      O.filter (fun m ↦ ¬ IsSatisfiable (instantiateSet HC m))
        (isLowerSet_paramUnsat HC hbody O.getLabel hm) := rfl

/-- Feasibility set of `clauseUnsatLattice`: nodes feasible in `O` whose instantiated clause set is
unsatisfiable. -/
@[simp, grind =]
theorem clauseUnsatLattice_feasible {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Antitone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (hbody : ∀ c ∈ HC, ParamHornClause.IsBodyParameterized c) :
    (clauseUnsatLattice O hm HC hbody).toOptLattice.feasible =
      O.toOptLattice.feasible ∩
        {o : L | ¬ IsSatisfiable (instantiateSet HC (O.getLabel o))} := rfl

/-- Objective function of `clauseUnsatLattice` agrees with the underlying objective of `O`. -/
@[simp, grind =]
theorem clauseUnsatLattice_obj {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Antitone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (hbody : ∀ c ∈ HC, ParamHornClause.IsBodyParameterized c) :
    (clauseUnsatLattice O hm HC hbody).toOptLattice.obj = O.toOptLattice.obj := rfl

/-- Labeling function of `clauseUnsatLattice` agrees with `O.getLabel`. -/
@[simp, grind =]
theorem clauseUnsatLattice_getLabel {L D : Type*} [CompleteLattice L] [LinearOrder D]
    (O : LabeledOptLattice L D (ParamSubst Par parArity U))
    (hm : Antitone O.getLabel)
    (HC : Set (ParamHornClause Sym Par arity parArity Env U))
    (hbody : ∀ c ∈ HC, ParamHornClause.IsBodyParameterized c) :
    (clauseUnsatLattice O hm HC hbody).getLabel = O.getLabel := rfl

/-- Flag-encoding map sending a subset `s` of nullary flag parameters to the substitution setting
`f ↦ True` for `f ∈ s` and `f ↦ False` for `f ∉ s`. -/
@[expose] def flagSubst (s : Set Par) : ParamSubst Par (fun _ ↦ 0) U :=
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
