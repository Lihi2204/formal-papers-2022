module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kafshdar Goharshady, S. Hitarth,
   Fatemeh Mohammadi, Harshit J Motwani, "Template-based Program Synthesis using Stellensätze",
   arXiv:2209.03602, https://arxiv.org/abs/2209.03602. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Rename
public import Papers.arxiv_2209_03602.Farkas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Transition Systems, Sketches, and Step 2 Constraints

This module formalizes Section 2 (`sec:problem-def`) and Step 2 (`main.tex:533-590`) of
*Template-based Program Synthesis using Stellensätze* (`arXiv:2209.03602`):

1. **Polynomial assertions and DNF normalization** (`main.tex:374-386`): boolean combinations of
   polynomial inequalities `p ≥ 0` and an exact semantics-preserving DNF conversion
   (`PolyFormula.eval_toDNF`).
2. **Polynomial transition systems (PTS), cutsets, basic paths, runs, validity, and inductive
   validity** (`main.tex:387-455`), including the proof that every inductively valid PTS is valid
   (`PTS.IsInductivelyValid.isValid`) and that cutsets yield a finite enumeration of all basic
   paths (`PTS.IsCutset.exists_list_basicPaths`).
3. **Symbolic polynomials, templates, SPTS, and TBSP** (`main.tex:473-498`).
4. **Step 2 (entailment constraints)** (`main.tex:533-590`) and its exact equivalence with
   inductive validity (`step2_equiv_inductivelyValid`, `step2_equiv_inductivelyValid_nonempty`).

## Main definitions

* `Papers.arxiv_2209_03602.PolyFormula`, `PolyCube`, `PolyDNF`, `PolyFormula.toDNF`.
* `Papers.arxiv_2209_03602.PTS`, `PTS.IsCutset`, `PTS.IsBasicPath`, `PTS.Run`, `PTS.IsValid`,
  `PTS.IsInductivelyValid`.
* `Papers.arxiv_2209_03602.SymPoly`, `SPTS`, `SPTS.instantiate`, `SPTS.IsSolvable`.
* `Papers.arxiv_2209_03602.StandardConstraint`, `boundIneqs`, `basicPathConstraints`.

## Main results

* `Papers.arxiv_2209_03602.PolyFormula.eval_toDNF`: DNF normalization is exact.
* `Papers.arxiv_2209_03602.PTS.IsCutset.exists_list_basicPaths`: cutsets yield finitely many
  basic paths.
* `Papers.arxiv_2209_03602.PTS.IsInductivelyValid.isValid`: every inductively valid PTS is valid.
* `Papers.arxiv_2209_03602.step2_equiv_inductivelyValid` and
  `step2_equiv_inductivelyValid_nonempty`: Step 2 standard constraints are equivalent to inductive
  validity.
-/

namespace Papers.arxiv_2209_03602

open MvPolynomial

public section

/-! ### Part 1: Polynomial Assertions and DNF Normalization -/

section PolynomialAssertions

/-- Boolean combinations of polynomial inequalities `p ≥ 0` over `n` real variables
(`main.tex:378`). -/
inductive PolyFormula (n : ℕ) : Type
  | geZero : MvPolynomial (Fin n) ℝ → PolyFormula n
  | and : PolyFormula n → PolyFormula n → PolyFormula n
  | not : PolyFormula n → PolyFormula n

/-- Truth value of a `PolyFormula` at a real valuation `x : Fin n → ℝ`. -/
@[expose] def PolyFormula.eval {n : ℕ} (x : Fin n → ℝ) : PolyFormula n → Prop
  | .geZero p => 0 ≤ MvPolynomial.eval x p
  | .and φ ψ => φ.eval x ∧ ψ.eval x
  | .not φ => ¬ φ.eval x

/-- Negate a polynomial inequality: `¬(p ≥ 0) ↔ -p > 0` and `¬(p > 0) ↔ -p ≥ 0`. -/
@[expose] noncomputable def PolyIneq.neg {n : ℕ} (e : PolyIneq n) : PolyIneq n :=
  ⟨-e.poly, e.op.neg⟩

theorem PolyIneq.satisfies_neg_iff {n : ℕ} (e : PolyIneq n) (x : Fin n → ℝ) :
    e.neg.Satisfies x ↔ ¬ e.Satisfies x := by
  rw [PolyIneq.satisfies_iff, PolyIneq.satisfies_iff]
  simp only [PolyIneq.neg, map_neg]
  exact (CmpOp.not_holds_iff e.op (MvPolynomial.eval x e.poly)).symm

/-- A conjunction (cube) of polynomial inequalities `e₁ ∧ … ∧ eᵣ`. -/
abbrev PolyCube (n : ℕ) : Type := List (PolyIneq n)

/-- A disjunctive normal form (DNF) polynomial assertion `⋁ᵢ ⋀ⱼ eᵢⱼ` (`main.tex:385`). -/
abbrev PolyDNF (n : ℕ) : Type := List (PolyCube n)

/-- Evaluation of a conjunction `PolyCube` at `x : Fin n → ℝ`. -/
@[expose] def PolyCube.eval {n : ℕ} (x : Fin n → ℝ) (c : PolyCube n) : Prop :=
  ∀ e ∈ c, e.Satisfies x

@[simp]
theorem PolyCube.eval_nil {n : ℕ} (x : Fin n → ℝ) : PolyCube.eval x [] ↔ True := by
  simp [PolyCube.eval]

@[simp]
theorem PolyCube.eval_cons {n : ℕ} (x : Fin n → ℝ) (e : PolyIneq n) (c : PolyCube n) :
    PolyCube.eval x (e :: c) ↔ e.Satisfies x ∧ PolyCube.eval x c := by
  simp [PolyCube.eval]

theorem PolyCube.eval_iff {n : ℕ} (x : Fin n → ℝ) (c : PolyCube n) :
    PolyCube.eval x c ↔ ∀ e ∈ c, e.Satisfies x :=
  Iff.rfl

/-- Evaluation of a `PolyDNF` assertion at `x : Fin n → ℝ`. -/
@[expose] def PolyDNF.eval {n : ℕ} (x : Fin n → ℝ) (d : PolyDNF n) : Prop :=
  ∃ c ∈ d, PolyCube.eval x c

@[simp]
theorem PolyDNF.eval_nil {n : ℕ} (x : Fin n → ℝ) : PolyDNF.eval x [] ↔ False := by
  simp [PolyDNF.eval]

@[simp]
theorem PolyDNF.eval_cons {n : ℕ} (x : Fin n → ℝ) (c : PolyCube n) (d : PolyDNF n) :
    PolyDNF.eval x (c :: d) ↔ PolyCube.eval x c ∨ PolyDNF.eval x d := by
  simp [PolyDNF.eval]

theorem PolyDNF.eval_iff {n : ℕ} (x : Fin n → ℝ) (d : PolyDNF n) :
    PolyDNF.eval x d ↔ ∃ c ∈ d, PolyCube.eval x c :=
  Iff.rfl

/-- Distributing conjunction over two DNF assertions. -/
@[expose] def PolyDNF.and {n : ℕ} (d₁ d₂ : PolyDNF n) : PolyDNF n :=
  d₁.flatMap fun c₁ ↦ d₂.map fun c₂ ↦ c₁ ++ c₂

theorem PolyDNF.and_eq {n : ℕ} (d₁ d₂ : PolyDNF n) :
    PolyDNF.and d₁ d₂ = d₁.flatMap fun c₁ ↦ d₂.map fun c₂ ↦ c₁ ++ c₂ :=
  rfl

theorem PolyDNF.eval_and {n : ℕ} (d₁ d₂ : PolyDNF n) (x : Fin n → ℝ) :
    PolyDNF.eval x (PolyDNF.and d₁ d₂) ↔ PolyDNF.eval x d₁ ∧ PolyDNF.eval x d₂ := by
  simp only [PolyDNF.eval, PolyDNF.and, List.mem_flatMap, List.mem_map, PolyCube.eval]
  constructor
  · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, h⟩
    exact ⟨⟨c₁, hc₁, fun e he ↦ h e (List.mem_append_left c₂ he)⟩,
      ⟨c₂, hc₂, fun e he ↦ h e (List.mem_append_right c₁ he)⟩⟩
  · rintro ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩
    refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun e he ↦ ?_⟩
    rcases List.mem_append.1 he with h | h
    · exact h₁ e h
    · exact h₂ e h

/-- Negating a single cube produces a DNF of singleton negated inequalities. -/
@[expose] noncomputable def PolyCube.neg {n : ℕ} (c : PolyCube n) : PolyDNF n :=
  c.map fun e ↦ [e.neg]

theorem PolyCube.eval_neg {n : ℕ} (c : PolyCube n) (x : Fin n → ℝ) :
    PolyDNF.eval x c.neg ↔ ¬ PolyCube.eval x c := by
  simp only [PolyDNF.eval, PolyCube.neg, List.mem_map, PolyCube.eval]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hsat⟩ hall
    exact (PolyIneq.satisfies_neg_iff e x).1 (hsat e.neg (List.mem_singleton.2 rfl)) (hall e he)
  · intro hnot
    push Not at hnot
    rcases hnot with ⟨e, he, hnsat⟩
    refine ⟨[e.neg], ⟨e, he, rfl⟩, fun e' he' ↦ ?_⟩
    rw [List.mem_singleton.1 he']
    exact (PolyIneq.satisfies_neg_iff e x).2 hnsat

/-- Negating a DNF assertion via De Morgan's laws and `PolyDNF.and`. -/
@[expose] noncomputable def PolyDNF.neg {n : ℕ} : PolyDNF n → PolyDNF n
  | [] => [[]]
  | c :: cs => PolyDNF.and (PolyCube.neg c) (PolyDNF.neg cs)

theorem PolyDNF.eval_neg {n : ℕ} (d : PolyDNF n) (x : Fin n → ℝ) :
    PolyDNF.eval x (PolyDNF.neg d) ↔ ¬ PolyDNF.eval x d := by
  induction d with
  | nil =>
    simp [PolyDNF.neg, PolyDNF.eval, PolyCube.eval]
  | cons c cs ih =>
    rw [PolyDNF.neg, PolyDNF.eval_and, PolyCube.eval_neg, ih]
    simp only [PolyDNF.eval, List.mem_cons]
    constructor
    · rintro ⟨hnc, hncs⟩ ⟨c', rfl | hmem, hc'⟩
      · exact hnc hc'
      · exact hncs ⟨c', hmem, hc'⟩
    · intro hnot
      exact ⟨fun hc ↦ hnot ⟨c, Or.inl rfl, hc⟩,
        fun ⟨c', hmem, hc'⟩ ↦ hnot ⟨c', Or.inr hmem, hc'⟩⟩

/-- Exact conversion from any `PolyFormula` to an equivalent `PolyDNF` (`main.tex:385`). -/
@[expose] noncomputable def PolyFormula.toDNF {n : ℕ} : PolyFormula n → PolyDNF n
  | .geZero p => [[⟨p, .ge⟩]]
  | .and φ ψ => PolyDNF.and φ.toDNF ψ.toDNF
  | .not φ => PolyDNF.neg φ.toDNF

/-- Every polynomial assertion is equivalent to its DNF translation (`main.tex:385`). -/
theorem PolyFormula.eval_toDNF {n : ℕ} (φ : PolyFormula n) (x : Fin n → ℝ) :
    PolyDNF.eval x φ.toDNF ↔ φ.eval x := by
  induction φ with
  | geZero p =>
    simp [PolyFormula.toDNF, PolyFormula.eval, PolyDNF.eval, PolyCube.eval,
      PolyIneq.satisfies_iff]
  | and φ ψ ih₁ ih₂ =>
    rw [PolyFormula.toDNF, PolyDNF.eval_and, ih₁, ih₂, PolyFormula.eval]
  | not φ ih =>
    rw [PolyFormula.toDNF, PolyDNF.eval_neg, ih, PolyFormula.eval]

/-- Rename variables in a `PolyIneq`. -/
@[expose] noncomputable def PolyIneq.rename {n m : ℕ} (f : Fin n → Fin m) (e : PolyIneq n) :
    PolyIneq m :=
  ⟨MvPolynomial.rename f e.poly, e.op⟩

@[simp]
theorem PolyIneq.rename_poly {n m : ℕ} (f : Fin n → Fin m) (e : PolyIneq n) :
    (e.rename f).poly = MvPolynomial.rename f e.poly :=
  rfl

@[simp]
theorem PolyIneq.rename_op {n m : ℕ} (f : Fin n → Fin m) (e : PolyIneq n) :
    (e.rename f).op = e.op :=
  rfl

/-- Rename variables in a `PolyCube`. -/
@[expose] noncomputable def PolyCube.rename {n m : ℕ} (f : Fin n → Fin m) (c : PolyCube n) :
    PolyCube m :=
  c.map (PolyIneq.rename f)

theorem PolyCube.rename_eq {n m : ℕ} (f : Fin n → Fin m) (c : PolyCube n) :
    PolyCube.rename f c = c.map (PolyIneq.rename f) :=
  rfl

/-- Rename variables in a `PolyDNF`. -/
@[expose] noncomputable def PolyDNF.rename {n m : ℕ} (f : Fin n → Fin m) (d : PolyDNF n) :
    PolyDNF m :=
  d.map (PolyCube.rename f)

theorem PolyDNF.rename_eq {n m : ℕ} (f : Fin n → Fin m) (d : PolyDNF n) :
    PolyDNF.rename f d = d.map (PolyCube.rename f) :=
  rfl

theorem PolyIneq.satisfies_rename {n m : ℕ} (f : Fin n → Fin m) (e : PolyIneq n)
    (x : Fin m → ℝ) :
    (e.rename f).Satisfies x ↔ e.Satisfies (x ∘ f) := by
  simp [PolyIneq.rename, PolyIneq.satisfies_iff, eval_rename]

theorem PolyCube.eval_rename {n m : ℕ} (f : Fin n → Fin m) (c : PolyCube n) (x : Fin m → ℝ) :
    PolyCube.eval x (PolyCube.rename f c) ↔ PolyCube.eval (x ∘ f) c := by
  simp only [PolyCube.eval, PolyCube.rename, List.mem_map]
  constructor
  · intro h e he
    exact (PolyIneq.satisfies_rename f e x).1 (h (e.rename f) ⟨e, he, rfl⟩)
  · rintro h _ ⟨e, he, rfl⟩
    exact (PolyIneq.satisfies_rename f e x).2 (h e he)

theorem PolyDNF.eval_rename {n m : ℕ} (f : Fin n → Fin m) (d : PolyDNF n) (x : Fin m → ℝ) :
    PolyDNF.eval x (PolyDNF.rename f d) ↔ PolyDNF.eval (x ∘ f) d := by
  simp only [PolyDNF.eval, PolyDNF.rename, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hsat⟩
    exact ⟨c, hc, (PolyCube.eval_rename f c x).1 hsat⟩
  · rintro ⟨c, hc, hsat⟩
    exact ⟨PolyCube.rename f c, ⟨c, hc, rfl⟩, (PolyCube.eval_rename f c x).2 hsat⟩

end PolynomialAssertions

/-! ### Part 2: Polynomial Transition Systems, Cutsets, Basic Paths, and Inductive Validity -/

section TransitionSystems

/-- A transition `(ℓ, ℓ', ρ_τ)` of a polynomial transition system (`main.tex:395`).
Pre-state variables are `Fin.castAdd n` and post-state variables are `Fin.natAdd n`. -/
@[ext]
structure PTSTransition (n : ℕ) (L : Type) where
  /-- Source (pre) location `ℓ`. -/
  src : L
  /-- Target (post) location `ℓ'`. -/
  dst : L
  /-- Transition relation `ρ_τ` in DNF over `𝕍 ∪ 𝕍'`. -/
  rel : PolyDNF (n + n)

/-- A Polynomial Transition System `PTS = (𝕍, 𝕃, ℓ₀, θ₀, ℓ_f, θ_f, 𝒯, 𝕀)` together with a
designated cutset `cutset` (`main.tex:387-397`). -/
structure PTS (n : ℕ) (L : Type) where
  /-- Initial location `ℓ₀`. -/
  loc₀ : L
  /-- Final location `ℓ_f`. -/
  locf : L
  /-- Initial assertion `θ₀` (pre-condition). -/
  theta₀ : PolyDNF n
  /-- Final assertion `θ_f` (post-condition). -/
  thetaf : PolyDNF n
  /-- Finite list of transitions `𝒯`. -/
  transitions : List (PTSTransition n L)
  /-- Cutset `𝒞 ⊆ 𝕃` of locations carrying invariants. -/
  cutset : Finset L
  /-- Invariant map `𝕀` assigning a polynomial assertion to each cutpoint. -/
  inv : L → PolyDNF n
  /-- `ℓ₀ ∈ 𝒞` (`main.tex:415`). -/
  loc₀_mem_cutset : loc₀ ∈ cutset
  /-- `ℓ_f ∈ 𝒞` (`main.tex:415`). -/
  locf_mem_cutset : locf ∈ cutset
  /-- `𝕀(ℓ₀) = θ₀` (`main.tex:396`). -/
  inv_loc₀ : inv loc₀ = theta₀
  /-- `𝕀(ℓ_f) = θ_f` (`main.tex:396`). -/
  inv_locf : inv locf = thetaf

/-- A chain of transitions in `P` starting at `src` and ending at `dst`. -/
@[expose] def PTS.IsChain {n : ℕ} {L : Type} (P : PTS n L) :
    L → L → List (PTSTransition n L) → Prop
  | src, dst, [] => src = dst
  | src, dst, τ :: rest => τ ∈ P.transitions ∧ τ.src = src ∧ P.IsChain τ.dst dst rest

/-- Internal vertices of a transition chain `τ₁, …, τₘ` are `τ₁.dst, …, τₘ₋₁.dst`
(equivalently `τ₂.src, …, τₘ.src`). -/
@[expose] def internalVertices {n : ℕ} {L : Type} : List (PTSTransition n L) → List L
  | [] => []
  | [_] => []
  | τ :: rest => τ.dst :: internalVertices rest

@[simp]
theorem internalVertices_nil {n : ℕ} {L : Type} :
    internalVertices ([] : List (PTSTransition n L)) = [] :=
  rfl

@[simp]
theorem internalVertices_singleton {n : ℕ} {L : Type} (τ : PTSTransition n L) :
    internalVertices [τ] = [] :=
  rfl

@[simp]
theorem internalVertices_cons_cons {n : ℕ} {L : Type}
    (τ₁ τ₂ : PTSTransition n L) (rest : List (PTSTransition n L)) :
    internalVertices (τ₁ :: τ₂ :: rest) = τ₁.dst :: internalVertices (τ₂ :: rest) :=
  rfl

/-- `P.cutset` is a valid **cutset** iff every non-empty directed cycle in the CFG of `P`
intersects `P.cutset` (`main.tex:413-417`). -/
def PTS.IsCutset {n : ℕ} {L : Type} (P : PTS n L) : Prop :=
  ∀ (l : L) (π : List (PTSTransition n L)),
    π ≠ [] → P.IsChain l l π → l ∈ P.cutset ∨ ∃ v ∈ internalVertices π, v ∈ P.cutset

theorem PTS.isCutset_iff {n : ℕ} {L : Type} (P : PTS n L) :
    P.IsCutset ↔
      ∀ (l : L) (π : List (PTSTransition n L)),
        π ≠ [] → P.IsChain l l π → l ∈ P.cutset ∨ ∃ v ∈ internalVertices π, v ∈ P.cutset :=
  Iff.rfl

/-- A **basic path** from `src ∈ P.cutset` to `dst ∈ P.cutset` is a transition chain whose
endpoints are cutpoints and none of whose internal locations lie in `P.cutset`
(`main.tex:418-422`). -/
def PTS.IsBasicPath {n : ℕ} {L : Type} (P : PTS n L) (src dst : L)
    (π : List (PTSTransition n L)) : Prop :=
  src ∈ P.cutset ∧ dst ∈ P.cutset ∧ P.IsChain src dst π ∧
    ∀ v ∈ internalVertices π, v ∉ P.cutset

theorem PTS.isBasicPath_iff {n : ℕ} {L : Type} (P : PTS n L) (src dst : L)
    (π : List (PTSTransition n L)) :
    P.IsBasicPath src dst π ↔
      src ∈ P.cutset ∧ dst ∈ P.cutset ∧ P.IsChain src dst π ∧
        ∀ v ∈ internalVertices π, v ∉ P.cutset :=
  Iff.rfl

/-- Sequential composition `ρ_π = ρ_{τₘ} ∘ … ∘ ρ_{τ₁}` of transition relations along a path
(`main.tex:423`). -/
@[expose] def PTS.PathRel {n : ℕ} {L : Type} :
    List (PTSTransition n L) → (Fin n → ℝ) → (Fin n → ℝ) → Prop
  | [], v, v' => v = v'
  | τ :: rest, v, v' => ∃ w : Fin n → ℝ, PolyDNF.eval (Fin.append v w) τ.rel ∧
      PTS.PathRel rest w v'

@[simp]
theorem PTS.pathRel_nil {n : ℕ} {L : Type} (v v' : Fin n → ℝ) :
    PTS.PathRel ([] : List (PTSTransition n L)) v v' ↔ v = v' :=
  Iff.rfl

theorem PTS.pathRel_cons {n : ℕ} {L : Type} (τ : PTSTransition n L)
    (rest : List (PTSTransition n L)) (v v' : Fin n → ℝ) :
    PTS.PathRel (τ :: rest) v v' ↔
      ∃ w : Fin n → ℝ, PolyDNF.eval (Fin.append v w) τ.rel ∧ PTS.PathRel rest w v' :=
  Iff.rfl

private theorem isChain_append {n : ℕ} {L : Type} {P : PTS n L}
    {a b c : L} {π₁ π₂ : List (PTSTransition n L)}
    (h₁ : P.IsChain a b π₁) (h₂ : P.IsChain b c π₂) :
    P.IsChain a c (π₁ ++ π₂) := by
  induction π₁ generalizing a with
  | nil =>
    cases h₁; exact h₂
  | cons τ rest ih =>
    rcases h₁ with ⟨hmem, hsrc, hrest⟩
    exact ⟨hmem, hsrc, ih hrest⟩

private theorem isChain_split {n : ℕ} {L : Type} {P : PTS n L}
    {a c : L} {π₁ π₂ : List (PTSTransition n L)}
    (h : P.IsChain a c (π₁ ++ π₂)) :
    ∃ b : L, P.IsChain a b π₁ ∧ P.IsChain b c π₂ := by
  induction π₁ generalizing a with
  | nil => exact ⟨a, rfl, h⟩
  | cons τ rest ih =>
    rcases h with ⟨hmem, hsrc, hrest⟩
    obtain ⟨b, h1, h2⟩ := ih hrest
    exact ⟨b, ⟨hmem, hsrc, h1⟩, h2⟩

private theorem internalVertices_nodup_of_basicPath {n : ℕ} {L : Type} {P : PTS n L}
    (hcut : P.IsCutset) {src dst : L} {π : List (PTSTransition n L)}
    (hbp : P.IsBasicPath src dst π) :
    (internalVertices π).Nodup := by
  rcases hbp with ⟨_, _, hch, hno⟩
  -- Auxiliary lemma: if `v ∈ internalVertices π`, split `π = π₁ ++ π₂` at `v`.
  have hsplit_internal : ∀ (a b : L) (p : List (PTSTransition n L)),
      P.IsChain a b p → ∀ v ∈ internalVertices p,
        ∃ p₁ p₂ : List (PTSTransition n L), p = p₁ ++ p₂ ∧ p₁ ≠ [] ∧ p₂ ≠ [] ∧
          P.IsChain a v p₁ ∧ P.IsChain v b p₂ ∧
          (∀ w ∈ internalVertices p₁, w ∈ internalVertices p) ∧
          (∀ w ∈ internalVertices p₂, w ∈ internalVertices p) := by
    intro a b p
    induction p generalizing a with
    | nil => intro _ _ hv; simp [internalVertices] at hv
    | cons τ rest ih =>
      cases rest with
      | nil => intro _ _ hv; simp [internalVertices] at hv
      | cons τ₂ rest₂ =>
        intro hch' v hv
        rcases hch' with ⟨hmem, hsrc, hrest⟩
        simp only [internalVertices, List.mem_cons] at hv
        rcases hv with rfl | hv_tail
        · refine ⟨[τ], τ₂ :: rest₂, rfl, by simp, by simp, ⟨hmem, hsrc, rfl⟩, hrest, ?_, ?_⟩
          · intro w hw; simp [internalVertices] at hw
          · intro w hw; exact List.mem_cons_of_mem _ hw
        · obtain ⟨p₁, p₂, heq, hp₁, hp₂, h1, h2, hsub1, hsub2⟩ := ih τ.dst hrest v hv_tail
          refine ⟨τ :: p₁, p₂, by simp [heq], by simp, hp₂, ⟨hmem, hsrc, h1⟩, h2, ?_, ?_⟩
          · intro w hw
            cases p₁ with
            | nil => exact False.elim (hp₁ rfl)
            | cons τ' r' =>
              simp only [internalVertices, List.mem_cons] at hw ⊢
              rcases hw with rfl | hw'
              · exact Or.inl rfl
              · exact Or.inr (hsub1 w hw')
          · intro w hw
            exact List.mem_cons_of_mem _ (hsub2 w hw)
  -- Show `(internalVertices π).Nodup` by induction on `π`.
  suffices hmain : ∀ (s : L) (p : List (PTSTransition n L)),
      P.IsChain s dst p → (∀ v ∈ internalVertices p, v ∉ P.cutset) →
      (internalVertices p).Nodup from hmain src π hch hno
  intro s p
  induction p generalizing s with
  | nil => intro _ _; simp [internalVertices]
  | cons τ rest ih =>
    cases rest with
    | nil => intro _ _; simp [internalVertices]
    | cons τ₂ rest₂ =>
      intro hch' hno'
      rcases hch' with ⟨_, _, hrest⟩
      simp only [internalVertices, List.nodup_cons]
      refine ⟨?_, ih τ.dst hrest (fun v hv ↦ hno' v (List.mem_cons_of_mem _ hv))⟩
      intro hdup
      obtain ⟨p₁, p₂, _, hp₁, _, h1, _, hsub1, _⟩ :=
        hsplit_internal τ.dst dst (τ₂ :: rest₂) hrest τ.dst hdup
      have hcyc := hcut τ.dst p₁ hp₁ h1
      rcases hcyc with hmem_cut | ⟨w, hw_in, hw_cut⟩
      · exact hno' τ.dst (List.mem_cons_self ..) hmem_cut
      · exact hno' w (List.mem_cons_of_mem _ (hsub1 w hw_in)) hw_cut

private theorem length_internalVertices {n : ℕ} {L : Type} (π : List (PTSTransition n L)) :
    (internalVertices π).length + 1 ≥ π.length := by
  induction π with
  | nil => simp [internalVertices]
  | cons τ rest ih =>
    cases rest with
    | nil => simp [internalVertices]
    | cons τ₂ rest₂ =>
      simp only [internalVertices, List.length_cons] at ih ⊢
      omega

/-- Under a valid cutset on a finite location set `L`, every basic path has length at most
`Fintype.card L + 1` (at most `|L|` internal vertices), so there are finitely many basic
paths (`main.tex:413-427`). -/
theorem PTS.IsCutset.basicPath_length_le {n : ℕ} {L : Type} [Fintype L] {P : PTS n L}
    (hcut : P.IsCutset) {src dst : L} {π : List (PTSTransition n L)}
    (hbp : P.IsBasicPath src dst π) :
    π.length ≤ Fintype.card L + 1 := by
  have hnodup := internalVertices_nodup_of_basicPath hcut hbp
  have hcard : (internalVertices π).length ≤ Fintype.card L := hnodup.length_le_card
  have hlen := length_internalVertices π
  omega

private def listsOfTransitionsUpTo {n : ℕ} {L : Type} (ts : List (PTSTransition n L)) :
    ℕ → List (List (PTSTransition n L))
  | 0 => [[]]
  | k + 1 =>
    let prev := listsOfTransitionsUpTo ts k
    prev ++ ts.flatMap fun τ ↦ prev.map fun p ↦ τ :: p

/-- Every PTS with a valid cutset over a finite location set has a finite enumeration of all
basic paths (bounded by length `Fintype.card L + 1`). -/
theorem PTS.IsCutset.exists_list_basicPaths {n : ℕ} {L : Type} [Finite L]
    {P : PTS n L} (hcut : P.IsCutset) :
    ∃ B : List (L × L × List (PTSTransition n L)),
      ∀ src dst π, P.IsBasicPath src dst π ↔ (src, dst, π) ∈ B := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have hmem_listsUpTo : ∀ (k : ℕ) (p : List (PTSTransition n L)),
      p.length ≤ k → (∀ τ ∈ p, τ ∈ P.transitions) → p ∈ listsOfTransitionsUpTo P.transitions k := by
    intro k
    induction k with
    | zero =>
      intro p hlen _
      cases p with
      | nil => simp [listsOfTransitionsUpTo]
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro p hlen hall
      cases p with
      | nil =>
        rw [listsOfTransitionsUpTo]
        exact List.mem_append_left _ (ih [] (Nat.zero_le k) (by simp))
      | cons τ rest =>
        simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
        rw [listsOfTransitionsUpTo]
        apply List.mem_append_right
        rw [List.mem_flatMap]
        refine ⟨τ, hall τ (List.mem_cons_self ..), ?_⟩
        rw [List.mem_map]
        exact ⟨rest, ih rest hlen fun t ht ↦ hall t (List.mem_cons_of_mem _ ht), rfl⟩
  have hchain_mem : ∀ a b p, P.IsChain a b p → ∀ τ ∈ p, τ ∈ P.transitions := by
    intro a b p
    induction p generalizing a with
    | nil => intro _ _ ht; simp at ht
    | cons τ rest ih =>
      rintro ⟨hmem, _, hrest⟩ t ht
      rcases List.mem_cons.1 ht with rfl | ht'
      · exact hmem
      · exact ih τ.dst hrest t ht'
  let locs : List L := (Finset.univ : Finset L).toList
  let allCandidates : List (L × L × List (PTSTransition n L)) :=
    locs.flatMap fun src ↦ locs.flatMap fun dst ↦
      (listsOfTransitionsUpTo P.transitions (Fintype.card L + 1)).map fun π ↦ (src, dst, π)
  refine ⟨allCandidates.filter fun x ↦ decide (P.IsBasicPath x.1 x.2.1 x.2.2), fun src dst π ↦ ?_⟩
  rw [List.mem_filter, decide_eq_true_iff]
  constructor
  · intro hbp
    refine ⟨?_, hbp⟩
    simp only [allCandidates, List.mem_flatMap, List.mem_map]
    refine ⟨src, Finset.mem_toList.2 (Finset.mem_univ src), dst,
      Finset.mem_toList.2 (Finset.mem_univ dst), π, ?_, rfl⟩
    exact hmem_listsUpTo _ π (hcut.basicPath_length_le hbp)
      (hchain_mem src dst π hbp.2.2.1)
  · exact fun h ↦ h.2

/-- A finite **run** `⟨(ℓᵢ, valᵢ)⟩_{i=0}^m` of a PTS (`main.tex:433-441`). -/
structure PTS.Run {n : ℕ} {L : Type} (P : PTS n L) where
  /-- Number of steps `m`. -/
  len : ℕ
  /-- Sequence of locations `ℓ₀, …, ℓₘ`. -/
  loc : Fin (len + 1) → L
  /-- Sequence of variable valuations `val₀, …, valₘ`. -/
  val : Fin (len + 1) → (Fin n → ℝ)
  /-- Run starts at initial location `ℓ₀`. -/
  init_loc : loc 0 = P.loc₀
  /-- Initial valuation satisfies precondition `θ₀`. -/
  init_val : PolyDNF.eval (val 0) P.theta₀
  /-- Each step follows a transition `τ ∈ 𝒯` whose relation holds on `(valᵢ, valᵢ₊₁)`. -/
  step : ∀ i : Fin len, ∃ τ ∈ P.transitions,
    τ.src = loc i.castSucc ∧ τ.dst = loc i.succ ∧
    PolyDNF.eval (Fin.append (val i.castSucc) (val i.succ)) τ.rel

/-- A run is **valid** iff every state at a cutpoint satisfies its invariant (`main.tex:443`). -/
def PTS.Run.IsValid {n : ℕ} {L : Type} {P : PTS n L} (R : P.Run) : Prop :=
  ∀ i : Fin (R.len + 1), R.loc i ∈ P.cutset → PolyDNF.eval (R.val i) (P.inv (R.loc i))

/-- A PTS is **valid** iff every run is valid (`main.tex:445`). -/
def PTS.IsValid {n : ℕ} {L : Type} (P : PTS n L) : Prop :=
  ∀ R : P.Run, R.IsValid

/-- A PTS is **inductively valid** iff it satisfies Initiation, Consecution, and Finalization
along all basic paths (`main.tex:447-452`). -/
structure PTS.IsInductivelyValid {n : ℕ} {L : Type} (P : PTS n L) : Prop where
  /-- Initiation: from `ℓ₀` to any cutpoint `ℓ` along a basic path. -/
  initiation : ∀ (l : L) (π : List (PTSTransition n L)),
    P.IsBasicPath P.loc₀ l π →
    ∀ v v' : Fin n → ℝ, PolyDNF.eval v P.theta₀ → PTS.PathRel π v v' →
      PolyDNF.eval v' (P.inv l)
  /-- Consecution: from any cutpoint `ℓ` to any cutpoint `ℓ'` along a basic path. -/
  consecution : ∀ (l l' : L) (π : List (PTSTransition n L)),
    P.IsBasicPath l l' π →
    ∀ v v' : Fin n → ℝ, PolyDNF.eval v (P.inv l) → PTS.PathRel π v v' →
      PolyDNF.eval v' (P.inv l')
  /-- Finalization: from any cutpoint `ℓ` to `ℓ_f` along a basic path. -/
  finalization : ∀ (l : L) (π : List (PTSTransition n L)),
    P.IsBasicPath l P.locf π →
    ∀ v v' : Fin n → ℝ, PolyDNF.eval v (P.inv l) → PTS.PathRel π v v' →
      PolyDNF.eval v' P.thetaf

theorem PTS.isInductivelyValid_iff {n : ℕ} {L : Type} (P : PTS n L) :
    P.IsInductivelyValid ↔
      ∀ (l l' : L) (π : List (PTSTransition n L)),
        P.IsBasicPath l l' π →
        ∀ v v' : Fin n → ℝ, PolyDNF.eval v (P.inv l) → PTS.PathRel π v v' →
          PolyDNF.eval v' (P.inv l') :=
  ⟨fun h ↦ h.consecution,
   fun h ↦ ⟨fun l π hbp v v' h0 hrel ↦ h P.loc₀ l π hbp v v' (P.inv_loc₀.symm ▸ h0) hrel,
     h, fun l π hbp v v' hv hrel ↦ P.inv_locf ▸ h l P.locf π hbp v v' hv hrel⟩⟩

/-- **Section 2 Soundness of Inductive Validity (`main.tex:453`)**: every inductively valid
polynomial transition system is valid. -/
theorem PTS.IsInductivelyValid.isValid {n : ℕ} {L : Type} {P : PTS n L}
    (hind : P.IsInductivelyValid) : P.IsValid := by
  classical
  intro R i
  -- Prove by strong induction on `k = i.1`.
  suffices hstrong : ∀ k : ℕ, (hk : k < R.len + 1) →
      R.loc ⟨k, hk⟩ ∈ P.cutset → PolyDNF.eval (R.val ⟨k, hk⟩) (P.inv (R.loc ⟨k, hk⟩)) from
    hstrong i.1 i.2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hcut_k
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h0 : (⟨0, hk⟩ : Fin (R.len + 1)) = 0 := rfl
      rw [h0, R.init_loc, P.inv_loc₀]
      exact R.init_val
    · -- Let `j < k` be the largest index `< k` with `R.loc j ∈ P.cutset`.
      let S : Finset ℕ := (Finset.range k).filter fun m ↦
        ∃ hm : m < R.len + 1, R.loc ⟨m, hm⟩ ∈ P.cutset
      have h0S : 0 ∈ S := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨hk_pos, Nat.zero_lt_succ R.len, ?_⟩
        change R.loc 0 ∈ P.cutset
        rw [R.init_loc]; exact P.loc₀_mem_cutset
      let j : ℕ := S.max' ⟨0, h0S⟩
      have hjS : j ∈ S := Finset.max'_mem S ⟨0, h0S⟩
      have hjk : j < k := Finset.mem_range.1 (Finset.mem_filter.1 hjS).1
      obtain ⟨hj_lt, hcut_j⟩ := (Finset.mem_filter.1 hjS).2
      have hno_between : ∀ m : ℕ, j < m → m < k → (hm : m < R.len + 1) →
          R.loc ⟨m, hm⟩ ∉ P.cutset := by
        intro m hjm hmk hm hmc
        have hmS : m ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hmk, hm, hmc⟩
        have hle : m ≤ j := Finset.le_max' S m hmS
        omega
      -- Build the transition chain `π` from `j` to `k` by induction on `d = k - j`.
      have hbuild : ∀ (d a : ℕ) (ha : a < R.len + 1) (hb : a + d < R.len + 1),
          (∀ m, a < m → m < a + d → (hm : m < R.len + 1) → R.loc ⟨m, hm⟩ ∉ P.cutset) →
          ∃ π : List (PTSTransition n L),
            π.length = d ∧
            P.IsChain (R.loc ⟨a, ha⟩) (R.loc ⟨a + d, hb⟩) π ∧
            (∀ v ∈ internalVertices π, v ∉ P.cutset) ∧
            PTS.PathRel π (R.val ⟨a, ha⟩) (R.val ⟨a + d, hb⟩) := by
        intro d
        induction d with
        | zero =>
          intro a ha hb _
          refine ⟨[], rfl, ?_, by simp [internalVertices], ?_⟩
          · congr 1
          · congr 1
        | succ d ihd =>
          intro a ha hb hmid
          have ha_len : a < R.len := by omega
          have ha1 : a + 1 < R.len + 1 := by omega
          obtain ⟨τ, hτmem, hτsrc, hτdst, hτrel⟩ := R.step ⟨a, ha_len⟩
          have hmid' : ∀ m, a + 1 < m → m < a + 1 + d → (hm : m < R.len + 1) →
              R.loc ⟨m, hm⟩ ∉ P.cutset := fun m h1 h2 hm ↦ hmid m (by omega) (by omega) hm
          obtain ⟨rest, hlen_r, hch_r, hint_r, hrel_r⟩ :=
            ihd (a + 1) ha1 (by omega) hmid'
          have hdst_eq : R.loc ⟨a + 1 + d, by omega⟩ = R.loc ⟨a + (d + 1), hb⟩ := by
            congr 1; exact Fin.ext (by dsimp; omega)
          have hval_eq : R.val ⟨a + 1 + d, by omega⟩ = R.val ⟨a + (d + 1), hb⟩ := by
            congr 1; exact Fin.ext (by dsimp; omega)
          rw [hdst_eq] at hch_r
          rw [hval_eq] at hrel_r
          have hτsrc' : τ.src = R.loc ⟨a, ha⟩ := hτsrc
          have hτdst' : τ.dst = R.loc ⟨a + 1, ha1⟩ := hτdst
          refine ⟨τ :: rest, by simp [hlen_r], ⟨hτmem, hτsrc', hτdst'.symm ▸ hch_r⟩, ?_,
            ⟨R.val ⟨a + 1, ha1⟩, hτrel, hrel_r⟩⟩
          intro v hv
          cases rest with
          | nil => simp [internalVertices] at hv
          | cons τ₂ rest₂ =>
            simp only [internalVertices, List.mem_cons] at hv
            rcases hv with rfl | hv'
            · rw [hτdst']
              have hd_pos : 0 < d := by simp at hlen_r; omega
              exact hmid (a + 1) (by omega) (by omega) ha1
            · exact hint_r v hv'
      obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le (le_of_lt hjk)
      have hmid_d : ∀ m, j < m → m < j + d → (hm : m < R.len + 1) →
          R.loc ⟨m, hm⟩ ∉ P.cutset := fun m h1 h2 hm ↦ hno_between m h1 (by omega) hm
      obtain ⟨π, _, hch, hint, hrel⟩ := hbuild d j hj_lt (by omega) hmid_d
      have hloc_k : R.loc ⟨j + d, by omega⟩ = R.loc ⟨k, hk⟩ := by
        congr 1; exact Fin.ext hd_eq.symm
      have hval_k : R.val ⟨j + d, by omega⟩ = R.val ⟨k, hk⟩ := by
        congr 1; exact Fin.ext hd_eq.symm
      rw [hloc_k] at hch
      rw [hval_k] at hrel
      have hbp : P.IsBasicPath (R.loc ⟨j, hj_lt⟩) (R.loc ⟨k, hk⟩) π :=
        ⟨hcut_j, hcut_k, hch, hint⟩
      exact hind.consecution _ _ π hbp _ _ (ih j hjk hj_lt hcut_j) hrel

end TransitionSystems

/-! ### Part 3: Symbolic Polynomials, Templates, SPTS, and TBSP -/

section SymbolicTransitionSystems

/-- A **symbolic polynomial** over `(𝕍, 𝕋)` is an element of `(ℝ[𝕋])[𝕍]` (`main.tex:473`). -/
abbrev SymPoly (n m : ℕ) : Type := MvPolynomial (Fin n) (MvPolynomial (Fin m) ℝ)

/-- A symbolic polynomial is a **template** if every coefficient polynomial in `ℝ[𝕋]` has degree
at most `1` (`main.tex:473`). -/
def SymPoly.IsTemplate {n m : ℕ} (p : SymPoly n m) : Prop :=
  ∀ α : Fin n →₀ ℕ, MvPolynomial.totalDegree (p.coeff α) ≤ 1

/-- Instantiate a symbolic polynomial at a template valuation `tval : Fin m → ℝ`
(`main.tex:494`). -/
@[expose] noncomputable def SymPoly.instantiate {n m : ℕ} (tval : Fin m → ℝ) :
    SymPoly n m →+* MvPolynomial (Fin n) ℝ :=
  MvPolynomial.map (MvPolynomial.eval tval)

@[simp]
theorem SymPoly.instantiate_C {n m : ℕ} (tval : Fin m → ℝ) (c : MvPolynomial (Fin m) ℝ) :
    SymPoly.instantiate (n := n) tval (C c) = C (MvPolynomial.eval tval c) :=
  MvPolynomial.map_C _ _

@[simp]
theorem SymPoly.instantiate_X {n m : ℕ} (tval : Fin m → ℝ) (i : Fin n) :
    SymPoly.instantiate tval (X i : SymPoly n m) = X i :=
  MvPolynomial.map_X _ _

theorem SymPoly.instantiate_eq_map {n m : ℕ} (tval : Fin m → ℝ) (p : SymPoly n m) :
    SymPoly.instantiate tval p = MvPolynomial.map (MvPolynomial.eval tval) p :=
  rfl

/-- A symbolic polynomial inequality `p ⋈ 0`. -/
@[ext]
structure SymIneq (n m : ℕ) where
  /-- Symbolic polynomial `p ∈ (ℝ[𝕋])[𝕍]`. -/
  poly : SymPoly n m
  /-- Comparison operator (`≥` or `>`). -/
  op : CmpOp

/-- Instantiate a symbolic inequality at `tval`. -/
@[expose] noncomputable def SymIneq.instantiate {n m : ℕ} (tval : Fin m → ℝ)
    (e : SymIneq n m) : PolyIneq n :=
  ⟨SymPoly.instantiate tval e.poly, e.op⟩

@[simp]
theorem SymIneq.instantiate_poly {n m : ℕ} (tval : Fin m → ℝ) (e : SymIneq n m) :
    (e.instantiate tval).poly = SymPoly.instantiate tval e.poly :=
  rfl

@[simp]
theorem SymIneq.instantiate_op {n m : ℕ} (tval : Fin m → ℝ) (e : SymIneq n m) :
    (e.instantiate tval).op = e.op :=
  rfl

/-- A symbolic conjunction (cube) of inequalities. -/
abbrev SymCube (n m : ℕ) : Type := List (SymIneq n m)

/-- A symbolic DNF assertion. -/
abbrev SymDNF (n m : ℕ) : Type := List (SymCube n m)

/-- Instantiate a symbolic DNF at `tval`. -/
@[expose] noncomputable def SymDNF.instantiate {n m : ℕ} (tval : Fin m → ℝ)
    (d : SymDNF n m) : PolyDNF n :=
  d.map fun c ↦ c.map (SymIneq.instantiate tval)

@[simp]
theorem SymDNF.instantiate_nil {n m : ℕ} (tval : Fin m → ℝ) :
    SymDNF.instantiate tval ([] : SymDNF n m) = [] :=
  rfl

@[simp]
theorem SymDNF.instantiate_cons {n m : ℕ} (tval : Fin m → ℝ)
    (c : SymCube n m) (d : SymDNF n m) :
    SymDNF.instantiate tval (c :: d) =
      c.map (SymIneq.instantiate tval) :: SymDNF.instantiate tval d :=
  rfl

theorem SymDNF.instantiate_eq_map {n m : ℕ} (tval : Fin m → ℝ) (d : SymDNF n m) :
    SymDNF.instantiate tval d = d.map fun c ↦ c.map (SymIneq.instantiate tval) :=
  rfl

/-- A transition of a Sketch Polynomial Transition System (`main.tex:478`). -/
@[ext]
structure SymTransition (n m : ℕ) (L : Type) where
  /-- Source location `ℓ`. -/
  src : L
  /-- Target location `ℓ'`. -/
  dst : L
  /-- Symbolic transition relation over `(𝕍 ∪ 𝕍', 𝕋)`. -/
  rel : SymDNF (n + n) m

/-- Instantiate a symbolic transition at a template valuation `tval`. -/
@[expose] noncomputable def SymTransition.instantiate {n m : ℕ} {L : Type} (tval : Fin m → ℝ)
    (τ : SymTransition n m L) : PTSTransition n L :=
  ⟨τ.src, τ.dst, SymDNF.instantiate tval τ.rel⟩

@[simp]
theorem SymTransition.instantiate_src {n m : ℕ} {L : Type} (tval : Fin m → ℝ)
    (τ : SymTransition n m L) : (τ.instantiate tval).src = τ.src :=
  rfl

@[simp]
theorem SymTransition.instantiate_dst {n m : ℕ} {L : Type} (tval : Fin m → ℝ)
    (τ : SymTransition n m L) : (τ.instantiate tval).dst = τ.dst :=
  rfl

@[simp]
theorem SymTransition.instantiate_rel {n m : ℕ} {L : Type} (tval : Fin m → ℝ)
    (τ : SymTransition n m L) : (τ.instantiate tval).rel = SymDNF.instantiate tval τ.rel :=
  rfl

/-- A **Sketch Polynomial Transition System (SPTS)**
`Γ = (𝕍, 𝕋, 𝕃, ℓ₀, θ₀, ℓ_f, θ_f, 𝒯, 𝕀)` (`main.tex:475-480`). -/
structure SPTS (n m : ℕ) (L : Type) where
  /-- Initial location `ℓ₀`. -/
  loc₀ : L
  /-- Final location `ℓ_f`. -/
  locf : L
  /-- Symbolic initial assertion `θ₀`. -/
  theta₀ : SymDNF n m
  /-- Symbolic final assertion `θ_f`. -/
  thetaf : SymDNF n m
  /-- Finite list of symbolic transitions `𝒯`. -/
  transitions : List (SymTransition n m L)
  /-- Designated cutset `𝒞 ⊆ 𝕃`. -/
  cutset : Finset L
  /-- Symbolic invariant map `𝕀`. -/
  inv : L → SymDNF n m
  /-- `ℓ₀ ∈ 𝒞`. -/
  loc₀_mem_cutset : loc₀ ∈ cutset
  /-- `ℓ_f ∈ 𝒞`. -/
  locf_mem_cutset : locf ∈ cutset
  /-- `𝕀(ℓ₀) = θ₀`. -/
  inv_loc₀ : inv loc₀ = theta₀
  /-- `𝕀(ℓ_f) = θ_f`. -/
  inv_locf : inv locf = thetaf

/-- Instantiate an SPTS `Γ` at a template valuation `tval : Fin m → ℝ` to obtain a concrete
PTS `Γ^{val_𝕋}` (`main.tex:494`). -/
@[expose] noncomputable def SPTS.instantiate {n m : ℕ} {L : Type}
    (Γ : SPTS n m L) (tval : Fin m → ℝ) : PTS n L where
  loc₀ := Γ.loc₀
  locf := Γ.locf
  theta₀ := SymDNF.instantiate tval Γ.theta₀
  thetaf := SymDNF.instantiate tval Γ.thetaf
  transitions := Γ.transitions.map (SymTransition.instantiate tval)
  cutset := Γ.cutset
  inv := fun l ↦ SymDNF.instantiate tval (Γ.inv l)
  loc₀_mem_cutset := Γ.loc₀_mem_cutset
  locf_mem_cutset := Γ.locf_mem_cutset
  inv_loc₀ := by rw [Γ.inv_loc₀]
  inv_locf := by rw [Γ.inv_locf]

@[simp]
theorem SPTS.instantiate_loc₀ {n m : ℕ} {L : Type} (Γ : SPTS n m L) (tval : Fin m → ℝ) :
    (Γ.instantiate tval).loc₀ = Γ.loc₀ :=
  rfl

@[simp]
theorem SPTS.instantiate_locf {n m : ℕ} {L : Type} (Γ : SPTS n m L) (tval : Fin m → ℝ) :
    (Γ.instantiate tval).locf = Γ.locf :=
  rfl

@[simp]
theorem SPTS.instantiate_transitions {n m : ℕ} {L : Type} (Γ : SPTS n m L) (tval : Fin m → ℝ) :
    (Γ.instantiate tval).transitions = Γ.transitions.map (SymTransition.instantiate tval) :=
  rfl

@[simp]
theorem SPTS.instantiate_cutset {n m : ℕ} {L : Type} (Γ : SPTS n m L) (tval : Fin m → ℝ) :
    (Γ.instantiate tval).cutset = Γ.cutset :=
  rfl

@[simp]
theorem SPTS.instantiate_inv {n m : ℕ} {L : Type} (Γ : SPTS n m L) (tval : Fin m → ℝ) (l : L) :
    (Γ.instantiate tval).inv l = SymDNF.instantiate tval (Γ.inv l) :=
  rfl

/-- **TBSP (Template-Based Synthesis over Polynomial programs)** (`main.tex:494`): an SPTS `Γ`
is solvable iff there exists a real valuation `tval : Fin m → ℝ` making `Γ.instantiate tval`
an inductively valid PTS. -/
def SPTS.IsSolvable {n m : ℕ} {L : Type} (Γ : SPTS n m L) : Prop :=
  ∃ tval : Fin m → ℝ, (Γ.instantiate tval).IsInductivelyValid

theorem SPTS.isSolvable_iff {n m : ℕ} {L : Type} (Γ : SPTS n m L) :
    Γ.IsSolvable ↔ ∃ tval : Fin m → ℝ, (Γ.instantiate tval).IsInductivelyValid :=
  Iff.rfl

/-- All assertions and transition relations of an SPTS use only template (degree `≤ 1` in `𝕋`)
symbolic polynomials (`main.tex:477-478`). -/
def SPTS.AllTemplates {n m : ℕ} {L : Type} (Γ : SPTS n m L) : Prop :=
  (∀ l ∈ Γ.cutset, ∀ c ∈ Γ.inv l, ∀ e ∈ c, e.poly.IsTemplate) ∧
  (∀ τ ∈ Γ.transitions, ∀ c ∈ τ.rel, ∀ e ∈ c, e.poly.IsTemplate)

end SymbolicTransitionSystems

/-! ### Part 4: Step 2 — Standard Entailment Constraints -/

section Step2

/-- A standard entailment constraint `f₁ ⋈₁ 0 ∧ … ∧ fᵣ ⋈ᵣ 0 ⇒ f ⋈ 0` (`main.tex:535`). -/
@[ext]
structure StandardConstraint (n : ℕ) where
  /-- Conjunctive left-hand-side inequalities `f₁ ⋈₁ 0, …, fᵣ ⋈ᵣ 0`. -/
  lhs : List (PolyIneq n)
  /-- Single right-hand-side inequality `f ⋈ 0`. -/
  rhs : PolyIneq n

/-- The LHS inequalities of a standard constraint as a `PolySystem`. -/
@[expose] def StandardConstraint.lhsSystem {n : ℕ} (c : StandardConstraint n) :
    PolySystem n c.lhs.length :=
  fun i ↦ c.lhs[i.1]

@[simp]
theorem StandardConstraint.lhsSystem_apply {n : ℕ} (c : StandardConstraint n)
    (i : Fin c.lhs.length) :
    c.lhsSystem i = c.lhs[i.1] :=
  rfl

/-- Validity of a standard constraint over all `x : Fin n → ℝ`. -/
def StandardConstraint.Holds {n : ℕ} (c : StandardConstraint n) : Prop :=
  c.lhsSystem.Entails c.rhs

theorem StandardConstraint.holds_iff_entails {n : ℕ} (c : StandardConstraint n) :
    c.Holds ↔ c.lhsSystem.Entails c.rhs :=
  Iff.rfl

theorem StandardConstraint.holds_iff {n : ℕ} (c : StandardConstraint n) :
    c.Holds ↔ ∀ x : Fin n → ℝ, PolyCube.eval x c.lhs → c.rhs.Satisfies x := by
  rw [StandardConstraint.Holds, PolySystem.entails_iff]
  constructor
  · intro h x hx
    apply h x
    rw [PolySystem.mem_sat_iff]
    intro i
    exact (PolyIneq.satisfies_iff _ _).1 (hx c.lhs[i.1] (List.getElem_mem i.2))
  · intro h x hx
    rw [PolySystem.mem_sat_iff] at hx
    apply h x
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    exact (PolyIneq.satisfies_iff _ _).2 (hx ⟨i, hi⟩)

/-- Bounding inequalities `xⱼ + M ≥ 0` and `M - xⱼ ≥ 0` for all `j : Fin n` (`main.tex:977`). -/
@[expose] noncomputable def boundIneqs (n : ℕ) (M : ℝ) : List (PolyIneq n) :=
  (List.finRange n).flatMap fun j ↦ [⟨X j + C M, .ge⟩, ⟨C M - X j, .ge⟩]

theorem boundIneqs_eq_flatMap (n : ℕ) (M : ℝ) :
    boundIneqs n M = (List.finRange n).flatMap fun j ↦ [⟨X j + C M, .ge⟩, ⟨C M - X j, .ge⟩] :=
  rfl

theorem eval_boundIneqs_iff {n : ℕ} (M : ℝ) (x : Fin n → ℝ) :
    PolyCube.eval x (boundIneqs n M) ↔ ∀ j : Fin n, -M ≤ x j ∧ x j ≤ M := by
  simp only [PolyCube.eval, boundIneqs, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h j
    have h1 := h ⟨X j + C M, .ge⟩ ⟨j, Or.inl rfl⟩
    have h2 := h ⟨C M - X j, .ge⟩ ⟨j, Or.inr rfl⟩
    simp only [PolyIneq.satisfies_iff, CmpOp.holds_ge, map_add, map_sub, eval_X, eval_C] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro h e ⟨j, rfl | rfl⟩
    · simp only [PolyIneq.satisfies_iff, CmpOp.holds_ge, map_add, eval_X, eval_C]
      linarith [(h j).1]
    · simp only [PolyIneq.satisfies_iff, CmpOp.holds_ge, map_sub, eval_X, eval_C]
      linarith [(h j).2]

/-- Append the boundedness box `-M ≤ xⱼ ≤ M` to the LHS of a standard constraint
(`main.tex:977`). -/
@[expose] noncomputable def StandardConstraint.withBound {n : ℕ} (M : ℝ)
    (c : StandardConstraint n) : StandardConstraint n :=
  ⟨c.lhs ++ boundIneqs n M, c.rhs⟩

@[simp]
theorem StandardConstraint.withBound_lhs {n : ℕ} (M : ℝ) (c : StandardConstraint n) :
    (c.withBound M).lhs = c.lhs ++ boundIneqs n M :=
  rfl

@[simp]
theorem StandardConstraint.withBound_rhs {n : ℕ} (M : ℝ) (c : StandardConstraint n) :
    (c.withBound M).rhs = c.rhs :=
  rfl

theorem StandardConstraint.holds_withBound_iff {n : ℕ} (M : ℝ) (c : StandardConstraint n) :
    (c.withBound M).Holds ↔
      ∀ x : Fin n → ℝ, (∀ j, -M ≤ x j ∧ x j ≤ M) → PolyCube.eval x c.lhs → c.rhs.Satisfies x := by
  rw [StandardConstraint.holds_iff]
  constructor
  · intro h x hbox hlhs
    apply h x
    intro e he
    rcases List.mem_append.1 he with h1 | h2
    · exact hlhs e h1
    · exact (eval_boundIneqs_iff M x).2 hbox e h2
  · intro h x hall
    apply h x
    · exact (eval_boundIneqs_iff M x).1 fun e he ↦ hall e (List.mem_append_right _ he)
    · exact fun e he ↦ hall e (List.mem_append_left _ he)

/-- Convert a single-cube implication `C ⇒ rhs` (where `rhs` is a DNF) into an equivalent list of
standard entailment constraints (`main.tex:535`). When `rhs = [D]` is a single cube, this emits
exactly `(C, α)` for each `α ∈ D` with no extra negated literals. -/
@[expose] noncomputable def cubeImpliesDNFToStd {n : ℕ} (lhs : PolyCube n) :
    PolyDNF n → List (StandardConstraint n)
  | [] => [⟨lhs, ⟨-1, .ge⟩⟩]
  | [D] => D.map fun e ↦ ⟨lhs, e⟩
  | D :: D₂ :: rest =>
    D.flatMap fun e ↦ cubeImpliesDNFToStd (lhs ++ [e.neg]) (D₂ :: rest)

@[simp]
theorem cubeImpliesDNFToStd_singleton {n : ℕ} (lhs D : PolyCube n) :
    cubeImpliesDNFToStd lhs [D] = D.map fun e ↦ ⟨lhs, e⟩ :=
  rfl

theorem forall_holds_cubeImpliesDNFToStd_iff {n : ℕ} (lhs : PolyCube n) (rhs : PolyDNF n) :
    (∀ c ∈ cubeImpliesDNFToStd lhs rhs, c.Holds) ↔
      ∀ x : Fin n → ℝ, PolyCube.eval x lhs → PolyDNF.eval x rhs := by
  induction rhs generalizing lhs with
  | nil =>
    simp only [cubeImpliesDNFToStd, List.mem_singleton, forall_eq, StandardConstraint.holds_iff,
      PolyIneq.satisfies_iff, CmpOp.holds_ge, map_neg, map_one, PolyDNF.eval, List.not_mem_nil,
      false_and, exists_false]
    constructor
    · intro h x hx; linarith [h x hx]
    · intro h x hx; exact False.elim (h x hx)
  | cons D rest ih =>
    cases rest with
    | nil =>
      simp only [cubeImpliesDNFToStd, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, StandardConstraint.holds_iff, PolyDNF.eval, List.mem_singleton,
        exists_eq_left, PolyCube.eval]
      exact ⟨fun h x hx e he ↦ h e he x hx, fun h e he x hx ↦ h x hx e he⟩
    | cons D₂ rest₂ =>
      simp only [cubeImpliesDNFToStd, List.mem_flatMap, forall_exists_index, and_imp]
      constructor
      · intro h x hx
        by_cases hD : PolyCube.eval x D
        · exact ⟨D, List.mem_cons_self .., hD⟩
        · simp only [PolyCube.eval] at hD
          push Not at hD
          rcases hD with ⟨e, he, hne⟩
          have hsub : ∀ c ∈ cubeImpliesDNFToStd (lhs ++ [e.neg]) (D₂ :: rest₂), c.Holds :=
            fun c hc ↦ h c e he hc
          have hx' : PolyCube.eval x (lhs ++ [e.neg]) := by
            intro e' he'
            rcases List.mem_append.1 he' with h1 | h2
            · exact hx e' h1
            · rw [List.mem_singleton.1 h2]
              exact (PolyIneq.satisfies_neg_iff e x).2 hne
          rcases (ih (lhs ++ [e.neg])).1 hsub x hx' with ⟨C, hC, hxC⟩
          exact ⟨C, List.mem_cons_of_mem _ hC, hxC⟩
      · intro h c e he hc
        refine (ih (lhs ++ [e.neg])).2 (fun x hx' ↦ ?_) c hc
        have hx : PolyCube.eval x lhs := fun e' he' ↦ hx' e' (List.mem_append_left _ he')
        have hne : ¬ e.Satisfies x :=
          (PolyIneq.satisfies_neg_iff e x).1 (hx' e.neg (List.mem_append_right _ (by simp)))
        rcases h x hx with ⟨C, hC, hxC⟩
        rcases List.mem_cons.1 hC with rfl | hC'
        · exact False.elim (hne (hxC e he))
        · exact ⟨C, hC', hxC⟩

/-- Convert a DNF implication `lhs ⇒ rhs` into an equivalent list of standard entailment
constraints (`main.tex:535`). -/
@[expose] noncomputable def dnfImpliesToStd {n : ℕ} (lhs rhs : PolyDNF n) :
    List (StandardConstraint n) :=
  lhs.flatMap fun c ↦ cubeImpliesDNFToStd c rhs

theorem dnfImpliesToStd_eq_flatMap {n : ℕ} (lhs rhs : PolyDNF n) :
    dnfImpliesToStd lhs rhs = lhs.flatMap fun c ↦ cubeImpliesDNFToStd c rhs :=
  rfl

theorem forall_holds_dnfImpliesToStd_iff {n : ℕ} (lhs rhs : PolyDNF n) :
    (∀ c ∈ dnfImpliesToStd lhs rhs, c.Holds) ↔
      ∀ x : Fin n → ℝ, PolyDNF.eval x lhs → PolyDNF.eval x rhs := by
  simp only [dnfImpliesToStd, List.mem_flatMap, forall_exists_index, and_imp]
  constructor
  · rintro h x ⟨C, hC, hxC⟩
    exact (forall_holds_cubeImpliesDNFToStd_iff C rhs).1 (fun c hc ↦ h c C hC hc) x hxC
  · intro h c C hC hc
    exact (forall_holds_cubeImpliesDNFToStd_iff C rhs).2 (fun x hxC ↦ h x ⟨C, hC, hxC⟩) c hc

/-- Variable embedding of state `k` (out of `m + 1` states `0, …, m`) into `Fin ((m + 1) * n)`. -/
@[expose] def stateVar {n m : ℕ} (k : Fin (m + 1)) (j : Fin n) : Fin ((m + 1) * n) :=
  ⟨k.1 * n + j.1, by
    have hk : k.1 + 1 ≤ m + 1 := k.2
    have hmul : (k.1 + 1) * n ≤ (m + 1) * n := Nat.mul_le_mul_right n hk
    linarith [j.2]⟩

@[simp]
theorem stateVar_val {n m : ℕ} (k : Fin (m + 1)) (j : Fin n) :
    (stateVar (n := n) (m := m) k j).1 = k.1 * n + j.1 :=
  rfl

/-- Variable embedding of transition step `k` (states `k` and `k + 1`) into `Fin ((m + 1) * n)`. -/
@[expose] def stepVar {n m : ℕ} (k : Fin m) : Fin (n + n) → Fin ((m + 1) * n) :=
  Fin.append (stateVar k.castSucc) (stateVar k.succ)

@[simp]
theorem stepVar_castAdd {n m : ℕ} (k : Fin m) (a : Fin n) :
    stepVar (n := n) (m := m) k (Fin.castAdd n a) = stateVar k.castSucc a :=
  Fin.append_left _ _ a

theorem stepVar_natAdd {n m : ℕ} (k : Fin m) (b : Fin n) :
    stepVar (n := n) (m := m) k (Fin.natAdd n b) = stateVar k.succ b :=
  Fin.append_right _ _ b

/-- Extract the `k`-th state valuation from a trajectory vector `X : Fin ((m + 1) * n) → ℝ`. -/
@[expose] def trajState {n m : ℕ} (X : Fin ((m + 1) * n) → ℝ) (k : Fin (m + 1)) : Fin n → ℝ :=
  fun j ↦ X (stateVar k j)

/-- Assemble a sequence of `m + 1` valuations `V : Fin (m + 1) → Fin n → ℝ` into a single
trajectory vector `Fin ((m + 1) * n) → ℝ`. -/
@[expose] def assembleTraj {n m : ℕ} (V : Fin (m + 1) → Fin n → ℝ) : Fin ((m + 1) * n) → ℝ :=
  fun idx ↦
    if hn : 0 < n then
      V ⟨idx.1 / n, Nat.div_lt_of_lt_mul (by have := idx.2; linarith [Nat.mul_comm (m + 1) n])⟩
        ⟨idx.1 % n, Nat.mod_lt _ hn⟩
    else 0

private theorem trajState_assembleTraj {n m : ℕ} (V : Fin (m + 1) → Fin n → ℝ)
    (k : Fin (m + 1)) :
    trajState (assembleTraj V) k = V k := by
  ext j
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j)
  simp only [trajState, assembleTraj, hn, dite_true, stateVar]
  have hdiv : (k.1 * n + j.1) / n = k.1 := by
    rw [mul_comm k.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.2, add_zero]
  have hmod : (k.1 * n + j.1) % n = j.1 := by
    rw [mul_comm k.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  congr 1 <;> exact Fin.ext (by assumption)

private theorem trajState_comp_stepVar {n m : ℕ} (X : Fin ((m + 1) * n) → ℝ) (k : Fin m) :
    X ∘ stepVar k = Fin.append (trajState X k.castSucc) (trajState X k.succ) := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp [stepVar, trajState, Fin.append_left]
  · change X (Fin.append (stateVar k.castSucc) (stateVar k.succ) (Fin.natAdd n j)) =
      Fin.append (trajState X k.castSucc) (trajState X k.succ) (Fin.natAdd n j)
    rw [Fin.append_right, Fin.append_right]
    rfl

/-- Path-relation premise over `Fin ((π.length + 1) * n)` asserting `v₀ ⊨ I(src)` and
`(v_k, v_{k+1}) ⊨ τ_k.rel` for each step `k < π.length`. -/
@[expose] noncomputable def basicPathPremise {n : ℕ} {L : Type} (P : PTS n L) (src : L)
    (π : List (PTSTransition n L)) : PolyDNF ((π.length + 1) * n) :=
  let initDNF := PolyDNF.rename (stateVar (m := π.length) 0) (P.inv src)
  (List.finRange π.length).foldl
    (fun acc k ↦ PolyDNF.and acc (PolyDNF.rename (stepVar k) (π[k.1]).rel))
    initDNF

/-- Path target assertion `v_m ⊨ I(dst)` over `Fin ((π.length + 1) * n)`. -/
@[expose] noncomputable def basicPathTarget {n : ℕ} {L : Type} (P : PTS n L) (dst : L)
    (m : ℕ) : PolyDNF ((m + 1) * n) :=
  PolyDNF.rename (stateVar (m := m) (Fin.last m)) (P.inv dst)

/-- The list of Step 2 standard entailment constraints generated for a basic path `π` from
`src` to `dst` (`main.tex:533-590`). -/
@[expose] noncomputable def basicPathConstraints {n : ℕ} {L : Type} (P : PTS n L) (src dst : L)
    (π : List (PTSTransition n L)) : List (StandardConstraint ((π.length + 1) * n)) :=
  dnfImpliesToStd (basicPathPremise P src π) (basicPathTarget P dst π.length)

theorem basicPathConstraints_singleton {n : ℕ} {L : Type} (P : PTS n L) (src dst : L)
    (τ : PTSTransition n L) :
    basicPathConstraints P src dst [τ] =
      dnfImpliesToStd
        (PolyDNF.and (PolyDNF.rename (stateVar (m := 1) 0) (P.inv src))
          (PolyDNF.rename (stepVar (m := 1) 0) τ.rel))
        (PolyDNF.rename (stateVar (m := 1) (Fin.last 1)) (P.inv dst)) :=
  rfl

private theorem eval_foldl_and {k : ℕ} {α : Type*} (l : List α) (f : α → PolyDNF k)
    (init : PolyDNF k) (X : Fin k → ℝ) :
    PolyDNF.eval X (l.foldl (fun acc a ↦ PolyDNF.and acc (f a)) init) ↔
      PolyDNF.eval X init ∧ ∀ a ∈ l, PolyDNF.eval X (f a) := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, PolyDNF.eval_and, List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem eval_basicPathPremise_iff {n : ℕ} {L : Type} (P : PTS n L) (src : L)
    (π : List (PTSTransition n L)) (X : Fin ((π.length + 1) * n) → ℝ) :
    PolyDNF.eval X (basicPathPremise P src π) ↔
      PolyDNF.eval (trajState X 0) (P.inv src) ∧
        ∀ k : Fin π.length,
          PolyDNF.eval (Fin.append (trajState X k.castSucc) (trajState X k.succ))
            (π[k.1]).rel := by
  simp only [basicPathPremise, eval_foldl_and, PolyDNF.eval_rename, List.mem_finRange,
    forall_true_left, trajState_comp_stepVar]
  rfl

private theorem pathRel_iff_exists_traj {n : ℕ} {L : Type} (π : List (PTSTransition n L))
    (v v' : Fin n → ℝ) :
    PTS.PathRel π v v' ↔
      ∃ V : Fin (π.length + 1) → Fin n → ℝ,
        V 0 = v ∧ V (Fin.last π.length) = v' ∧
        ∀ k : Fin π.length,
          PolyDNF.eval (Fin.append (V k.castSucc) (V k.succ)) (π[k.1]).rel := by
  induction π generalizing v with
  | nil =>
    simp only [PTS.PathRel, List.length_nil]
    constructor
    · rintro rfl
      exact ⟨fun _ ↦ v, rfl, rfl, fun k ↦ Fin.elim0 k⟩
    · rintro ⟨V, h0, hlast, _⟩
      have : (0 : Fin 1) = Fin.last 0 := rfl
      rw [← h0, this, hlast]
  | cons τ rest ih =>
    simp only [PTS.PathRel, List.length_cons]
    constructor
    · rintro ⟨w, hτ, hrest⟩
      obtain ⟨V, hV0, hVlast, hVstep⟩ := (ih w).1 hrest
      refine ⟨Fin.cons v V, rfl, by simp [hVlast], fun k ↦ ?_⟩
      refine Fin.cases ?_ (fun k' ↦ ?_) k
      · simpa [Fin.cons_zero, Fin.cons_succ, hV0] using hτ
      · simpa [Fin.cons_succ] using hVstep k'
    · rintro ⟨V, hV0, hVlast, hVstep⟩
      refine ⟨V 1, ?_, (ih (V 1)).2 ⟨fun i ↦ V i.succ, rfl, hVlast, fun k' ↦ ?_⟩⟩
      · simpa [hV0] using hVstep 0
      · simpa using hVstep k'.succ

/-- Step 2 standard constraints for a basic path `π` hold iff the consecution implication along `π`
holds (`main.tex:533-590`). -/
theorem basicPathConstraints_holds_iff {n : ℕ} {L : Type} (P : PTS n L) (src dst : L)
    (π : List (PTSTransition n L)) :
    (∀ c ∈ basicPathConstraints P src dst π, c.Holds) ↔
      ∀ v v' : Fin n → ℝ, PolyDNF.eval v (P.inv src) → PTS.PathRel π v v' →
        PolyDNF.eval v' (P.inv dst) := by
  rw [basicPathConstraints, forall_holds_dnfImpliesToStd_iff]
  constructor
  · intro h v v' hv hrel
    obtain ⟨V, hV0, hVlast, hVstep⟩ := (pathRel_iff_exists_traj π v v').1 hrel
    let X := assembleTraj V
    have hprem : PolyDNF.eval X (basicPathPremise P src π) := by
      rw [eval_basicPathPremise_iff]
      refine ⟨by simpa [X, trajState_assembleTraj, hV0] using hv, fun k ↦ ?_⟩
      simpa [X, trajState_assembleTraj] using hVstep k
    have htgt := h X hprem
    rw [basicPathTarget, PolyDNF.eval_rename] at htgt
    change PolyDNF.eval (trajState (assembleTraj V) (Fin.last π.length)) (P.inv dst) at htgt
    rw [trajState_assembleTraj, hVlast] at htgt
    exact htgt
  · intro h X hprem
    rw [eval_basicPathPremise_iff] at hprem
    rcases hprem with ⟨hinit, hsteps⟩
    have hrel : PTS.PathRel π (trajState X 0) (trajState X (Fin.last π.length)) :=
      (pathRel_iff_exists_traj π _ _).2 ⟨trajState X, rfl, rfl, hsteps⟩
    rw [basicPathTarget, PolyDNF.eval_rename]
    exact h _ _ hinit hrel

/-- **Completeness and Soundness of Step 2 (`main.tex:533-590, 989, 1001`)**: a PTS is inductively
valid if and only if every Step 2 standard constraint over every basic path holds. -/
theorem step2_equiv_inductivelyValid {n : ℕ} {L : Type} (P : PTS n L) :
    P.IsInductivelyValid ↔
      ∀ src dst π, P.IsBasicPath src dst π →
        ∀ c ∈ basicPathConstraints P src dst π, c.Holds := by
  constructor
  · intro hind src dst π hbp
    exact (basicPathConstraints_holds_iff P src dst π).2 (hind.consecution src dst π hbp)
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · intro l π hbp v v' hv hrel
      rw [← P.inv_loc₀] at hv
      exact (basicPathConstraints_holds_iff P P.loc₀ l π).1 (hall P.loc₀ l π hbp) v v' hv hrel
    · intro l l' π hbp
      exact (basicPathConstraints_holds_iff P l l' π).1 (hall l l' π hbp)
    · intro l π hbp v v' hv hrel
      rw [← P.inv_locf]
      exact (basicPathConstraints_holds_iff P l P.locf π).1 (hall l P.locf π hbp) v v' hv hrel

/-- **Non-empty basic paths suffice for Step 2 (`main.tex:426, 541`)**: since the empty basic
path `π = []` has `src = dst` and identity relation `v = v'`, its consecution constraint holds
tautologically for every PTS. -/
theorem step2_equiv_inductivelyValid_nonempty {n : ℕ} {L : Type} (P : PTS n L) :
    P.IsInductivelyValid ↔
      ∀ src dst π, P.IsBasicPath src dst π → π ≠ [] →
        ∀ c ∈ basicPathConstraints P src dst π, c.Holds := by
  rw [step2_equiv_inductivelyValid]
  constructor
  · exact fun h src dst π hbp _ ↦ h src dst π hbp
  · intro h src dst π hbp
    cases π with
    | nil =>
      rw [basicPathConstraints_holds_iff]
      have heq : src = dst := hbp.2.2.1
      subst heq
      intro v v' hv hrel
      rw [PTS.PathRel] at hrel; subst hrel; exact hv
    | cons τ rest =>
      exact h src dst (τ :: rest) hbp (by simp)

end Step2

end

end Papers.arxiv_2209_03602
