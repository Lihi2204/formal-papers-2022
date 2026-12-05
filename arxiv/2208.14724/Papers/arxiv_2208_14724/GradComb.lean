module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samira Attou, Ludovic Mignot, Clément
   Miklarz, Florent Nicart, "Monadic Expressions and their Derivatives", arXiv:2208.14724,
   https://arxiv.org/abs/2208.14724, DOI: https://doi.org/10.4204/EPTCS.367.4. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14724.Automata
public import Papers.arxiv_2208_14724.Operad

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# The Graded Linear-Combination Monad (`GradComb`) and Examples 7–8

This module formalizes Section 6 (`sec new mon`, `main.tex:960-1154`) of Attou, Mignot,
Miklarz, and Nicart, *"Monadic Expressions and their Derivatives"*:

## Main definitions

* `Papers.arxiv_2208_14724.RawGradComb`, `Papers.arxiv_2208_14724.toOp`,
  `Papers.arxiv_2208_14724.alpha`, `Papers.arxiv_2208_14724.rawPure`,
  `Papers.arxiv_2208_14724.rawBind`: the raw composite functor
  `GradMod (endOperad K) (LinComb K S)` and its conversion operations (`main.tex:960-983`).
* `Papers.arxiv_2208_14724.GradComb`: the evaluation quotient of `RawGradComb K S`, forming
  a lawful monad with `Semiring (GradComb K PUnit)` isomorphic to `K → K`.
* `Papers.arxiv_2208_14724.gradCombSupport`: the `ExpressiveSupport (GradComb K) A`
  realizing operadic composition on pointwise-lifted operations (`main.tex:984-1017`).
* `Papers.arxiv_2208_14724.extDistFiniteAutomaton`: the explicit 7-state finite
  `CatAutomaton (KleisliCat (GradComb ℕ)) TwoChar` for Example 7 (`main.tex:1018-1143`).
* `Papers.arxiv_2208_14724.ThreeChar`, `Papers.arxiv_2208_14724.extDistMulStarC`,
  `Papers.arxiv_2208_14724.extDistMulStarCTerm`: setup for Example 8 (`main.tex:1147-1154`).

## Main results

* `Papers.arxiv_2208_14724.rawGradComb_bind_pure_ne` and
  `Papers.arxiv_2208_14724.gradComb_paperOne_mul_ne`: formalization-note counterexamples
  showing that raw `RawGradComb` fails right monad identity before evaluation quotienting and
  that `(id, (1, ⊤))` fails `1 * 1 = 1` under pointwise operadic multiplication.
* `Papers.arxiv_2208_14724.GradComb.instLawfulMonad`,
  `Papers.arxiv_2208_14724.GradComb.unitRingEquiv`: `GradComb K` is a lawful monad and
  `GradComb K PUnit ≃+* (K → K)`.
* `Papers.arxiv_2208_14724.extDistGCExpr_derivWord_aaa_null`,
  `Papers.arxiv_2208_14724.extDistGCExpr_derivWord_aab_null`, and
  `Papers.arxiv_2208_14724.extDistFiniteAutomaton_weight`: Example 7 (`ex finite deriv`) and
  exact recognition of `ExtDist(a*b* + b*a*, b*a*b*, a*b*a*)` by a 7-state finite
  `KleisliCat (GradComb ℕ)`-automaton.
* `Papers.arxiv_2208_14724.extDistMulStarC_derivWord_aPow_weight`,
  `Papers.arxiv_2208_14724.extDistMulStarCTerm_null`, and
  `Papers.arxiv_2208_14724.extDistMulStarCTerm_series_infinite`: Example 8 (`F = E · c*`
  produces infinitely many semantically distinct derivated terms).
-/

namespace Papers.arxiv_2208_14724

open CategoryTheory

public section

universe u

/-! ## Raw `GradComb`, `toOp`, and `alpha` (`main.tex:960-983`) -/

/-- The raw composite functor `GradComb(𝕆, 𝕂)(S) = GradMod (endOperad K) (LinComb K S)`
(`main.tex:961`). -/
abbrev RawGradComb (K : Type u) [Semiring K] (S : Type u) : Type u :=
  GradMod (endOperad K) (LinComb K S)

/-- Evaluation of an operadic combination in `GradMod (endOperad K) S` under a valuation
`φ : S → K`. -/
def evalGradMod {K : Type u} {S : Type u} (g : GradMod (endOperad K) S) (φ : S → K) : K :=
  g.op (fun i ↦ φ (g.args i))

theorem evalGradMod_pure {K : Type u} {S : Type u} (s : S) (φ : S → K) :
    evalGradMod (pure s : GradMod (endOperad K) S) φ = φ s := by
  rw [GradMod.pure_eq, evalGradMod]
  rfl

theorem evalGradMod_bind {K : Type u} {α β : Type u} (g : GradMod (endOperad K) α)
    (f : α → GradMod (endOperad K) β) (φ : β → K) :
    evalGradMod (g >>= f) φ = g.op (fun i ↦ evalGradMod (f (g.args i)) φ) := by
  rw [GradMod.bind_eq, evalGradMod]
  refine congrArg g.op (funext fun i ↦ congrArg (f (g.args i)).op (funext fun j ↦ ?_))
  dsimp only
  rw [sliceArgs_eq_comp_flatIdx, flatArgs_flatIdx]

/-- Convert a linear combination `L ∈ LinComb K S` into an operadic combination in
`GradMod (endOperad K) S` (`toOp`, `main.tex:967-969`). -/
noncomputable def toOp {K : Type u} [Semiring K] {S : Type u} (L : LinComb K S) :
    GradMod (endOperad K) S := by
  classical
  let xs : List S := L.toFinsupp.support.toList
  exact
    ⟨xs.length,
     fun v ↦ ∑ i : Fin xs.length, L.toFinsupp (xs.get i) * v i,
     fun i ↦ xs.get i⟩

private theorem list_sum_fin_get {K : Type u} [AddCommMonoid K] {α : Type*} (l : List α)
    (f : α → K) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    have h : (∑ i : Fin (x :: xs).length, f ((x :: xs).get i)) =
        ∑ i : Fin (xs.length + 1), f ((x :: xs).get i) := rfl
    rw [h, Fin.sum_univ_succ]
    exact congrArg (f x + ·) ih

private theorem finset_sum_toList {K : Type u} [AddCommMonoid K] {α : Type*} (s : Finset α)
    (f : α → K) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  have h : (s.toList.map f).sum = (Multiset.map f (s.toList : Multiset α)).sum := by
    rw [Multiset.map_coe, Multiset.sum_coe]
  rw [h, Finset.coe_toList]
  rfl

theorem evalGradMod_toOp {K : Type u} [Semiring K] {S : Type u} (L : LinComb K S) (φ : S → K) :
    evalGradMod (toOp L) φ = L.toFinsupp.sum fun s k ↦ k * φ s := by
  classical
  unfold evalGradMod toOp
  dsimp only
  rw [list_sum_fin_get (f := fun s ↦ L.toFinsupp s * φ s), finset_sum_toList]
  rfl

/-- Natural transformation `α : RawGradComb K S → GradMod (endOperad K) S` (`main.tex:971-975`),
defined as monadic bind with `toOp` in `GradMod (endOperad K)`. -/
noncomputable def alpha {K : Type u} [Semiring K] {S : Type u} (m : RawGradComb K S) :
    GradMod (endOperad K) S :=
  @Bind.bind (GradMod (endOperad K)) _ (LinComb K S) S m toOp

/-- Evaluation of a raw `RawGradComb K S` element under `φ : S → K`. -/
noncomputable def evalRaw {K : Type u} [Semiring K] {S : Type u} (m : RawGradComb K S)
    (φ : S → K) : K :=
  m.op (fun i ↦ (m.args i).toFinsupp.sum fun s k ↦ k * φ s)

theorem evalGradMod_alpha {K : Type u} [Semiring K] {S : Type u} (m : RawGradComb K S)
    (φ : S → K) :
    evalGradMod (alpha m) φ = evalRaw m φ := by
  rw [alpha, evalGradMod_bind, evalRaw]
  exact congrArg m.op (funext fun i ↦ evalGradMod_toOp (m.args i) φ)

/-- Raw `pure(s) = (id, (1, s))` (`main.tex:979`). -/
noncomputable def rawPure {K : Type u} [Semiring K] {S : Type u} (s : S) : RawGradComb K S :=
  ⟨1, (endOperad K).id, fun _ ↦ pure s⟩

/-- Raw `m >>= f = alpha(m) >>=_{GradMod} f` (`main.tex:980`). -/
noncomputable def rawBind {K : Type u} [Semiring K] {S T : Type u} (m : RawGradComb K S)
    (f : S → RawGradComb K T) : RawGradComb K T :=
  @Bind.bind (GradMod (endOperad K)) _ S (LinComb K T) (alpha m) f

theorem evalRaw_rawPure {K : Type u} [Semiring K] {S : Type u} (s : S) (φ : S → K) :
    evalRaw (rawPure (K := K) s) φ = φ s := by
  unfold evalRaw rawPure
  change (pure s : LinComb K S).toFinsupp.sum (fun t k ↦ k * φ t) = φ s
  rw [LinComb.pure_toFinsupp, Finsupp.sum_single_index (zero_mul _), one_mul]

theorem evalRaw_rawBind {K : Type u} [Semiring K] {S T : Type u} (m : RawGradComb K S)
    (f : S → RawGradComb K T) (φ : T → K) :
    evalRaw (rawBind m f) φ = evalRaw m (fun s ↦ evalRaw (f s) φ) := by
  have hraw : ∀ (g : RawGradComb K T),
      evalRaw g φ = evalGradMod g (fun L ↦ L.toFinsupp.sum fun t k ↦ k * φ t) := fun _ ↦ rfl
  rw [rawBind, hraw, evalGradMod_bind]
  change evalGradMod (alpha m) (fun s ↦ evalRaw (f s) φ) = _
  exact evalGradMod_alpha m (fun s ↦ evalRaw (f s) φ)

/-- Constant `0`-ary element `(const c, ())` in `RawGradComb K S`. -/
def rawConst {K : Type u} [Semiring K] {S : Type u} (c : K) : RawGradComb K S :=
  ⟨0, fun _ ↦ c, Fin.elim0⟩

theorem evalRaw_rawConst {K : Type u} [Semiring K] {S : Type u} (c : K) (φ : S → K) :
    evalRaw (rawConst (S := S) c) φ = c := by rfl

/-- Raw sum `(o + o', L ++ L')` (`main.tex:990-991, 1014`). -/
def rawAdd {K : Type u} [Semiring K] {S : Type u} (m₁ m₂ : RawGradComb K S) :
    RawGradComb K S :=
  ⟨m₁.arity + m₂.arity,
   fun v ↦ m₁.op (fun i ↦ v (Fin.castAdd m₂.arity i)) +
     m₂.op (fun j ↦ v (Fin.natAdd m₁.arity j)),
   Fin.addCases m₁.args m₂.args⟩

theorem evalRaw_rawAdd {K : Type u} [Semiring K] {S : Type u} (m₁ m₂ : RawGradComb K S)
    (φ : S → K) :
    evalRaw (rawAdd m₁ m₂) φ = evalRaw m₁ φ + evalRaw m₂ φ := by
  unfold evalRaw rawAdd
  dsimp only
  congr 1
  · exact congrArg m₁.op (funext fun i ↦ by rw [Fin.addCases_left])
  · exact congrArg m₂.op (funext fun j ↦ by rw [Fin.addCases_right])

/-- Raw product `(o * o', L ++ L')` (`main.tex:992-993, 1015`). -/
def rawMul {K : Type u} [Semiring K] {S : Type u} (m₁ m₂ : RawGradComb K S) :
    RawGradComb K S :=
  ⟨m₁.arity + m₂.arity,
   fun v ↦ m₁.op (fun i ↦ v (Fin.castAdd m₂.arity i)) *
     m₂.op (fun j ↦ v (Fin.natAdd m₁.arity j)),
   Fin.addCases m₁.args m₂.args⟩

theorem evalRaw_rawMul {K : Type u} [Semiring K] {S : Type u} (m₁ m₂ : RawGradComb K S)
    (φ : S → K) :
    evalRaw (rawMul m₁ m₂) φ = evalRaw m₁ φ * evalRaw m₂ φ := by
  unfold evalRaw rawMul
  dsimp only
  congr 1
  · exact congrArg m₁.op (funext fun i ↦ by rw [Fin.addCases_left])
  · exact congrArg m₂.op (funext fun j ↦ by rw [Fin.addCases_right])

/-- Left scaling `(c * o, L)` by a scalar `c : K` (`main.tex:1005`). -/
def rawScaleLeft {K : Type u} [Semiring K] {S : Type u} (c : K) (m : RawGradComb K S) :
    RawGradComb K S :=
  ⟨m.arity, fun v ↦ c * m.op v, m.args⟩

theorem evalRaw_rawScaleLeft {K : Type u} [Semiring K] {S : Type u} (c : K) (m : RawGradComb K S)
    (φ : S → K) :
    evalRaw (rawScaleLeft c m) φ = c * evalRaw m φ := by rfl

/-- Right scaling `(o * c, L)` by a scalar `c : K` (`main.tex:1007`). -/
def rawScaleRight {K : Type u} [Semiring K] {S : Type u} (m : RawGradComb K S) (c : K) :
    RawGradComb K S :=
  ⟨m.arity, fun v ↦ m.op v * c, m.args⟩

theorem evalRaw_rawScaleRight {K : Type u} [Semiring K] {S : Type u} (m : RawGradComb K S) (c : K)
    (φ : S → K) :
    evalRaw (rawScaleRight m c) φ = evalRaw m φ * c := by rfl

/-- Operadic action `f ⊘ (m₁, ..., mₙ) = (f ∘ (o₁, ..., oₙ), concat L)` (`main.tex:1009-1011`). -/
def rawOpAct {K : Type u} [Semiring K] {S : Type u} {n : ℕ} (f : (Fin n → K) → K)
    (ms : Fin n → RawGradComb K S) : RawGradComb K S :=
  ⟨flatSum n (fun i ↦ (ms i).arity),
   (endOperad K).comp f (fun i ↦ (ms i).op),
   flatArgs (fun i ↦ (ms i).args)⟩

theorem evalRaw_rawOpAct {K : Type u} [Semiring K] {S : Type u} {n : ℕ} (f : (Fin n → K) → K)
    (ms : Fin n → RawGradComb K S) (φ : S → K) :
    evalRaw (rawOpAct f ms) φ = f (fun i ↦ evalRaw (ms i) φ) := by
  unfold evalRaw rawOpAct
  change f (fun i ↦ (ms i).op (sliceArgs
    (fun z ↦ (flatArgs (fun t ↦ (ms t).args) z).toFinsupp.sum fun s k ↦ k * φ s) i)) = _
  refine congrArg f (funext fun i ↦ congrArg (ms i).op (funext fun j ↦ ?_))
  rw [sliceArgs_eq_comp_flatIdx, flatArgs_flatIdx]

/-! ## Formalization Note Counterexample 3a: Raw `GradComb` Right Identity (`main.tex:979-981`) -/

/-- **Counterexample (`main.tex:979-981`)**: On unquotiented `RawGradComb ℕ PUnit`, the right
monad identity `rawBind m rawPure = m` fails for `m = (id, (2, ()))`, because `rawBind` pushes
the coefficient `2` into the outer operation. -/
theorem rawGradComb_bind_pure_ne :
    let m : RawGradComb ℕ PUnit.{1} := ⟨1, (endOperad ℕ).id, fun _ ↦ LinComb.ofScalar 2⟩
    rawBind m rawPure ≠ m := by
  intro m h
  have hop := congrArg (fun g : RawGradComb ℕ PUnit.{1} ↦ g.op (fun _ ↦ 1)) h
  have hlhs : (rawBind m rawPure).op (fun _ ↦ 1) = 2 := by
    have hev : (rawBind m rawPure).op (fun _ ↦ 1) = evalGradMod (alpha m) (fun _ ↦ 1) := by
      change (alpha m).op (fun i ↦ (endOperad ℕ).id (sliceArgs (k := fun _ ↦ 1) (fun _ ↦ 1) i)) =
        (alpha m).op (fun _ ↦ 1)
      exact congrArg (alpha m).op
        (funext fun i ↦ sliceArgs_eq_comp_flatIdx (k := fun _ ↦ 1) (fun _ ↦ 1) i 0)
    rw [hev, evalGradMod_alpha]
    change (LinComb.ofScalar 2).toFinsupp.sum (fun _ k ↦ k * 1) = 2
    rw [LinComb.ofScalar_toFinsupp, Finsupp.sum_single_index (zero_mul _), mul_one]
  have hrhs : m.op (fun _ ↦ 1) = 1 := rfl
  rw [hlhs, hrhs] at hop
  exact absurd hop (by decide)

/-! ## Quotient Monad `GradComb K` and `Semiring (GradComb K PUnit)` (`main.tex:960-1017`) -/

/-- Evaluation equivalence on `RawGradComb K S`: two elements are equivalent iff they have the
same value under every valuation `φ : S → K`. -/
def evalCombSetoid (K : Type u) [Semiring K] (S : Type u) : Setoid (RawGradComb K S) where
  r m₁ m₂ := ∀ φ : S → K, evalRaw m₁ φ = evalRaw m₂ φ
  iseqv := ⟨fun _ _ ↦ rfl, fun h φ ↦ (h φ).symm, fun h₁ h₂ φ ↦ (h₁ φ).trans (h₂ φ)⟩

/-- The lawful graded linear-combination monad `GradComb K S`, obtained by quotienting
`RawGradComb K S` modulo evaluation equivalence. -/
abbrev GradComb (K : Type u) [Semiring K] (S : Type u) : Type u :=
  Quotient (evalCombSetoid K S)

namespace GradComb

variable {K : Type u} [Semiring K]

/-- Quotient constructor from `RawGradComb K S` into `GradComb K S`. -/
def mk {S : Type u} (r : RawGradComb K S) : GradComb K S :=
  Quotient.mk (evalCombSetoid K S) r

/-- Chosen raw representative of a quotient class in `GradComb K S`. -/
noncomputable def rep {S : Type u} (m : GradComb K S) : RawGradComb K S :=
  Quotient.out (s := evalCombSetoid K S) m

theorem mk_rep {S : Type u} (m : GradComb K S) : mk m.rep = m :=
  Quotient.out_eq (s := evalCombSetoid K S) m

/-- Evaluation of `m : GradComb K S` under `φ : S → K`. -/
noncomputable def eval {S : Type u} (m : GradComb K S) (φ : S → K) : K :=
  Quotient.liftOn m (fun r ↦ evalRaw r φ) (fun _ _ h ↦ h φ)

@[simp]
theorem eval_mk {S : Type u} (r : RawGradComb K S) (φ : S → K) :
    (mk r).eval φ = evalRaw r φ := by rfl

@[simp]
theorem evalRaw_rep {S : Type u} (m : GradComb K S) (φ : S → K) :
    evalRaw m.rep φ = m.eval φ := by
  simpa [eval_mk] using congrArg (fun x : GradComb K S ↦ x.eval φ) (mk_rep m)

@[ext]
theorem ext {S : Type u} {m₁ m₂ : GradComb K S} (h : ∀ φ : S → K, m₁.eval φ = m₂.eval φ) :
    m₁ = m₂ := by
  induction m₁ using Quotient.ind with
  | _ r₁ =>
    induction m₂ using Quotient.ind with
    | _ r₂ => exact Quotient.sound h

/-- Monad instance on `GradComb K` (`main.tex:979-981`, quotiented by evaluation). -/
noncomputable instance instMonad : Monad (GradComb K) where
  pure s := mk (rawPure s)
  bind m f :=
    Quotient.liftOn m (fun r ↦ mk (rawBind r (fun s ↦ (f s).rep))) fun r₁ r₂ h ↦ by
      apply Quotient.sound
      intro φ
      rw [evalRaw_rawBind, evalRaw_rawBind]
      change ∀ ψ, evalRaw r₁ ψ = evalRaw r₂ ψ at h
      exact h _

theorem eval_pure {S : Type u} (s : S) (φ : S → K) :
    (pure s : GradComb K S).eval φ = φ s :=
  evalRaw_rawPure s φ

theorem eval_bind {S T : Type u} (m : GradComb K S) (f : S → GradComb K T) (φ : T → K) :
    (m >>= f).eval φ = m.eval (fun s ↦ (f s).eval φ) := by
  induction m using Quotient.ind with
  | _ r =>
    change (mk (rawBind r (fun s ↦ (f s).rep))).eval φ = evalRaw r (fun s ↦ (f s).eval φ)
    rw [eval_mk, evalRaw_rawBind]
    exact congrArg (evalRaw r) (funext fun s ↦ evalRaw_rep (f s) φ)

theorem eval_map {S T : Type u} (f : S → T) (m : GradComb K S) (φ : T → K) :
    (f <$> m).eval φ = m.eval (fun s ↦ φ (f s)) := by
  change (m >>= fun s ↦ pure (f s)).eval φ = _
  rw [eval_bind]
  exact congrArg m.eval (funext fun s ↦ eval_pure (f s) φ)

/-- `GradComb K` is a genuine `LawfulMonad` (`main.tex:977-982`). -/
noncomputable instance instLawfulMonad : LawfulMonad (GradComb K) := LawfulMonad.mk'
  (id_map := fun m ↦ by ext φ; rw [eval_map]; rfl)
  (pure_bind := fun s f ↦ by ext φ; rw [eval_bind, eval_pure])
  (bind_assoc := fun m f g ↦ by ext φ; simp only [eval_bind])
  (bind_pure_comp := fun _ _ ↦ rfl)

/-- Constant element in `GradComb K S`. -/
def const {S : Type u} (c : K) : GradComb K S :=
  mk (rawConst c)

@[simp]
theorem eval_const {S : Type u} (c : K) (φ : S → K) : (const (S := S) c).eval φ = c := by rfl

/-- Pointwise addition lifted from `rawAdd` (`main.tex:990-991, 1014`). -/
def add {S : Type u} (m₁ m₂ : GradComb K S) : GradComb K S :=
  Quotient.liftOn₂ m₁ m₂ (fun r₁ r₂ ↦ mk (rawAdd r₁ r₂)) fun _ _ _ _ h₁ h₂ ↦ by
    apply Quotient.sound; intro φ
    rw [evalRaw_rawAdd, evalRaw_rawAdd, h₁ φ, h₂ φ]

@[simp]
theorem eval_add {S : Type u} (m₁ m₂ : GradComb K S) (φ : S → K) :
    (add m₁ m₂).eval φ = m₁.eval φ + m₂.eval φ := by
  induction m₁ using Quotient.ind with
  | _ r₁ =>
    induction m₂ using Quotient.ind with
    | _ r₂ => exact evalRaw_rawAdd r₁ r₂ φ

/-- Pointwise multiplication lifted from `rawMul` (`main.tex:992-993, 1015`). -/
def mul {S : Type u} (m₁ m₂ : GradComb K S) : GradComb K S :=
  Quotient.liftOn₂ m₁ m₂ (fun r₁ r₂ ↦ mk (rawMul r₁ r₂)) fun _ _ _ _ h₁ h₂ ↦ by
    apply Quotient.sound; intro φ
    rw [evalRaw_rawMul, evalRaw_rawMul, h₁ φ, h₂ φ]

@[simp]
theorem eval_mul {S : Type u} (m₁ m₂ : GradComb K S) (φ : S → K) :
    (mul m₁ m₂).eval φ = m₁.eval φ * m₂.eval φ := by
  induction m₁ using Quotient.ind with
  | _ r₁ =>
    induction m₂ using Quotient.ind with
    | _ r₂ => exact evalRaw_rawMul r₁ r₂ φ

/-- Left scalar action by `c : K` (`main.tex:1005`). -/
def scaleLeft {S : Type u} (c : K) (m : GradComb K S) : GradComb K S :=
  Quotient.liftOn m (fun r ↦ mk (rawScaleLeft c r)) fun _ _ h ↦ by
    apply Quotient.sound; intro φ
    rw [evalRaw_rawScaleLeft, evalRaw_rawScaleLeft, h φ]

@[simp]
theorem eval_scaleLeft {S : Type u} (c : K) (m : GradComb K S) (φ : S → K) :
    (scaleLeft c m).eval φ = c * m.eval φ := by
  induction m using Quotient.ind with
  | _ r => exact evalRaw_rawScaleLeft c r φ

/-- Right scalar action by `c : K` (`main.tex:1007`). -/
def scaleRight {S : Type u} (m : GradComb K S) (c : K) : GradComb K S :=
  Quotient.liftOn m (fun r ↦ mk (rawScaleRight r c)) fun _ _ h ↦ by
    apply Quotient.sound; intro φ
    rw [evalRaw_rawScaleRight, evalRaw_rawScaleRight, h φ]

@[simp]
theorem eval_scaleRight {S : Type u} (m : GradComb K S) (c : K) (φ : S → K) :
    (scaleRight m c).eval φ = m.eval φ * c := by
  induction m using Quotient.ind with
  | _ r => exact evalRaw_rawScaleRight r c φ

/-- Operadic action `f ⊘ (m₁, ..., mₙ)` lifted to `GradComb K S` (`main.tex:1009-1011`). -/
noncomputable def opAct {S : Type u} {n : ℕ} (f : (Fin n → K) → K)
    (ms : Fin n → GradComb K S) : GradComb K S :=
  mk (rawOpAct f (fun i ↦ (ms i).rep))

@[simp]
theorem eval_opAct {S : Type u} {n : ℕ} (f : (Fin n → K) → K)
    (ms : Fin n → GradComb K S) (φ : S → K) :
    (opAct f ms).eval φ = f (fun i ↦ (ms i).eval φ) := by
  rw [opAct, eval_mk, evalRaw_rawOpAct]
  exact congrArg f (funext fun i ↦ evalRaw_rep (ms i) φ)

instance instZeroPUnit : Zero (GradComb K PUnit.{u + 1}) where
  zero := const 0

instance instOnePUnit : One (GradComb K PUnit.{u + 1}) where
  one := const 1

instance instAddPUnit : Add (GradComb K PUnit.{u + 1}) where
  add := add

instance instMulPUnit : Mul (GradComb K PUnit.{u + 1}) where
  mul := mul

@[simp]
theorem eval_zero_punit (φ : PUnit.{u + 1} → K) :
    (0 : GradComb K PUnit.{u + 1}).eval φ = 0 := by rfl

@[simp]
theorem eval_one_punit (φ : PUnit.{u + 1} → K) :
    (1 : GradComb K PUnit.{u + 1}).eval φ = 1 := by rfl

@[simp]
theorem eval_add_punit (a b : GradComb K PUnit.{u + 1}) (φ : PUnit.{u + 1} → K) :
    (a + b).eval φ = a.eval φ + b.eval φ :=
  eval_add a b φ

@[simp]
theorem eval_mul_punit (a b : GradComb K PUnit.{u + 1}) (φ : PUnit.{u + 1} → K) :
    (a * b).eval φ = a.eval φ * b.eval φ :=
  eval_mul a b φ

/-- Semiring structure on `GradComb K PUnit` with `0 = const 0`, `1 = const 1`, and pointwise
addition and multiplication. -/
instance instSemiringPUnit : Semiring (GradComb K PUnit.{u + 1}) where
  add := (· + ·)
  add_assoc a b c := by ext φ; simp [add_assoc]
  zero := 0
  zero_add a := by ext φ; simp
  add_zero a := by ext φ; simp
  add_comm a b := by ext φ; simp [add_comm]
  nsmul := nsmulRec
  mul := (· * ·)
  mul_assoc a b c := by ext φ; simp [mul_assoc]
  one := 1
  one_mul a := by ext φ; simp
  mul_one a := by ext φ; simp
  left_distrib a b c := by ext φ; simp [mul_add]
  right_distrib a b c := by ext φ; simp [add_mul]
  zero_mul a := by ext φ; simp
  mul_zero a := by ext φ; simp

@[simp]
theorem const_zero_punit : const (S := PUnit.{u + 1}) (0 : K) = 0 := by rfl

@[simp]
theorem const_one_punit : const (S := PUnit.{u + 1}) (1 : K) = 1 := by rfl

theorem const_add_punit (a b : K) :
    const (S := PUnit.{u + 1}) (a + b) = const a + const b := by
  ext φ; simp

theorem const_mul_punit (a b : K) :
    const (S := PUnit.{u + 1}) (a * b) = const a * const b := by
  ext φ; simp

/-- Evaluation at `1` (`evalAtOne m = m.eval (fun _ ↦ 1)`), recovering scalar weights in `K`
as in `main.tex:1029-1033`. -/
noncomputable def evalAtOne : GradComb K PUnit.{u + 1} →+* K where
  toFun m := m.eval (fun _ ↦ 1)
  map_one' := rfl
  map_mul' a b := eval_mul_punit a b _
  map_zero' := rfl
  map_add' a b := eval_add_punit a b _

@[simp]
theorem evalAtOne_const (c : K) : evalAtOne (const (S := PUnit.{u + 1}) c) = c := by rfl

theorem evalAtOne_pure : evalAtOne (pure PUnit.unit : GradComb K PUnit.{u + 1}) = 1 :=
  eval_pure PUnit.unit (fun _ ↦ 1)

theorem evalAtOne_bind {S : Type u} (m : GradComb K S) (f : S → GradComb K PUnit.{u + 1}) :
    evalAtOne (m >>= f) = m.eval (fun s ↦ evalAtOne (f s)) :=
  eval_bind m f (fun _ ↦ 1)

/-- Ring isomorphism `GradComb K PUnit ≃+* (K → K)` sending `m` to `x ↦ m.eval (fun _ ↦ x)`. -/
noncomputable def unitRingEquiv : GradComb K PUnit.{u + 1} ≃+* (K → K) where
  toFun m x := m.eval (fun _ ↦ x)
  invFun g := mk ⟨1, fun v ↦ g (v 0), fun _ ↦ pure PUnit.unit⟩
  left_inv m := by
    ext φ
    have hφ : φ = fun _ ↦ φ PUnit.unit := by funext ⟨⟩; rfl
    change evalRaw ⟨1, fun v ↦ m.eval (fun _ ↦ v 0), fun _ ↦ pure PUnit.unit⟩ φ = m.eval φ
    unfold evalRaw
    dsimp only
    rw [LinComb.pure_toFinsupp, Finsupp.sum_single_index (zero_mul _), one_mul, ← hφ]
  right_inv g := by
    funext x
    change evalRaw ⟨1, fun v ↦ g (v 0), fun _ ↦ pure PUnit.unit⟩ (fun _ ↦ x) = g x
    unfold evalRaw
    dsimp only
    rw [LinComb.pure_toFinsupp, Finsupp.sum_single_index (zero_mul _), one_mul]
  map_mul' a b := by funext x; exact eval_mul_punit a b _
  map_add' a b := by funext x; exact eval_add_punit a b _

/-- Pointwise lifting of an `n`-ary operation `g : (Fin n → K) → K` to
`(Fin n → GradComb K PUnit) → GradComb K PUnit`. -/
noncomputable def liftOp {n : ℕ} (g : (Fin n → K) → K) :
    (Fin n → GradComb K PUnit.{u + 1}) → GradComb K PUnit.{u + 1} :=
  opAct g

@[simp]
theorem eval_liftOp {n : ℕ} (g : (Fin n → K) → K) (vs : Fin n → GradComb K PUnit.{u + 1})
    (φ : PUnit.{u + 1} → K) :
    (liftOp g vs).eval φ = g (fun i ↦ (vs i).eval φ) :=
  eval_opAct g vs φ

theorem liftOp_const {n : ℕ} (g : (Fin n → K) → K) (x : Fin n → K) :
    liftOp g (fun i ↦ const (x i)) = const (g x) := by
  ext φ; simp

theorem liftOp_injective {n : ℕ} : Function.Injective (liftOp (K := K) (n := n)) := by
  intro g₁ g₂ h
  funext x
  have h1 := congrArg (fun F ↦ (F (fun i ↦ const (x i))).eval (fun _ ↦ 0)) h
  simpa using h1

end GradComb

/-! ## Formalization Note Counterexample 3b: Paper's `1 = (id, (1, ⊤))` (`main.tex:997`) -/

/-- **Counterexample (`main.tex:992-997`)**: Even in the lawful quotient monad `GradComb ℕ PUnit`,
the paper's element `1_paper = (id, (1, ⊤)) = pure PUnit.unit` fails `1_paper * 1_paper = 1_paper`
under pointwise operadic multiplication, because it evaluates to `x ↦ x` (so its square evaluates
to `x ↦ x² ≠ x` at `x = 2`). -/
theorem gradComb_paperOne_mul_ne :
    let paperOne : GradComb ℕ PUnit.{1} := pure PUnit.unit
    paperOne * paperOne ≠ paperOne := by
  intro paperOne h
  have h2 := congrArg (fun m : GradComb ℕ PUnit.{1} ↦ m.eval (fun _ ↦ 2)) h
  rw [GradComb.eval_mul_punit, GradComb.eval_pure] at h2
  omega

/-! ## Expressive Support for `GradComb K` (`main.tex:984-1017`) -/

section GradCombSupport

variable {K : Type u} [Semiring K] {A : Type u}

/-- Convert a linear combination of `GradComb`-expressions into a single `ProperExpr`
(`main.tex:987`). -/
private noncomputable def linCombGCExp (L : LinComb K (ProperExpr (GradComb K) A)) :
    ProperExpr (GradComb K) A := by
  classical
  exact ProperExpr.sumList
    (L.toFinsupp.support.toList.map fun E ↦ ProperExpr.lsmul (GradComb.const (L.toFinsupp E)) E)

private theorem eval_weight_linCombGCExp (L : LinComb K (ProperExpr (GradComb K) A))
    (w : List A) (φ : PUnit.{u + 1} → K) :
    (ProperExpr.weight w (linCombGCExp L)).eval φ =
      L.toFinsupp.sum fun E k ↦ k * (ProperExpr.weight w E).eval φ := by
  classical
  have hlist : ∀ (ls : List (GradComb K PUnit.{u + 1})),
      ls.sum.eval φ = (ls.map fun x ↦ x.eval φ).sum := by
    intro ls
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      rw [List.sum_cons, List.map_cons, List.sum_cons, GradComb.eval_add_punit, ih]
  unfold linCombGCExp
  rw [ProperExpr.weight_sumList, hlist, List.map_map, List.map_map]
  have hfun :
      (((fun x : GradComb K PUnit.{u + 1} ↦ x.eval φ) ∘ ProperExpr.weight w) ∘
        fun E ↦ ProperExpr.lsmul (GradComb.const (L.toFinsupp E)) E) =
      fun E ↦ L.toFinsupp E * (ProperExpr.weight w E).eval φ := by
    funext E
    simp [ProperExpr.weight_lsmul]
  rw [hfun, finset_sum_toList]
  rfl

private def endOpFn {n : ℕ} (o : (endOperad K).carrier n) : (Fin n → K) → K := o

/-- `toExp` for `GradComb K` (`main.tex:987`): converts `(o, (L₁, ..., Lₙ))` to
`o(toExp(L₁), ..., toExp(Lₙ))`. -/
noncomputable def gradCombToExp (m : GradComb K (ProperExpr (GradComb K) A)) :
    ProperExpr (GradComb K) A :=
  ProperExpr.func (GradComb.liftOp (endOpFn m.rep.op))
    (fun i ↦ linCombGCExp (m.rep.args i))

theorem weight_gradCombToExp (w : List A) (m : GradComb K (ProperExpr (GradComb K) A)) :
    ProperExpr.weight w (gradCombToExp m) = (m >>= ProperExpr.weight w) := by
  ext φ
  rw [gradCombToExp, ProperExpr.weight_func, GradComb.eval_liftOp, GradComb.eval_bind,
    ← GradComb.evalRaw_rep m]
  unfold evalRaw endOpFn
  exact congrArg m.rep.op (funext fun i ↦ eval_weight_linCombGCExp (m.rep.args i) w φ)

end GradCombSupport

/-- The expressive support for `GradComb K` (`main.tex:984-1017`): uses operadic `add`,
`rmul m F = pure (toExp(m) · F)`, scalar scaling on constant weights, and operadic composition
`GradComb.opAct g ms` on all pointwise-lifted `n`-ary operations `GradComb.liftOp g`. -/
noncomputable def gradCombSupport (K : Type u) [Semiring K] (A : Type u) :
    ExpressiveSupport (GradComb K) A where
  toExp := gradCombToExp
  zero := GradComb.const 0
  add := GradComb.add
  rmul m F := pure (ProperExpr.mul (gradCombToExp m) F)
  lsmul α m := by
    classical
    exact if h : ∃ c : K, α = GradComb.const c then
      GradComb.scaleLeft (Classical.choose h) m
    else
      pure (ProperExpr.lsmul α (gradCombToExp m))
  rsmul m α := by
    classical
    exact if h : ∃ c : K, α = GradComb.const c then
      GradComb.scaleRight m (Classical.choose h)
    else
      pure (ProperExpr.rsmul (gradCombToExp m) α)
  opAct {n} f ms := by
    classical
    exact if h : ∃ g : (Fin n → K) → K, f = GradComb.liftOp g then
      GradComb.opAct (Classical.choose h) ms
    else
      pure (ProperExpr.func f (fun i ↦ gradCombToExp (ms i)))
  weight_toExp := weight_gradCombToExp
  series_toExp_zero := by
    apply FormalSeries.ext; funext w
    rw [← ProperExpr.weight_eq_series_coeff, weight_gradCombToExp, FormalSeries.zero_coeff]
    ext φ; rw [GradComb.eval_bind, GradComb.eval_const, GradComb.eval_zero_punit]
  series_toExp_add m₁ m₂ := by
    apply FormalSeries.ext; funext w
    rw [FormalSeries.add_coeff, ← ProperExpr.weight_eq_series_coeff,
      ← ProperExpr.weight_eq_series_coeff, ← ProperExpr.weight_eq_series_coeff,
      weight_gradCombToExp, weight_gradCombToExp, weight_gradCombToExp]
    ext φ; simp [GradComb.eval_bind]
  series_toExp_rmul m F := by
    apply FormalSeries.ext; funext w
    rw [← ProperExpr.weight_eq_series_coeff, weight_gradCombToExp, pure_bind,
      ProperExpr.weight_eq_series_coeff, ProperExpr.series_mul]
  series_toExp_lsmul α m := by
    classical
    apply FormalSeries.ext; funext w
    rw [← ProperExpr.weight_eq_series_coeff, weight_gradCombToExp, FormalSeries.lsmul_coeff,
      ← ProperExpr.weight_eq_series_coeff, weight_gradCombToExp]
    split_ifs with h
    · ext φ
      rw [GradComb.eval_bind, GradComb.eval_scaleLeft, GradComb.eval_mul_punit, GradComb.eval_bind]
      have hα : α.eval φ = Classical.choose h := by
        have hspec := Classical.choose_spec h
        simpa [GradComb.eval_const] using
          congrArg (fun x : GradComb K PUnit.{u + 1} ↦ x.eval φ) hspec
      rw [hα]
    · rw [pure_bind, ProperExpr.weight_lsmul, weight_gradCombToExp]
  series_toExp_rsmul m α := by
    classical
    apply FormalSeries.ext; funext w
    rw [← ProperExpr.weight_eq_series_coeff, weight_gradCombToExp, FormalSeries.rsmul_coeff,
      ← ProperExpr.weight_eq_series_coeff, weight_gradCombToExp]
    split_ifs with h
    · ext φ
      rw [GradComb.eval_bind, GradComb.eval_scaleRight, GradComb.eval_mul_punit,
        GradComb.eval_bind]
      have hα : α.eval φ = Classical.choose h := by
        have hspec := Classical.choose_spec h
        simpa [GradComb.eval_const] using
          congrArg (fun x : GradComb K PUnit.{u + 1} ↦ x.eval φ) hspec
      rw [hα]
    · rw [pure_bind, ProperExpr.weight_rsmul, weight_gradCombToExp]
  series_toExp_opAct {n} f ms := by
    classical
    apply FormalSeries.ext; funext w
    rw [← ProperExpr.weight_eq_series_coeff, weight_gradCombToExp, FormalSeries.applyOp_coeff]
    split_ifs with h
    · ext φ
      rw [GradComb.eval_bind, GradComb.eval_opAct]
      have hf : (f fun i ↦ (gradCombToExp (ms i)).series.coeff w).eval φ =
          Classical.choose h (fun i ↦ ((gradCombToExp (ms i)).series.coeff w).eval φ) := by
        have hspec := Classical.choose_spec h
        simpa [GradComb.eval_liftOp] using
          congrArg (fun F ↦ (F fun i ↦ (gradCombToExp (ms i)).series.coeff w).eval φ) hspec
      rw [hf]
      refine congrArg (Classical.choose h) (funext fun i ↦ ?_)
      rw [← ProperExpr.weight_eq_series_coeff, weight_gradCombToExp, GradComb.eval_bind]
    · rw [pure_bind, ProperExpr.weight_func]
      congr 1; funext i
      exact ProperExpr.weight_eq_series_coeff w (gradCombToExp (ms i))

/-- On any pointwise-lifted operation `GradComb.liftOp g`, `(gradCombSupport K A).opAct`
coincides with operadic composition `GradComb.opAct g` (`main.tex:1009-1011`). -/
theorem gradCombSupport_opAct_liftOp {K : Type u} [Semiring K] {A : Type u} {n : ℕ}
    (g : (Fin n → K) → K) (ms : Fin n → GradComb K (ProperExpr (GradComb K) A)) :
    (gradCombSupport K A).opAct (GradComb.liftOp g) ms = GradComb.opAct g ms := by
  classical
  change (if h : ∃ g' : (Fin n → K) → K, GradComb.liftOp g = GradComb.liftOp g' then
      GradComb.opAct (Classical.choose h) ms
    else
      pure (ProperExpr.func (GradComb.liftOp g) (fun i ↦ gradCombToExp (ms i)))) = _
  split_ifs with h
  · congr 1
    exact (GradComb.liftOp_injective (Classical.choose_spec h)).symm
  · exact absurd ⟨g, rfl⟩ h

/-! ## Example 7: `ExtDist` in `GradComb(ℕ)` and Finite 7-State Automaton (`main.tex:1018-1143`) -/

section Example7

/-- Star of `a` in `ProperExpr (GradComb ℕ) TwoChar`. -/
noncomputable def starAGC : ProperExpr (GradComb ℕ) TwoChar :=
  ProperExpr.star (ProperExpr.char TwoChar.a) (ProperExpr.null_char TwoChar.a)

/-- Star of `b` in `ProperExpr (GradComb ℕ) TwoChar`. -/
noncomputable def starBGC : ProperExpr (GradComb ℕ) TwoChar :=
  ProperExpr.star (ProperExpr.char TwoChar.b) (ProperExpr.null_char TwoChar.b)

/-- The `GradComb(ℕ)`-monadic expression
`E = ExtDist(a*b* + b*a*, b*a*b*, a*b*a*)` from Example 7 (`ex finite deriv`,
`main.tex:1020`). -/
noncomputable def extDistGCExpr : ProperExpr (GradComb ℕ) TwoChar :=
  ProperExpr.func (GradComb.liftOp extDist)
    ![ProperExpr.add (ProperExpr.mul starAGC starBGC) (ProperExpr.mul starBGC starAGC),
      ProperExpr.mul starBGC (ProperExpr.mul starAGC starBGC),
      ProperExpr.mul starAGC (ProperExpr.mul starBGC starAGC)]

private theorem gc_star_coeff_const (c : TwoChar) (w : List TwoChar) :
    (FormalSeries.star (ProperExpr.char (M := GradComb ℕ) c).series).coeff w =
      GradComb.const (if ∀ x ∈ w, x = c then 1 else 0) := by
  induction w with
  | nil =>
    rw [FormalSeries.star_coeff_nil]
    simp
  | cons y v ih =>
    rw [FormalSeries.star_coeff_cons, Finset.sum_eq_single 0]
    · simp only [List.take_zero, List.drop_zero, ProperExpr.series_char]
      rw [FormalSeries.char_coeff_cons]
      rw [ProperExpr.series_char] at ih
      by_cases hyc : y = c
      · simp [hyc, ih]
      · simp [hyc]
    · intro i hi hne0
      have hne : v.take i ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_take, List.length_nil] at hlen
        have hi' : i ≤ v.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        omega
      rw [ProperExpr.series_char, FormalSeries.char_coeff_cons]
      simp [hne]
    · intro h; simp at h

private theorem gc_const_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, GradComb.const (S := PUnit.{1}) (f i)) = GradComb.const (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, GradComb.const_add_punit]

private theorem lc_sum_scalar {ι : Type*} (s : Finset ι) (f : ι → LinComb ℕ PUnit.{1}) :
    LinComb.toScalar (∑ i ∈ s, f i) = ∑ i ∈ s, LinComb.toScalar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, LinComb.toScalar_add, ih]

private theorem gc_mul_weight_eq_const (E₁ E₂ : ProperExpr (GradComb ℕ) TwoChar)
    (F₁ F₂ : ProperExpr (LinComb ℕ) TwoChar)
    (h₁ : ∀ u, ProperExpr.weight u E₁ = GradComb.const (LinComb.toScalar (ProperExpr.weight u F₁)))
    (h₂ : ∀ u, ProperExpr.weight u E₂ = GradComb.const (LinComb.toScalar (ProperExpr.weight u F₂)))
    (w : List TwoChar) :
    ProperExpr.weight w (ProperExpr.mul E₁ E₂) =
      GradComb.const (LinComb.toScalar (ProperExpr.weight w (ProperExpr.mul F₁ F₂))) := by
  rw [ProperExpr.weight_mul, ProperExpr.weight_mul, lc_sum_scalar, ← gc_const_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h₁, h₂, LinComb.toScalar_mul, GradComb.const_mul_punit]

private theorem starAGC_weight (w : List TwoChar) :
    ProperExpr.weight w starAGC =
      GradComb.const (LinComb.toScalar (ProperExpr.weight w starA)) := by
  rw [ProperExpr.weight_eq_series_coeff, starAGC, ProperExpr.series_star, gc_star_coeff_const,
    toScalar_starA]

private theorem starBGC_weight (w : List TwoChar) :
    ProperExpr.weight w starBGC =
      GradComb.const (LinComb.toScalar (ProperExpr.weight w starB)) := by
  rw [ProperExpr.weight_eq_series_coeff, starBGC, ProperExpr.series_star, gc_star_coeff_const,
    toScalar_starB]

/-- Exact weight agreement between the `GradComb(ℕ)` and `LinComb(ℕ)` realizations of
`E = ExtDist(a*b* + b*a*, b*a*b*, a*b*a*)` on every word `w : List TwoChar`. -/
theorem extDistGCExpr_weight (w : List TwoChar) :
    ProperExpr.weight w extDistGCExpr =
      GradComb.const (LinComb.toScalar (ProperExpr.weight w extDistExpr)) := by
  rw [extDistGCExpr, ProperExpr.weight_func, extDistExpr_weight_eq]
  have hab : ∀ u, ProperExpr.weight u (ProperExpr.mul starAGC starBGC) =
      GradComb.const (LinComb.toScalar (ProperExpr.weight u (ProperExpr.mul starA starB))) :=
    gc_mul_weight_eq_const starAGC starBGC starA starB starAGC_weight starBGC_weight
  have hba : ∀ u, ProperExpr.weight u (ProperExpr.mul starBGC starAGC) =
      GradComb.const (LinComb.toScalar (ProperExpr.weight u (ProperExpr.mul starB starA))) :=
    gc_mul_weight_eq_const starBGC starAGC starB starA starBGC_weight starAGC_weight
  have hbab : ∀ u, ProperExpr.weight u (ProperExpr.mul starBGC (ProperExpr.mul starAGC starBGC)) =
      GradComb.const (LinComb.toScalar
        (ProperExpr.weight u (ProperExpr.mul starB (ProperExpr.mul starA starB)))) :=
    gc_mul_weight_eq_const _ _ _ _ starBGC_weight hab
  have haba : ∀ u, ProperExpr.weight u (ProperExpr.mul starAGC (ProperExpr.mul starBGC starAGC)) =
      GradComb.const (LinComb.toScalar
        (ProperExpr.weight u (ProperExpr.mul starA (ProperExpr.mul starB starA)))) :=
    gc_mul_weight_eq_const _ _ _ _ starAGC_weight hba
  have harg : (fun i : Fin 3 ↦ ProperExpr.weight w
      (![ProperExpr.add (ProperExpr.mul starAGC starBGC) (ProperExpr.mul starBGC starAGC),
         ProperExpr.mul starBGC (ProperExpr.mul starAGC starBGC),
         ProperExpr.mul starAGC (ProperExpr.mul starBGC starAGC)] i)) =
      fun i ↦ GradComb.const
        (![LinComb.toScalar
             (ProperExpr.weight w
               (ProperExpr.add (ProperExpr.mul starA starB) (ProperExpr.mul starB starA))),
           LinComb.toScalar
             (ProperExpr.weight w (ProperExpr.mul starB (ProperExpr.mul starA starB))),
           LinComb.toScalar
             (ProperExpr.weight w (ProperExpr.mul starA (ProperExpr.mul starB starA)))] i) := by
    funext i; fin_cases i
    · change ProperExpr.weight w
          (ProperExpr.add (ProperExpr.mul starAGC starBGC) (ProperExpr.mul starBGC starAGC)) =
        GradComb.const (LinComb.toScalar (ProperExpr.weight w
          (ProperExpr.add (ProperExpr.mul starA starB) (ProperExpr.mul starB starA))))
      rw [ProperExpr.weight_add, ProperExpr.weight_add, hab, hba,
        LinComb.toScalar_add, GradComb.const_add_punit]
    · exact hbab w
    · exact haba w
  rw [harg, GradComb.liftOp_const]

/-- **Example 7** (`ex finite deriv`, `main.tex:1029-1031`):
`weight_{aaa}(E) = d_{aaa}(E) >>= Null = 3` in `GradComb(ℕ)`. -/
theorem extDistGCExpr_derivWord_aaa_null :
    GradComb.evalAtOne
      (derivWord (gradCombSupport ℕ TwoChar) [.a, .a, .a] extDistGCExpr >>= ProperExpr.null) =
        3 := by
  rw [← weight_eq_derivWord_bind_null, extDistGCExpr_weight, GradComb.evalAtOne_const]
  exact extDistExpr_weight_aaa

/-- **Example 7** (`ex finite deriv`, `main.tex:1032-1033`):
`weight_{aab}(E) = d_{aab}(E) >>= Null = 0` in `GradComb(ℕ)`. -/
theorem extDistGCExpr_derivWord_aab_null :
    GradComb.evalAtOne
      (derivWord (gradCombSupport ℕ TwoChar) [.a, .a, .b] extDistGCExpr >>= ProperExpr.null) =
        0 := by
  rw [← weight_eq_derivWord_bind_null, extDistGCExpr_weight, GradComb.evalAtOne_const]
  exact extDistExpr_weight_aab

/-- Explicit transition step of the 7-state finite `GradComb(ℕ)`-automaton for Example 7. -/
private noncomputable def extDistStep : TwoChar → Fin 7 → GradComb ℕ (Fin 7)
  | .a, ⟨0, _⟩ => GradComb.opAct extDist
      ![GradComb.add (pure 1) (pure 2), pure 1, GradComb.add (pure 5) (pure 2)]
  | .a, ⟨1, _⟩ => pure 1
  | .a, ⟨2, _⟩ => pure 2
  | .a, ⟨3, _⟩ => GradComb.const 0
  | .a, ⟨4, _⟩ => pure 2
  | .a, ⟨5, _⟩ => GradComb.add (pure 5) (pure 2)
  | .a, ⟨6, _⟩ => pure 1
  | .b, ⟨0, _⟩ => GradComb.opAct extDist
      ![GradComb.add (pure 3) (pure 4), GradComb.add (pure 6) (pure 3), pure 4]
  | .b, ⟨1, _⟩ => pure 3
  | .b, ⟨2, _⟩ => GradComb.const 0
  | .b, ⟨3, _⟩ => pure 3
  | .b, ⟨4, _⟩ => pure 4
  | .b, ⟨5, _⟩ => pure 4
  | .b, ⟨6, _⟩ => GradComb.add (pure 6) (pure 3)

/-- The 7-state finite `CatAutomaton (KleisliCat (GradComb ℕ)) TwoChar` for Example 7
(Figure 2, `main.tex:1035-1143`). The states `0, ..., 6` represent:
`0 ↦ E`, `1 ↦ a*b*`, `2 ↦ a*`, `3 ↦ b*`, `4 ↦ b*a*`, `5 ↦ a*b*a*`, `6 ↦ b*a*b*`. -/
noncomputable def extDistFiniteAutomaton :
    CatAutomaton (KleisliCat (GradComb ℕ)) TwoChar
      (KleisliCat.mk (GradComb ℕ) PUnit.{1}) (KleisliCat.mk (GradComb ℕ) (Fin 7))
      (KleisliCat.mk (GradComb ℕ) PUnit.{1}) where
  initMor _ := pure (0 : Fin 7)
  trans c q := extDistStep c q
  finalMor _ := GradComb.const 1

private theorem extDistFiniteAutomaton_trans (c : TwoChar) (q : Fin 7) :
    kleisliEval (extDistFiniteAutomaton.trans c) q = extDistStep c q :=
  kleisliEval_apply (extDistStep c) q

private theorem extDistFiniteAutomaton_init :
    kleisliEval extDistFiniteAutomaton.initMor PUnit.unit = pure (0 : Fin 7) :=
  kleisliEval_apply (fun _ : PUnit.{1} ↦ (pure (0 : Fin 7) : GradComb ℕ (Fin 7))) PUnit.unit

private theorem extDistFiniteAutomaton_final (q : Fin 7) :
    kleisliEval extDistFiniteAutomaton.finalMor q = GradComb.const 1 :=
  kleisliEval_apply (fun _ : Fin 7 ↦ (GradComb.const 1 : GradComb ℕ PUnit.{1})) q

private noncomputable def stateExpr7 : Fin 7 → ProperExpr (LinComb ℕ) TwoChar
  | ⟨0, _⟩ => extDistExpr
  | ⟨1, _⟩ => ProperExpr.mul starA starB
  | ⟨2, _⟩ => starA
  | ⟨3, _⟩ => starB
  | ⟨4, _⟩ => ProperExpr.mul starB starA
  | ⟨5, _⟩ => ProperExpr.mul starA (ProperExpr.mul starB starA)
  | ⟨6, _⟩ => ProperExpr.mul starB (ProperExpr.mul starA starB)

private theorem weight_cons_starA (c : TwoChar) (v : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight (c :: v) starA) =
      match c with
      | .a => LinComb.toScalar (ProperExpr.weight v starA)
      | .b => 0 := by
  rw [toScalar_starA, toScalar_starA]
  cases c <;> simp

private theorem weight_cons_starB (c : TwoChar) (v : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight (c :: v) starB) =
      match c with
      | .a => 0
      | .b => LinComb.toScalar (ProperExpr.weight v starB) := by
  rw [toScalar_starB, toScalar_starB]
  cases c <;> simp

private theorem weight_cons_mul_lc (E₁ E₂ : ProperExpr (LinComb ℕ) TwoChar) (c : TwoChar)
    (v : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight (c :: v) (ProperExpr.mul E₁ E₂)) =
      (∑ i ∈ Finset.range (v.length + 1),
        LinComb.toScalar (ProperExpr.weight (c :: v.take i) E₁) *
          LinComb.toScalar (ProperExpr.weight (v.drop i) E₂)) +
      LinComb.toScalar (ProperExpr.weight [] E₁) *
        LinComb.toScalar (ProperExpr.weight (c :: v) E₂) := by
  rw [ProperExpr.weight_eq_series_coeff, ProperExpr.series_mul,
    FormalSeries.mul_coeff_reverse_split, LinComb.toScalar_add, lc_sum_scalar,
    LinComb.toScalar_mul]
  simp only [← ProperExpr.weight_eq_series_coeff]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ LinComb.toScalar_mul _ _

private theorem weight_nil_starA : LinComb.toScalar (ProperExpr.weight [] starA) = 1 := by
  rw [toScalar_starA]; simp

private theorem weight_nil_starB : LinComb.toScalar (ProperExpr.weight [] starB) = 1 := by
  rw [toScalar_starB]; simp

private theorem weight_cons_ab (c : TwoChar) (v : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight (c :: v) (ProperExpr.mul starA starB)) =
      match c with
      | .a => LinComb.toScalar (ProperExpr.weight v (ProperExpr.mul starA starB))
      | .b => LinComb.toScalar (ProperExpr.weight v starB) := by
  rw [weight_cons_mul_lc, weight_nil_starA, one_mul, weight_cons_starB]
  cases c with
  | a =>
    simp only [weight_cons_starA, add_zero]
    rw [ProperExpr.weight_mul, lc_sum_scalar]
    refine Finset.sum_congr rfl fun i _ ↦ (LinComb.toScalar_mul _ _).symm
  | b =>
    simp [weight_cons_starA]

private theorem weight_cons_ba (c : TwoChar) (v : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight (c :: v) (ProperExpr.mul starB starA)) =
      match c with
      | .a => LinComb.toScalar (ProperExpr.weight v starA)
      | .b => LinComb.toScalar (ProperExpr.weight v (ProperExpr.mul starB starA)) := by
  rw [weight_cons_mul_lc, weight_nil_starB, one_mul, weight_cons_starA]
  cases c with
  | a =>
    simp [weight_cons_starB]
  | b =>
    simp only [weight_cons_starB, add_zero]
    rw [ProperExpr.weight_mul, lc_sum_scalar]
    refine Finset.sum_congr rfl fun i _ ↦ (LinComb.toScalar_mul _ _).symm

private theorem weight_cons_aba (c : TwoChar) (v : List TwoChar) :
    LinComb.toScalar
      (ProperExpr.weight (c :: v) (ProperExpr.mul starA (ProperExpr.mul starB starA))) =
      match c with
      | .a =>
        LinComb.toScalar
          (ProperExpr.weight v (ProperExpr.mul starA (ProperExpr.mul starB starA))) +
        LinComb.toScalar (ProperExpr.weight v starA)
      | .b => LinComb.toScalar (ProperExpr.weight v (ProperExpr.mul starB starA)) := by
  rw [weight_cons_mul_lc, weight_nil_starA, one_mul, weight_cons_ba]
  cases c with
  | a =>
    simp only [weight_cons_starA]
    congr 1
    rw [ProperExpr.weight_mul, lc_sum_scalar]
    refine Finset.sum_congr rfl fun i _ ↦ (LinComb.toScalar_mul _ _).symm
  | b =>
    simp [weight_cons_starA]

private theorem weight_cons_bab (c : TwoChar) (v : List TwoChar) :
    LinComb.toScalar
      (ProperExpr.weight (c :: v) (ProperExpr.mul starB (ProperExpr.mul starA starB))) =
      match c with
      | .a => LinComb.toScalar (ProperExpr.weight v (ProperExpr.mul starA starB))
      | .b =>
        LinComb.toScalar
          (ProperExpr.weight v (ProperExpr.mul starB (ProperExpr.mul starA starB))) +
        LinComb.toScalar (ProperExpr.weight v starB) := by
  rw [weight_cons_mul_lc, weight_nil_starB, one_mul, weight_cons_ab]
  cases c with
  | a =>
    simp [weight_cons_starB]
  | b =>
    simp only [weight_cons_starB]
    congr 1
    rw [ProperExpr.weight_mul, lc_sum_scalar]
    refine Finset.sum_congr rfl fun i _ ↦ (LinComb.toScalar_mul _ _).symm

private theorem stateExpr7_nil (q : Fin 7) :
    LinComb.toScalar (ProperExpr.weight [] (stateExpr7 q)) = 1 := by
  fin_cases q
  · rw [stateExpr7, extDistExpr_weight_eq, extDist_apply]
    have h0 : LinComb.toScalar (ProperExpr.weight []
        (ProperExpr.add (ProperExpr.mul starA starB) (ProperExpr.mul starB starA))) = 2 := by
      rw [ProperExpr.weight_add, LinComb.toScalar_add, ProperExpr.weight_mul, ProperExpr.weight_mul]
      simp [weight_nil_starA, weight_nil_starB]
    have h1 : LinComb.toScalar (ProperExpr.weight []
        (ProperExpr.mul starB (ProperExpr.mul starA starB))) = 1 := by
      rw [ProperExpr.weight_mul]
      simp [weight_nil_starA, weight_nil_starB, ProperExpr.weight_mul]
    have h2 : LinComb.toScalar (ProperExpr.weight []
        (ProperExpr.mul starA (ProperExpr.mul starB starA))) = 1 := by
      rw [ProperExpr.weight_mul]
      simp [weight_nil_starA, weight_nil_starB, ProperExpr.weight_mul]
    rw [h0, h1, h2]
    decide
  · rw [stateExpr7, ProperExpr.weight_mul]
    simp [weight_nil_starA, weight_nil_starB]
  · exact weight_nil_starA
  · exact weight_nil_starB
  · rw [stateExpr7, ProperExpr.weight_mul]
    simp [weight_nil_starA, weight_nil_starB]
  · rw [stateExpr7, ProperExpr.weight_mul]
    simp [weight_nil_starA, weight_nil_starB, ProperExpr.weight_mul]
  · rw [stateExpr7, ProperExpr.weight_mul]
    simp [weight_nil_starA, weight_nil_starB, ProperExpr.weight_mul]

private theorem extDistFiniteAutomaton_run (w : List TwoChar) (q : Fin 7) :
    kleisliEval (extDistFiniteAutomaton.transWord w ≫ extDistFiniteAutomaton.finalMor) q =
      GradComb.const (LinComb.toScalar (ProperExpr.weight w (stateExpr7 q))) := by
  induction w generalizing q with
  | nil =>
    rw [CatAutomaton.transWord_nil, Category.id_comp, extDistFiniteAutomaton_final, stateExpr7_nil]
  | cons c v ih =>
    rw [CatAutomaton.transWord_cons, Category.assoc, kleisliEval_comp]
    ext φ
    rw [GradComb.eval_bind, GradComb.eval_const]
    have hih : (fun s : Fin 7 ↦
        (kleisliEval (extDistFiniteAutomaton.transWord v ≫ extDistFiniteAutomaton.finalMor) s).eval
          φ) = fun s ↦ LinComb.toScalar (ProperExpr.weight v (stateExpr7 s)) := by
      funext s; rw [ih s, GradComb.eval_const]
    rw [hih, extDistFiniteAutomaton_trans]
    fin_cases q <;> cases c <;> dsimp only [extDistStep, stateExpr7]
    · rw [GradComb.eval_opAct, extDistExpr_weight_eq]
      congr 1; funext i; fin_cases i
      · change (GradComb.add (pure (1 : Fin 7)) (pure 2)).eval _ = _
        rw [GradComb.eval_add, GradComb.eval_pure, GradComb.eval_pure,
          ProperExpr.weight_add, LinComb.toScalar_add, weight_cons_ab, weight_cons_ba]; rfl
      · change (pure (1 : Fin 7) : GradComb ℕ (Fin 7)).eval _ = _
        rw [GradComb.eval_pure, weight_cons_bab]; rfl
      · change (GradComb.add (pure (5 : Fin 7)) (pure 2)).eval _ = _
        rw [GradComb.eval_add, GradComb.eval_pure, GradComb.eval_pure, weight_cons_aba]; rfl
    · rw [GradComb.eval_opAct, extDistExpr_weight_eq]
      congr 1; funext i; fin_cases i
      · change (GradComb.add (pure (3 : Fin 7)) (pure 4)).eval _ = _
        rw [GradComb.eval_add, GradComb.eval_pure, GradComb.eval_pure,
          ProperExpr.weight_add, LinComb.toScalar_add, weight_cons_ab, weight_cons_ba]; rfl
      · change (GradComb.add (pure (6 : Fin 7)) (pure 3)).eval _ = _
        rw [GradComb.eval_add, GradComb.eval_pure, GradComb.eval_pure, weight_cons_bab]; rfl
      · change (pure (4 : Fin 7) : GradComb ℕ (Fin 7)).eval _ = _
        rw [GradComb.eval_pure, weight_cons_aba]; rfl
    · rw [GradComb.eval_pure, weight_cons_ab]
    · rw [GradComb.eval_pure, weight_cons_ab]
    · rw [GradComb.eval_pure, weight_cons_starA]
    · rw [GradComb.eval_const, weight_cons_starA]
    · rw [GradComb.eval_const, weight_cons_starB]
    · rw [GradComb.eval_pure, weight_cons_starB]
    · rw [GradComb.eval_pure, weight_cons_ba]
    · rw [GradComb.eval_pure, weight_cons_ba]
    · rw [GradComb.eval_add, GradComb.eval_pure, GradComb.eval_pure, weight_cons_aba]
    · rw [GradComb.eval_pure, weight_cons_aba]
    · rw [GradComb.eval_pure, weight_cons_bab]
    · rw [GradComb.eval_add, GradComb.eval_pure, GradComb.eval_pure, weight_cons_bab]

/-- **Example 7** (`ex finite deriv`, Figure 2, `main.tex:1035-1143`): the 7-state finite
`KleisliCat (GradComb ℕ)`-automaton `extDistFiniteAutomaton` recognizes the exact formal series
of `ExtDist(a*b* + b*a*, b*a*b*, a*b*a*)` on every word `w : List TwoChar`. -/
theorem extDistFiniteAutomaton_weight (w : List TwoChar) :
    kleisliEval (extDistFiniteAutomaton.weight w) PUnit.unit =
      ProperExpr.weight w extDistGCExpr := by
  rw [CatAutomaton.weight_eq, kleisliEval_comp, extDistFiniteAutomaton_init, pure_bind,
    extDistFiniteAutomaton_run, extDistGCExpr_weight]
  rfl

theorem extDistFiniteAutomaton_evalAtOne_weight (w : List TwoChar) :
    GradComb.evalAtOne (kleisliEval (extDistFiniteAutomaton.weight w) PUnit.unit) =
      LinComb.toScalar (ProperExpr.weight w extDistExpr) := by
  rw [extDistFiniteAutomaton_weight, extDistGCExpr_weight, GradComb.evalAtOne_const]

end Example7

/-! ## Example 8: Infinitely Many Derivated Terms for `F = E · c*` (`main.tex:1147-1154`) -/

section Example8

/-- Three-letter alphabet `{a, b, c}` used in Example 8 (`main.tex:1148`). -/
inductive ThreeChar : Type where
  /-- Letter `a`. -/
  | a : ThreeChar
  /-- Letter `b`. -/
  | b : ThreeChar
  /-- Letter `c`. -/
  | c : ThreeChar
deriving DecidableEq

/-- Star of `a` over `ThreeChar` in `GradComb ℕ`. -/
noncomputable def starA3 : ProperExpr (GradComb ℕ) ThreeChar :=
  ProperExpr.star (ProperExpr.char ThreeChar.a) (ProperExpr.null_char ThreeChar.a)

/-- Star of `b` over `ThreeChar` in `GradComb ℕ`. -/
noncomputable def starB3 : ProperExpr (GradComb ℕ) ThreeChar :=
  ProperExpr.star (ProperExpr.char ThreeChar.b) (ProperExpr.null_char ThreeChar.b)

/-- Star of `c` over `ThreeChar` in `GradComb ℕ`. -/
noncomputable def starC3 : ProperExpr (GradComb ℕ) ThreeChar :=
  ProperExpr.star (ProperExpr.char ThreeChar.c) (ProperExpr.null_char ThreeChar.c)

/-- `E = ExtDist(a*b* + b*a*, b*a*b*, a*b*a*)` over `ThreeChar` in `GradComb ℕ`. -/
noncomputable def extDistGC3 : ProperExpr (GradComb ℕ) ThreeChar :=
  ProperExpr.func (GradComb.liftOp extDist)
    ![ProperExpr.add (ProperExpr.mul starA3 starB3) (ProperExpr.mul starB3 starA3),
      ProperExpr.mul starB3 (ProperExpr.mul starA3 starB3),
      ProperExpr.mul starA3 (ProperExpr.mul starB3 starA3)]

/-- The expression `F = E · c*` of Example 8 (`main.tex:1148`). -/
noncomputable def extDistMulStarC : ProperExpr (GradComb ℕ) ThreeChar :=
  ProperExpr.mul extDistGC3 starC3

/-- The `n`-th derivated term `toExp(d_{aⁿ}(E)) · c*` from Example 8 (`main.tex:1151`). -/
noncomputable def extDistMulStarCTerm (n : ℕ) : ProperExpr (GradComb ℕ) ThreeChar :=
  ProperExpr.mul
    ((gradCombSupport ℕ ThreeChar).toExp
      (derivWord (gradCombSupport ℕ ThreeChar) (List.replicate n ThreeChar.a) extDistGC3))
    starC3

private theorem gc3_star_coeff_const (ch : ThreeChar) (w : List ThreeChar) :
    (FormalSeries.star (ProperExpr.char (M := GradComb ℕ) ch).series).coeff w =
      GradComb.const (if ∀ x ∈ w, x = ch then 1 else 0) := by
  induction w with
  | nil =>
    rw [FormalSeries.star_coeff_nil]
    simp
  | cons y v ih =>
    rw [FormalSeries.star_coeff_cons, Finset.sum_eq_single 0]
    · simp only [List.take_zero, List.drop_zero, ProperExpr.series_char]
      rw [FormalSeries.char_coeff_cons]
      rw [ProperExpr.series_char] at ih
      by_cases hyc : y = ch
      · simp [hyc, ih]
      · simp [hyc]
    · intro i hi hne0
      have hne : v.take i ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_take, List.length_nil] at hlen
        have hi' : i ≤ v.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        omega
      rw [ProperExpr.series_char, FormalSeries.char_coeff_cons]
      simp [hne]
    · intro h; simp at h

private theorem starC3_weight (w : List ThreeChar) :
    ProperExpr.weight w starC3 = GradComb.const (if ∀ x ∈ w, x = ThreeChar.c then 1 else 0) := by
  rw [ProperExpr.weight_eq_series_coeff, starC3, ProperExpr.series_star, gc3_star_coeff_const]

private theorem starA3_weight (w : List ThreeChar) :
    ProperExpr.weight w starA3 = GradComb.const (if ∀ x ∈ w, x = ThreeChar.a then 1 else 0) := by
  rw [ProperExpr.weight_eq_series_coeff, starA3, ProperExpr.series_star, gc3_star_coeff_const]

private theorem starB3_weight (w : List ThreeChar) :
    ProperExpr.weight w starB3 = GradComb.const (if ∀ x ∈ w, x = ThreeChar.b then 1 else 0) := by
  rw [ProperExpr.weight_eq_series_coeff, starB3, ProperExpr.series_star, gc3_star_coeff_const]

private theorem extDistGC3_weight_aPow (n : ℕ) (hn : 1 ≤ n) :
    ProperExpr.weight (List.replicate n ThreeChar.a) extDistGC3 = GradComb.const n := by
  have hab : ProperExpr.weight (List.replicate n ThreeChar.a) (ProperExpr.mul starA3 starB3) =
      GradComb.const 1 := by
    rw [ProperExpr.weight_mul, List.length_replicate, Finset.sum_eq_single n]
    · simp [starA3_weight, starB3_weight]
    · intro i hi hne
      have hlt : i < n := by have := Finset.mem_range.mp hi; omega
      have hdrop : (List.replicate n ThreeChar.a).drop i = List.replicate (n - i) ThreeChar.a := by
        simp [List.drop_replicate]
      rw [starB3_weight, hdrop]
      have hsub : n - i ≠ 0 := by omega
      simp [hsub]
    · intro h; simp at h
  have hba : ∀ m : ℕ,
      ProperExpr.weight (List.replicate m ThreeChar.a) (ProperExpr.mul starB3 starA3) =
        GradComb.const 1 := by
    intro m
    rw [ProperExpr.weight_mul, List.length_replicate, Finset.sum_eq_single 0]
    · simp [starA3_weight, starB3_weight]
    · intro i hi hne
      have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have htake : (List.replicate m ThreeChar.a).take i = List.replicate i ThreeChar.a := by
        simp [List.take_replicate, Nat.min_eq_left hle]
      rw [starB3_weight, htake]
      simp [hne]
    · intro h; simp at h
  have hbab : ProperExpr.weight (List.replicate n ThreeChar.a)
      (ProperExpr.mul starB3 (ProperExpr.mul starA3 starB3)) = GradComb.const 1 := by
    rw [ProperExpr.weight_mul, List.length_replicate, Finset.sum_eq_single 0]
    · simp [starB3_weight, hab]
    · intro i hi hne
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have htake : (List.replicate n ThreeChar.a).take i = List.replicate i ThreeChar.a := by
        simp [List.take_replicate, Nat.min_eq_left hle]
      rw [starB3_weight, htake]
      simp [hne]
    · intro h; simp at h
  have haba : ProperExpr.weight (List.replicate n ThreeChar.a)
      (ProperExpr.mul starA3 (ProperExpr.mul starB3 starA3)) = GradComb.const (n + 1) := by
    rw [ProperExpr.weight_mul, List.length_replicate]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        ProperExpr.weight ((List.replicate n ThreeChar.a).take i) starA3 *
          ProperExpr.weight ((List.replicate n ThreeChar.a).drop i)
            (ProperExpr.mul starB3 starA3) = GradComb.const 1 := by
      intro i hi
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have htake : (List.replicate n ThreeChar.a).take i = List.replicate i ThreeChar.a := by
        simp [List.take_replicate, Nat.min_eq_left hle]
      have hdrop : (List.replicate n ThreeChar.a).drop i = List.replicate (n - i) ThreeChar.a := by
        simp [List.drop_replicate]
      rw [htake, hdrop, starA3_weight, hba]
      simp
    rw [Finset.sum_congr rfl hterm, gc_const_sum]
    simp
  rw [extDistGC3, ProperExpr.weight_func]
  have h0 : ProperExpr.weight (List.replicate n ThreeChar.a)
      (ProperExpr.add (ProperExpr.mul starA3 starB3) (ProperExpr.mul starB3 starA3)) =
      GradComb.const 2 := by
    rw [ProperExpr.weight_add, hab, hba, ← GradComb.const_add_punit]
  have hvec : (fun i : Fin 3 ↦ ProperExpr.weight (List.replicate n ThreeChar.a)
      (![ProperExpr.add (ProperExpr.mul starA3 starB3) (ProperExpr.mul starB3 starA3),
         ProperExpr.mul starB3 (ProperExpr.mul starA3 starB3),
         ProperExpr.mul starA3 (ProperExpr.mul starB3 starA3)] i)) =
      fun i ↦ GradComb.const (![2, 1, n + 1] i) := by
    funext i; fin_cases i
    · simpa using h0
    · simpa using hbab
    · simpa using haba
  rw [hvec, GradComb.liftOp_const, extDist_apply]
  congr 1
  omega

/-- **Example 8** (`main.tex:1150-1153`): For every `n : ℕ` and word `w : List ThreeChar`,
`d_{aⁿ}(E · c*)` has the exact same weight as the single derivated term
`toExp(d_{aⁿ}(E)) · c*`. -/
theorem extDistMulStarC_derivWord_aPow_weight (n : ℕ) (w : List ThreeChar) :
    (derivWord (gradCombSupport ℕ ThreeChar) (List.replicate n ThreeChar.a) extDistMulStarC >>=
        ProperExpr.weight w) =
      ProperExpr.weight w (extDistMulStarCTerm n) := by
  rw [← weight_append_eq_derivWord_bind_weight, extDistMulStarC, ProperExpr.weight_mul,
    extDistMulStarCTerm, ProperExpr.weight_mul, List.length_append, List.length_replicate]
  rw [show n + w.length + 1 = n + (w.length + 1) by omega, Finset.sum_range_add]
  have hzero :
      (∑ i ∈ Finset.range n,
        ProperExpr.weight ((List.replicate n ThreeChar.a ++ w).take i) extDistGC3 *
          ProperExpr.weight ((List.replicate n ThreeChar.a ++ w).drop i) starC3) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hlt : i < n := Finset.mem_range.mp hi
    rw [starC3_weight]
    have ha_mem : ThreeChar.a ∈ (List.replicate n ThreeChar.a ++ w).drop i := by
      have hdrop : (List.replicate n ThreeChar.a ++ w).drop i =
          List.replicate (n - i) ThreeChar.a ++ w := by
        rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
      rw [hdrop, List.mem_append]
      exact Or.inl (List.mem_replicate.mpr ⟨by omega, rfl⟩)
    have hnot : ¬ ∀ x ∈ (List.replicate n ThreeChar.a ++ w).drop i, x = ThreeChar.c := by
      intro hall
      have := hall ThreeChar.a ha_mem
      exact ThreeChar.noConfusion this
    simp [hnot]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htake : (List.replicate n ThreeChar.a ++ w).take (n + j) =
      List.replicate n ThreeChar.a ++ w.take j := by
    rw [List.take_append, List.length_replicate, List.take_of_length_le (by simp),
      Nat.add_sub_cancel_left]
  have hdrop : (List.replicate n ThreeChar.a ++ w).drop (n + j) = w.drop j := by
    rw [List.drop_append, List.length_replicate, List.drop_of_length_le (by simp),
      Nat.add_sub_cancel_left, List.nil_append]
  rw [htake, hdrop, weight_append_eq_derivWord_bind_weight (gradCombSupport ℕ ThreeChar),
    ← (gradCombSupport ℕ ThreeChar).weight_toExp]

/-- Nullability of the `n`-th derivated term `toExp(d_{aⁿ}(E)) · c*` (`n ≥ 1`) equals `n`
(`main.tex:1151-1153`). -/
theorem extDistMulStarCTerm_null (n : ℕ) (hn : 1 ≤ n) :
    GradComb.evalAtOne (extDistMulStarCTerm n).null = n := by
  rw [ProperExpr.null_eq_weight_nil, extDistMulStarCTerm, ProperExpr.weight_mul]
  simp only [List.length_nil, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
    List.take_zero, List.drop_zero, starC3_weight, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, ↓reduceIte, GradComb.const_one_punit, mul_one]
  rw [(gradCombSupport ℕ ThreeChar).weight_toExp,
    ← weight_append_eq_derivWord_bind_weight, List.append_nil, extDistGC3_weight_aPow n hn,
    GradComb.evalAtOne_const]

/-- **Example 8** (`main.tex:1147-1154`): The derivated terms `toExp(d_{aⁿ}(E)) · c*` have
pairwise distinct formal series for all `n ≥ 1`, so `F = E · c*` produces infinitely many
semantically distinct derivated terms even under `GradComb(ℕ)`. -/
theorem extDistMulStarCTerm_series_infinite :
    Set.Infinite (Set.range fun n : ℕ ↦ (extDistMulStarCTerm n).series) := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ (extDistMulStarCTerm (n + 1)).series) ?_ ?_
  · intro m n hmn
    have h0 := congrArg (fun S : FormalSeries ThreeChar (GradComb ℕ PUnit.{1}) ↦
      GradComb.evalAtOne (S.coeff [])) hmn
    simp only [← ProperExpr.weight_eq_series_coeff, ← ProperExpr.null_eq_weight_nil,
      extDistMulStarCTerm_null (m + 1) (by omega),
      extDistMulStarCTerm_null (n + 1) (by omega)] at h0
    omega
  · intro n; exact ⟨n + 1, rfl⟩

/-- Corollary of Example 8: the set of word derivatives `{ d_w(E · c*) | w ∈ {a, b, c}* }` in
`GradComb(ℕ)` is infinite (`main.tex:1147-1154`). -/
theorem extDistMulStarC_derivWord_infinite :
    Set.Infinite (Set.range fun w : List ThreeChar ↦
      derivWord (gradCombSupport ℕ ThreeChar) w extDistMulStarC) := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦
      derivWord (gradCombSupport ℕ ThreeChar)
        (List.replicate (n + 1) ThreeChar.a) extDistMulStarC) ?_ ?_
  · intro m n hmn
    have h0 := congrArg (fun d ↦ GradComb.evalAtOne (d >>= ProperExpr.weight [])) hmn
    rw [extDistMulStarC_derivWord_aPow_weight, extDistMulStarC_derivWord_aPow_weight,
      ← ProperExpr.null_eq_weight_nil, ← ProperExpr.null_eq_weight_nil,
      extDistMulStarCTerm_null (m + 1) (by omega),
      extDistMulStarCTerm_null (n + 1) (by omega)] at h0
    omega
  · intro n; exact ⟨List.replicate (n + 1) ThreeChar.a, rfl⟩

end Example8

end

end Papers.arxiv_2208_14724
