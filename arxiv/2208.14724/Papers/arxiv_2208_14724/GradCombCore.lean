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
# The Graded Linear-Combination Monad (`GradComb`)

This module formalizes the core `GradComb` monad and expressive support from Section 6
(`sec new mon`, `main.tex:960-1017`) of Attou, Mignot, Miklarz, and Nicart,
*"Monadic Expressions and their Derivatives"*:

* `Papers.arxiv_2208_14724.RawGradComb`, `Papers.arxiv_2208_14724.toOp`,
  `Papers.arxiv_2208_14724.alpha`, `Papers.arxiv_2208_14724.rawPure`,
  `Papers.arxiv_2208_14724.rawBind`: the raw composite functor
  `GradMod (endOperad K) (LinComb K S)` and its conversion operations (`main.tex:960-983`).
* `Papers.arxiv_2208_14724.GradComb`: the evaluation quotient of `RawGradComb K S`, forming
  a lawful monad with `Semiring (GradComb K PUnit)` isomorphic to `K → K`.
* `Papers.arxiv_2208_14724.gradCombSupport`: the `ExpressiveSupport (GradComb K) A`
  realizing operadic composition on pointwise-lifted operations (`main.tex:984-1017`).
* `Papers.arxiv_2208_14724.rawGradComb_bind_pure_ne` and
  `Papers.arxiv_2208_14724.gradComb_paperOne_mul_ne`: formalization-note counterexamples.
* `Papers.arxiv_2208_14724.GradComb.instLawfulMonad`,
  `Papers.arxiv_2208_14724.GradComb.unitRingEquiv`, and
  `Papers.arxiv_2208_14724.derivChar_gradCombToExp`.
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

theorem evalRaw_eq {K : Type u} [Semiring K] {S : Type u} (m : RawGradComb K S)
    (φ : S → K) :
    evalRaw m φ = m.op (fun i ↦ (m.args i).toFinsupp.sum fun s k ↦ k * φ s) := by rfl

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

@[simp]
theorem gradCombSupport_toExp {K : Type u} [Semiring K] {A : Type u} :
    (gradCombSupport K A).toExp = gradCombToExp := by rfl

@[simp]
theorem gradCombSupport_zero {K : Type u} [Semiring K] {A : Type u} :
    (gradCombSupport K A).zero = GradComb.const 0 := by rfl

@[simp]
theorem gradCombSupport_add {K : Type u} [Semiring K] {A : Type u}
    (m₁ m₂ : GradComb K (ProperExpr (GradComb K) A)) :
    (gradCombSupport K A).add m₁ m₂ = GradComb.add m₁ m₂ := by rfl

@[simp]
theorem gradCombSupport_rmul {K : Type u} [Semiring K] {A : Type u}
    (m : GradComb K (ProperExpr (GradComb K) A)) (F : ProperExpr (GradComb K) A) :
    (gradCombSupport K A).rmul m F = pure (ProperExpr.mul (gradCombToExp m) F) := by rfl

theorem gradCombSupport_lsmul_const {K : Type u} [Semiring K] {A : Type u} (c : K)
    (m : GradComb K (ProperExpr (GradComb K) A)) :
    (gradCombSupport K A).lsmul (GradComb.const c) m = GradComb.scaleLeft c m := by
  classical
  change (if h : ∃ c' : K, GradComb.const (S := PUnit.{u + 1}) c = GradComb.const c' then
      GradComb.scaleLeft (Classical.choose h) m else _) = _
  split_ifs with h
  · have hch : Classical.choose h = c := by
      have hspec := congrArg (fun x : GradComb K PUnit.{u + 1} ↦ x.eval (fun _ ↦ 0))
        (Classical.choose_spec h)
      simpa [GradComb.eval_const] using hspec.symm
    rw [hch]
  · exact absurd ⟨c, rfl⟩ h

theorem gradComb_bind_add {K : Type u} [Semiring K] {S T : Type u}
    (m₁ m₂ : GradComb K S) (f : S → GradComb K T) :
    (GradComb.add m₁ m₂ >>= f) = GradComb.add (m₁ >>= f) (m₂ >>= f) := by
  ext φ; simp [GradComb.eval_bind]

theorem gradComb_bind_const_zero {K : Type u} [Semiring K] {S T : Type u}
    (f : S → GradComb K T) : (GradComb.const 0 >>= f) = GradComb.const 0 := by
  ext φ; simp [GradComb.eval_bind]

theorem gradComb_bind_scaleLeft {K : Type u} [Semiring K] {S T : Type u} (c : K)
    (m : GradComb K S) (f : S → GradComb K T) :
    (GradComb.scaleLeft c m >>= f) = GradComb.scaleLeft c (m >>= f) := by
  ext φ; simp [GradComb.eval_bind]

theorem gradComb_map_add {K : Type u} [Semiring K] {S T : Type u} (f : S → T)
    (m₁ m₂ : GradComb K S) : f <$> GradComb.add m₁ m₂ = GradComb.add (f <$> m₁) (f <$> m₂) := by
  ext φ; simp [GradComb.eval_map]

theorem gradComb_map_const_zero {K : Type u} [Semiring K] {S T : Type u} (f : S → T) :
    f <$> (GradComb.const 0 : GradComb K S) = GradComb.const 0 := by
  ext φ; simp [GradComb.eval_map]

theorem gradComb_map_opAct {K : Type u} [Semiring K] {S T : Type u} {n : ℕ}
    (f : S → T) (g : (Fin n → K) → K) (ms : Fin n → GradComb K S) :
    f <$> GradComb.opAct g ms = GradComb.opAct g (fun i ↦ f <$> ms i) := by
  ext φ; simp [GradComb.eval_map]

private theorem eval_derivChar_sumList {K : Type u} [Semiring K] {A : Type u} (a : A)
    (Es : List (ProperExpr (GradComb K) A)) (φ : ProperExpr (GradComb K) A → K) :
    (derivChar (gradCombSupport K A) a (ProperExpr.sumList Es)).eval φ =
      (Es.map fun E ↦ (derivChar (gradCombSupport K A) a E).eval φ).sum := by
  induction Es with
  | nil => simp [ProperExpr.sumList_nil]
  | cons E Es ih =>
    rw [ProperExpr.sumList_cons, derivChar_add, gradCombSupport_add, GradComb.eval_add, ih]
    simp

/-- `d_a(toExp m) = m >>= d_a` for `gradCombSupport` (`main.tex:987`). -/
theorem derivChar_gradCombToExp {K : Type u} [Semiring K] {A : Type u} (a : A)
    (m : GradComb K (ProperExpr (GradComb K) A)) :
    derivChar (gradCombSupport K A) a (gradCombToExp m) =
      (m >>= derivChar (gradCombSupport K A) a) := by
  ext φ
  rw [gradCombToExp, derivChar_func, gradCombSupport_opAct_liftOp, GradComb.eval_opAct,
    GradComb.eval_bind, ← GradComb.evalRaw_rep]
  change m.rep.op (fun i ↦
      (derivChar (gradCombSupport K A) a (linCombGCExp (m.rep.args i))).eval φ) =
    m.rep.op (fun i ↦ (m.rep.args i).toFinsupp.sum fun E k ↦
      k * (derivChar (gradCombSupport K A) a E).eval φ)
  refine congrArg m.rep.op (funext fun i ↦ ?_)
  rw [linCombGCExp, eval_derivChar_sumList, List.map_map, finset_sum_toList]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [Function.comp_apply, derivChar_lsmul, gradCombSupport_lsmul_const, GradComb.eval_scaleLeft]

end

end Papers.arxiv_2208_14724
