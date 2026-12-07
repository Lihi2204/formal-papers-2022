module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ngoc Hoang Anh Mai, "A symbolic algorithm
   for exact polynomial optimization strengthened with Fritz John conditions", arXiv:2206.02643,
   https://arxiv.org/abs/2206.02643. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.QuadraticModule.RealRadical
public import PaperLib.Algebra.Order.RealNullstellensatz
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Core Definitions for Exact Polynomial Optimization with Fritz John Conditions

Defines `S(g)` via `MvPolynomial.basicClosedSet`, optimal value `f^*`, polynomial gradients,
Fritz John and KKT optimality conditions (bridged to `Optimization.NonlinearProgram`), lifted
systems (`h_FJ`, `h_FJ^+`, `h_KKT`, `h_KKT^+`), sets `W_1, …, W_4`, critical point sets `C(g)`,
`C^+(g)`, singularities of `S(g)`, and singular systems `h_sing`, `h_sing^+` for
`arXiv:2206.02643v2`.
-/

public section

open MvPolynomial Set

namespace Papers.arxiv_2206_02643

/-- Basic semi-algebraic set `S(g) = {x ∈ ℝⁿ : ∀ j, g_j(x) ≥ 0}` via `MvPolynomial.basicClosedSet`.
-/
@[expose] def basicSemialgebraicSet {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    Set (Fin n → ℝ) :=
  MvPolynomial.basicClosedSet (Set.range g)

theorem basicSemialgebraicSet_def {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    basicSemialgebraicSet g = MvPolynomial.basicClosedSet (Set.range g) := rfl

@[simp, grind =]
theorem mem_basicSemialgebraicSet_iff {n m : ℕ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {x : Fin n → ℝ} :
    x ∈ basicSemialgebraicSet g ↔ ∀ j : Fin m, 0 ≤ eval x (g j) := by
  simp [basicSemialgebraicSet, MvPolynomial.mem_basicClosedSet_iff]

/-- Extended-real optimal value `f^* = inf_{x ∈ S(g)} f(x) ∈ ℝ ∪ {±∞}` (Eq. 1). -/
@[expose] noncomputable def popOptimalValue {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : EReal :=
  sInf ((fun x ↦ ((eval x f : ℝ) : EReal)) '' basicSemialgebraicSet g)

theorem popOptimalValue_def {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    popOptimalValue f g =
      sInf ((fun x ↦ ((eval x f : ℝ) : EReal)) '' basicSemialgebraicSet g) := rfl

/-- Predicate that `xStar` is a global optimal solution of `min_{x ∈ S(g)} f(x)`. -/
@[expose] def IsOptimalSolution {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (xStar : Fin n → ℝ) : Prop :=
  xStar ∈ basicSemialgebraicSet g ∧ ∀ x ∈ basicSemialgebraicSet g, eval xStar f ≤ eval x f

@[simp, grind =]
theorem isOptimalSolution_iff {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {xStar : Fin n → ℝ} :
    IsOptimalSolution f g xStar ↔
      xStar ∈ basicSemialgebraicSet g ∧ ∀ x ∈ basicSemialgebraicSet g, eval xStar f ≤ eval x f :=
  Iff.rfl

/-- If `xStar` is a global optimal solution of `min_{x ∈ S(g)} f(x)`, then `f^* = f(xStar)`. -/
theorem IsOptimalSolution.popOptimalValue_eq {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {xStar : Fin n → ℝ}
    (hopt : IsOptimalSolution f g xStar) :
    popOptimalValue f g = (eval xStar f : EReal) := by
  refine le_antisymm ?_ ?_
  · exact sInf_le ⟨xStar, hopt.1, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.2 (hopt.2 x hx)

/-- Coordinate gradient `∇ p(x) = (∂p/∂x_1(x), …, ∂p/∂x_n(x))`. -/
@[expose] noncomputable def polyGrad {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i ↦ eval x (pderiv i p)

theorem polyGrad_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    polyGrad p x = fun i ↦ eval x (pderiv i p) := rfl

@[simp]
theorem polyGrad_apply {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    polyGrad p x i = eval x (pderiv i p) := rfl

/-- Nonnegative-multiplier Fritz John optimality conditions at `u ∈ S(g)` (Eq. 3). -/
@[expose] def SatisfiesFritzJohn {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) : Prop :=
  u ∈ basicSemialgebraicSet g ∧
  ∃ lam : Fin (m + 1) → ℝ, (∀ j : Fin (m + 1), 0 ≤ lam j) ∧
    (∀ i : Fin n, lam 0 * polyGrad f u i = ∑ j : Fin m, lam j.succ * polyGrad (g j) u i) ∧
    (∀ j : Fin m, lam j.succ * eval u (g j) = 0) ∧ ∑ j : Fin (m + 1), lam j ^ 2 = 1

theorem satisfiesFritzJohn_def {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) :
    SatisfiesFritzJohn f g u ↔
      u ∈ basicSemialgebraicSet g ∧
      ∃ lam : Fin (m + 1) → ℝ, (∀ j : Fin (m + 1), 0 ≤ lam j) ∧
        (∀ i : Fin n, lam 0 * polyGrad f u i = ∑ j : Fin m, lam j.succ * polyGrad (g j) u i) ∧
        (∀ j : Fin m, lam j.succ * eval u (g j) = 0) ∧ ∑ j : Fin (m + 1), lam j ^ 2 = 1 :=
  Iff.rfl

/-- Squared-multiplier Fritz John optimality conditions at `u ∈ S(g)` (Eq. 3). -/
@[expose] def SatisfiesFritzJohnSq {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) : Prop :=
  u ∈ basicSemialgebraicSet g ∧
  ∃ lam : Fin (m + 1) → ℝ,
    (∀ i : Fin n, lam 0 ^ 2 * polyGrad f u i =
      ∑ j : Fin m, lam j.succ ^ 2 * polyGrad (g j) u i) ∧
    (∀ j : Fin m, lam j.succ ^ 2 * eval u (g j) = 0) ∧ ∑ j : Fin (m + 1), lam j ^ 2 = 1

theorem satisfiesFritzJohnSq_def {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) :
    SatisfiesFritzJohnSq f g u ↔
      u ∈ basicSemialgebraicSet g ∧
      ∃ lam : Fin (m + 1) → ℝ,
        (∀ i : Fin n, lam 0 ^ 2 * polyGrad f u i =
          ∑ j : Fin m, lam j.succ ^ 2 * polyGrad (g j) u i) ∧
        (∀ j : Fin m, lam j.succ ^ 2 * eval u (g j) = 0) ∧ ∑ j : Fin (m + 1), lam j ^ 2 = 1 :=
  Iff.rfl

/-- Nonnegative-multiplier KKT optimality conditions at `u ∈ S(g)` (Eq. 4). -/
@[expose] def SatisfiesKKT {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) : Prop :=
  u ∈ basicSemialgebraicSet g ∧
  ∃ lam : Fin m → ℝ, (∀ j : Fin m, 0 ≤ lam j) ∧
    (∀ i : Fin n, polyGrad f u i = ∑ j : Fin m, lam j * polyGrad (g j) u i) ∧
    (∀ j : Fin m, lam j * eval u (g j) = 0)

theorem satisfiesKKT_def {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) :
    SatisfiesKKT f g u ↔
      u ∈ basicSemialgebraicSet g ∧
      ∃ lam : Fin m → ℝ, (∀ j : Fin m, 0 ≤ lam j) ∧
        (∀ i : Fin n, polyGrad f u i = ∑ j : Fin m, lam j * polyGrad (g j) u i) ∧
        (∀ j : Fin m, lam j * eval u (g j) = 0) :=
  Iff.rfl

/-- Squared-multiplier KKT optimality conditions at `u ∈ S(g)` (Eq. 4). -/
@[expose] def SatisfiesKKTSq {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) : Prop :=
  u ∈ basicSemialgebraicSet g ∧
  ∃ lam : Fin m → ℝ,
    (∀ i : Fin n, polyGrad f u i = ∑ j : Fin m, lam j ^ 2 * polyGrad (g j) u i) ∧
    (∀ j : Fin m, lam j ^ 2 * eval u (g j) = 0)

theorem satisfiesKKTSq_def {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) :
    SatisfiesKKTSq f g u ↔
      u ∈ basicSemialgebraicSet g ∧
      ∃ lam : Fin m → ℝ,
        (∀ i : Fin n, polyGrad f u i = ∑ j : Fin m, lam j ^ 2 * polyGrad (g j) u i) ∧
        (∀ j : Fin m, lam j ^ 2 * eval u (g j) = 0) :=
  Iff.rfl

/-- Canonical `Optimization.NonlinearProgram` carrier for `min_{x ∈ S(g)} f(x)`. -/
@[expose] noncomputable def polyOptProgram {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    Optimization.NonlinearProgram (Fin n → ℝ) Empty (Fin m) where
  obj x := eval x f
  eqCon := Empty.elim
  ineqCon j x := eval x (g j)

@[simp]
theorem polyOptProgram_obj {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    (polyOptProgram f g).obj x = eval x f := rfl

@[simp]
theorem polyOptProgram_ineqCon {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (j : Fin m) (x : Fin n → ℝ) :
    (polyOptProgram f g).ineqCon j x = eval x (g j) := rfl

theorem isFeasible_polyOptProgram_iff {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    (polyOptProgram f g).IsFeasible x ↔ x ∈ basicSemialgebraicSet g := by
  simp [Optimization.NonlinearProgram.isFeasible_iff, polyOptProgram]

/-- Lift a polynomial in `x ∈ ℝⁿ` to `ℝⁿ × ℝᵏ` via `Sum.inl`. -/
@[expose] noncomputable def liftX {n k : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n ⊕ Fin k) ℝ :=
  rename Sum.inl p

theorem liftX_def {n k : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    liftX (k := k) p = rename Sum.inl p := rfl

/-- Coordinate variable `λ_j` in `ℝⁿ × ℝᵏ` via `Sum.inr j`. -/
@[expose] noncomputable def varLam {n k : ℕ} (j : Fin k) : MvPolynomial (Fin n ⊕ Fin k) ℝ :=
  X (Sum.inr j)

theorem varLam_def {n k : ℕ} (j : Fin k) :
    varLam (n := n) j = X (Sum.inr j) := rfl

@[simp] theorem eval_liftX {n k : ℕ} (p : MvPolynomial (Fin n) ℝ) (z : Fin n ⊕ Fin k → ℝ) :
    eval z (liftX p) = eval (z ∘ Sum.inl) p := by simp [liftX, eval_rename]

@[simp] theorem eval_varLam {n k : ℕ} (j : Fin k) (z : Fin n ⊕ Fin k → ℝ) :
    eval z (varLam j) = z (Sum.inr j) := by simp [varLam]

@[simp] theorem aeval_liftX {n k : ℕ} (p : MvPolynomial (Fin n) ℝ) (z : Fin n ⊕ Fin k → ℝ) :
    aeval z (liftX p) = eval (z ∘ Sum.inl) p := by simp [liftX, aeval_rename]

@[simp] theorem aeval_varLam {n k : ℕ} (j : Fin k) (z : Fin n ⊕ Fin k → ℝ) :
    aeval z (varLam j) = z (Sum.inr j) := by simp [varLam]

/-- Fritz John polynomial system `h_FJ` in `ℝ[x, λ_0, …, λ_m]` (Eq. 6). -/
@[expose] noncomputable def polyFJ {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : Set (MvPolynomial (Fin n ⊕ Fin (m + 1)) ℝ) :=
  range (fun i : Fin n ↦
      varLam 0 * liftX (pderiv i f) - ∑ j : Fin m, varLam j.succ * liftX (pderiv i (g j))) ∪
    range (fun j : Fin m ↦ varLam j.succ * liftX (g j)) ∪ {1 - ∑ j : Fin (m + 1), varLam j ^ 2}

theorem polyFJ_def {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    polyFJ f g =
      range (fun i : Fin n ↦
        varLam 0 * liftX (pderiv i f) - ∑ j : Fin m, varLam j.succ * liftX (pderiv i (g j))) ∪
      range (fun j : Fin m ↦ varLam j.succ * liftX (g j)) ∪
      {1 - ∑ j : Fin (m + 1), varLam j ^ 2} := rfl

/-- Squared-multiplier Fritz John system `h_FJ^+` in `ℝ[x, λ_0, …, λ_m]` (Eq. 7). -/
@[expose] noncomputable def polyFJPlus {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : Set (MvPolynomial (Fin n ⊕ Fin (m + 1)) ℝ) :=
  range (fun i : Fin n ↦
      varLam 0 ^ 2 * liftX (pderiv i f) -
        ∑ j : Fin m, varLam j.succ ^ 2 * liftX (pderiv i (g j))) ∪
    range (fun j : Fin m ↦ varLam j.succ ^ 2 * liftX (g j)) ∪ {1 - ∑ j : Fin (m + 1), varLam j ^ 2}

theorem polyFJPlus_def {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    polyFJPlus f g =
      range (fun i : Fin n ↦
        varLam 0 ^ 2 * liftX (pderiv i f) -
          ∑ j : Fin m, varLam j.succ ^ 2 * liftX (pderiv i (g j))) ∪
      range (fun j : Fin m ↦ varLam j.succ ^ 2 * liftX (g j)) ∪
      {1 - ∑ j : Fin (m + 1), varLam j ^ 2} := rfl

/-- KKT polynomial system `h_KKT` in `ℝ[x, λ_1, …, λ_m]` (Eq. 8). -/
@[expose] noncomputable def polyKKT {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : Set (MvPolynomial (Fin n ⊕ Fin m) ℝ) :=
  range (fun i : Fin n ↦ liftX (pderiv i f) - ∑ j : Fin m, varLam j * liftX (pderiv i (g j))) ∪
    range (fun j : Fin m ↦ varLam j * liftX (g j))

theorem polyKKT_def {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    polyKKT f g =
      range (fun i : Fin n ↦ liftX (pderiv i f) - ∑ j : Fin m, varLam j * liftX (pderiv i (g j))) ∪
      range (fun j : Fin m ↦ varLam j * liftX (g j)) := rfl

/-- Squared-multiplier KKT system `h_KKT^+` in `ℝ[x, λ_1, …, λ_m]` (Eq. 9). -/
@[expose] noncomputable def polyKKTPlus {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : Set (MvPolynomial (Fin n ⊕ Fin m) ℝ) :=
  range (fun i : Fin n ↦
      liftX (pderiv i f) - ∑ j : Fin m, varLam j ^ 2 * liftX (pderiv i (g j))) ∪
    range (fun j : Fin m ↦ varLam j ^ 2 * liftX (g j))

theorem polyKKTPlus_def {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    polyKKTPlus f g =
      range (fun i : Fin n ↦
        liftX (pderiv i f) - ∑ j : Fin m, varLam j ^ 2 * liftX (pderiv i (g j))) ∪
      range (fun j : Fin m ↦ varLam j ^ 2 * liftX (g j)) := rfl

/-- Lifted Fritz John set `W_1 = (S(g) × ℝ^{m+1}) ∩ V(h_FJ)` (Eq. 10). -/
@[expose] noncomputable def fjSet {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : Set (Fin n ⊕ Fin (m + 1) → ℝ) :=
  {z | z ∘ Sum.inl ∈ basicSemialgebraicSet g} ∩ zeroLocus ℝ (Ideal.span (polyFJ f g))

theorem fjSet_def {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    fjSet f g =
      {z | z ∘ Sum.inl ∈ basicSemialgebraicSet g} ∩ zeroLocus ℝ (Ideal.span (polyFJ f g)) := rfl

@[simp, grind =]
theorem mem_fjSet_iff {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {z : Fin n ⊕ Fin (m + 1) → ℝ} :
    z ∈ fjSet f g ↔
      z ∘ Sum.inl ∈ basicSemialgebraicSet g ∧ z ∈ zeroLocus ℝ (Ideal.span (polyFJ f g)) :=
  Iff.rfl

/-- Lifted squared-multiplier Fritz John set `W_2 = (S(g) × ℝ^{m+1}) ∩ V(h_FJ^+)` (Eq. 10). -/
@[expose] noncomputable def fjPlusSet {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : Set (Fin n ⊕ Fin (m + 1) → ℝ) :=
  {z | z ∘ Sum.inl ∈ basicSemialgebraicSet g} ∩ zeroLocus ℝ (Ideal.span (polyFJPlus f g))

theorem fjPlusSet_def {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    fjPlusSet f g =
      {z | z ∘ Sum.inl ∈ basicSemialgebraicSet g} ∩ zeroLocus ℝ (Ideal.span (polyFJPlus f g)) :=
  rfl

@[simp, grind =]
theorem mem_fjPlusSet_iff {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {z : Fin n ⊕ Fin (m + 1) → ℝ} :
    z ∈ fjPlusSet f g ↔
      z ∘ Sum.inl ∈ basicSemialgebraicSet g ∧ z ∈ zeroLocus ℝ (Ideal.span (polyFJPlus f g)) :=
  Iff.rfl

/-- Lifted KKT set `W_3 = (S(g) × ℝ^m) ∩ V(h_KKT)` (Eq. 10). -/
@[expose] noncomputable def kktSet {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : Set (Fin n ⊕ Fin m → ℝ) :=
  {z | z ∘ Sum.inl ∈ basicSemialgebraicSet g} ∩ zeroLocus ℝ (Ideal.span (polyKKT f g))

theorem kktSet_def {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    kktSet f g =
      {z | z ∘ Sum.inl ∈ basicSemialgebraicSet g} ∩ zeroLocus ℝ (Ideal.span (polyKKT f g)) := rfl

@[simp, grind =]
theorem mem_kktSet_iff {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {z : Fin n ⊕ Fin m → ℝ} :
    z ∈ kktSet f g ↔
      z ∘ Sum.inl ∈ basicSemialgebraicSet g ∧ z ∈ zeroLocus ℝ (Ideal.span (polyKKT f g)) :=
  Iff.rfl

/-- Lifted squared-multiplier KKT set `W_4 = (S(g) × ℝ^m) ∩ V(h_KKT^+)` (Eq. 10). -/
@[expose] noncomputable def kktPlusSet {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : Set (Fin n ⊕ Fin m → ℝ) :=
  {z | z ∘ Sum.inl ∈ basicSemialgebraicSet g} ∩ zeroLocus ℝ (Ideal.span (polyKKTPlus f g))

theorem kktPlusSet_def {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    kktPlusSet f g =
      {z | z ∘ Sum.inl ∈ basicSemialgebraicSet g} ∩ zeroLocus ℝ (Ideal.span (polyKKTPlus f g)) :=
  rfl

@[simp, grind =]
theorem mem_kktPlusSet_iff {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {z : Fin n ⊕ Fin m → ℝ} :
    z ∈ kktPlusSet f g ↔
      z ∘ Sum.inl ∈ basicSemialgebraicSet g ∧ z ∈ zeroLocus ℝ (Ideal.span (polyKKTPlus f g)) :=
  Iff.rfl

/-- The `(n + m) × m` matrix `φ^g(x) = [∇ g(x); diag(g(x))]` associated with `g` (Eq. 23). -/
@[expose] noncomputable def constraintJacobianMat {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : Matrix (Fin n ⊕ Fin m) (Fin m) ℝ :=
  Matrix.of fun r j ↦ match r with
    | Sum.inl i => polyGrad (g j) x i
    | Sum.inr k => if k = j then eval x (g j) else 0

@[simp] theorem constraintJacobianMat_inl {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) (j : Fin m) :
    constraintJacobianMat g x (Sum.inl i) j = polyGrad (g j) x i := rfl

@[simp] theorem constraintJacobianMat_inr {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (k j : Fin m) :
    constraintJacobianMat g x (Sum.inr k) j = if k = j then eval x (g j) else 0 := rfl

/-- Positive rank `rank^+(A)`: largest number of columns whose convex hull over `ℝ` avoids `0`. -/
@[expose] noncomputable def posRank {ι ρ : Type*} (A : Matrix ι ρ ℝ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset ρ, S.card = k ∧
    (0 : ι → ℝ) ∉ convexHull ℝ ((fun j i ↦ A i j) '' (S : Set ρ))}

theorem posRank_def {ι ρ : Type*} (A : Matrix ι ρ ℝ) :
    posRank A =
      sSup {k : ℕ | ∃ S : Finset ρ, S.card = k ∧
        (0 : ι → ℝ) ∉ convexHull ℝ ((fun j i ↦ A i j) '' (S : Set ρ))} := rfl

/-- Critical point set `C(g) = {x ∈ ℝⁿ : rank(φ^g(x)) < m}` (Eq. 24). -/
@[expose] noncomputable def criticalSet {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    Set (Fin n → ℝ) :=
  {x | (constraintJacobianMat g x).rank < m}

theorem criticalSet_def {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    criticalSet g = {x | (constraintJacobianMat g x).rank < m} := rfl

/-- Positive critical point set `C^+(g) = {x ∈ ℝⁿ : rank^+(φ^g(x)) < m}` (Eq. 25). -/
@[expose] noncomputable def posCriticalSet {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    Set (Fin n → ℝ) :=
  {x | posRank (constraintJacobianMat g x) < m}

theorem posCriticalSet_def {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    posCriticalSet g = {x | posRank (constraintJacobianMat g x) < m} := rfl

@[simp] theorem mem_criticalSet_iff {n m : ℕ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {x : Fin n → ℝ} : x ∈ criticalSet g ↔ (constraintJacobianMat g x).rank < m := Iff.rfl

@[simp] theorem mem_posCriticalSet_iff {n m : ℕ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {x : Fin n → ℝ} : x ∈ posCriticalSet g ↔ posRank (constraintJacobianMat g x) < m := Iff.rfl

/-- A point `x ∈ S(g)` is a singularity of `S(g)` if `rank^+(φ^g(x)) < m` (Section 2.4). -/
@[expose] def IsSingularity {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    Prop :=
  x ∈ basicSemialgebraicSet g ∧ x ∈ posCriticalSet g

@[simp] theorem isSingularity_iff {n m : ℕ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {x : Fin n → ℝ} : IsSingularity g x ↔ x ∈ basicSemialgebraicSet g ∧ x ∈ posCriticalSet g :=
  Iff.rfl

/-- Singular multiplier polynomial system `h_sing` in `ℝ[x, λ_1, …, λ_m]` (Eq. 36). -/
@[expose] noncomputable def polySing {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    Set (MvPolynomial (Fin n ⊕ Fin m) ℝ) :=
  range (fun i : Fin n ↦ ∑ j : Fin m, varLam j * liftX (pderiv i (g j))) ∪
    range (fun j : Fin m ↦ varLam j * liftX (g j)) ∪ {∑ j : Fin m, varLam j ^ 2 - 1}

theorem polySing_def {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    polySing g =
      range (fun i : Fin n ↦ ∑ j : Fin m, varLam j * liftX (pderiv i (g j))) ∪
      range (fun j : Fin m ↦ varLam j * liftX (g j)) ∪ {∑ j : Fin m, varLam j ^ 2 - 1} := rfl

/-- Squared-multiplier singular system `h_sing^+` in `ℝ[x, λ_1, …, λ_m]` (Eq. 37). -/
@[expose] noncomputable def polySingPlus {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    Set (MvPolynomial (Fin n ⊕ Fin m) ℝ) :=
  range (fun i : Fin n ↦ ∑ j : Fin m, varLam j ^ 2 * liftX (pderiv i (g j))) ∪
    range (fun j : Fin m ↦ varLam j ^ 2 * liftX (g j)) ∪ {∑ j : Fin m, varLam j ^ 2 - 1}

theorem polySingPlus_def {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    polySingPlus g =
      range (fun i : Fin n ↦ ∑ j : Fin m, varLam j ^ 2 * liftX (pderiv i (g j))) ∪
      range (fun j : Fin m ↦ varLam j ^ 2 * liftX (g j)) ∪ {∑ j : Fin m, varLam j ^ 2 - 1} := rfl

end Papers.arxiv_2206_02643
