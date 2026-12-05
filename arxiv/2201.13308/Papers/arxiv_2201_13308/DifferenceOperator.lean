module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina S. Apanovich, Alexander P. Lyapin,
   Konstantin V. Shadrin, "Solving the Cauchy problem for a three-dimensional difference
   equation in a parallelepiped", arXiv:2201.13308v1, https://arxiv.org/abs/2201.13308v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Polynomial Difference Operators and the Cauchy Problem in a Parallelepiped

This module formalizes Section 2 of Marina S. Apanovich, Alexander P. Lyapin, and Konstantin V.
Shadrin, *Solving the Cauchy problem for a three-dimensional difference equation in a
parallelepiped* (`arXiv:2201.13308v1`), covering both the general `n`-dimensional formulation
and its three-dimensional specialization:

1. **Multi-index shift operators and polynomial difference operators in `n` variables**:
   - Coordinate shifts `DifferenceOperator.shiftOp` and multi-index shifts
     `DifferenceOperator.multiShiftOp` on lattice functions `(Fin n → ℕ) → K`.
   - Box-supported constant-coefficient polynomial difference operators
     `DifferenceOperator.eval` and their characteristic multivariate polynomials
     `DifferenceOperator.charPoly` in `MvPolynomial (Fin n) K`, together with the last-coordinate
     decomposition `DifferenceOperator.eval_eq_sum_last`.
   - The `n`-dimensional lattice parallelepiped `DifferenceOperator.parallelepiped`, interior
     parallelepiped `DifferenceOperator.interiorParallelepiped`, initial-data set
     `DifferenceOperator.initialDataSet`, and Cauchy problem predicate
     `DifferenceOperator.IsCauchySolution`.
2. **Three-dimensional specialization (`n = 3`)**:
   - Coordinate shift operators `DifferenceOperator.shiftX`, `DifferenceOperator.shiftY`,
     `DifferenceOperator.shiftZ` on `ℕ → ℕ → ℕ → K` and the 3D polynomial difference operator
     `DifferenceOperator.eval3D` with characteristic polynomial `DifferenceOperator.charPoly3D` in
     `MvPolynomial (Fin 3) K`.
   - The 3D lattice parallelepiped `DifferenceOperator.parallelepiped3D`, interior unknown region
     `DifferenceOperator.interior3D`, initial-data set `DifferenceOperator.initialDataSet3D`,
     and 3D Cauchy problem `DifferenceOperator.IsCauchySolution3D`.
   - The Apanovich strict diagonal dominance solvability criterion
     `DifferenceOperator.IsTopLayerDiagDominant3D`, and the Cartesian-to-matrix coordinate
     conversion `DifferenceOperator.cartesianToMatrix` from Section 3.

## Main declarations

- `DifferenceOperator.shiftOp`, `DifferenceOperator.multiIndexNorm`,
  `DifferenceOperator.multiShiftOp`, `DifferenceOperator.multiShiftOp_eq_foldr_shiftOp`,
  `DifferenceOperator.boxFinset`, `DifferenceOperator.eval`, `DifferenceOperator.charPoly`,
  `DifferenceOperator.eval_eq_sum_last`.
- `DifferenceOperator.parallelepiped`, `DifferenceOperator.interiorParallelepiped`,
  `DifferenceOperator.initialDataSet`, `DifferenceOperator.IsCauchySolution`.
- `DifferenceOperator.shiftX`, `DifferenceOperator.shiftY`, `DifferenceOperator.shiftZ`,
  `DifferenceOperator.eval3D`, `DifferenceOperator.charPoly3D`,
  `DifferenceOperator.parallelepiped3D`, `DifferenceOperator.interior3D`,
  `DifferenceOperator.initialDataSet3D`, `DifferenceOperator.IsCauchySolution3D`.
- `DifferenceOperator.IsTopLayerDiagDominant3D`, `DifferenceOperator.cartesianToMatrix`.

## Source correspondence

`sn-article.tex` (`arXiv:2201.13308v1`, Sections 2–3):
- Section 2, Equations (1)–(2) (lines 145–166): `DifferenceOperator.shiftOp`,
  `DifferenceOperator.multiIndexNorm`, `DifferenceOperator.multiShiftOp`,
  `DifferenceOperator.multiShiftOp_eq_foldr_shiftOp`, `DifferenceOperator.eval`,
  `DifferenceOperator.charPoly`, `DifferenceOperator.eval_eq_sum_last`.
- Section 2, Equations (3)–(4) (lines 168–193):
  `DifferenceOperator.parallelepiped`, `DifferenceOperator.interiorParallelepiped`,
  `DifferenceOperator.initialDataSet`, `DifferenceOperator.eqDomain`,
  `DifferenceOperator.IsCauchySolution`.
- Section 2, Equations (5)–(9) (lines 198–231):
  `DifferenceOperator.shiftX`, `DifferenceOperator.shiftY`, `DifferenceOperator.shiftZ`,
  `DifferenceOperator.eval3D`, `DifferenceOperator.charPoly3D`,
  `DifferenceOperator.parallelepiped3D`, `DifferenceOperator.interior3D`,
  `DifferenceOperator.initialDataSet3D`, `DifferenceOperator.eqDomain3D`,
  `DifferenceOperator.IsCauchySolution3D`.
- Section 2, Equation (10) (lines 233–237):
  `DifferenceOperator.IsTopLayerDiagDominant3D`.
- Section 3 (lines 340–346): `DifferenceOperator.cartesianToMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2201_13308

namespace DifferenceOperator

/-! ### General `n`-dimensional shift operators and polynomial difference operators -/

section GeneralDim

variable {n : ℕ} {K : Type*}

/-- The multi-index norm (order sum) `‖α‖ = α₀ + ⋯ + α_{n-1}` (Section 2, line 146). -/
def multiIndexNorm (α : Fin n → ℕ) : ℕ := ∑ i : Fin n, α i

/-- Definitional expansion of `DifferenceOperator.multiIndexNorm`. -/
theorem multiIndexNorm_def (α : Fin n → ℕ) : multiIndexNorm α = ∑ i : Fin n, α i := rfl

@[simp, grind =]
theorem multiIndexNorm_zero : multiIndexNorm (0 : Fin n → ℕ) = 0 := by
  simp [multiIndexNorm_def]

@[simp, grind =]
theorem multiIndexNorm_add (α β : Fin n → ℕ) :
    multiIndexNorm (α + β) = multiIndexNorm α + multiIndexNorm β := by
  simp [multiIndexNorm_def, Finset.sum_add_distrib]

/-- The coordinate shift operator `δ_j` acting on a function `f : (Fin n → ℕ) → K` by
`(δ_j f)(t) = f(t_1, …, t_j + 1, …, t_n)`. -/
def shiftOp (j : Fin n) (f : (Fin n → ℕ) → K) (t : Fin n → ℕ) : K :=
  f (Function.update t j (t j + 1))

/-- Definitional expansion of `DifferenceOperator.shiftOp`. -/
theorem shiftOp_def (j : Fin n) (f : (Fin n → ℕ) → K) (t : Fin n → ℕ) :
    shiftOp j f t = f (Function.update t j (t j + 1)) := rfl

@[simp, grind =]
theorem shiftOp_apply (j : Fin n) (f : (Fin n → ℕ) → K) (t : Fin n → ℕ) :
    shiftOp j f t = f (Function.update t j (t j + 1)) := rfl

/-- The multi-index shift operator `δ^α` acting on `f : (Fin n → ℕ) → K` by
`(δ^α f)(t) = f(t + α)`. -/
def multiShiftOp (α : Fin n → ℕ) (f : (Fin n → ℕ) → K) (t : Fin n → ℕ) : K :=
  f (t + α)

/-- Definitional expansion of `DifferenceOperator.multiShiftOp`. -/
theorem multiShiftOp_def (α : Fin n → ℕ) (f : (Fin n → ℕ) → K) (t : Fin n → ℕ) :
    multiShiftOp α f t = f (t + α) := rfl

@[simp, grind =]
theorem multiShiftOp_apply (α : Fin n → ℕ) (f : (Fin n → ℕ) → K) (t : Fin n → ℕ) :
    multiShiftOp α f t = f (t + α) := rfl

@[simp, grind =]
theorem multiShiftOp_zero (f : (Fin n → ℕ) → K) : multiShiftOp 0 f = f := by
  funext t
  simp

/-- Multi-index shift composition law `δ^α (δ^β f) = δ^(α + β) f`. -/
@[simp, grind =]
theorem multiShiftOp_comp (α β : Fin n → ℕ) (f : (Fin n → ℕ) → K) :
    multiShiftOp α (multiShiftOp β f) = multiShiftOp (α + β) f := by
  funext t
  simp [add_assoc]

/-- Coordinate shifts commute: `δ_i (δ_j f) = δ_j (δ_i f)`. -/
theorem shiftOp_comm (i j : Fin n) (f : (Fin n → ℕ) → K) :
    shiftOp i (shiftOp j f) = shiftOp j (shiftOp i f) := by
  funext t
  simp only [shiftOp_def]
  congr 1
  funext k
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki hkj
    simp
  · subst hki
    simp [hkj]
  · subst hkj
    simp [hki]
  · simp [hki, hkj]

/-- The `k`-th iterate of `shiftOp j` shifts the `j`-th coordinate by `k`. -/
theorem shiftOp_iterate_apply (j : Fin n) (k : ℕ) (f : (Fin n → ℕ) → K) (t : Fin n → ℕ) :
    (shiftOp j)^[k] f t = f (Function.update t j (t j + k)) := by
  induction k generalizing t with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', shiftOp_apply, ih]
    congr 1
    funext i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      omega
    · simp [hi]

/-- Single-coordinate shift equals multi-index shift along the standard basis vector. -/
theorem shiftOp_eq_multiShiftOp_single (j : Fin n) (f : (Fin n → ℕ) → K) :
    shiftOp j f = multiShiftOp (Pi.single j 1) f := by
  funext t
  simp only [shiftOp_def, multiShiftOp_def]
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi
    simp
  · simp [hi]

private theorem foldr_shiftOp_nodup (α : Fin n → ℕ) (f : (Fin n → ℕ) → K) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ t : Fin n → ℕ,
      List.foldr (fun j acc ↦ (shiftOp j)^[α j] acc) f l t =
        f (fun i ↦ t i + if i ∈ l then α i else 0) := by
  intro l hl
  induction l with
  | nil =>
    intro t
    simp
  | cons a l ih =>
    intro t
    rw [List.nodup_cons] at hl
    simp only [List.foldr_cons, shiftOp_iterate_apply]
    rw [ih hl.2]
    congr 1
    funext i
    by_cases hia : i = a
    · subst hia
      simp [hl.1]
    · simp [hia]

/-- Multi-index shift `δ^α` equals the product composition `δ_0^{α_0} ⋯ δ_{n-1}^{α_{n-1}}`
of iterated coordinate shift operators (Section 2, line 147). -/
theorem multiShiftOp_eq_foldr_shiftOp (α : Fin n → ℕ) (f : (Fin n → ℕ) → K) :
    List.foldr (fun j acc ↦ (shiftOp j)^[α j] acc) f (List.finRange n) =
      multiShiftOp α f := by
  funext t
  rw [foldr_shiftOp_nodup α f (List.finRange n) (List.nodup_finRange n) t, multiShiftOp_def]
  congr 1
  funext i
  simp [List.mem_finRange]

/-- The finite lattice box `{α : Fin n → ℕ | ∀ i, α i ≤ m i}` as a `Finset`. -/
def boxFinset (m : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.Iic (m i)

/-- Membership in `boxFinset m` is coordinatewise `α ≤ m`. -/
@[simp, grind =]
theorem mem_boxFinset_iff {m α : Fin n → ℕ} :
    α ∈ boxFinset m ↔ α ≤ m := by
  simp [boxFinset, Pi.le_def]

/-- Evaluation of the constant-coefficient polynomial difference operator
`P(δ) f(t) = ∑_{0 ≤ α ≤ m} c_α f(t + α)`. -/
def eval [Semiring K] (m : Fin n → ℕ) (c : (Fin n → ℕ) → K) (f : (Fin n → ℕ) → K)
    (t : Fin n → ℕ) : K :=
  ∑ α ∈ boxFinset m, c α * multiShiftOp α f t

/-- Definitional expansion of `DifferenceOperator.eval`. -/
theorem eval_def [Semiring K] (m : Fin n → ℕ) (c : (Fin n → ℕ) → K) (f : (Fin n → ℕ) → K)
    (t : Fin n → ℕ) :
    eval m c f t = ∑ α ∈ boxFinset m, c α * f (t + α) := rfl

/-- Linearity of `DifferenceOperator.eval` in `f` under addition. -/
@[simp, grind =]
theorem eval_add [Semiring K] (m : Fin n → ℕ) (c : (Fin n → ℕ) → K) (f g : (Fin n → ℕ) → K)
    (t : Fin n → ℕ) :
    eval m c (f + g) t = eval m c f t + eval m c g t := by
  simp only [eval_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of `DifferenceOperator.eval` in `f` under subtraction. -/
@[simp, grind =]
theorem eval_sub [Ring K] (m : Fin n → ℕ) (c : (Fin n → ℕ) → K) (f g : (Fin n → ℕ) → K)
    (t : Fin n → ℕ) :
    eval m c (f - g) t = eval m c f t - eval m c g t := by
  simp only [eval_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `DifferenceOperator.eval` in `f`. -/
@[simp, grind =]
theorem eval_smul [CommSemiring K] (m : Fin n → ℕ) (c : (Fin n → ℕ) → K) (a : K)
    (f : (Fin n → ℕ) → K) (t : Fin n → ℕ) :
    eval m c (a • f) t = a * eval m c f t := by
  simp only [eval_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

/-- The characteristic polynomial `P(z) = ∑_{0 ≤ α ≤ m} c_α z^α` in `MvPolynomial (Fin n) K`. -/
noncomputable def charPoly [CommSemiring K] (m : Fin n → ℕ) (c : (Fin n → ℕ) → K) :
    MvPolynomial (Fin n) K :=
  ∑ α ∈ boxFinset m, MvPolynomial.C (c α) * ∏ i : Fin n, (MvPolynomial.X i) ^ (α i)

/-- Definitional expansion of `DifferenceOperator.charPoly`. -/
theorem charPoly_def [CommSemiring K] (m : Fin n → ℕ) (c : (Fin n → ℕ) → K) :
    charPoly m c =
      ∑ α ∈ boxFinset m, MvPolynomial.C (c α) * ∏ i : Fin n, (MvPolynomial.X i) ^ (α i) := rfl

/-- Evaluating `charPoly` at `z : Fin n → K` yields `∑_{0 ≤ α ≤ m} c_α ∏_i z_i^{α_i}`. -/
@[simp, grind =]
theorem eval_charPoly [CommSemiring K] (m : Fin n → ℕ) (c : (Fin n → ℕ) → K) (z : Fin n → K) :
    MvPolynomial.eval z (charPoly m c) =
      ∑ α ∈ boxFinset m, c α * ∏ i : Fin n, (z i) ^ (α i) := by
  simp [charPoly_def, map_sum, map_mul, map_prod]

/-- Action of a polynomial difference operator on an exponential lattice function
`t ↦ ∏ i, (z i) ^ (t i)` multiplies it by `P(z)`. -/
theorem eval_exponential [CommSemiring K] (m : Fin n → ℕ) (c : (Fin n → ℕ) → K)
    (z : Fin n → K) (t : Fin n → ℕ) :
    eval m c (fun s ↦ ∏ i : Fin n, (z i) ^ (s i)) t =
      MvPolynomial.eval z (charPoly m c) * ∏ i : Fin n, (z i) ^ (t i) := by
  rw [eval_def, eval_charPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

/-- Decomposition of an `(n + 1)`-dimensional polynomial difference operator by powers of the
last shift operator `δ_{n+1}` (Section 2, Equation (2)). -/
theorem eval_eq_sum_last [Semiring K] (m : Fin (n + 1) → ℕ) (c : (Fin (n + 1) → ℕ) → K)
    (f : (Fin (n + 1) → ℕ) → K) (t : Fin (n + 1) → ℕ) :
    eval m c f t =
      ∑ k ∈ Finset.Iic (m (Fin.last n)),
        ∑ α' ∈ boxFinset (Fin.init m),
          c (Fin.snoc α' k) * f (t + Fin.snoc α' k) := by
  rw [eval_def, ← Finset.sum_product']
  refine Finset.sum_bij (fun α _ ↦ (α (Fin.last n), Fin.init α)) ?_ ?_ ?_ ?_
  · intro α hα
    rw [mem_boxFinset_iff] at hα
    rw [Finset.mem_product, Finset.mem_Iic, mem_boxFinset_iff]
    exact ⟨hα (Fin.last n), fun i ↦ by simpa [Fin.init] using hα i.castSucc⟩
  · intro α₁ _ α₂ _ h
    have hlast : α₁ (Fin.last n) = α₂ (Fin.last n) := congrArg Prod.fst h
    have hinit : Fin.init α₁ = Fin.init α₂ := congrArg Prod.snd h
    funext i
    refine Fin.lastCases hlast (fun j ↦ ?_) i
    exact congrFun hinit j
  · intro ⟨k, α'⟩ h
    rw [Finset.mem_product, Finset.mem_Iic, mem_boxFinset_iff] at h
    refine ⟨Fin.snoc α' k, ?_, ?_⟩
    · rw [mem_boxFinset_iff]
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using h.1
      · simpa [Fin.init] using h.2 j
    · ext
      · simp
      · simp
  · intro α _
    simp [Fin.snoc_init_self]

/-- The `n`-dimensional lattice parallelepiped `{t : Fin n → ℕ | t ≤ B}` (Section 2). -/
def parallelepiped (B : Fin n → ℕ) : Set (Fin n → ℕ) :=
  {t | t ≤ B}

/-- Membership in `parallelepiped B`. -/
@[simp, grind =]
theorem mem_parallelepiped_iff {B t : Fin n → ℕ} :
    t ∈ parallelepiped B ↔ t ≤ B := Iff.rfl

/-- The interior parallelepiped `Π_{'β, 'm} × {t_n ≥ m_n}` in `Fin (n + 1) → ℕ`: points `t`
with `β_i ≤ t_i ≤ B_i - m_i + β_i` for `i < n` and `m_n ≤ t_n ≤ B_n`. -/
def interiorParallelepiped (B m : Fin (n + 1) → ℕ) (β' : Fin n → ℕ) : Set (Fin (n + 1) → ℕ) :=
  {t | (∀ i : Fin n, β' i ≤ t i.castSucc ∧ t i.castSucc + m i.castSucc ≤ B i.castSucc + β' i) ∧
    m (Fin.last n) ≤ t (Fin.last n) ∧ t (Fin.last n) ≤ B (Fin.last n)}

/-- Membership characterization for `interiorParallelepiped`. -/
@[simp, grind =]
theorem mem_interiorParallelepiped_iff {B m : Fin (n + 1) → ℕ} {β' : Fin n → ℕ}
    {t : Fin (n + 1) → ℕ} :
    t ∈ interiorParallelepiped B m β' ↔
      (∀ i : Fin n, β' i ≤ t i.castSucc ∧ t i.castSucc + m i.castSucc ≤ B i.castSucc + β' i) ∧
      m (Fin.last n) ≤ t (Fin.last n) ∧ t (Fin.last n) ≤ B (Fin.last n) := Iff.rfl

/-- The initial-data set `L = Π \ Π_β` for the `(n + 1)`-dimensional Cauchy problem. -/
def initialDataSet (B m : Fin (n + 1) → ℕ) (β' : Fin n → ℕ) : Set (Fin (n + 1) → ℕ) :=
  parallelepiped B \ interiorParallelepiped B m β'

/-- Membership characterization for `initialDataSet`. -/
@[simp, grind =]
theorem mem_initialDataSet_iff {B m : Fin (n + 1) → ℕ} {β' : Fin n → ℕ}
    {t : Fin (n + 1) → ℕ} :
    t ∈ initialDataSet B m β' ↔
      t ∈ parallelepiped B ∧ t ∉ interiorParallelepiped B m β' := Iff.rfl

/-- The stencil base points in `Π` whose shifted stencil `t + [0, m]` remains inside `Π`. -/
def eqDomain (B m : Fin (n + 1) → ℕ) : Set (Fin (n + 1) → ℕ) :=
  {t | t + m ≤ B}

/-- Membership in `eqDomain B m`. -/
@[simp, grind =]
theorem mem_eqDomain_iff {B m t : Fin (n + 1) → ℕ} :
    t ∈ eqDomain B m ↔ t + m ≤ B := Iff.rfl

/-- The `(n + 1)`-dimensional Cauchy problem (Equations (3)–(4)): `f` solves
`P(δ) f(t) = g(t)` on `eqDomain B m` (all base points whose stencil lies in `Π`) and satisfies
`f(t) = φ(t)` on `initialDataSet B m β'`. -/
def IsCauchySolution [Semiring K] (B m : Fin (n + 1) → ℕ) (β' : Fin n → ℕ)
    (c g φ f : (Fin (n + 1) → ℕ) → K) : Prop :=
  (∀ t ∈ eqDomain B m, eval m c f t = g t) ∧
    (∀ t ∈ initialDataSet B m β', f t = φ t)

/-- Definitional characterization of `DifferenceOperator.IsCauchySolution`. -/
theorem isCauchySolution_iff [Semiring K] {B m : Fin (n + 1) → ℕ} {β' : Fin n → ℕ}
    {c g φ f : (Fin (n + 1) → ℕ) → K} :
    IsCauchySolution B m β' c g φ f ↔
      (∀ t ∈ eqDomain B m, eval m c f t = g t) ∧
        (∀ t ∈ initialDataSet B m β', f t = φ t) := Iff.rfl

end GeneralDim

/-! ### Three-dimensional specialization (`n = 3`) -/

section Dim3

variable {K : Type*}

/-- Shift operator `δ₁` in the `x`-coordinate on `ℕ → ℕ → ℕ → K`. -/
def shiftX (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) : K := f (x + 1) y z

/-- Shift operator `δ₂` in the `y`-coordinate on `ℕ → ℕ → ℕ → K`. -/
def shiftY (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) : K := f x (y + 1) z

/-- Shift operator `δ₃` in the `z`-coordinate on `ℕ → ℕ → ℕ → K`. -/
def shiftZ (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) : K := f x y (z + 1)

@[simp, grind =]
theorem shiftX_apply (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) :
    shiftX f x y z = f (x + 1) y z := rfl

@[simp, grind =]
theorem shiftY_apply (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) :
    shiftY f x y z = f x (y + 1) z := rfl

@[simp, grind =]
theorem shiftZ_apply (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) :
    shiftZ f x y z = f x y (z + 1) := rfl

/-- Iterated `x`-shift `(δ₁)^k f(x, y, z) = f(x + k, y, z)`. -/
@[simp, grind =]
theorem shiftX_iterate (k : ℕ) (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) :
    shiftX^[k] f x y z = f (x + k) y z := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', shiftX_apply, ih, add_assoc, add_comm 1 k]

/-- Iterated `y`-shift `(δ₂)^k f(x, y, z) = f(x, y + k, z)`. -/
@[simp, grind =]
theorem shiftY_iterate (k : ℕ) (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) :
    shiftY^[k] f x y z = f x (y + k) z := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', shiftY_apply, ih, add_assoc, add_comm 1 k]

/-- Iterated `z`-shift `(δ₃)^k f(x, y, z) = f(x, y, z + k)`. -/
@[simp, grind =]
theorem shiftZ_iterate (k : ℕ) (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) :
    shiftZ^[k] f x y z = f x y (z + k) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', shiftZ_apply, ih, add_assoc, add_comm 1 k]

/-- The 2D horizontal slice operator `P_j(δ₁, δ₂) f(x, y, z)` at layer `j`
(Section 2, Equation (6)). -/
def sliceOp3D [Semiring K] (bx by_ : ℕ) (c : ℕ → ℕ → ℕ → K) (j : ℕ)
    (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) : K :=
  ∑ iy ∈ Finset.Iic by_, ∑ ix ∈ Finset.Iic bx, c ix iy j * f (x + ix) (y + iy) z

/-- Definitional expansion of `DifferenceOperator.sliceOp3D`. -/
theorem sliceOp3D_def [Semiring K] (bx by_ : ℕ) (c : ℕ → ℕ → ℕ → K) (j : ℕ)
    (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) :
    sliceOp3D bx by_ c j f x y z =
      ∑ iy ∈ Finset.Iic by_, ∑ ix ∈ Finset.Iic bx, c ix iy j * f (x + ix) (y + iy) z := rfl

/-- The 3D polynomial difference operator
`P(δ₁, δ₂, δ₃) f(x, y, z) = ∑_{j=0}^m ∑_{iy=0}^{by} ∑_{ix=0}^{bx} c_{ix, iy, j} f(x+ix, y+iy, z+j)`
(Section 2, Equation (5)). -/
def eval3D [Semiring K] (bx by_ m : ℕ) (c : ℕ → ℕ → ℕ → K)
    (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) : K :=
  ∑ j ∈ Finset.Iic m, sliceOp3D bx by_ c j f x y (z + j)

/-- Definitional expansion of `DifferenceOperator.eval3D`. -/
theorem eval3D_def [Semiring K] (bx by_ m : ℕ) (c : ℕ → ℕ → ℕ → K)
    (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) :
    eval3D bx by_ m c f x y z =
      ∑ j ∈ Finset.Iic m, ∑ iy ∈ Finset.Iic by_, ∑ ix ∈ Finset.Iic bx,
        c ix iy j * f (x + ix) (y + iy) (z + j) := rfl

/-- The 3D operator expressed via iterated shift operators `δ₁^{ix} δ₂^{iy} δ₃^j`. -/
theorem eval3D_eq_sum_iterated_shifts [Semiring K] (bx by_ m : ℕ) (c : ℕ → ℕ → ℕ → K)
    (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) :
    eval3D bx by_ m c f x y z =
      ∑ j ∈ Finset.Iic m, ∑ iy ∈ Finset.Iic by_, ∑ ix ∈ Finset.Iic bx,
        c ix iy j * (shiftX^[ix] (shiftY^[iy] (shiftZ^[j] f)) x y z) := by
  simp [eval3D_def]

/-- The 3D operator equals the general `n = 3` operator `DifferenceOperator.eval` on the
corresponding tuple-indexed coefficient and lattice functions. -/
theorem eval3D_eq_eval_fin3 [Semiring K] (bx by_ m : ℕ) (c : ℕ → ℕ → ℕ → K)
    (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) :
    eval3D bx by_ m c f x y z =
      eval ![bx, by_, m] (fun α ↦ c (α 0) (α 1) (α 2))
        (fun t ↦ f (t 0) (t 1) (t 2)) ![x, y, z] := by
  rw [eval3D_def, eval_def]
  symm
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_bij (fun α _ ↦ ((α 2, α 1), α 0)) ?_ ?_ ?_ ?_
  · intro α hα
    rw [mem_boxFinset_iff] at hα
    simp only [Finset.mem_product, Finset.mem_Iic]
    exact ⟨⟨hα 2, hα 1⟩, hα 0⟩
  · intro α₁ _ α₂ _ h
    simp only [Prod.mk.injEq] at h
    funext i
    fin_cases i
    · exact h.2
    · exact h.1.2
    · exact h.1.1
  · intro ⟨⟨j, iy⟩, ix⟩ h
    simp only [Finset.mem_product, Finset.mem_Iic] at h
    refine ⟨![ix, iy, j], ?_, by simp⟩
    rw [mem_boxFinset_iff]
    intro i
    fin_cases i
    · exact h.2
    · exact h.1.2
    · exact h.1.1
  · intro α _
    simp [Pi.add_apply]

/-- Additivity of `eval3D` in the lattice function `f`. -/
@[simp]
theorem eval3D_add [Semiring K] (bx by_ m : ℕ) (c : ℕ → ℕ → ℕ → K)
    (f g : ℕ → ℕ → ℕ → K) (x y z : ℕ) :
    eval3D bx by_ m c (fun a b d ↦ f a b d + g a b d) x y z =
      eval3D bx by_ m c f x y z + eval3D bx by_ m c g x y z := by
  simp only [eval3D_def, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `eval3D` in the lattice function `f`. -/
@[simp]
theorem eval3D_sub [Ring K] (bx by_ m : ℕ) (c : ℕ → ℕ → ℕ → K)
    (f g : ℕ → ℕ → ℕ → K) (x y z : ℕ) :
    eval3D bx by_ m c (fun a b d ↦ f a b d - g a b d) x y z =
      eval3D bx by_ m c f x y z - eval3D bx by_ m c g x y z := by
  simp only [eval3D_def, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `eval3D` in the lattice function `f`. -/
@[simp]
theorem eval3D_smul [CommSemiring K] (bx by_ m : ℕ) (c : ℕ → ℕ → ℕ → K) (a : K)
    (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) :
    eval3D bx by_ m c (fun i j k ↦ a * f i j k) x y z = a * eval3D bx by_ m c f x y z := by
  simp only [eval3D_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun iy _ ↦
    Finset.sum_congr rfl fun ix _ ↦ ?_
  ring

/-- Splitting off the top `z`-layer `j = m` from `eval3D`. -/
theorem eval3D_eq_lower_add_top [Semiring K] (bx by_ m : ℕ) (c : ℕ → ℕ → ℕ → K)
    (f : ℕ → ℕ → ℕ → K) (x y z : ℕ) :
    eval3D bx by_ m c f x y z =
      (∑ j ∈ Finset.range m, sliceOp3D bx by_ c j f x y (z + j)) +
        sliceOp3D bx by_ c m f x y (z + m) := by
  have hIic : Finset.Iic m = Finset.range (m + 1) := by
    ext k
    simp
  rw [eval3D, hIic, Finset.sum_range_succ]

/-- The 3D characteristic polynomial `P(s, w, v) = ∑_{j, ix, iy} c_{ix, iy, j} s^{ix} w^{iy} v^j`
in `MvPolynomial (Fin 3) K` (Section 2, Equation (7)). -/
noncomputable def charPoly3D [CommSemiring K] (bx by_ m : ℕ) (c : ℕ → ℕ → ℕ → K) :
    MvPolynomial (Fin 3) K :=
  ∑ j ∈ Finset.Iic m, ∑ ix ∈ Finset.Iic bx, ∑ iy ∈ Finset.Iic by_,
    MvPolynomial.C (c ix iy j) *
      (MvPolynomial.X 0) ^ ix * (MvPolynomial.X 1) ^ iy * (MvPolynomial.X 2) ^ j

/-- Evaluation of `charPoly3D` at `(s, w, v)`. -/
@[simp, grind =]
theorem eval_charPoly3D [CommSemiring K] (bx by_ m : ℕ) (c : ℕ → ℕ → ℕ → K) (s w v : K) :
    MvPolynomial.eval ![s, w, v] (charPoly3D bx by_ m c) =
      ∑ j ∈ Finset.Iic m, ∑ ix ∈ Finset.Iic bx, ∑ iy ∈ Finset.Iic by_,
        c ix iy j * s ^ ix * w ^ iy * v ^ j := by
  simp [charPoly3D, map_sum, map_mul]

/-- The 3D infinite-height lattice parallelepiped
`Π = {(x, y, z) ∈ ℕ³ | x ≤ Bx ∧ y ≤ By}` (Section 2, line 199). -/
def parallelepiped3D (Bx By : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {p | p.1 ≤ Bx ∧ p.2.1 ≤ By}

@[simp, grind =]
theorem mem_parallelepiped3D_iff {Bx By x y z : ℕ} :
    (x, y, z) ∈ parallelepiped3D Bx By ↔ x ≤ Bx ∧ y ≤ By := Iff.rfl

/-- The 3D interior unknown region
`Π_β = {(x, y, z) ∈ ℕ³ | xβ ≤ x ≤ xβ + (Bx - bx) ∧ yβ ≤ y ≤ yβ + (By - by) ∧ m ≤ z}`
(Section 2, line 217; note `z > m - 1` for `z ∈ ℕ` is equivalent to `m ≤ z` when `m ≥ 1`, and for
`m = 0` all `z ≥ 0` are included, so `m ≤ z` captures both uniformly). -/
def interior3D (Bx By bx by_ m xβ yβ : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {p | xβ ≤ p.1 ∧ p.1 + bx ≤ Bx + xβ ∧ yβ ≤ p.2.1 ∧ p.2.1 + by_ ≤ By + yβ ∧ m ≤ p.2.2}

@[simp, grind =]
theorem mem_interior3D_iff {Bx By bx by_ m xβ yβ x y z : ℕ} :
    (x, y, z) ∈ interior3D Bx By bx by_ m xβ yβ ↔
      xβ ≤ x ∧ x + bx ≤ Bx + xβ ∧ yβ ≤ y ∧ y + by_ ≤ By + yβ ∧ m ≤ z := Iff.rfl

/-- Under `xβ ≤ bx` and `yβ ≤ by_`, every point of `interior3D` belongs to `parallelepiped3D`. -/
theorem interior3D_subset_parallelepiped3D {Bx By bx by_ m xβ yβ : ℕ}
    (hxβ : xβ ≤ bx) (hyβ : yβ ≤ by_) :
    interior3D Bx By bx by_ m xβ yβ ⊆ parallelepiped3D Bx By := by
  intro ⟨x, y, z⟩ hp
  simp only [mem_interior3D_iff] at hp
  simp only [mem_parallelepiped3D_iff]
  omega

/-- The 3D initial-data set `L = Π \ Π_β` (Section 2, line 218). -/
def initialDataSet3D (Bx By bx by_ m xβ yβ : ℕ) : Set (ℕ × ℕ × ℕ) :=
  parallelepiped3D Bx By \ interior3D Bx By bx by_ m xβ yβ

@[simp, grind =]
theorem mem_initialDataSet3D_iff {Bx By bx by_ m xβ yβ x y z : ℕ} :
    (x, y, z) ∈ initialDataSet3D Bx By bx by_ m xβ yβ ↔
      (x, y, z) ∈ parallelepiped3D Bx By ∧ (x, y, z) ∉ interior3D Bx By bx by_ m xβ yβ := Iff.rfl

/-- The stencil base domain `{(x, y, z) | x + bx ≤ Bx ∧ y + by_ ≤ By}` where `P(δ) f(x, y, z)`
uses only points inside `parallelepiped3D Bx By`. -/
def eqDomain3D (Bx By bx by_ : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {p | p.1 + bx ≤ Bx ∧ p.2.1 + by_ ≤ By}

@[simp, grind =]
theorem mem_eqDomain3D_iff {Bx By bx by_ x y z : ℕ} :
    (x, y, z) ∈ eqDomain3D Bx By bx by_ ↔ x + bx ≤ Bx ∧ y + by_ ≤ By := Iff.rfl

/-- Every stencil point `(x + ix, y + iy, z + j)` for `(x, y, z) ∈ eqDomain3D Bx By bx by_`
lies in `parallelepiped3D Bx By`. -/
theorem stencil_mem_parallelepiped3D {Bx By bx by_ x y z ix iy j : ℕ}
    (hdom : (x, y, z) ∈ eqDomain3D Bx By bx by_) (hix : ix ≤ bx) (hiy : iy ≤ by_) :
    (x + ix, y + iy, z + j) ∈ parallelepiped3D Bx By := by
  simp only [mem_eqDomain3D_iff] at hdom
  simp only [mem_parallelepiped3D_iff]
  omega

/-- The 3D Cauchy problem (Section 2, Equations (8)–(9)) in the parallelepiped `Π`:
`P(δ₁, δ₂, δ₃) f(x, y, z) = g(x, y, z)` for all `(x, y, z) ∈ eqDomain3D Bx By bx by_` and
`f(x, y, z) = φ(x, y, z)` for all `(x, y, z) ∈ initialDataSet3D Bx By bx by_ m xβ yβ`. -/
def IsCauchySolution3D [Semiring K] (Bx By bx by_ m xβ yβ : ℕ)
    (c g φ f : ℕ → ℕ → ℕ → K) : Prop :=
  (∀ x y z, (x, y, z) ∈ eqDomain3D Bx By bx by_ → eval3D bx by_ m c f x y z = g x y z) ∧
    (∀ x y z, (x, y, z) ∈ initialDataSet3D Bx By bx by_ m xβ yβ → f x y z = φ x y z)

/-- Definitional characterization of `DifferenceOperator.IsCauchySolution3D`. -/
theorem isCauchySolution3D_iff [Semiring K] {Bx By bx by_ m xβ yβ : ℕ}
    {c g φ f : ℕ → ℕ → ℕ → K} :
    IsCauchySolution3D Bx By bx by_ m xβ yβ c g φ f ↔
      (∀ x y z, (x, y, z) ∈ eqDomain3D Bx By bx by_ → eval3D bx by_ m c f x y z = g x y z) ∧
        (∀ x y z, (x, y, z) ∈ initialDataSet3D Bx By bx by_ m xβ yβ → f x y z = φ x y z) :=
  Iff.rfl

/-- Apanovich's strict diagonal dominance condition on the top `z`-layer `j = m` (Section 2,
Equation (10)):
`‖c_{xβ, yβ, m}‖ > ∑_{(α₁, α₂) ≠ (xβ, yβ)} ‖c_{α₁, α₂, m}‖`. -/
def IsTopLayerDiagDominant3D [Norm K] (bx by_ m xβ yβ : ℕ) (c : ℕ → ℕ → ℕ → K) : Prop :=
  (∑ p ∈ (Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ), ‖c p.1 p.2 m‖) < ‖c xβ yβ m‖

/-- Definitional characterization of `IsTopLayerDiagDominant3D`. -/
theorem isTopLayerDiagDominant3D_iff [Norm K] {bx by_ m xβ yβ : ℕ} {c : ℕ → ℕ → ℕ → K} :
    IsTopLayerDiagDominant3D bx by_ m xβ yβ c ↔
      (∑ p ∈ (Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ), ‖c p.1 p.2 m‖) < ‖c xβ yβ m‖ :=
  Iff.rfl

/-- Equivalent total-sum form of `IsTopLayerDiagDominant3D` (used in Section 5, line 604):
`∑_{ix ≤ bx} ∑_{iy ≤ by} ‖c_{ix, iy, m}‖ - ‖c_{xβ, yβ, m}‖ < ‖c_{xβ, yβ, m}‖`. -/
theorem isTopLayerDiagDominant3D_iff_total_sub [Norm K] {bx by_ m xβ yβ : ℕ}
    (hxβ : xβ ≤ bx) (hyβ : yβ ≤ by_) (c : ℕ → ℕ → ℕ → K) :
    IsTopLayerDiagDominant3D bx by_ m xβ yβ c ↔
      (∑ ix ∈ Finset.Iic bx, ∑ iy ∈ Finset.Iic by_, ‖c ix iy m‖) - ‖c xβ yβ m‖ <
        ‖c xβ yβ m‖ := by
  rw [isTopLayerDiagDominant3D_iff]
  have hmem : (xβ, yβ) ∈ Finset.Iic bx ×ˢ Finset.Iic by_ := by
    simp [hxβ, hyβ]
  have hsum :
      (∑ p ∈ (Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ), ‖c p.1 p.2 m‖) + ‖c xβ yβ m‖ =
        ∑ ix ∈ Finset.Iic bx, ∑ iy ∈ Finset.Iic by_, ‖c ix iy m‖ := by
    rw [Finset.sum_erase_add _ _ hmem, Finset.sum_product]
  constructor <;> intro h <;> linarith

/-- Under `IsTopLayerDiagDominant3D` over a normed additive group, the pivot coefficient
`c_{xβ, yβ, m}` is nonzero. -/
theorem IsTopLayerDiagDominant3D.pivot_ne_zero [NormedAddCommGroup K] {bx by_ m xβ yβ : ℕ}
    {c : ℕ → ℕ → ℕ → K} (h : IsTopLayerDiagDominant3D bx by_ m xβ yβ c) :
    c xβ yβ m ≠ 0 := by
  intro hc
  have hnonneg :
      0 ≤ ∑ p ∈ (Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ), ‖c p.1 p.2 m‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [isTopLayerDiagDominant3D_iff, hc, norm_zero] at h
  linarith

/-- Coordinate transformation from 0-indexed Cartesian coordinates `(d₁, d₂, d₃)` to 1-indexed
matrix coordinates `(m₁, m₂, m₃) = (d₂ + 1, d₁ + 1, d₃ + 1)` (Section 3, lines 340–346). -/
def cartesianToMatrix (d : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (d.2.1 + 1, d.1 + 1, d.2.2 + 1)

/-- Definitional expansion of `cartesianToMatrix`. -/
@[simp, grind =]
theorem cartesianToMatrix_apply (d₁ d₂ d₃ : ℕ) :
    cartesianToMatrix (d₁, d₂, d₃) = (d₂ + 1, d₁ + 1, d₃ + 1) := rfl

/-- `cartesianToMatrix` is injective. -/
theorem cartesianToMatrix_injective : Function.Injective cartesianToMatrix := by
  intro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
  simp only [cartesianToMatrix_apply, Prod.mk.injEq, add_left_inj] at h
  obtain ⟨hy, hx, hz⟩ := h
  subst hx hy hz
  rfl

end Dim3

end DifferenceOperator

end Papers.arxiv_2201_13308
