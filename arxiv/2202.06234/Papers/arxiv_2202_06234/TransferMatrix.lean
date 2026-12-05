module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George Spahn, "Enumerating solutions to grid based puzzles with a fixed number of rows",
arXiv:2202.06234, https://arxiv.org/abs/2202.06234. Original paper copyright (c) 2022 George Spahn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Transfer-Matrix Generating Functions for Finite-State Grid Automata

This module formalizes the finite-state transfer-matrix method used throughout George Spahn's
*Enumerating solutions to grid based puzzles with a fixed number of rows* (`arXiv:2202.06234`,
Section 3).

Given a finite state space `S`, a transition matrix `A : Matrix S S R`, and an initial weight
vector `v₀ : S → R`:

- `Papers.arxiv_2202_06234.walkCount A v₀ n i` computes the entry `(Matrix.vecMul v₀ (A ^ n)) i`
  counting weighted walks of length `n` ending at state `i`.
- `Papers.arxiv_2202_06234.stateGenFun A v₀ i` is the formal power series
  $F_i(x) = \sum_{n \ge 0} \mathrm{walkCount}(A, v_0, n, i)\,x^n \in R\llbracket x \rrbracket$.
- `Papers.arxiv_2202_06234.stateGenFun_eq` proves the coupled linear generating-function system
  $F_i = v_0(i) + x \sum_j A_{j,i} F_j$, specializing for $v_0 = e_{s_0}$ to
  $F_{s_0} = 1 + x \sum_j A_{j,s_0} F_j$ and $F_i = x \sum_j A_{j,i} F_j$ ($i \ne s_0$).
- `Papers.arxiv_2202_06234.poly_mul_stateGenFun_eq` certifies rational generating functions:
  whenever polynomials $Q$ and $P_i$ satisfy the polynomial linear system
  $P_i = v_0(i) Q + X \sum_j A_{j,i} P_j$, then $Q \cdot F_i = P_i$ in $R\llbracket X \rrbracket$.
- `Papers.arxiv_2202_06234.StatePath`, `Papers.arxiv_2202_06234.OpenStatePath`, and
  `Papers.arxiv_2202_06234.adjMatrixOfRel` connect `0`-`1` transition relations directly to
  matrix powers and walk counts.

## Main declarations

- `Papers.arxiv_2202_06234.walkCount`, `Papers.arxiv_2202_06234.stateGenFun`,
  `Papers.arxiv_2202_06234.totalGenFun`
- `Papers.arxiv_2202_06234.stateGenFun_eq`, `Papers.arxiv_2202_06234.stateGenFun_start`,
  `Papers.arxiv_2202_06234.stateGenFun_ne_start`,
  `Papers.arxiv_2202_06234.stateGenFun_unique`
- `Papers.arxiv_2202_06234.poly_mul_stateGenFun_eq`,
  `Papers.arxiv_2202_06234.poly_mul_totalGenFun_eq`,
  `Papers.arxiv_2202_06234.exists_isSolution_stateGenFun`
- `Papers.arxiv_2202_06234.adjMatrixOfRel`, `Papers.arxiv_2202_06234.StatePath`,
  `Papers.arxiv_2202_06234.card_statePath_eq_walkCount`,
  `Papers.arxiv_2202_06234.OpenStatePath`,
  `Papers.arxiv_2202_06234.card_openStatePath_eq_sum_walkCount`

## Source correspondence

- `main.tex` (Section 3, lines 107–109):
  linear system $F_i = x \sum_j F_j$ ($i \ne 0$) and $F_0 = 1 + x \sum_j F_j$ for finite-state
  walk counts and their generating functions.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2202_06234

open Polynomial
open scoped PowerSeries Matrix

@[expose] public section

section WalkCount

variable {S : Type*} [Fintype S] {R : Type*} [CommRing R]

/-- Uniqueness for a generalized inhomogeneous linear power-series system
`G i = b i + X * ∑ j, C (A j i) * G j`. -/
theorem powerSeries_system_unique (A : Matrix S S R) (b G₁ G₂ : S → R⟦X⟧)
    (h₁ : ∀ i, G₁ i = b i + PowerSeries.X * ∑ j : S, PowerSeries.C (A j i) * G₁ j)
    (h₂ : ∀ i, G₂ i = b i + PowerSeries.X * ∑ j : S, PowerSeries.C (A j i) * G₂ j) (i : S) :
    G₁ i = G₂ i := by
  have hcoeff : ∀ n j, PowerSeries.coeff n (G₁ j) = PowerSeries.coeff n (G₂ j) := by
    intro n
    induction n with
    | zero =>
      intro j
      rw [h₁ j, h₂ j]
      simp
    | succ n ih =>
      intro j
      rw [h₁ j, h₂ j]
      simp [PowerSeries.coeff_succ_X_mul, map_sum, PowerSeries.coeff_C_mul, ih]
  ext n
  exact hcoeff n i

section WithDecidableEq

variable [DecidableEq S]

/-- The weighted count of length-`n` walks ending at state `i` for transition matrix `A` (where
`A j i` is the weight of transitions `j → i`) and initial state weights `v₀`. -/
def walkCount (A : Matrix S S R) (v₀ : S → R) (n : ℕ) (i : S) : R :=
  ∑ j : S, v₀ j * (A ^ n) j i

/-- Definitional unfolding of `Papers.arxiv_2202_06234.walkCount`. -/
theorem walkCount_def (A : Matrix S S R) (v₀ : S → R) (n : ℕ) (i : S) :
    walkCount A v₀ n i = ∑ j : S, v₀ j * (A ^ n) j i := rfl

/-- At length `0`, the walk count at state `i` equals the initial weight `v₀ i`. -/
@[simp, grind =]
theorem walkCount_zero (A : Matrix S S R) (v₀ : S → R) (i : S) :
    walkCount A v₀ 0 i = v₀ i := by
  simp [walkCount_def, Matrix.one_apply]

/-- One-step recursion for `Papers.arxiv_2202_06234.walkCount`: length-`(n + 1)` walks to `i`
extend length-`n` walks to `j` by a transition `j → i`. -/
@[simp, grind =]
theorem walkCount_succ (A : Matrix S S R) (v₀ : S → R) (n : ℕ) (i : S) :
    walkCount A v₀ (n + 1) i = ∑ j : S, walkCount A v₀ n j * A j i := by
  simp only [walkCount_def, pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- For a unit-mass initial vector `Pi.single s₀ 1`, `walkCount` equals the `(s₀, i)` entry of
`A ^ n`. -/
@[simp, grind =]
theorem walkCount_single (A : Matrix S S R) (s₀ : S) (n : ℕ) (i : S) :
    walkCount A (Pi.single s₀ 1) n i = (A ^ n) s₀ i := by
  simp [walkCount_def, Pi.single_apply]

/-- The formal power series generating function for length-`n` walks ending at state `i`. -/
noncomputable def stateGenFun (A : Matrix S S R) (v₀ : S → R) (i : S) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ walkCount A v₀ n i

/-- Definitional unfolding of `Papers.arxiv_2202_06234.stateGenFun`. -/
theorem stateGenFun_def (A : Matrix S S R) (v₀ : S → R) (i : S) :
    stateGenFun A v₀ i = PowerSeries.mk (fun n ↦ walkCount A v₀ n i) := rfl

/-- The `n`-th coefficient of `stateGenFun A v₀ i` is `walkCount A v₀ n i`. -/
@[simp, grind =]
theorem coeff_stateGenFun (A : Matrix S S R) (v₀ : S → R) (i : S) (n : ℕ) :
    PowerSeries.coeff n (stateGenFun A v₀ i) = walkCount A v₀ n i :=
  PowerSeries.coeff_mk n _

/-- The weighted sum `∑ i, w i * stateGenFun A v₀ i` of state generating functions. -/
noncomputable def totalGenFun (A : Matrix S S R) (v₀ w : S → R) : R⟦X⟧ :=
  ∑ i : S, PowerSeries.C (w i) * stateGenFun A v₀ i

/-- Definitional unfolding of `Papers.arxiv_2202_06234.totalGenFun`. -/
theorem totalGenFun_def (A : Matrix S S R) (v₀ w : S → R) :
    totalGenFun A v₀ w = ∑ i : S, PowerSeries.C (w i) * stateGenFun A v₀ i := rfl

/-- Coefficient extraction for `Papers.arxiv_2202_06234.totalGenFun`. -/
@[simp, grind =]
theorem coeff_totalGenFun (A : Matrix S S R) (v₀ w : S → R) (n : ℕ) :
    PowerSeries.coeff n (totalGenFun A v₀ w) = ∑ i : S, w i * walkCount A v₀ n i := by
  simp [totalGenFun_def, map_sum, PowerSeries.coeff_C_mul]

/-- The coupled linear generating-function system $F_i = v_0(i) + X \sum_j A_{j,i} F_j$ in
`R⟦X⟧`. -/
theorem stateGenFun_eq (A : Matrix S S R) (v₀ : S → R) (i : S) :
    stateGenFun A v₀ i =
      PowerSeries.C (v₀ i) +
        PowerSeries.X * ∑ j : S, PowerSeries.C (A j i) * stateGenFun A v₀ j := by
  ext n
  cases n with
  | zero =>
    simp
  | succ n =>
    simp [PowerSeries.coeff_succ_X_mul, map_sum, mul_comm]

/-- Start-state equation $F_{s_0} = 1 + X \sum_j A_{j,s_0} F_j$ for unit-mass initialization at
`s₀`. -/
theorem stateGenFun_start (A : Matrix S S R) (s₀ : S) :
    stateGenFun A (Pi.single s₀ 1) s₀ =
      1 + PowerSeries.X *
        ∑ j : S, PowerSeries.C (A j s₀) * stateGenFun A (Pi.single s₀ 1) j := by
  have h := stateGenFun_eq A (Pi.single s₀ 1) s₀
  simpa only [Pi.single_eq_same, map_one] using h

/-- Non-start-state equation $F_i = X \sum_j A_{j,i} F_j$ for $i \ne s_0$ under unit-mass
initialization at `s₀`. -/
theorem stateGenFun_ne_start (A : Matrix S S R) {s₀ i : S} (hi : i ≠ s₀) :
    stateGenFun A (Pi.single s₀ 1) i =
      PowerSeries.X * ∑ j : S, PowerSeries.C (A j i) * stateGenFun A (Pi.single s₀ 1) j := by
  have h := stateGenFun_eq A (Pi.single s₀ 1) i
  simpa only [Pi.single_eq_of_ne hi, map_zero, zero_add] using h

/-- Uniqueness of solutions to the finite-state linear power-series system: any family
`F : S → R⟦X⟧` satisfying `F i = C (v₀ i) + X * ∑ j, C (A j i) * F j` equals `stateGenFun A v₀`.
-/
theorem stateGenFun_unique (A : Matrix S S R) (v₀ : S → R) (F : S → R⟦X⟧)
    (hF : ∀ i, F i = PowerSeries.C (v₀ i) +
      PowerSeries.X * ∑ j : S, PowerSeries.C (A j i) * F j) (i : S) :
    F i = stateGenFun A v₀ i := by
  have hcoeff : ∀ n j, PowerSeries.coeff n (F j) = walkCount A v₀ n j := by
    intro n
    induction n with
    | zero =>
      intro j
      rw [hF j]
      simp
    | succ n ih =>
      intro j
      rw [hF j]
      simp [PowerSeries.coeff_succ_X_mul, map_sum, ih, mul_comm]
  ext n
  rw [hcoeff n i, coeff_stateGenFun]

/-- **Polynomial Rationality Certificate**: if polynomials `Q : R[X]` and `P : S → R[X]` satisfy
`P i = C (v₀ i) * Q + X * ∑ j, C (A j i) * P j` for every state `i`, then
`(Q : R⟦X⟧) * stateGenFun A v₀ i = (P i : R⟦X⟧)` in `R⟦X⟧`. -/
theorem poly_mul_stateGenFun_eq (A : Matrix S S R) (v₀ : S → R) (Q : R[X]) (P : S → R[X])
    (hP : ∀ i, P i = Polynomial.C (v₀ i) * Q +
      Polynomial.X * ∑ j : S, Polynomial.C (A j i) * P j) (i : S) :
    (Q : R⟦X⟧) * stateGenFun A v₀ i = (P i : R⟦X⟧) := by
  let b : S → R⟦X⟧ := fun k ↦ PowerSeries.C (v₀ k) * (Q : R⟦X⟧)
  have h₁ : ∀ k, (Q : R⟦X⟧) * stateGenFun A v₀ k =
      b k + PowerSeries.X *
        ∑ j : S, PowerSeries.C (A j k) * ((Q : R⟦X⟧) * stateGenFun A v₀ j) := by
    intro k
    conv_lhs => rw [stateGenFun_eq A v₀ k]
    rw [mul_add, mul_comm (Q : R⟦X⟧) (PowerSeries.C (v₀ k)), mul_left_comm, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h₂ : ∀ k, (P k : R⟦X⟧) =
      b k + PowerSeries.X * ∑ j : S, PowerSeries.C (A j k) * (P j : R⟦X⟧) := by
    intro k
    have hk := congrArg (Polynomial.coeToPowerSeries.ringHom (R := R)) (hP k)
    simpa [b, map_add, map_mul, map_sum, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X] using hk
  exact powerSeries_system_unique A b (fun k ↦ (Q : R⟦X⟧) * stateGenFun A v₀ k)
    (fun k ↦ (P k : R⟦X⟧)) h₁ h₂ i

/-- Rationality certificate for a weighted sum `totalGenFun A v₀ w` of state generating
functions. -/
theorem poly_mul_totalGenFun_eq (A : Matrix S S R) (v₀ w : S → R) (Q : R[X]) (P : S → R[X])
    (hP : ∀ i, P i = Polynomial.C (v₀ i) * Q +
      Polynomial.X * ∑ j : S, Polynomial.C (A j i) * P j) :
    (Q : R⟦X⟧) * totalGenFun A v₀ w =
      ((∑ i : S, Polynomial.C (w i) * P i : R[X]) : R⟦X⟧) := by
  rw [totalGenFun_def, Finset.mul_sum]
  have hcoe : ((∑ i : S, Polynomial.C (w i) * P i : R[X]) : R⟦X⟧) =
      ∑ i : S, PowerSeries.C (w i) * (P i : R⟦X⟧) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
  rw [hcoe]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, poly_mul_stateGenFun_eq A v₀ Q P hP i]

/-- Any sequence certified by `(Q : R⟦X⟧) * stateGenFun A v₀ i = (P i : R⟦X⟧)` with unit constant
term `Q.coeff 0` satisfies a homogeneous linear recurrence over `R`. -/
theorem exists_isSolution_stateGenFun (A : Matrix S S R) (v₀ : S → R) (Q : R[X]) (P : S → R[X])
    (hQ : IsUnit (Q.coeff 0))
    (hP : ∀ k, P k = Polynomial.C (v₀ k) * Q +
      Polynomial.X * ∑ j : S, Polynomial.C (A j k) * P j) (i : S) :
    ∃ E : LinearRecurrence R, E.IsSolution (fun n ↦ walkCount A v₀ n i) :=
  LinearRecurrence.exists_isSolution_of_coe_mul_mk_eq_coe hQ
    (poly_mul_stateGenFun_eq A v₀ Q P hP i)

end WithDecidableEq

end WalkCount

section CoeffExtraction

variable {R : Type*} [CommRing R]

/-- Coefficient identity extracted from `(Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧)`: for every
`n` with `Q.natDegree ≤ d ≤ n`, the Cauchy convolution
`∑ k ∈ Finset.range (d + 1), Q.coeff k * u (n - k)` equals `P.coeff n`. -/
theorem sum_coeff_mul_eq_of_poly_mul_mk_eq {u : ℕ → R} {Q P : R[X]} {d : ℕ}
    (hQd : Q.natDegree ≤ d) (h : (Q : R⟦X⟧) * PowerSeries.mk u = (P : R⟦X⟧)) {n : ℕ}
    (hn : d ≤ n) :
    ∑ k ∈ Finset.range (d + 1), Q.coeff k * u (n - k) = P.coeff n := by
  have hcoeff := congrArg (PowerSeries.coeff n) h
  rw [Polynomial.coeff_coe, PowerSeries.coeff_mul] at hcoeff
  rw [← hcoeff]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k m ↦ PowerSeries.coeff k (Q : R⟦X⟧) * PowerSeries.coeff m (PowerSeries.mk u))]
  have hsub : Finset.range (d + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.succ_le_succ hn)
  symm
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ ↦ by simp [Polynomial.coeff_coe]
  · intro k hk hkd
    simp only [Finset.mem_range, not_lt] at hk hkd
    have hgt : Q.natDegree < k := lt_of_le_of_lt hQd (Nat.lt_of_succ_le hkd)
    simp [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

end CoeffExtraction

section RelPathsDef

variable {S : Type*}

/-- The `0`-`1` adjacency matrix over `R` associated with a decidable transition relation
`rel : S → S → Prop`. -/
def adjMatrixOfRel (rel : S → S → Prop) [DecidableRel rel] (R : Type*) [Semiring R] :
    Matrix S S R :=
  Matrix.of fun i j ↦ if rel i j then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2202_06234.adjMatrixOfRel`. -/
theorem adjMatrixOfRel_def (rel : S → S → Prop) [DecidableRel rel] (R : Type*) [Semiring R] :
    adjMatrixOfRel rel R = Matrix.of (fun i j ↦ if rel i j then (1 : R) else 0) := rfl

/-- Entry evaluation for `Papers.arxiv_2202_06234.adjMatrixOfRel`. -/
@[simp, grind =]
theorem adjMatrixOfRel_apply (rel : S → S → Prop) [DecidableRel rel] (R : Type*) [Semiring R]
    (i j : S) :
    adjMatrixOfRel rel R i j = if rel i j then 1 else 0 := rfl

/-- Finite paths of length `n` in the state graph of `rel`, starting at `s₀` and ending at `s`. -/
def StatePath (rel : S → S → Prop) (s₀ : S) (n : ℕ) (s : S) : Type _ :=
  { p : Fin (n + 1) → S //
      p 0 = s₀ ∧ p (Fin.last n) = s ∧ ∀ t : Fin n, rel (p t.castSucc) (p t.succ) }

/-- Definitional unfolding of `Papers.arxiv_2202_06234.StatePath`. -/
theorem statePath_def (rel : S → S → Prop) (s₀ : S) (n : ℕ) (s : S) :
    StatePath rel s₀ n s =
      { p : Fin (n + 1) → S //
          p 0 = s₀ ∧ p (Fin.last n) = s ∧ ∀ t : Fin n, rel (p t.castSucc) (p t.succ) } := rfl

/-- Finite paths of `n + 1` vertices (length `n`) in the state graph of `rel` with arbitrary start
and end states. -/
def OpenStatePath (rel : S → S → Prop) (n : ℕ) : Type _ :=
  { p : Fin (n + 1) → S // ∀ t : Fin n, rel (p t.castSucc) (p t.succ) }

/-- Definitional unfolding of `Papers.arxiv_2202_06234.OpenStatePath`. -/
theorem openStatePath_def (rel : S → S → Prop) (n : ℕ) :
    OpenStatePath rel n =
      { p : Fin (n + 1) → S // ∀ t : Fin n, rel (p t.castSucc) (p t.succ) } := rfl

end RelPathsDef

section RelPathsCard

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `Fintype` instance for fixed-endpoint state paths `Papers.arxiv_2202_06234.StatePath`. -/
instance instFintypeStatePath (rel : S → S → Prop) [DecidableRel rel] (s₀ : S) (n : ℕ) (s : S) :
    Fintype (StatePath rel s₀ n s) :=
  Subtype.fintype fun p : Fin (n + 1) → S ↦
    p 0 = s₀ ∧ p (Fin.last n) = s ∧ ∀ t : Fin n, rel (p t.castSucc) (p t.succ)

/-- `Fintype` instance for open state paths `Papers.arxiv_2202_06234.OpenStatePath`. -/
instance instFintypeOpenStatePath (rel : S → S → Prop) [DecidableRel rel] (n : ℕ) :
    Fintype (OpenStatePath rel n) :=
  Subtype.fintype fun p : Fin (n + 1) → S ↦ ∀ t : Fin n, rel (p t.castSucc) (p t.succ)

private def statePathZeroEquiv (rel : S → S → Prop) (s₀ s : S) :
    StatePath rel s₀ 0 s ≃ PLift (s₀ = s) where
  toFun p := ⟨p.2.1.symm.trans p.2.2.1⟩
  invFun h :=
    ⟨fun _ ↦ s₀, rfl, h.down, fun t ↦ Fin.elim0 t⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact p.2.1.symm
  right_inv _ := rfl

omit [Fintype S] [DecidableEq S] in
private lemma statePath_heq_of_val_eq {rel : S → S → Prop} {s₀ s₁ s₂ : S} {n : ℕ}
    {a : StatePath rel s₀ n s₁} {b : StatePath rel s₀ n s₂} (hval : a.1 = b.1) :
    HEq a b := by
  have hs : s₁ = s₂ := by
    rw [← a.2.2.1, ← b.2.2.1, hval]
  subst hs
  exact heq_of_eq (Subtype.ext hval)

private def statePathSuccEquiv (rel : S → S → Prop) (s₀ : S) (n : ℕ) (s : S) :
    StatePath rel s₀ (n + 1) s ≃
      Σ j : { j : S // rel j s }, StatePath rel s₀ n j.1 where
  toFun p :=
    ⟨⟨p.1 (Fin.last n).castSucc, by
        have hstep := p.2.2.2 (Fin.last n)
        simpa only [Fin.succ_last, p.2.2.1] using hstep⟩,
      ⟨fun i ↦ p.1 i.castSucc, p.2.1, rfl, fun t ↦ p.2.2.2 t.castSucc⟩⟩
  invFun q :=
    ⟨Fin.snoc (α := fun _ ↦ S) q.2.1 s,
      by simp [q.2.2.1],
      by simp [Fin.snoc_last],
      fun t ↦ by
        refine Fin.lastCases ?_ ?_ t
        · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, q.2.2.2.1] using q.1.2
        · intro i
          simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using q.2.2.2.2 i⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last, p.2.2.1]
    · intro j
      simp [Fin.snoc_castSucc]
  right_inv q := by
    rcases q with ⟨⟨j, hj⟩, ⟨p, hp0, hplast, hpstep⟩⟩
    cases hplast
    apply Sigma.ext
    · apply Subtype.ext
      exact Fin.snoc_castSucc (α := fun _ ↦ S) s p (Fin.last n)
    · refine statePath_heq_of_val_eq ?_
      funext i
      exact Fin.snoc_castSucc (α := fun _ ↦ S) s p i

/-- The number of length-`n` paths from `s₀` to `s` in `rel` equals `walkCount` of the `0`-`1`
adjacency matrix over any commutative ring `R`. -/
theorem card_statePath_eq_walkCount {R : Type*} [CommRing R] (rel : S → S → Prop)
    [DecidableRel rel] (s₀ : S) (n : ℕ) (s : S) :
    (Fintype.card (StatePath rel s₀ n s) : R) =
      walkCount (adjMatrixOfRel rel R) (Pi.single s₀ 1) n s := by
  induction n generalizing s with
  | zero =>
    rw [Fintype.card_congr (statePathZeroEquiv rel s₀ s), walkCount_zero, Pi.single_apply]
    by_cases h : s = s₀
    · subst h
      simp
    · have h' : s₀ ≠ s := Ne.symm h
      have : IsEmpty (PLift (s₀ = s)) := ⟨fun e ↦ h' e.down⟩
      simp [h, Fintype.card_eq_zero]
  | succ n ih =>
    rw [Fintype.card_congr (statePathSuccEquiv rel s₀ n s), Fintype.card_sigma, walkCount_succ]
    push_cast
    rw [← Finset.sum_subtype (Finset.univ.filter fun j : S ↦ rel j s)
      (by intro x; simp) (fun j ↦ (Fintype.card (StatePath rel s₀ n j) : R))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih j, adjMatrixOfRel_apply]
    split_ifs <;> simp

private def openStatePathEquiv (rel : S → S → Prop) (n : ℕ) :
    OpenStatePath rel n ≃ Σ p : S × S, StatePath rel p.1 n p.2 where
  toFun q := ⟨(q.1 0, q.1 (Fin.last n)), ⟨q.1, rfl, rfl, q.2⟩⟩
  invFun r := ⟨r.2.1, r.2.2.2.2⟩
  left_inv _ := rfl
  right_inv r := by
    rcases r with ⟨⟨a, b⟩, ⟨p, hp0, hplast, hp⟩⟩
    cases hp0
    cases hplast
    rfl

/-- The number of `(n + 1)`-vertex paths in `rel` with arbitrary start and end states equals the
sum of `walkCount` over all states for all-ones initial vector. -/
theorem card_openStatePath_eq_sum_walkCount {R : Type*} [CommRing R] (rel : S → S → Prop)
    [DecidableRel rel] (n : ℕ) :
    (Fintype.card (OpenStatePath rel n) : R) =
      ∑ s : S, walkCount (adjMatrixOfRel rel R) (fun _ ↦ 1) n s := by
  rw [Fintype.card_congr (openStatePathEquiv rel n), Fintype.card_sigma, Fintype.sum_prod_type]
  push_cast
  have hinner : ∀ a b : S,
      (Fintype.card (StatePath rel a n b) : R) = ((adjMatrixOfRel rel R) ^ n) a b := by
    intro a b
    rw [card_statePath_eq_walkCount, walkCount_single]
  simp_rw [hinner, walkCount_def, one_mul]
  exact Finset.sum_comm

end RelPathsCard

section Witnesses

/-- Two-state Fibonacci transition relation (`0 → 1`, `1 → 0`, `1 → 1`). -/
def fibRel (i j : Fin 2) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1)

/-- Definitional unfolding of `Papers.arxiv_2202_06234.fibRel`. -/
theorem fibRel_def (i j : Fin 2) :
    fibRel i j = ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1)) := rfl

instance instDecidableRelFibRel : DecidableRel fibRel := fun i j ↦
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1)))

/-- Positive witness: for the 2-state Fibonacci automaton (`0 → 1`, `1 → 0`, `1 → 1`), the
polynomial rationality certificate gives `(1 - X - X^2) * F_0 = 1 - X`. -/
theorem fibRel_genFun_witness :
    ((1 - Polynomial.X - Polynomial.X ^ 2 : ℤ[X]) : ℤ⟦X⟧) *
        stateGenFun (adjMatrixOfRel fibRel ℤ) (Pi.single (0 : Fin 2) (1 : ℤ)) 0 =
      ((1 - Polynomial.X : ℤ[X]) : ℤ⟦X⟧) := by
  let Q : ℤ[X] := 1 - Polynomial.X - Polynomial.X ^ 2
  let P : Fin 2 → ℤ[X] := ![1 - Polynomial.X, Polynomial.X]
  let v₀ : Fin 2 → ℤ := Pi.single (0 : Fin 2) (1 : ℤ)
  have hP : ∀ i : Fin 2, P i = Polynomial.C (v₀ i) * Q +
      Polynomial.X * ∑ j : Fin 2, Polynomial.C (adjMatrixOfRel fibRel ℤ j i) * P j := by
    intro i
    fin_cases i
    · simp [P, Q, v₀, fibRel]
      ring
    · simp [P, Q, v₀, fibRel]
  exact poly_mul_stateGenFun_eq (adjMatrixOfRel fibRel ℤ) v₀ Q P hP 0

/-- Negative witness: for `fibRel`, the start state `0` has no length-`1` return path (`walkCount`
at `n = 1` is `0`, not `1`). -/
theorem fibRel_walkCount_one_ne_one :
    walkCount (adjMatrixOfRel fibRel ℤ) (Pi.single (0 : Fin 2) (1 : ℤ)) 1 0 ≠ 1 := by
  simp [walkCount_succ, fibRel]

end Witnesses

end

end Papers.arxiv_2202_06234
