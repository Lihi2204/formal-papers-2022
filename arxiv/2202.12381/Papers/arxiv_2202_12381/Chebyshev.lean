module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Dikhaminjia, Jemal Rogava, Mikheil
   Tsiklauri, "Parallel Type Decomposition Scheme for Quasi-Linear Abstract Hyperbolic
   Equation", arXiv:2202.12381 (v1), https://arxiv.org/abs/2202.12381, DOI:
   https://doi.org/10.1515/gmj-2022-2176. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevKinds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Two-Variable Chebyshev Polynomials, Operator Propagators, and Norm Estimates

This module formalizes the Chebyshev polynomial machinery and spectral norm bounds for
*Parallel Type Decomposition Scheme for Quasi-Linear Abstract Hyperbolic Equation*
(`arXiv:2202.12381v1`) by N. Dikhaminjia, J. Rogava, and M. Tsiklauri:

1. **Two-variable Chebyshev polynomials**: the recurrence $\widetilde{U}_k(x, y)$, relation
   $\widetilde{U}_k(2x, 1) = U_k(x)$, homogeneous scaling $\widetilde{U}_k(x, y) = \sqrt{y^k}\,
   \widetilde{U}_k(x / \sqrt{y}, 1)$ for $y > 0$, and operator scaling
   $\widetilde{U}_k(2 B^2, B^2) = B^k U_k(B)$.
2. **Three-layer Chebyshev solution representations**: the explicit propagator operators
   $U_k(B)$ (`chebyshevOpU`) and $R_k = B^k U_k(B)$ with $R_{-1} = 0$ (`chebyshevPropOp`), the
   explicit solution formulas for three-layer operator recurrences, the difference-quotient
   reformulations, and the second-difference identity
   $R_k + B^2 R_{k-2} - (I + B^2) R_{k-1} = -B^{k-1}(I - B^2) U_{k-1}(B)$.
3. **Scalar Chebyshev bounds**: estimates on $U_k(x)$, $U_k(x) - U_{k-1}(x)$,
   $U_k(x) - x U_{k-1}(x) = T_k(x) = \cos(k \arccos x)$ (together with a concrete counterexample
   at $k = 1, \theta = \pi / 4$ to the intermediate $\cos((k + 1)\theta)$ typo), and
   $x U_k(x) - U_{k-1}(x) = T_{k+1}(x) = \cos((k + 1) \arccos x)$.
4. **Operator norm estimates**: spectral enclosure for $B = S^{1/2}$ when
   $0 \le S \le (1 + \tau^2 \nu)^{-1} I$, the four operator norm bounds on $B U_k(B)$,
   $U_k(B)(I - B^2)^{1/2}$, $U_k(B) - B U_{k-1}(B)$, and $B U_k(B) - U_{k-1}(B)$, and the
   propagator difference bounds for $R_k$ and $(2 R_n - R_{n-1})(I - B^2)^{1/2}$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_12381

open Polynomial

/-! ### 1. Two-Variable Chebyshev Polynomials -/

/-- Two-variable Chebyshev polynomials $\widetilde{U}_k(x, y)$ defined over any ring by
$\widetilde{U}_0(x, y) = 1$, $\widetilde{U}_1(x, y) = x$, and
$\widetilde{U}_{k+2}(x, y) = x \widetilde{U}_{k+1}(x, y) - y \widetilde{U}_k(x, y)$. -/
def twoVarChebyshevU {R : Type*} [Ring R] : ℕ → R → R → R
  | 0, _, _ => 1
  | 1, x, _ => x
  | k + 2, x, y => x * twoVarChebyshevU (k + 1) x y - y * twoVarChebyshevU k x y

/-- Base value $\widetilde{U}_0(x, y) = 1$. -/
@[simp, grind =]
theorem twoVarChebyshevU_zero {R : Type*} [Ring R] (x y : R) :
    twoVarChebyshevU 0 x y = 1 := by rfl

/-- Base value $\widetilde{U}_1(x, y) = x$. -/
@[simp, grind =]
theorem twoVarChebyshevU_one {R : Type*} [Ring R] (x y : R) :
    twoVarChebyshevU 1 x y = x := by rfl

/-- Two-step recurrence $\widetilde{U}_{k+2}(x, y) = x \widetilde{U}_{k+1}(x, y) -
y \widetilde{U}_k(x, y)$. -/
@[simp, grind =]
theorem twoVarChebyshevU_add_two {R : Type*} [Ring R] (k : ℕ) (x y : R) :
    twoVarChebyshevU (k + 2) x y =
      x * twoVarChebyshevU (k + 1) x y - y * twoVarChebyshevU k x y := by rfl

/-- Shifted three-term recurrence $\widetilde{U}_{k+1}(x, y) = x \widetilde{U}_k(x, y) -
y \widetilde{U}_{k-1}(x, y)$ for $k \ge 1$. -/
theorem twoVarChebyshevU_succ_of_pos {R : Type*} [Ring R] {k : ℕ} (hk : 1 ≤ k) (x y : R) :
    twoVarChebyshevU (k + 1) x y =
      x * twoVarChebyshevU k x y - y * twoVarChebyshevU (k - 1) x y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- An element commuting with both $x$ and $y$ commutes with $\widetilde{U}_k(x, y)$. -/
theorem Commute.twoVarChebyshevU_right {R : Type*} [Ring R] {z x y : R}
    (hzx : Commute z x) (hzy : Commute z y) (k : ℕ) :
    Commute z (twoVarChebyshevU k x y) := by
  induction k using Nat.twoStepInduction with
  | zero => exact Commute.one_right z
  | one => exact hzx
  | more k ihk ihk1 =>
    rw [twoVarChebyshevU_add_two]
    exact (hzx.mul_right ihk1).sub_right (hzy.mul_right ihk)

/-- Specialization $\widetilde{U}_k(2x, 1) = U_k(x)$ over any commutative ring. -/
theorem twoVarChebyshevU_two_mul_one {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    twoVarChebyshevU k (2 * x) 1 = (Polynomial.Chebyshev.U R (k : ℤ)).eval x := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ihk ihk1 =>
    rw [twoVarChebyshevU_add_two, ihk, ihk1]
    have hrec := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two R (k : ℤ))
    push_cast at hrec ⊢
    rw [hrec]
    simp [Polynomial.eval_sub, Polynomial.eval_mul]

/-- Algebra specialization $\widetilde{U}_k(2 \cdot a, 1) = U_k(a)$ in any $R$-algebra. -/
theorem twoVarChebyshevU_two_smul_one {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (k : ℕ) (a : A) :
    twoVarChebyshevU k ((2 : R) • a) 1 =
      Polynomial.aeval a (Polynomial.Chebyshev.U R (k : ℤ)) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [two_smul, two_mul]
  | more k ihk ihk1 =>
    rw [twoVarChebyshevU_add_two, ihk, ihk1]
    have hrec := congrArg (Polynomial.aeval a) (Polynomial.Chebyshev.U_add_two R (k : ℤ))
    push_cast at hrec ⊢
    rw [hrec, map_sub, map_mul, map_mul, map_ofNat, aeval_X, one_mul, two_smul, two_mul]

/-- Homogeneous scaling $\widetilde{U}_k(c x, c^2 y) = c^k \widetilde{U}_k(x, y)$ whenever $c$
commutes with $x$ and $y$. -/
theorem twoVarChebyshevU_mul_sq_mul {R : Type*} [Ring R] {c x y : R}
    (hcx : Commute c x) (hcy : Commute c y) (k : ℕ) :
    twoVarChebyshevU k (c * x) (c ^ 2 * y) = c ^ k * twoVarChebyshevU k x y := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ihk ihk1 =>
    rw [twoVarChebyshevU_add_two, ihk, ihk1, twoVarChebyshevU_add_two, mul_sub]
    congr 1
    · calc
        c * x * (c ^ (k + 1) * twoVarChebyshevU (k + 1) x y)
            = c * (x * c ^ (k + 1)) * twoVarChebyshevU (k + 1) x y := by
              simp only [mul_assoc]
        _ = c * (c ^ (k + 1) * x) * twoVarChebyshevU (k + 1) x y := by
              rw [(hcx.pow_left (k + 1)).symm.eq]
        _ = c ^ (k + 2) * (x * twoVarChebyshevU (k + 1) x y) := by
              rw [← mul_assoc c, ← pow_succ', mul_assoc]
    · calc
        c ^ 2 * y * (c ^ k * twoVarChebyshevU k x y)
            = c ^ 2 * (y * c ^ k) * twoVarChebyshevU k x y := by
              simp only [mul_assoc]
        _ = c ^ 2 * (c ^ k * y) * twoVarChebyshevU k x y := by
              rw [(hcy.pow_left k).symm.eq]
        _ = c ^ (k + 2) * (y * twoVarChebyshevU k x y) := by
              rw [← mul_assoc (c ^ 2), ← pow_add, Nat.add_comm 2 k, mul_assoc]

private lemma sqrt_pow_eq_pow_sqrt {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    Real.sqrt (y ^ k) = Real.sqrt y ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hy k), ih]

/-- Real scaling formula $\widetilde{U}_k(x, y) = \sqrt{y^k}\,\widetilde{U}_k(x / \sqrt{y}, 1)$
for $y > 0$. -/
theorem twoVarChebyshevU_eq_sqrt_pow_mul (k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    twoVarChebyshevU k x y =
      Real.sqrt (y ^ k) * twoVarChebyshevU k (x / Real.sqrt y) 1 := by
  have hsqrt_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hcx : Real.sqrt y * (x / Real.sqrt y) = x := mul_div_cancel₀ x hsqrt_ne
  have hcy : Real.sqrt y ^ 2 * (1 : ℝ) = y := by rw [mul_one, Real.sq_sqrt hy.le]
  calc
    twoVarChebyshevU k x y
        = twoVarChebyshevU k (Real.sqrt y * (x / Real.sqrt y)) (Real.sqrt y ^ 2 * 1) := by
          rw [hcx, hcy]
    _ = Real.sqrt y ^ k * twoVarChebyshevU k (x / Real.sqrt y) 1 :=
          twoVarChebyshevU_mul_sq_mul (Commute.all _ _) (Commute.all _ _) k
    _ = Real.sqrt (y ^ k) * twoVarChebyshevU k (x / Real.sqrt y) 1 := by
          rw [sqrt_pow_eq_pow_sqrt hy.le]

/-- Explicit representation $\widetilde{U}_k(x, y) = (\sqrt{y})^k U_k(x / (2 \sqrt{y}))$
for $y > 0$. -/
theorem twoVarChebyshevU_eq_sqrt_pow_mul_chebyshevU (k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    twoVarChebyshevU k x y =
      Real.sqrt y ^ k * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (x / (2 * Real.sqrt y)) := by
  rw [twoVarChebyshevU_eq_sqrt_pow_mul k x hy, sqrt_pow_eq_pow_sqrt hy.le]
  have hdiv : x / Real.sqrt y = 2 * (x / (2 * Real.sqrt y)) := by ring
  rw [hdiv, twoVarChebyshevU_two_mul_one]

/-! ### 2. Operator Chebyshev Polynomials and Three-Layer Recurrence -/

section OperatorRecurrence

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Second-kind Chebyshev operator polynomial $U_k(B)$ for $B : H \to_L[\mathbb{R}] H$ and
$k \in \mathbb{Z}$ (with $U_{-1}(B) = 0$ and $U_0(B) = I$). -/
noncomputable def chebyshevOpU (B : H →L[ℝ] H) (k : ℤ) : H →L[ℝ] H :=
  Polynomial.aeval B (Polynomial.Chebyshev.U ℝ k)

/-- Definitional equation for `chebyshevOpU`. -/
theorem chebyshevOpU_def (B : H →L[ℝ] H) (k : ℤ) :
    chebyshevOpU B k = Polynomial.aeval B (Polynomial.Chebyshev.U ℝ k) := by rfl

/-- $U_{-1}(B) = 0$. -/
@[simp, grind =]
theorem chebyshevOpU_neg_one (B : H →L[ℝ] H) : chebyshevOpU B (-1) = 0 := by
  simp [chebyshevOpU_def]

/-- $U_0(B) = I$. -/
@[simp, grind =]
theorem chebyshevOpU_zero (B : H →L[ℝ] H) : chebyshevOpU B 0 = 1 := by
  simp [chebyshevOpU_def]

/-- $U_1(B) = 2 B$. -/
@[simp, grind =]
theorem chebyshevOpU_one (B : H →L[ℝ] H) : chebyshevOpU B 1 = (2 : ℝ) • B := by
  simp [chebyshevOpU_def, two_smul, two_mul]

/-- Three-term operator recurrence $U_{k+2}(B) = 2 B U_{k+1}(B) - U_k(B)$. -/
theorem chebyshevOpU_add_two (B : H →L[ℝ] H) (k : ℤ) :
    chebyshevOpU B (k + 2) = (2 : ℝ) • B * chebyshevOpU B (k + 1) - chebyshevOpU B k := by
  rw [chebyshevOpU_def, chebyshevOpU_def, chebyshevOpU_def, Polynomial.Chebyshev.U_add_two,
    map_sub, map_mul, map_mul, map_ofNat, aeval_X, two_smul, two_mul]

/-- Shifted three-term operator recurrence $U_{k+1}(B) = 2 B U_k(B) - U_{k-1}(B)$. -/
theorem chebyshevOpU_add_one (B : H →L[ℝ] H) (k : ℤ) :
    chebyshevOpU B (k + 1) = (2 : ℝ) • B * chebyshevOpU B k - chebyshevOpU B (k - 1) := by
  have h := chebyshevOpU_add_two B (k - 1)
  have h1 : k - 1 + 2 = k + 1 := by omega
  have h2 : k - 1 + 1 = k := by omega
  rwa [h1, h2] at h

/-- Operator scaling identity $\widetilde{U}_k(2 B^2, B^2) = B^k U_k(B)$. -/
theorem twoVarChebyshevU_two_smul_sq (B : H →L[ℝ] H) (k : ℕ) :
    twoVarChebyshevU k ((2 : ℝ) • B ^ 2) (B ^ 2) = B ^ k * chebyshevOpU B (k : ℤ) := by
  have hx : B * ((2 : ℝ) • B) = (2 : ℝ) • B ^ 2 := by rw [mul_smul_comm, sq]
  have hy : B ^ 2 * (1 : H →L[ℝ] H) = B ^ 2 := mul_one _
  have hcomm : Commute B ((2 : ℝ) • B) := (Commute.refl B).smul_right 2
  rw [← hx, ← hy, twoVarChebyshevU_mul_sq_mul hcomm (Commute.one_right B) k,
    twoVarChebyshevU_two_smul_one, chebyshevOpU_def]

/-- Propagator operator $R_k = B^k U_k(B)$ for $k \ge 0$ and $R_k = 0$ for $k < 0$
(in particular $R_{-1} = 0$). -/
noncomputable def chebyshevPropOp (B : H →L[ℝ] H) (k : ℤ) : H →L[ℝ] H :=
  if 0 ≤ k then B ^ k.toNat * chebyshevOpU B k else 0

/-- Definitional equation for `chebyshevPropOp`. -/
theorem chebyshevPropOp_def (B : H →L[ℝ] H) (k : ℤ) :
    chebyshevPropOp B k = if 0 ≤ k then B ^ k.toNat * chebyshevOpU B k else 0 := by rfl

/-- For $k \in \mathbb{N}$, $R_k = B^k U_k(B)$. -/
@[simp, grind =]
theorem chebyshevPropOp_natCast (B : H →L[ℝ] H) (k : ℕ) :
    chebyshevPropOp B (k : ℤ) = B ^ k * chebyshevOpU B (k : ℤ) := by
  simp [chebyshevPropOp_def]

/-- For $k < 0$, $R_k = 0$. -/
@[simp]
theorem chebyshevPropOp_of_neg (B : H →L[ℝ] H) {k : ℤ} (hk : k < 0) :
    chebyshevPropOp B k = 0 := by
  rw [chebyshevPropOp_def, ite_eq_right_iff.mpr fun h ↦ absurd hk (not_lt.mpr h)]

/-- Boundary convention $R_{-1} = 0$. -/
@[grind =]
theorem chebyshevPropOp_neg_one (B : H →L[ℝ] H) : chebyshevPropOp B (-1) = 0 :=
  chebyshevPropOp_of_neg B (by norm_num)

/-- Boundary value $R_{-2} = 0$. -/
@[grind =]
theorem chebyshevPropOp_neg_two (B : H →L[ℝ] H) : chebyshevPropOp B (-2) = 0 :=
  chebyshevPropOp_of_neg B (by norm_num)

/-- Initial propagator $R_0 = I$. -/
@[simp, grind =]
theorem chebyshevPropOp_zero (B : H →L[ℝ] H) : chebyshevPropOp B 0 = 1 := by
  simp [chebyshevPropOp_def]

/-- First propagator $R_1 = 2 B^2$. -/
@[simp, grind =]
theorem chebyshevPropOp_one (B : H →L[ℝ] H) : chebyshevPropOp B 1 = (2 : ℝ) • B ^ 2 := by
  simp [chebyshevPropOp_def, sq]

/-- Identification $\widetilde{U}_k(2 B^2, B^2) = R_k$ for all $k \in \mathbb{N}$. -/
theorem twoVarChebyshevU_two_smul_sq_eq_chebyshevPropOp (B : H →L[ℝ] H) (k : ℕ) :
    twoVarChebyshevU k ((2 : ℝ) • B ^ 2) (B ^ 2) = chebyshevPropOp B (k : ℤ) := by
  rw [twoVarChebyshevU_two_smul_sq, chebyshevPropOp_natCast]

private lemma commute_self_aeval (B : H →L[ℝ] H) (p : ℝ[X]) :
    Commute B (Polynomial.aeval B p) := by
  induction p using Polynomial.induction_on with
  | C r =>
    rw [aeval_C]
    exact (Algebra.commutes r B).symm
  | add p q ihp ihq =>
    rw [map_add]
    exact ihp.add_right ihq
  | monomial n r _ =>
    rw [map_mul, aeval_C, map_pow, aeval_X]
    exact Commute.mul_right (Algebra.commutes r B).symm ((Commute.refl B).pow_right (n + 1))

private lemma commute_self_chebyshevOpU (B : H →L[ℝ] H) (k : ℤ) :
    Commute B (chebyshevOpU B k) := by
  rw [chebyshevOpU_def]
  exact commute_self_aeval B _

private lemma commute_self_chebyshevPropOp (B : H →L[ℝ] H) (k : ℤ) :
    Commute B (chebyshevPropOp B k) := by
  rw [chebyshevPropOp_def]
  split_ifs
  · exact ((Commute.refl B).pow_right k.toNat).mul_right (commute_self_chebyshevOpU B k)
  · exact Commute.zero_right B

/-- Three-term recurrence $R_{k+1} = 2 B^2 R_k - B^2 R_{k-1}$ for every $k \in \mathbb{N}$
(including $k = 0$ via $R_{-1} = 0$). -/
theorem chebyshevPropOp_succ_natCast (B : H →L[ℝ] H) (k : ℕ) :
    chebyshevPropOp B ((k + 1 : ℕ) : ℤ) =
      (2 : ℝ) • B ^ 2 * chebyshevPropOp B (k : ℤ) -
        B ^ 2 * chebyshevPropOp B ((k : ℤ) - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    have hm1 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    rw [hm1, chebyshevPropOp_natCast, chebyshevPropOp_natCast, chebyshevPropOp_natCast]
    have hrec := chebyshevOpU_add_two B (m : ℤ)
    have hcast : ((m + 1 + 1 : ℕ) : ℤ) = (m : ℤ) + 2 := by omega
    have hcast1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
    rw [hcast, hcast1, hrec, mul_sub]
    congr 1
    · rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_succ,
        ← pow_add, show 2 + (m + 1) = m + 1 + 1 + 1 by omega]
    · rw [← mul_assoc, ← pow_add, Nat.add_comm 2 m]

/-- Explicit solution representation via two-variable Chebyshev polynomials for any sequence
satisfying $z_{i+1} - 2 S z_i + S z_{i-1} = r_i$ on $1 \le i \le k$. -/
theorem threeLayerRecurrence_twoVarChebyshevU {S : H →L[ℝ] H} {z r : ℕ → H} {k : ℕ}
    (hk : 1 ≤ k)
    (hrec : ∀ i ∈ Finset.Icc 1 k, z (i + 1) - (2 : ℝ) • S (z i) + S (z (i - 1)) = r i) :
    z (k + 1) =
      twoVarChebyshevU k ((2 : ℝ) • S) S (z 1) -
        (S * twoVarChebyshevU (k - 1) ((2 : ℝ) • S) S) (z 0) +
        ∑ i ∈ Finset.Icc 1 k, twoVarChebyshevU (k - i) ((2 : ℝ) • S) S (r i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m using Nat.twoStepInduction generalizing z r with
  | zero =>
    have h1 : z 2 - (2 : ℝ) • S (z 1) + S (z 0) = r 1 := hrec 1 (by simp)
    simp only [Nat.reduceAdd, Nat.sub_self, Finset.Icc_self, Finset.sum_singleton,
      twoVarChebyshevU_one, twoVarChebyshevU_zero, mul_one, smul_apply, one_apply_eq_self]
    calc
      z 2 = (2 : ℝ) • S (z 1) - S (z 0) +
            (z 2 - (2 : ℝ) • S (z 1) + S (z 0)) := by abel
      _ = (2 : ℝ) • S (z 1) - S (z 0) + r 1 := by rw [h1]
  | one =>
    have h1 : z 2 - (2 : ℝ) • S (z 1) + S (z 0) = r 1 := hrec 1 (by simp)
    have h2 : z 3 - (2 : ℝ) • S (z 2) + S (z 1) = r 2 := hrec 2 (by simp)
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    simp only [Nat.reduceAdd, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.reduceSub,
      twoVarChebyshevU_add_two, twoVarChebyshevU_one, twoVarChebyshevU_zero, mul_one,
      sub_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self]
    have hz2 : z 2 = (2 : ℝ) • S (z 1) - S (z 0) + r 1 := by
      calc
        z 2 = (2 : ℝ) • S (z 1) - S (z 0) + (z 2 - (2 : ℝ) • S (z 1) + S (z 0)) := by abel
        _ = (2 : ℝ) • S (z 1) - S (z 0) + r 1 := by rw [h1]
    have hz3 : z 3 = (2 : ℝ) • S (z 2) - S (z 1) + r 2 := by
      calc
        z 3 = (2 : ℝ) • S (z 2) - S (z 1) + (z 3 - (2 : ℝ) • S (z 2) + S (z 1)) := by abel
        _ = (2 : ℝ) • S (z 2) - S (z 1) + r 2 := by rw [h2]
    rw [hz3, hz2]
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub]
    abel
  | more m ihm ihm1 =>
    have ih_k : z (m + 2) =
        twoVarChebyshevU (m + 1) ((2 : ℝ) • S) S (z 1) -
          (S * twoVarChebyshevU m ((2 : ℝ) • S) S) (z 0) +
          ∑ i ∈ Finset.Icc 1 (m + 1),
            twoVarChebyshevU (m + 1 - i) ((2 : ℝ) • S) S (r i) :=
      ihm fun i hi ↦ hrec i (Finset.Icc_subset_Icc_right (by omega) hi)
    have ih_k1 : z (m + 3) =
        twoVarChebyshevU (m + 2) ((2 : ℝ) • S) S (z 1) -
          (S * twoVarChebyshevU (m + 1) ((2 : ℝ) • S) S) (z 0) +
          ∑ i ∈ Finset.Icc 1 (m + 2),
            twoVarChebyshevU (m + 2 - i) ((2 : ℝ) • S) S (r i) :=
      ihm1 fun i hi ↦ hrec i (Finset.Icc_subset_Icc_right (by omega) hi)
    have hstep : z (m + 4) - (2 : ℝ) • S (z (m + 3)) + S (z (m + 2)) = r (m + 3) := by
      simpa [Nat.add_sub_cancel] using hrec (m + 3) (by simp)
    have hz_next : z (m + 4) = (2 : ℝ) • S (z (m + 3)) - S (z (m + 2)) + r (m + 3) := by
      calc
        z (m + 4) = (2 : ℝ) • S (z (m + 3)) - S (z (m + 2)) +
              (z (m + 4) - (2 : ℝ) • S (z (m + 3)) + S (z (m + 2))) := by abel
        _ = (2 : ℝ) • S (z (m + 3)) - S (z (m + 2)) + r (m + 3) := by rw [hstep]
    have hsum1 : ∑ i ∈ Finset.Icc 1 (m + 2),
        twoVarChebyshevU (m + 2 - i) ((2 : ℝ) • S) S (r i) =
        (∑ i ∈ Finset.Icc 1 (m + 1),
          twoVarChebyshevU (m + 2 - i) ((2 : ℝ) • S) S (r i)) + r (m + 2) := by
      rw [show m + 2 = (m + 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
      simp
    have hsum2 : ∑ i ∈ Finset.Icc 1 (m + 3),
        twoVarChebyshevU (m + 3 - i) ((2 : ℝ) • S) S (r i) =
        (∑ i ∈ Finset.Icc 1 (m + 1),
          twoVarChebyshevU (m + 3 - i) ((2 : ℝ) • S) S (r i)) +
          (2 : ℝ) • S (r (m + 2)) + r (m + 3) := by
      rw [show m + 3 = (m + 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
        show m + 2 = (m + 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
      simp
    have hsum_rec :
        (2 : ℝ) • S (∑ i ∈ Finset.Icc 1 (m + 1),
          twoVarChebyshevU (m + 2 - i) ((2 : ℝ) • S) S (r i)) -
        S (∑ i ∈ Finset.Icc 1 (m + 1),
          twoVarChebyshevU (m + 1 - i) ((2 : ℝ) • S) S (r i)) =
        ∑ i ∈ Finset.Icc 1 (m + 1),
          twoVarChebyshevU (m + 3 - i) ((2 : ℝ) • S) S (r i) := by
      rw [map_sum, Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ m + 1 := (Finset.mem_Icc.mp hi).2
      have hsub1 : m + 2 - i = (m + 1 - i) + 1 := by omega
      have hsub2 : m + 3 - i = (m + 1 - i) + 2 := by omega
      rw [hsub1, hsub2, twoVarChebyshevU_add_two]
      rfl
    have hz0_rec :
        (2 : ℝ) • S ((S * twoVarChebyshevU (m + 1) ((2 : ℝ) • S) S) (z 0)) -
        S ((S * twoVarChebyshevU m ((2 : ℝ) • S) S) (z 0)) =
        (S * twoVarChebyshevU (m + 2) ((2 : ℝ) • S) S) (z 0) := by
      rw [twoVarChebyshevU_add_two, mul_sub]
      simp only [sub_apply, mul_apply_eq_comp, smul_apply, map_smul]
    have hz1_rec :
        (2 : ℝ) • S (twoVarChebyshevU (m + 2) ((2 : ℝ) • S) S (z 1)) -
        S (twoVarChebyshevU (m + 1) ((2 : ℝ) • S) S (z 1)) =
        twoVarChebyshevU (m + 3) ((2 : ℝ) • S) S (z 1) := by
      rw [show m + 3 = (m + 1) + 2 by omega, twoVarChebyshevU_add_two]
      rfl
    have hidx1 : m + 2 + 1 + 1 = m + 4 := by omega
    have hidx2 : m + 2 + 1 = m + 3 := by omega
    have hidx3 : m + 2 + 1 - 1 = m + 2 := by omega
    rw [hidx1, hidx2, hidx3, hz_next, ih_k1, ih_k, hsum1, hsum2]
    simp only [map_add, map_sub, smul_add, smul_sub]
    rw [← hz1_rec, ← hz0_rec, ← hsum_rec]
    abel

/-- Propagator solution representation $z_{k+1} = R_k z_1 - R_{k-1} B^2 z_0 +
\sum_{i=1}^k R_{k-i} r_i$ for all $k \in \mathbb{N}$ (including $k = 0$ via $R_{-1} = 0$) whenever
$B^2 = S$. -/
theorem threeLayerRecurrence_chebyshevPropOp_of_sq {B S : H →L[ℝ] H} (hB2 : B ^ 2 = S)
    {z r : ℕ → H} (k : ℕ)
    (hrec : ∀ i ∈ Finset.Icc 1 k, z (i + 1) - (2 : ℝ) • S (z i) + S (z (i - 1)) = r i) :
    z (k + 1) =
      chebyshevPropOp B (k : ℤ) (z 1) -
        (chebyshevPropOp B ((k : ℤ) - 1) * S) (z 0) +
        ∑ i ∈ Finset.Icc 1 k, chebyshevPropOp B ((k : ℤ) - (i : ℤ)) (r i) := by
  cases k with
  | zero => simp
  | succ m =>
    have h38 := threeLayerRecurrence_twoVarChebyshevU (Nat.succ_le_succ (Nat.zero_le m)) hrec
    rw [h38, ← hB2]
    congr 1
    · congr 1
      · rw [twoVarChebyshevU_two_smul_sq_eq_chebyshevPropOp]
      · have hm : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
        rw [Nat.succ_sub_one, hm, twoVarChebyshevU_two_smul_sq_eq_chebyshevPropOp, sq,
          ((commute_self_chebyshevPropOp B m).mul_left (commute_self_chebyshevPropOp B m)).eq]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ m + 1 := (Finset.mem_Icc.mp hi).2
      have hcast : ((m + 1 : ℕ) : ℤ) - (i : ℤ) = ((m + 1 - i : ℕ) : ℤ) := by omega
      rw [hcast, twoVarChebyshevU_two_smul_sq_eq_chebyshevPropOp]

/-- Explicit $U_k(B)$ representation $z_{k+1} = B^k U_k(B) z_1 - B^{k+1} U_{k-1}(B) z_0 +
\sum_{i=1}^k B^{k-i} U_{k-i}(B) r_i$ for all $k \in \mathbb{N}$ whenever $B^2 = S$. -/
theorem threeLayerRecurrence_chebyshevOpU_of_sq {B S : H →L[ℝ] H} (hB2 : B ^ 2 = S)
    {z r : ℕ → H} (k : ℕ)
    (hrec : ∀ i ∈ Finset.Icc 1 k, z (i + 1) - (2 : ℝ) • S (z i) + S (z (i - 1)) = r i) :
    z (k + 1) =
      (B ^ k * chebyshevOpU B (k : ℤ)) (z 1) -
        (B ^ (k + 1) * chebyshevOpU B ((k : ℤ) - 1)) (z 0) +
        ∑ i ∈ Finset.Icc 1 k, (B ^ (k - i) * chebyshevOpU B ((k : ℤ) - (i : ℤ))) (r i) := by
  rw [threeLayerRecurrence_chebyshevPropOp_of_sq hB2 k hrec, chebyshevPropOp_natCast]
  congr 1
  · congr 1
    cases k with
    | zero => simp
    | succ m =>
      have hm : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      rw [hm, chebyshevPropOp_natCast, ← hB2, mul_assoc,
        ((commute_self_chebyshevOpU B m).pow_left 2).symm.eq, ← mul_assoc, ← pow_add]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ k := (Finset.mem_Icc.mp hi).2
    have hcast : (k : ℤ) - (i : ℤ) = ((k - i : ℕ) : ℤ) := by omega
    rw [hcast, chebyshevPropOp_natCast]

/-- Difference-quotient form $z_{k+1} = \tau R_k (\Delta z_0 / \tau) +
B^k (U_k(B) - B U_{k-1}(B)) z_0 + \sum_{i=1}^k R_{k-i} r_i$ for $\tau \ne 0$ and $B^2 = S$. -/
theorem threeLayerRecurrence_diff_form_of_sq {B S : H →L[ℝ] H} (hB2 : B ^ 2 = S)
    {z r : ℕ → H} {τ : ℝ} (hτ : τ ≠ 0) (k : ℕ)
    (hrec : ∀ i ∈ Finset.Icc 1 k, z (i + 1) - (2 : ℝ) • S (z i) + S (z (i - 1)) = r i) :
    z (k + 1) =
      τ • chebyshevPropOp B (k : ℤ) (τ⁻¹ • (z 1 - z 0)) +
        (B ^ k * (chebyshevOpU B (k : ℤ) - B * chebyshevOpU B ((k : ℤ) - 1))) (z 0) +
        ∑ i ∈ Finset.Icc 1 k, chebyshevPropOp B ((k : ℤ) - (i : ℤ)) (r i) := by
  have hbase := threeLayerRecurrence_chebyshevOpU_of_sq hB2 k hrec
  have hsum_eq : ∑ i ∈ Finset.Icc 1 k, (B ^ (k - i) * chebyshevOpU B ((k : ℤ) - (i : ℤ))) (r i) =
      ∑ i ∈ Finset.Icc 1 k, chebyshevPropOp B ((k : ℤ) - (i : ℤ)) (r i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ k := (Finset.mem_Icc.mp hi).2
    have hcast : (k : ℤ) - (i : ℤ) = ((k - i : ℕ) : ℤ) := by omega
    rw [hcast, chebyshevPropOp_natCast]
  rw [hbase, hsum_eq, map_smul, smul_smul, mul_inv_cancel₀ hτ, one_smul,
    chebyshevPropOp_natCast, map_sub, mul_sub, sub_apply, ← mul_assoc, ← pow_succ]
  abel

/-- First-difference propagator representation $z_{k+1} - z_k = (R_k - R_{k-1}) z_1 -
(R_{k-1} - R_{k-2}) B^2 z_0 + \Phi_k$ for $k \ge 1$ and $B^2 = S$. -/
theorem threeLayerRecurrence_first_diff_of_sq {B S : H →L[ℝ] H} (hB2 : B ^ 2 = S)
    {z r : ℕ → H} {k : ℕ} (hk : 1 ≤ k)
    (hrec : ∀ i ∈ Finset.Icc 1 k, z (i + 1) - (2 : ℝ) • S (z i) + S (z (i - 1)) = r i) :
    z (k + 1) - z k =
      (chebyshevPropOp B (k : ℤ) - chebyshevPropOp B ((k : ℤ) - 1)) (z 1) -
        ((chebyshevPropOp B ((k : ℤ) - 1) - chebyshevPropOp B ((k : ℤ) - 2)) * B ^ 2) (z 0) +
        ((∑ i ∈ Finset.Icc 1 k, chebyshevPropOp B ((k : ℤ) - (i : ℤ)) (r i)) -
          ∑ i ∈ Finset.Icc 1 (k - 1), chebyshevPropOp B ((k : ℤ) - 1 - (i : ℤ)) (r i)) := by
  have hk1 : z (k + 1) =
      chebyshevPropOp B (k : ℤ) (z 1) -
        (chebyshevPropOp B ((k : ℤ) - 1) * S) (z 0) +
        ∑ i ∈ Finset.Icc 1 k, chebyshevPropOp B ((k : ℤ) - (i : ℤ)) (r i) :=
    threeLayerRecurrence_chebyshevPropOp_of_sq hB2 k hrec
  have hk0 : z k =
      chebyshevPropOp B ((k - 1 : ℕ) : ℤ) (z 1) -
        (chebyshevPropOp B (((k - 1 : ℕ) : ℤ) - 1) * S) (z 0) +
        ∑ i ∈ Finset.Icc 1 (k - 1),
          chebyshevPropOp B (((k - 1 : ℕ) : ℤ) - (i : ℤ)) (r i) := by
    have hidx : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    rw [← hidx]
    exact threeLayerRecurrence_chebyshevPropOp_of_sq hB2 (k - 1) fun i hi ↦
      hrec i (Finset.Icc_subset_Icc_right (Nat.sub_le k 1) hi)
  have hc1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hc2 : (k : ℤ) - 1 - 1 = (k : ℤ) - 2 := by omega
  rw [hk1, hk0, hc1, hc2, ← hB2, sub_mul]
  simp only [sub_apply]
  abel

/-- Divided first-difference representation $\Delta z_k / \tau = (R_k - R_{k-1})(\Delta z_0 / \tau)
+ \tau^{-1} [R_k + B^2 R_{k-2} - (I + B^2) R_{k-1}] z_0 + \tau^{-1} \Phi_k$ for $k \ge 1$ and
$\tau \ne 0$. -/
theorem threeLayerRecurrence_div_first_diff_of_sq {B S : H →L[ℝ] H} (hB2 : B ^ 2 = S)
    {z r : ℕ → H} {τ : ℝ} (_hτ : τ ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hrec : ∀ i ∈ Finset.Icc 1 k, z (i + 1) - (2 : ℝ) • S (z i) + S (z (i - 1)) = r i) :
    τ⁻¹ • (z (k + 1) - z k) =
      (chebyshevPropOp B (k : ℤ) - chebyshevPropOp B ((k : ℤ) - 1)) (τ⁻¹ • (z 1 - z 0)) +
        τ⁻¹ • (chebyshevPropOp B (k : ℤ) + B ^ 2 * chebyshevPropOp B ((k : ℤ) - 2) -
          ((1 : H →L[ℝ] H) + B ^ 2) * chebyshevPropOp B ((k : ℤ) - 1)) (z 0) +
        τ⁻¹ • ((∑ i ∈ Finset.Icc 1 k, chebyshevPropOp B ((k : ℤ) - (i : ℤ)) (r i)) -
          ∑ i ∈ Finset.Icc 1 (k - 1), chebyshevPropOp B ((k : ℤ) - 1 - (i : ℤ)) (r i)) := by
  have hc1 : Commute (B ^ 2) (chebyshevPropOp B ((k : ℤ) - 1)) :=
    (commute_self_chebyshevPropOp B ((k : ℤ) - 1)).pow_left 2
  have hc2 : Commute (B ^ 2) (chebyshevPropOp B ((k : ℤ) - 2)) :=
    (commute_self_chebyshevPropOp B ((k : ℤ) - 2)).pow_left 2
  have hz0 :
      ((chebyshevPropOp B ((k : ℤ) - 1) - chebyshevPropOp B ((k : ℤ) - 2)) * B ^ 2) (z 0) =
        (chebyshevPropOp B (k : ℤ) - chebyshevPropOp B ((k : ℤ) - 1)) (z 0) -
          (chebyshevPropOp B (k : ℤ) + B ^ 2 * chebyshevPropOp B ((k : ℤ) - 2) -
            ((1 : H →L[ℝ] H) + B ^ 2) * chebyshevPropOp B ((k : ℤ) - 1)) (z 0) := by
    rw [sub_mul, hc1.symm.eq, hc2.symm.eq, add_mul, one_mul]
    simp only [sub_apply, add_apply]
    abel
  rw [threeLayerRecurrence_first_diff_of_sq hB2 hk hrec, map_smul, smul_add, smul_sub,
    map_sub, smul_sub]
  congr 1
  rw [hz0, smul_sub, smul_sub]
  abel

/-- Exact second-difference identity $R_k + B^2 R_{k-2} - (I + B^2) R_{k-1} =
-B^{k-1}(I - B^2) U_{k-1}(B)$ for all $k \ge 1$ (using $R_{-1} = 0$ at $k = 1$). -/
theorem chebyshevPropOp_second_diff_eq (B : H →L[ℝ] H) {k : ℕ} (hk : 1 ≤ k) :
    chebyshevPropOp B (k : ℤ) + B ^ 2 * chebyshevPropOp B ((k : ℤ) - 2) -
        (1 + B ^ 2) * chebyshevPropOp B ((k : ℤ) - 1) =
      -(B ^ (k - 1) * (1 - B ^ 2) * chebyshevOpU B ((k : ℤ) - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero =>
    simp [two_smul]
  | succ n =>
    have hc2 : (((n + 1 + 1 : ℕ) : ℤ) - 2) = (n : ℤ) := by omega
    have hc1 : (((n + 1 + 1 : ℕ) : ℤ) - 1) = ((n + 1 : ℕ) : ℤ) := by omega
    have hsub : n + 1 + 1 - 1 = n + 1 := by omega
    rw [hc2, hc1, hsub, chebyshevPropOp_natCast, chebyshevPropOp_natCast, chebyshevPropOp_natCast]
    have hrec : chebyshevOpU B ((n + 1 + 1 : ℕ) : ℤ) =
        (2 : ℝ) • B * chebyshevOpU B ((n + 1 : ℕ) : ℤ) - chebyshevOpU B (n : ℤ) := by
      have hcast2 : ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 := by omega
      have hcast1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      rw [hcast2, hcast1, chebyshevOpU_add_two]
    have hpow1 : B ^ (n + 1 + 1) = B ^ (n + 1) * B := pow_succ B (n + 1)
    have hpow2 : B ^ 2 * (B ^ n * chebyshevOpU B (n : ℤ)) =
        B ^ (n + 1) * (B * chebyshevOpU B (n : ℤ)) := by
      rw [← mul_assoc, ← pow_add, Nat.add_comm 2 n, pow_succ B (n + 1), mul_assoc]
    have hcomm_one_add : (1 + B ^ 2) * (B ^ (n + 1) * chebyshevOpU B ((n + 1 : ℕ) : ℤ)) =
        B ^ (n + 1) * ((1 + B ^ 2) * chebyshevOpU B ((n + 1 : ℕ) : ℤ)) := by
      have hc : Commute (1 + B ^ 2) (B ^ (n + 1)) :=
        (Commute.one_left _).add_left ((Commute.refl B).pow_left 2 |>.pow_right (n + 1))
      rw [← mul_assoc, hc.eq, mul_assoc]
    have hrhs : -(B ^ (n + 1) * (1 - B ^ 2) * chebyshevOpU B ((n + 1 : ℕ) : ℤ)) =
        B ^ (n + 1) * -((1 - B ^ 2) * chebyshevOpU B ((n + 1 : ℕ) : ℤ)) := by
      rw [mul_assoc (B ^ (n + 1)), mul_neg]
    rw [hrec, hpow1, hpow2, hcomm_one_add, mul_assoc (B ^ (n + 1)), ← mul_add, ← mul_sub, hrhs]
    congr 1
    rw [mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc B B, ← sq, add_mul, one_mul,
      sub_mul, two_smul]
    abel

/-- Propagator regrouping identity $2 R_n - R_{n-1} = B^{n-1} U_{n+1}(B)$ for $n \ge 1$. -/
theorem two_smul_chebyshevPropOp_sub_eq (B : H →L[ℝ] H) {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) • chebyshevPropOp B (n : ℤ) - chebyshevPropOp B ((n : ℤ) - 1) =
      B ^ (n - 1) * chebyshevOpU B ((n + 1 : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
  have hcast2 : ((m + 1 + 1 : ℕ) : ℤ) = (m : ℤ) + 2 := by omega
  have hcast1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
  rw [hm, Nat.add_sub_cancel, chebyshevPropOp_natCast, chebyshevPropOp_natCast, hcast2,
    chebyshevOpU_add_two, ← hcast1, mul_sub, pow_succ B m, mul_assoc (B ^ m), smul_mul_assoc,
    ← mul_smul_comm]

/-- Sum telescoping identity $\sum_{i=1}^k R_{k-i} r_i - \sum_{i=1}^{k-1} R_{k-1-i} r_i =
\sum_{i=1}^k (R_{k-i} - R_{k-1-i}) r_i$ for $k \ge 1$ using $R_{-1} = 0$. -/
theorem chebyshevPropOp_inhomogeneous_diff_eq (B : H →L[ℝ] H) (r : ℕ → H) {k : ℕ}
    (hk : 1 ≤ k) :
    (∑ i ∈ Finset.Icc 1 k, chebyshevPropOp B ((k : ℤ) - (i : ℤ)) (r i)) -
        ∑ i ∈ Finset.Icc 1 (k - 1), chebyshevPropOp B ((k : ℤ) - 1 - (i : ℤ)) (r i) =
      ∑ i ∈ Finset.Icc 1 k,
        (chebyshevPropOp B ((k : ℤ) - (i : ℤ)) -
          chebyshevPropOp B ((k : ℤ) - 1 - (i : ℤ))) (r i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  have hneg : ((m + 1 : ℕ) : ℤ) - 1 - ((m + 1 : ℕ) : ℤ) = -1 := by omega
  simp only [hneg, chebyshevPropOp_neg_one, sub_zero, sub_apply, Finset.sum_sub_distrib]
  abel

end OperatorRecurrence

/-! ### 3. Scalar Chebyshev Polynomial Identities and Inequalities -/

/-- Closed-interval bound $|U_k(x) \sqrt{1 - x^2}| \le 1$ for $k \in \mathbb{Z}$ and
$x \in [-1, 1]$. -/
theorem abs_chebyshevU_mul_sqrt_one_sub_sq_le_one (k : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.U ℝ k).eval x * Real.sqrt (1 - x ^ 2)| ≤ 1 := by
  set θ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have hsqrt : Real.sqrt (1 - x ^ 2) = Real.sin θ := by
    rw [← hcos]
    exact Polynomial.Chebyshev.sqrt_one_sub_cos_sq_eq (Real.arccos_nonneg x) (Real.arccos_le_pi x)
  rw [hsqrt, ← hcos, Polynomial.Chebyshev.U_real_cos]
  exact Real.abs_sin_le_one _

/-- Scalar Chebyshev bound $|U_k(x)| \le 1 / \sqrt{1 - x^2}$ for $k \in \mathbb{Z}$ and
$x \in (-1, 1)$. -/
theorem abs_chebyshevU_le_one_div_sqrt_one_sub_sq (k : ℤ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.U ℝ k).eval x| ≤ 1 / Real.sqrt (1 - x ^ 2) := by
  have hx_sq : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by linarith)
  rw [le_div_iff₀ hsqrt_pos, ← abs_of_pos hsqrt_pos, ← abs_mul]
  exact abs_chebyshevU_mul_sqrt_one_sub_sq_le_one k ⟨hx.1.le, hx.2.le⟩

/-- Difference bound $|U_k(x) - U_{k-1}(x)| \le \sqrt{2 / (1 + x)}$ for $k \in \mathbb{N}$ and
$x \in (-1, 1)$. -/
theorem abs_chebyshevU_sub_le_sqrt_two_div (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x -
        (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval x| ≤
      Real.sqrt (2 / (1 + x)) := by
  set θ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1.le hx.2.le
  have hsqrt_pos : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr (by linarith [hx.1])
  have hV : (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x -
      (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval x =
      (Polynomial.Chebyshev.V ℝ k).eval x := by
    rw [Polynomial.Chebyshev.V_def, Polynomial.eval_sub]
  have hmul : Real.sqrt (1 + x) * (Polynomial.Chebyshev.V ℝ k).eval x =
      Real.sqrt 2 * Real.cos (((k : ℝ) + 1 / 2) * θ) := by
    rw [← hcos,
      Polynomial.Chebyshev.sqrt_one_add_cos_eq (Real.arccos_nonneg x) (Real.arccos_le_pi x),
      mul_assoc, Polynomial.Chebyshev.V_real_cos]
  rw [hV, Real.sqrt_div zero_le_two, le_div_iff₀ hsqrt_pos, mul_comm,
    ← abs_of_pos hsqrt_pos, ← abs_mul, hmul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)

/-- Exact trigonometric identity $U_k(\cos \theta) - \cos \theta\,U_{k-1}(\cos \theta) =
\cos(k \theta)$. -/
theorem chebyshevU_eval_cos_sub_mul_eq_cos (k : ℤ) (θ : ℝ) :
    (Polynomial.Chebyshev.U ℝ k).eval (Real.cos θ) -
        Real.cos θ * (Polynomial.Chebyshev.U ℝ (k - 1)).eval (Real.cos θ) =
      Real.cos ((k : ℝ) * θ) := by
  have hT := congrArg (Polynomial.eval (Real.cos θ))
    (Polynomial.Chebyshev.T_eq_U_sub_X_mul_U ℝ k)
  simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.Chebyshev.T_real_cos] using hT.symm

/-- Exact identity $|U_k(x) - x U_{k-1}(x)| = |\cos(k \arccos x)|$ for $x \in [-1, 1]$. -/
theorem abs_chebyshevU_sub_mul_eq_abs_cos_arccos (k : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.U ℝ k).eval x -
        x * (Polynomial.Chebyshev.U ℝ (k - 1)).eval x| =
      |Real.cos ((k : ℝ) * Real.arccos x)| := by
  conv_lhs => rw [← Real.cos_arccos hx.1 hx.2]
  rw [chebyshevU_eval_cos_sub_mul_eq_cos]

/-- Uniform bound $|U_k(x) - x U_{k-1}(x)| \le 1$ for $k \in \mathbb{Z}$ and $x \in [-1, 1]$. -/
theorem abs_chebyshevU_sub_mul_le_one (k : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.U ℝ k).eval x -
        x * (Polynomial.Chebyshev.U ℝ (k - 1)).eval x| ≤ 1 := by
  rw [abs_chebyshevU_sub_mul_eq_abs_cos_arccos k hx]
  exact Real.abs_cos_le_one _

/-- Concrete counterexample at $k = 1$ and $\theta = \pi / 4$ ($x = \cos(\pi / 4) \in (-1, 1)$)
refuting the intermediate inequality $|U_k(x) - x U_{k-1}(x)| \le |\cos((k + 1)\theta)|$: here
$|\cos((1 + 1) \cdot \pi / 4)| = 0 < \sqrt{2} / 2 = |U_1(x) - x U_0(x)|$. -/
theorem not_chebyshevU_sub_mul_le_abs_cos_succ :
    Real.cos (Real.pi / 4) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      Real.arccos (Real.cos (Real.pi / 4)) = Real.pi / 4 ∧
      |Real.cos (((1 : ℝ) + 1) * (Real.pi / 4))| <
        |(Polynomial.Chebyshev.U ℝ 1).eval (Real.cos (Real.pi / 4)) -
          Real.cos (Real.pi / 4) *
            (Polynomial.Chebyshev.U ℝ 0).eval (Real.cos (Real.pi / 4))| := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2_lt_two : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.cos_pi_div_four]
    constructor <;> linarith
  · exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  · have hangle : ((1 : ℝ) + 1) * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [hangle, Real.cos_pi_div_two, abs_zero]
    simp only [Polynomial.Chebyshev.U_one, Polynomial.Chebyshev.U_zero, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one, mul_one, Real.cos_pi_div_four]
    have hval : 2 * (Real.sqrt 2 / 2) - Real.sqrt 2 / 2 = Real.sqrt 2 / 2 := by ring
    rw [hval, abs_of_pos (by positivity)]
    positivity

/-- Exact trigonometric identity $\cos \theta\,U_k(\cos \theta) - U_{k-1}(\cos \theta) =
\cos((k + 1)\theta)$. -/
theorem mul_chebyshevU_eval_cos_sub_eq_cos_succ (k : ℤ) (θ : ℝ) :
    Real.cos θ * (Polynomial.Chebyshev.U ℝ k).eval (Real.cos θ) -
        (Polynomial.Chebyshev.U ℝ (k - 1)).eval (Real.cos θ) =
      Real.cos (((k : ℝ) + 1) * θ) := by
  have hT := congrArg (Polynomial.eval (Real.cos θ))
    (Polynomial.Chebyshev.T_eq_X_mul_U_sub_U ℝ (k - 1))
  have h1 : k - 1 + 2 = k + 1 := by omega
  have h2 : k - 1 + 1 = k := by omega
  rw [h1, h2] at hT
  simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.Chebyshev.T_real_cos] using hT.symm

/-- Exact identity $|x U_k(x) - U_{k-1}(x)| = |\cos((k + 1)\arccos x)|$ for $x \in [-1, 1]$. -/
theorem abs_mul_chebyshevU_sub_eq_abs_cos_succ_arccos (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |x * (Polynomial.Chebyshev.U ℝ k).eval x -
        (Polynomial.Chebyshev.U ℝ (k - 1)).eval x| =
      |Real.cos (((k : ℝ) + 1) * Real.arccos x)| := by
  conv_lhs => rw [← Real.cos_arccos hx.1 hx.2]
  rw [mul_chebyshevU_eval_cos_sub_eq_cos_succ]

/-- Uniform bound $|x U_k(x) - U_{k-1}(x)| \le 1$ for $k \in \mathbb{Z}$ and $x \in [-1, 1]$. -/
theorem abs_mul_chebyshevU_sub_le_one (k : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |x * (Polynomial.Chebyshev.U ℝ k).eval x -
        (Polynomial.Chebyshev.U ℝ (k - 1)).eval x| ≤ 1 := by
  rw [abs_mul_chebyshevU_sub_eq_abs_cos_succ_arccos k hx]
  exact Real.abs_cos_le_one _

/-! ### 4. Operator Norm Estimates on Hilbert Spaces -/

section HilbertNormBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For $0 \le S$ and $B = S^{1/2}$, the two-variable Chebyshev polynomial satisfies
$\widetilde{U}_k(2S, S) = R_k$. -/
theorem twoVarChebyshevU_eq_chebyshevPropOp_cfcSqrt {S : H →L[ℝ] H} (hS : 0 ≤ S) (k : ℕ) :
    twoVarChebyshevU k ((2 : ℝ) • S) S = chebyshevPropOp (CFC.sqrt S) (k : ℤ) := by
  conv_lhs => rw [← CFC.sq_sqrt S hS]
  rw [twoVarChebyshevU_two_smul_sq_eq_chebyshevPropOp]

/-- Propagator solution representation for $0 \le S$ and $B = S^{1/2}$. -/
theorem threeLayerRecurrence_chebyshevPropOp {S : H →L[ℝ] H} (hS : 0 ≤ S) {z r : ℕ → H} (k : ℕ)
    (hrec : ∀ i ∈ Finset.Icc 1 k, z (i + 1) - (2 : ℝ) • S (z i) + S (z (i - 1)) = r i) :
    z (k + 1) =
      chebyshevPropOp (CFC.sqrt S) (k : ℤ) (z 1) -
        (chebyshevPropOp (CFC.sqrt S) ((k : ℤ) - 1) * S) (z 0) +
        ∑ i ∈ Finset.Icc 1 k, chebyshevPropOp (CFC.sqrt S) ((k : ℤ) - (i : ℤ)) (r i) :=
  threeLayerRecurrence_chebyshevPropOp_of_sq (CFC.sq_sqrt S hS) k hrec

/-- Explicit $U_k(S^{1/2})$ representation for $0 \le S$. -/
theorem threeLayerRecurrence_chebyshevOpU {S : H →L[ℝ] H} (hS : 0 ≤ S) {z r : ℕ → H} (k : ℕ)
    (hrec : ∀ i ∈ Finset.Icc 1 k, z (i + 1) - (2 : ℝ) • S (z i) + S (z (i - 1)) = r i) :
    z (k + 1) =
      ((CFC.sqrt S) ^ k * chebyshevOpU (CFC.sqrt S) (k : ℤ)) (z 1) -
        ((CFC.sqrt S) ^ (k + 1) * chebyshevOpU (CFC.sqrt S) ((k : ℤ) - 1)) (z 0) +
        ∑ i ∈ Finset.Icc 1 k,
          ((CFC.sqrt S) ^ (k - i) * chebyshevOpU (CFC.sqrt S) ((k : ℤ) - (i : ℤ))) (r i) :=
  threeLayerRecurrence_chebyshevOpU_of_sq (CFC.sq_sqrt S hS) k hrec

/-- Difference-quotient representation for $0 \le S$, $B = S^{1/2}$, and $\tau \ne 0$. -/
theorem threeLayerRecurrence_diff_form {S : H →L[ℝ] H} (hS : 0 ≤ S) {z r : ℕ → H} {τ : ℝ}
    (hτ : τ ≠ 0) (k : ℕ)
    (hrec : ∀ i ∈ Finset.Icc 1 k, z (i + 1) - (2 : ℝ) • S (z i) + S (z (i - 1)) = r i) :
    z (k + 1) =
      τ • chebyshevPropOp (CFC.sqrt S) (k : ℤ) (τ⁻¹ • (z 1 - z 0)) +
        ((CFC.sqrt S) ^ k *
          (chebyshevOpU (CFC.sqrt S) (k : ℤ) -
            CFC.sqrt S * chebyshevOpU (CFC.sqrt S) ((k : ℤ) - 1))) (z 0) +
        ∑ i ∈ Finset.Icc 1 k, chebyshevPropOp (CFC.sqrt S) ((k : ℤ) - (i : ℤ)) (r i) :=
  threeLayerRecurrence_diff_form_of_sq (CFC.sq_sqrt S hS) hτ k hrec

/-- First-difference representation for $0 \le S$, $B = S^{1/2}$, and $k \ge 1$. -/
theorem threeLayerRecurrence_first_diff {S : H →L[ℝ] H} (hS : 0 ≤ S) {z r : ℕ → H} {k : ℕ}
    (hk : 1 ≤ k)
    (hrec : ∀ i ∈ Finset.Icc 1 k, z (i + 1) - (2 : ℝ) • S (z i) + S (z (i - 1)) = r i) :
    z (k + 1) - z k =
      (chebyshevPropOp (CFC.sqrt S) (k : ℤ) -
          chebyshevPropOp (CFC.sqrt S) ((k : ℤ) - 1)) (z 1) -
        ((chebyshevPropOp (CFC.sqrt S) ((k : ℤ) - 1) -
            chebyshevPropOp (CFC.sqrt S) ((k : ℤ) - 2)) * (CFC.sqrt S) ^ 2) (z 0) +
        ((∑ i ∈ Finset.Icc 1 k, chebyshevPropOp (CFC.sqrt S) ((k : ℤ) - (i : ℤ)) (r i)) -
          ∑ i ∈ Finset.Icc 1 (k - 1),
            chebyshevPropOp (CFC.sqrt S) ((k : ℤ) - 1 - (i : ℤ)) (r i)) :=
  threeLayerRecurrence_first_diff_of_sq (CFC.sq_sqrt S hS) hk hrec

/-- Divided first-difference representation for $0 \le S$, $B = S^{1/2}$, $k \ge 1$, and
$\tau \ne 0$. -/
theorem threeLayerRecurrence_div_first_diff {S : H →L[ℝ] H} (hS : 0 ≤ S) {z r : ℕ → H} {τ : ℝ}
    (hτ : τ ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hrec : ∀ i ∈ Finset.Icc 1 k, z (i + 1) - (2 : ℝ) • S (z i) + S (z (i - 1)) = r i) :
    τ⁻¹ • (z (k + 1) - z k) =
      (chebyshevPropOp (CFC.sqrt S) (k : ℤ) -
          chebyshevPropOp (CFC.sqrt S) ((k : ℤ) - 1)) (τ⁻¹ • (z 1 - z 0)) +
        τ⁻¹ • (chebyshevPropOp (CFC.sqrt S) (k : ℤ) +
          (CFC.sqrt S) ^ 2 * chebyshevPropOp (CFC.sqrt S) ((k : ℤ) - 2) -
          ((1 : H →L[ℝ] H) + (CFC.sqrt S) ^ 2) * chebyshevPropOp (CFC.sqrt S) ((k : ℤ) - 1))
          (z 0) +
        τ⁻¹ • ((∑ i ∈ Finset.Icc 1 k, chebyshevPropOp (CFC.sqrt S) ((k : ℤ) - (i : ℤ)) (r i)) -
          ∑ i ∈ Finset.Icc 1 (k - 1),
            chebyshevPropOp (CFC.sqrt S) ((k : ℤ) - 1 - (i : ℤ)) (r i)) :=
  threeLayerRecurrence_div_first_diff_of_sq (CFC.sq_sqrt S hS) hτ hk hrec

private lemma isSelfAdjoint_of_nonneg_op {B : H →L[ℝ] H} (hB0 : 0 ≤ B) : IsSelfAdjoint B :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hB0).isSelfAdjoint

private lemma spectrum_subset_Icc_of_bounds {B : H →L[ℝ] H} {b : ℝ} (hB0 : 0 ≤ B)
    (hBb : B ≤ b • (1 : H →L[ℝ] H)) : spectrum ℝ B ⊆ Set.Icc 0 b := by
  have hsa : IsSelfAdjoint B := isSelfAdjoint_of_nonneg_op hB0
  refine (ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc hsa 0 b).mp ?_
  simpa using And.intro hB0 hBb

private lemma spectrum_subset_Icc_zero_one {B : H →L[ℝ] H} (hB0 : 0 ≤ B)
    (hB1 : B ≤ (1 : H →L[ℝ] H)) : spectrum ℝ B ⊆ Set.Icc 0 1 :=
  spectrum_subset_Icc_of_bounds hB0 (by simpa using hB1)

private lemma norm_pow_le_one_of_bounds {B : H →L[ℝ] H} (hB0 : 0 ≤ B)
    (hB1 : B ≤ (1 : H →L[ℝ] H)) (m : ℕ) : ‖B ^ m‖ ≤ 1 := by
  have hsa : IsSelfAdjoint B := isSelfAdjoint_of_nonneg_op hB0
  rw [← cfc_pow_id (R := ℝ) B m hsa]
  refine norm_cfc_le zero_le_one fun x hx ↦ ?_
  have hx01 := spectrum_subset_Icc_zero_one hB0 hB1 hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx01.1 m)]
  exact pow_le_one₀ hx01.1 hx01.2

private lemma cfcSqrt_one_sub_sq_eq_cfc {B : H →L[ℝ] H} (hB0 : 0 ≤ B)
    (hB1 : B ≤ (1 : H →L[ℝ] H)) :
    CFC.sqrt (1 - B ^ 2) = cfc (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) B := by
  have hsa : IsSelfAdjoint B := isSelfAdjoint_of_nonneg_op hB0
  have hcont : Continuous (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) := by fun_prop
  have h1sub : (1 : H →L[ℝ] H) - B ^ 2 = cfc (fun x : ℝ ↦ 1 - x ^ 2) B := by
    rw [cfc_sub (a := B) (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ x ^ 2)
      continuousOn_const (continuous_pow 2).continuousOn,
      cfc_const (1 : ℝ) B, map_one, cfc_pow_id (R := ℝ) B 2 hsa]
  have h1sub_nn : 0 ≤ (1 : H →L[ℝ] H) - B ^ 2 := by
    rw [h1sub]
    refine cfc_nonneg fun x hx ↦ ?_
    have hx01 := spectrum_subset_Icc_zero_one hB0 hB1 hx
    nlinarith [hx01.1, hx01.2]
  symm
  refine (ContinuousLinearMap.eq_cfcSqrt_iff h1sub_nn).mpr ⟨?_, ?_⟩
  · exact cfc_nonneg fun x _ ↦ Real.sqrt_nonneg _
  · change cfc (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) B *
        cfc (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) B = 1 - B ^ 2
    rw [← cfc_mul _ _ B hcont.continuousOn hcont.continuousOn, h1sub]
    refine cfc_congr fun x hx ↦ ?_
    have hx01 := spectrum_subset_Icc_zero_one hB0 hB1 hx
    exact Real.mul_self_sqrt (by nlinarith [hx01.1, hx01.2])

/-- Spectral enclosure $\mathrm{Sp}(S^{1/2}) \subseteq [0, (1 + \tau^2 \nu)^{-1/2}]$ and
contraction bound $\|S^{1/2}\| \le 1$ when $0 \le S \le (1 + \tau^2 \nu)^{-1} I$ with
$\tau, \nu > 0$. -/
theorem spectrum_cfcSqrt_subset_Icc_and_norm_le_one {S : H →L[ℝ] H} {τ ν : ℝ}
    (_hS0 : 0 ≤ S) (hτ : 0 < τ) (hν : 0 < ν)
    (hS_ub : S ≤ (1 + τ ^ 2 * ν)⁻¹ • (1 : H →L[ℝ] H)) :
    spectrum ℝ (CFC.sqrt S) ⊆ Set.Icc 0 ((Real.sqrt (1 + τ ^ 2 * ν))⁻¹) ∧
      CFC.sqrt S ≤ (1 : H →L[ℝ] H) ∧ ‖CFC.sqrt S‖ ≤ 1 := by
  have hB0 : 0 ≤ CFC.sqrt S := CFC.sqrt_nonneg S
  have hBb : CFC.sqrt S ≤ (Real.sqrt (1 + τ ^ 2 * ν))⁻¹ • (1 : H →L[ℝ] H) := by
    simpa [Real.sqrt_inv] using ContinuousLinearMap.cfcSqrt_le_sqrt_smul_one hS_ub
  have hgt1 : 1 < 1 + τ ^ 2 * ν := by nlinarith [sq_pos_of_pos hτ]
  have hinv_le : (Real.sqrt (1 + τ ^ 2 * ν))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hgt1.le)
  have hS_le1 : S ≤ (1 : ℝ) • (1 : H →L[ℝ] H) := by
    refine hS_ub.trans ?_
    have hinv_le' : (1 + τ ^ 2 * ν)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgt1.le
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def', ← sub_smul]
    refine ⟨by simp [IsSelfAdjoint], fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply,
      one_apply_eq_self, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_nonneg (sub_nonneg.mpr hinv_le') (sq_nonneg ‖x‖)
  have hB1 : CFC.sqrt S ≤ (1 : H →L[ℝ] H) := by
    simpa using ContinuousLinearMap.cfcSqrt_le_sqrt_smul_one hS_le1
  have hnorm : ‖CFC.sqrt S‖ ≤ 1 := by
    simpa using ContinuousLinearMap.opNorm_cfcSqrt_le hS_le1
  exact ⟨spectrum_subset_Icc_of_bounds hB0 hBb, hB1, hnorm⟩

/-- Operator norm estimate $\|B U_k(B)\| \le (\tau \sqrt{\nu})^{-1}$ for $0 \le B \le
(1 + \tau^2 \nu)^{-1/2} I$ with $\tau, \nu > 0$. -/
theorem norm_mul_chebyshevOpU_le_of_le {B : H →L[ℝ] H} {τ ν : ℝ} (hB0 : 0 ≤ B)
    (hτ : 0 < τ) (hν : 0 < ν)
    (hB_ub : B ≤ (Real.sqrt (1 + τ ^ 2 * ν))⁻¹ • (1 : H →L[ℝ] H)) (k : ℕ) :
    ‖B * chebyshevOpU B (k : ℤ)‖ ≤ (τ * Real.sqrt ν)⁻¹ := by
  have hsa : IsSelfAdjoint B := isSelfAdjoint_of_nonneg_op hB0
  have hpoly : B * chebyshevOpU B (k : ℤ) =
      cfc (Polynomial.X * Polynomial.Chebyshev.U ℝ (k : ℤ)).eval B := by
    rw [cfc_polynomial _ B hsa, map_mul, aeval_X, chebyshevOpU_def]
  rw [hpoly]
  have hpos : 0 < τ * Real.sqrt ν := mul_pos hτ (Real.sqrt_pos.mpr hν)
  refine norm_cfc_le (inv_nonneg.mpr hpos.le) fun x hx ↦ ?_
  have hx_mem := spectrum_subset_Icc_of_bounds hB0 hB_ub hx
  have hx0 : 0 ≤ x := hx_mem.1
  have hxb : x ≤ (Real.sqrt (1 + τ ^ 2 * ν))⁻¹ := hx_mem.2
  have h1pos : 0 < 1 + τ ^ 2 * ν := by positivity
  have hx2_le : x ^ 2 ≤ (1 + τ ^ 2 * ν)⁻¹ := by
    calc
      x ^ 2 ≤ ((Real.sqrt (1 + τ ^ 2 * ν))⁻¹) ^ 2 :=
        pow_le_pow_left₀ hx0 hxb 2
      _ = (1 + τ ^ 2 * ν)⁻¹ := by rw [inv_pow, Real.sq_sqrt h1pos.le]
  have hx2_mul : x ^ 2 * (1 + τ ^ 2 * ν) ≤ 1 :=
    (le_inv_mul_iff₀' h1pos).mp (by simpa using hx2_le)
  have hprod_sq : (x * (τ * Real.sqrt ν)) ^ 2 ≤ 1 - x ^ 2 := by
    have hnu : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν.le
    nlinarith
  have hx2_lt1 : x ^ 2 < 1 := by
    have : 0 < τ ^ 2 * ν := by positivity
    have : (1 + τ ^ 2 * ν)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hprod_le_sqrt : x * (τ * Real.sqrt ν) ≤ Real.sqrt (1 - x ^ 2) := by
    rw [← Real.sqrt_sq (mul_nonneg hx0 hpos.le)]
    exact Real.sqrt_le_sqrt hprod_sq
  have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := by
    have hlt1 : x < 1 := by nlinarith
    exact ⟨by linarith, hlt1⟩
  have hU := abs_chebyshevU_le_one_div_sqrt_one_sub_sq (k : ℤ) hx_Ioo
  rw [Polynomial.eval_mul, Polynomial.eval_X, Real.norm_eq_abs, abs_mul, abs_of_nonneg hx0]
  calc
    x * |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x|
        ≤ x * (1 / Real.sqrt (1 - x ^ 2)) := mul_le_mul_of_nonneg_left hU hx0
    _ = x / Real.sqrt (1 - x ^ 2) := mul_one_div x _
    _ ≤ (τ * Real.sqrt ν)⁻¹ := by
      rw [div_le_iff₀ hsqrt_pos, le_inv_mul_iff₀ hpos]
      linarith [hprod_le_sqrt]

/-- Operator norm estimate $\|S^{1/2} U_k(S^{1/2})\| \le (\tau \sqrt{\nu})^{-1}$ for
$0 \le S \le (1 + \tau^2 \nu)^{-1} I$ with $\tau, \nu > 0$. -/
theorem norm_mul_chebyshevOpU_le {S : H →L[ℝ] H} {τ ν : ℝ} (_hS0 : 0 ≤ S)
    (hτ : 0 < τ) (hν : 0 < ν)
    (hS_ub : S ≤ (1 + τ ^ 2 * ν)⁻¹ • (1 : H →L[ℝ] H)) (k : ℕ) :
    ‖CFC.sqrt S * chebyshevOpU (CFC.sqrt S) (k : ℤ)‖ ≤ (τ * Real.sqrt ν)⁻¹ := by
  have hBb : CFC.sqrt S ≤ (Real.sqrt (1 + τ ^ 2 * ν))⁻¹ • (1 : H →L[ℝ] H) := by
    simpa [Real.sqrt_inv] using ContinuousLinearMap.cfcSqrt_le_sqrt_smul_one hS_ub
  exact norm_mul_chebyshevOpU_le_of_le (CFC.sqrt_nonneg S) hτ hν hBb k

/-- Operator norm estimate $\|U_k(B)(I - B^2)^{1/2}\| \le 1$ for $0 \le B \le I$ and
$k \in \mathbb{N}$ (and more generally $k \in \mathbb{Z}$). -/
theorem norm_chebyshevOpU_mul_sqrt_one_sub_sq_le {B : H →L[ℝ] H} (hB0 : 0 ≤ B)
    (hB1 : B ≤ (1 : H →L[ℝ] H)) (k : ℤ) :
    ‖chebyshevOpU B k * CFC.sqrt (1 - B ^ 2)‖ ≤ 1 := by
  have hsa : IsSelfAdjoint B := isSelfAdjoint_of_nonneg_op hB0
  have hcontU : Continuous (Polynomial.Chebyshev.U ℝ k).eval := Polynomial.continuous _
  have hcontS : Continuous (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) := by fun_prop
  rw [chebyshevOpU_def, ← cfc_polynomial _ B hsa, cfcSqrt_one_sub_sq_eq_cfc hB0 hB1,
    ← cfc_mul _ _ B hcontU.continuousOn hcontS.continuousOn]
  refine norm_cfc_le zero_le_one fun x hx ↦ ?_
  have hx01 := spectrum_subset_Icc_zero_one hB0 hB1 hx
  rw [Real.norm_eq_abs]
  exact abs_chebyshevU_mul_sqrt_one_sub_sq_le_one k ⟨by linarith [hx01.1], hx01.2⟩

/-- Propagator norm estimate $\|R_k (I - B^2)^{1/2}\| \le 1$ for $0 \le B \le I$ and all
$k \in \mathbb{Z}$. -/
theorem norm_chebyshevPropOp_mul_sqrt_one_sub_sq_le {B : H →L[ℝ] H} (hB0 : 0 ≤ B)
    (hB1 : B ≤ (1 : H →L[ℝ] H)) (k : ℤ) :
    ‖chebyshevPropOp B k * CFC.sqrt (1 - B ^ 2)‖ ≤ 1 := by
  rw [chebyshevPropOp_def]
  split_ifs with hk
  · rw [mul_assoc]
    exact (norm_mul_le _ _).trans <|
      (mul_le_mul (norm_pow_le_one_of_bounds hB0 hB1 k.toNat)
        (norm_chebyshevOpU_mul_sqrt_one_sub_sq_le hB0 hB1 k)
        (norm_nonneg _) zero_le_one).trans (by norm_num)
  · simp

/-- Propagator norm estimate $\|R_k(S^{1/2})(I - S)^{1/2}\| \le 1$ for $0 \le S \le I$ and all
$k \in \mathbb{Z}$. -/
theorem norm_chebyshevPropOp_cfcSqrt_mul_sqrt_one_sub_le {S : H →L[ℝ] H} (hS0 : 0 ≤ S)
    (hS1 : S ≤ (1 : H →L[ℝ] H)) (k : ℤ) :
    ‖chebyshevPropOp (CFC.sqrt S) k * CFC.sqrt (1 - S)‖ ≤ 1 := by
  have hB1 : CFC.sqrt S ≤ (1 : H →L[ℝ] H) := by
    have hS1' : S ≤ (1 : ℝ) • (1 : H →L[ℝ] H) := by rwa [one_smul]
    simpa using ContinuousLinearMap.cfcSqrt_le_sqrt_smul_one hS1'
  have hsq : CFC.sqrt (1 - S) = CFC.sqrt (1 - CFC.sqrt S ^ 2) := by
    rw [CFC.sq_sqrt S hS0]
  rw [hsq]
  exact norm_chebyshevPropOp_mul_sqrt_one_sub_sq_le (CFC.sqrt_nonneg S) hB1 k

/-- Operator norm estimate $\|U_k(B) - B U_{k-1}(B)\| \le 1$ for $0 \le B \le I$ and
$k \in \mathbb{N}$. -/
theorem norm_chebyshevOpU_sub_mul_le {B : H →L[ℝ] H} (hB0 : 0 ≤ B)
    (hB1 : B ≤ (1 : H →L[ℝ] H)) (k : ℕ) :
    ‖chebyshevOpU B (k : ℤ) - B * chebyshevOpU B ((k : ℤ) - 1)‖ ≤ 1 := by
  have hsa : IsSelfAdjoint B := isSelfAdjoint_of_nonneg_op hB0
  have hpoly : chebyshevOpU B (k : ℤ) - B * chebyshevOpU B ((k : ℤ) - 1) =
      cfc (Polynomial.Chebyshev.U ℝ (k : ℤ) -
        Polynomial.X * Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval B := by
    rw [cfc_polynomial _ B hsa, map_sub, map_mul, aeval_X, chebyshevOpU_def, chebyshevOpU_def]
  rw [hpoly]
  refine norm_cfc_le zero_le_one fun x hx ↦ ?_
  have hx01 := spectrum_subset_Icc_zero_one hB0 hB1 hx
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Real.norm_eq_abs]
  exact abs_chebyshevU_sub_mul_le_one (k : ℤ) ⟨by linarith [hx01.1], hx01.2⟩

/-- Operator norm estimate $\|B U_k(B) - U_{k-1}(B)\| \le 1$ for $0 \le B \le I$ and
$k \in \mathbb{N}$. -/
theorem norm_mul_chebyshevOpU_sub_le {B : H →L[ℝ] H} (hB0 : 0 ≤ B)
    (hB1 : B ≤ (1 : H →L[ℝ] H)) (k : ℕ) :
    ‖B * chebyshevOpU B (k : ℤ) - chebyshevOpU B ((k : ℤ) - 1)‖ ≤ 1 := by
  have hsa : IsSelfAdjoint B := isSelfAdjoint_of_nonneg_op hB0
  have hpoly : B * chebyshevOpU B (k : ℤ) - chebyshevOpU B ((k : ℤ) - 1) =
      cfc (Polynomial.X * Polynomial.Chebyshev.U ℝ (k : ℤ) -
        Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval B := by
    rw [cfc_polynomial _ B hsa, map_sub, map_mul, aeval_X, chebyshevOpU_def, chebyshevOpU_def]
  rw [hpoly]
  refine norm_cfc_le zero_le_one fun x hx ↦ ?_
  have hx01 := spectrum_subset_Icc_zero_one hB0 hB1 hx
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Real.norm_eq_abs]
  exact abs_mul_chebyshevU_sub_le_one (k : ℤ) ⟨by linarith [hx01.1], hx01.2⟩

private lemma mul_one_sub_pow_le_one (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ((m + 1 : ℕ) : ℝ) * u * (1 - u) ^ m ≤ 1 := by
  induction m with
  | zero => simp [hu1]
  | succ m ihm =>
    have h1u0 : 0 ≤ 1 - u := by linarith
    have hpow_le : (1 - u) ^ (m + 1) ≤ 1 := pow_le_one₀ h1u0 (by linarith)
    calc
      ((m + 1 + 1 : ℕ) : ℝ) * u * (1 - u) ^ (m + 1)
          = ((m + 1 : ℕ) : ℝ) * u * (1 - u) ^ m * (1 - u) + u * (1 - u) ^ (m + 1) := by
            push_cast; rw [pow_succ]; ring
      _ ≤ 1 * (1 - u) + u * 1 :=
          add_le_add (mul_le_mul_of_nonneg_right ihm h1u0)
            (mul_le_mul_of_nonneg_left hpow_le hu0)
      _ = 1 := by ring

/-- Spectral decay estimate $\|B^{k-1}(I - B^2)^{1/2}\| \le 1 / \sqrt{k}$ for $0 \le B \le I$
and $k \ge 1$. -/
theorem norm_pow_mul_sqrt_one_sub_sq_le {B : H →L[ℝ] H} (hB0 : 0 ≤ B)
    (hB1 : B ≤ (1 : H →L[ℝ] H)) {k : ℕ} (hk : 1 ≤ k) :
    ‖B ^ (k - 1) * CFC.sqrt (1 - B ^ 2)‖ ≤ 1 / Real.sqrt (k : ℝ) := by
  have hsa : IsSelfAdjoint B := isSelfAdjoint_of_nonneg_op hB0
  have hcontP : Continuous (fun x : ℝ ↦ x ^ (k - 1)) := continuous_pow _
  have hcontS : Continuous (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) := by fun_prop
  rw [← cfc_pow_id (R := ℝ) B (k - 1) hsa, cfcSqrt_one_sub_sq_eq_cfc hB0 hB1,
    ← cfc_mul _ _ B hcontP.continuousOn hcontS.continuousOn]
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  refine norm_cfc_le (by positivity) fun x hx ↦ ?_
  have hx01 := spectrum_subset_Icc_zero_one hB0 hB1 hx
  have hx0 : 0 ≤ x := hx01.1
  have hx1 : x ≤ 1 := hx01.2
  have hu0 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hu1 : 1 - x ^ 2 ≤ 1 := by nlinarith
  have hm := mul_one_sub_pow_le_one (k - 1) hu0 hu1
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [hk_eq, show 1 - (1 - x ^ 2) = x ^ 2 by ring] at hm
  have hsq : (x ^ (k - 1) * Real.sqrt (1 - x ^ 2)) ^ 2 ≤ 1 / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos, mul_pow, Real.sq_sqrt hu0]
    calc
      (x ^ (k - 1)) ^ 2 * (1 - x ^ 2) * (k : ℝ)
          = (k : ℝ) * (1 - x ^ 2) * (x ^ 2) ^ (k - 1) := by
            rw [← pow_mul, Nat.mul_comm, pow_mul]; ring
      _ ≤ 1 := hm
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx0 _) (Real.sqrt_nonneg _)),
    ← Real.sqrt_sq (mul_nonneg (pow_nonneg hx0 _) (Real.sqrt_nonneg _))]
  conv_rhs => rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
  exact Real.sqrt_le_sqrt hsq

/-- Second-difference norm estimate $\|R_k + B^2 R_{k-2} - (I + B^2) R_{k-1}\| \le 1 / \sqrt{k}$
for $0 \le B \le I$ and $k \ge 1$. -/
theorem norm_chebyshevPropOp_second_diff_le {B : H →L[ℝ] H} (hB0 : 0 ≤ B)
    (hB1 : B ≤ (1 : H →L[ℝ] H)) {k : ℕ} (hk : 1 ≤ k) :
    ‖chebyshevPropOp B (k : ℤ) + B ^ 2 * chebyshevPropOp B ((k : ℤ) - 2) -
        (1 + B ^ 2) * chebyshevPropOp B ((k : ℤ) - 1)‖ ≤
      1 / Real.sqrt (k : ℝ) := by
  rw [chebyshevPropOp_second_diff_eq B hk, norm_neg]
  have h1sub_nn : 0 ≤ (1 : H →L[ℝ] H) - B ^ 2 := by
    have hsa : IsSelfAdjoint B := isSelfAdjoint_of_nonneg_op hB0
    rw [← map_one (algebraMap ℝ (H →L[ℝ] H)), ← cfc_const (1 : ℝ) B,
      ← cfc_pow_id (R := ℝ) B 2 hsa,
      ← cfc_sub (a := B) (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ x ^ 2)
        continuousOn_const (continuous_pow 2).continuousOn]
    refine cfc_nonneg fun x hx ↦ ?_
    have hx01 := spectrum_subset_Icc_zero_one hB0 hB1 hx
    nlinarith [hx01.1, hx01.2]
  have hsqrt_sq : CFC.sqrt (1 - B ^ 2) * CFC.sqrt (1 - B ^ 2) = 1 - B ^ 2 :=
    CFC.sqrt_mul_sqrt_self (1 - B ^ 2) h1sub_nn
  have hcomm : CFC.sqrt (1 - B ^ 2) * chebyshevOpU B ((k : ℤ) - 1) =
      chebyshevOpU B ((k : ℤ) - 1) * CFC.sqrt (1 - B ^ 2) := by
    have hsa : IsSelfAdjoint B := isSelfAdjoint_of_nonneg_op hB0
    have hcontU : Continuous (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval :=
      Polynomial.continuous _
    have hcontS : Continuous (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) := by fun_prop
    rw [cfcSqrt_one_sub_sq_eq_cfc hB0 hB1, chebyshevOpU_def, ← cfc_polynomial _ B hsa,
      ← cfc_mul _ _ B hcontS.continuousOn hcontU.continuousOn,
      ← cfc_mul _ _ B hcontU.continuousOn hcontS.continuousOn]
    exact cfc_congr fun x _ ↦ mul_comm _ _
  have hfac : B ^ (k - 1) * (1 - B ^ 2) * chebyshevOpU B ((k : ℤ) - 1) =
      (B ^ (k - 1) * CFC.sqrt (1 - B ^ 2)) *
        (chebyshevOpU B ((k : ℤ) - 1) * CFC.sqrt (1 - B ^ 2)) := by
    conv_lhs => rw [← hsqrt_sq]
    calc
      B ^ (k - 1) * (CFC.sqrt (1 - B ^ 2) * CFC.sqrt (1 - B ^ 2)) *
          chebyshevOpU B ((k : ℤ) - 1)
          = (B ^ (k - 1) * CFC.sqrt (1 - B ^ 2)) *
              (CFC.sqrt (1 - B ^ 2) * chebyshevOpU B ((k : ℤ) - 1)) := by
            simp only [mul_assoc]
      _ = (B ^ (k - 1) * CFC.sqrt (1 - B ^ 2)) *
            (chebyshevOpU B ((k : ℤ) - 1) * CFC.sqrt (1 - B ^ 2)) := by rw [hcomm]
  rw [hfac]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (norm_chebyshevOpU_mul_sqrt_one_sub_sq_le hB0 hB1 ((k : ℤ) - 1)) |>.trans
    (norm_pow_mul_sqrt_one_sub_sq_le hB0 hB1 hk))

/-- Propagator first-difference norm bound $\|R_n - R_{n-1}\| \le 1$ for $0 \le B \le I$ and all
$n \in \mathbb{N}$ (including $n = 0$). -/
theorem norm_chebyshevPropOp_sub_le {B : H →L[ℝ] H} (hB0 : 0 ≤ B)
    (hB1 : B ≤ (1 : H →L[ℝ] H)) (n : ℕ) :
    ‖chebyshevPropOp B (n : ℤ) - chebyshevPropOp B ((n : ℤ) - 1)‖ ≤ 1 := by
  cases n with
  | zero =>
    simpa using norm_pow_le_one_of_bounds hB0 hB1 0
  | succ m =>
    have hm : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    rw [hm, chebyshevPropOp_natCast, chebyshevPropOp_natCast, pow_succ B m, mul_assoc, ← mul_sub]
    have h414 := norm_mul_chebyshevOpU_sub_le hB0 hB1 (m + 1)
    rw [hm] at h414
    exact (norm_mul_le _ _).trans <|
      (mul_le_mul (norm_pow_le_one_of_bounds hB0 hB1 m) h414 (norm_nonneg _) zero_le_one).trans
        (by norm_num)

/-- Integer-indexed propagator first-difference norm bound $\|R_k - R_{k-1}\| \le 1$ for
$0 \le B \le I$ and all $k \in \mathbb{Z}$. -/
theorem norm_chebyshevPropOp_int_sub_le {B : H →L[ℝ] H} (hB0 : 0 ≤ B)
    (hB1 : B ≤ (1 : H →L[ℝ] H)) (k : ℤ) :
    ‖chebyshevPropOp B k - chebyshevPropOp B (k - 1)‖ ≤ 1 := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    exact norm_chebyshevPropOp_sub_le hB0 hB1 k
  · have hk_lt : k < 0 := not_le.mp hk
    rw [chebyshevPropOp_of_neg B hk_lt, chebyshevPropOp_of_neg B (by omega), sub_self, norm_zero]
    exact zero_le_one

/-- Regrouped propagator norm bound $\|(2 R_n - R_{n-1})(I - B^2)^{1/2}\| \le 1$ for
$0 \le B \le I$ and $n \ge 1$. -/
theorem norm_two_smul_chebyshevPropOp_sub_mul_sqrt_le {B : H →L[ℝ] H} (hB0 : 0 ≤ B)
    (hB1 : B ≤ (1 : H →L[ℝ] H)) {n : ℕ} (hn : 1 ≤ n) :
    ‖((2 : ℝ) • chebyshevPropOp B (n : ℤ) - chebyshevPropOp B ((n : ℤ) - 1)) *
        CFC.sqrt (1 - B ^ 2)‖ ≤ 1 := by
  rw [two_smul_chebyshevPropOp_sub_eq B hn, mul_assoc]
  exact (norm_mul_le _ _).trans <|
    (mul_le_mul (norm_pow_le_one_of_bounds hB0 hB1 (n - 1))
      (norm_chebyshevOpU_mul_sqrt_one_sub_sq_le hB0 hB1 ((n + 1 : ℕ) : ℤ))
      (norm_nonneg _) zero_le_one).trans (by norm_num)

end HilbertNormBounds

end Papers.arxiv_2202_12381
