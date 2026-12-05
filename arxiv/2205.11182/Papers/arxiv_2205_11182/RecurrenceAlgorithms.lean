module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Amodio, L. Brugnano, F. Iavernaro, "A
   note on a stable algorithm for computing the fractional integrals of orthogonal polynomials",
   arXiv:2205.11182, https://arxiv.org/abs/2205.11182, DOI:
   https://doi.org/10.1016/j.aml.2022.108338. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11182.Defs
public import Papers.arxiv_2205_11182.FractionalCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Three-Term Recurrence, Triangular Table, Three-Vector, and Horner Algorithms

Formalizes Section 2 and the Appendix of P. Amodio, L. Brugnano, and F. Iavernaro, *"A note on a
stable algorithm for computing the fractional integrals of orthogonal polynomials"*
(`arXiv:2205.11182v1`, `threterm_new.tex`), proved under standard
Lean axioms:

- Three-term polynomial recurrence (`threeTermPoly`), degree bound, congruence, pointwise
  evaluation, and equivalence with `IsThreeTermOrthonormalSystem` on $[0, 1]$.
- Theorem 1: three-term recurrence for normalized and unnormalized Riemann–Liouville fractional
  integrals $I_{0^+}^\alpha P_j(c)$ and $\Psi^\alpha P_j(c)$.
- Corollary 1, Remark 1, and Appendix: lower-triangular table `psiTriangularTable` and the
  three-vector sliding-window algorithm `fracIntThreeVec`.
- Canonical monomial fractional-integral expansion (`canonicalFracIntCoeff`) and generalized Horner
  evaluation (`fractionalHorner`), and exact-arithmetic equivalence with `fracIntThreeVec`.
-/

public section

namespace Papers.arxiv_2205_11182

open MeasureTheory Polynomial Set
open scoped Polynomial

/-! ### Three-Term Polynomial Recurrence -/

/-- Three-term polynomial recurrence written with subtraction indices for $j \ge 2$. -/
theorem threeTermPoly_of_two_le (a b d : ℕ → ℝ) {j : ℕ} (hj : 2 ≤ j) :
    threeTermPoly a b d j =
      (C (a j) * X - C (b j)) * threeTermPoly a b d (j - 1) -
        C (d j) * threeTermPoly a b d (j - 2) := by
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.mp hj
  simp

/-- Pointwise evaluation of `threeTermPoly` at degree $0$. -/
theorem eval_threeTermPoly_zero (a b d : ℕ → ℝ) (c : ℝ) :
    (threeTermPoly a b d 0).eval c = 1 := by simp

/-- Pointwise evaluation of `threeTermPoly` at degree $1$. -/
theorem eval_threeTermPoly_one (a b d : ℕ → ℝ) (c : ℝ) :
    (threeTermPoly a b d 1).eval c = a 1 * c - b 1 := by simp

/-- Pointwise evaluation of `threeTermPoly` at index $j + 2$. -/
theorem eval_threeTermPoly_add_two (a b d : ℕ → ℝ) (j : ℕ) (c : ℝ) :
    (threeTermPoly a b d (j + 2)).eval c =
      (a (j + 2) * c - b (j + 2)) * (threeTermPoly a b d (j + 1)).eval c -
        d (j + 2) * (threeTermPoly a b d j).eval c := by simp

/-- Pointwise evaluation of `threeTermPoly` for $j \ge 2$. -/
theorem eval_threeTermPoly_of_two_le (a b d : ℕ → ℝ) {j : ℕ} (hj : 2 ≤ j) (c : ℝ) :
    (threeTermPoly a b d j).eval c =
      (a j * c - b j) * (threeTermPoly a b d (j - 1)).eval c -
        d j * (threeTermPoly a b d (j - 2)).eval c := by
  rw [threeTermPoly_of_two_le a b d hj]
  simp

/-- Degree bound $\mathrm{natDegree}(P_j) \le j$ for `threeTermPoly a b d j`. -/
theorem natDegree_threeTermPoly_le (a b d : ℕ → ℝ) (j : ℕ) :
    (threeTermPoly a b d j).natDegree ≤ j := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [threeTermPoly_one]
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  | more k ih0 ih1 =>
    rw [threeTermPoly_add_two]
    have hlin : (C (a (k + 2)) * X - C (b (k + 2))).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    exact (natDegree_sub_le _ _).trans
      (max_le (natDegree_mul_le.trans (by omega)) ((natDegree_C_mul_le _ _).trans (by omega)))

/-- Extensionality of `threeTermPoly a b d j` in `a k` ($k \ge 1$), `b k` ($k \ge 1$), and `d k`
($k \ge 2$). -/
theorem threeTermPoly_congr {a₁ b₁ d₁ a₂ b₂ d₂ : ℕ → ℝ} (ha : ∀ k, 1 ≤ k → a₁ k = a₂ k)
    (hb : ∀ k, 1 ≤ k → b₁ k = b₂ k) (hd : ∀ k, 2 ≤ k → d₁ k = d₂ k) (j : ℕ) :
    threeTermPoly a₁ b₁ d₁ j = threeTermPoly a₂ b₂ d₂ j := by
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => rw [threeTermPoly_one, threeTermPoly_one, ha 1 le_rfl, hb 1 le_rfl]
  | more k ih0 ih1 =>
    rw [threeTermPoly_add_two, threeTermPoly_add_two, ha (k + 2) (by omega),
      hb (k + 2) (by omega), hd (k + 2) (by omega), ih1, ih0]

/-- Every three-term orthonormal polynomial system on $[0, 1]$ with unit total measure
$\mu([0, 1]) = 1$ coincides with `threeTermPoly` for the normalized Jacobi recurrence parameters
$a_k = \beta_k^{-1}$, $b_k = \alpha_{k - 1} / \beta_k$, and $d_k = \beta_{k - 1} / \beta_k$
($k \ge 2$, $d_0 = d_1 = 0$). -/
theorem eq_threeTermPoly_of_isThreeTermOrthonormalSystem {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    {α_jac β_jac : ℕ → ℝ} (hs : IsThreeTermOrthonormalSystem 0 1 μ P α_jac β_jac)
    (hmass : μ.real (Set.Icc 0 1) = 1) (j : ℕ) :
    P j = threeTermPoly (fun k ↦ (β_jac k)⁻¹) (fun k ↦ α_jac (k - 1) / β_jac k)
      (fun k ↦ if k ≤ 1 then 0 else β_jac (k - 1) / β_jac k) j := by
  induction j using Nat.twoStepInduction with
  | zero =>
    rw [hs.zero_eq, hmass, Real.one_rpow, map_one, threeTermPoly_zero]
  | one =>
    have hp0 : P 0 = 1 := by rw [hs.zero_eq, hmass, Real.one_rpow, map_one]
    have hb1 : β_jac 1 ≠ 0 := (hs.beta_pos le_rfl).ne'
    have hstep := hs.mul_X_zero
    rw [hp0, mul_one, mul_one] at hstep
    refine eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun x _ ↦ ?_)
    simp only [Set.mem_ofPred_eq, threeTermPoly_one, eval_sub, eval_mul, eval_C, eval_X,
      Nat.sub_self]
    have hev := congrArg (eval x) hstep
    simp only [eval_X, eval_add, eval_mul, eval_C] at hev
    field_simp [hb1]
    linarith
  | more k ih0 ih1 =>
    have hbk2 : β_jac (k + 2) ≠ 0 := (hs.beta_pos (by omega)).ne'
    have hstep := hs.mul_X_of_one_le (k := k + 1) (by omega)
    rw [Nat.add_sub_cancel] at hstep
    rw [threeTermPoly_add_two, ← ih0, ← ih1]
    refine eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun x _ ↦ ?_)
    simp only [Set.mem_ofPred_eq, eval_sub, eval_mul, eval_C, eval_X,
      show ¬ (k + 2 ≤ 1) by omega, ↓reduceIte, show k + 2 - 1 = k + 1 by omega]
    have hev := congrArg (eval x) hstep
    simp only [eval_mul, eval_X, eval_add, eval_C] at hev
    field_simp [hbk2]
    linarith

/-! ### Theorem 1: Fractional Integral Three-Term Recurrence -/

/-- Normalized Riemann–Liouville fractional integral of `threeTermPoly` expressed as
$I_{0^+}^\alpha P_j(c) = \Psi^\alpha P_j(c) / \Gamma(\alpha)$. -/
theorem riemannLiouvilleIntegral_threeTermPoly_eq_div (a b d : ℕ → ℝ) (α c : ℝ) (j : ℕ) :
    riemannLiouvilleIntegral α 0 (fun x ↦ (threeTermPoly a b d j).eval x) c =
      unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d j).eval x) c / Real.Gamma α :=
  riemannLiouvilleIntegral_eq_unnormalizedRLIntegral_div α _ c

/-- Base step $\Psi^\alpha P_0(c) = c^\alpha / \alpha$ of the fractional three-term recurrence
for $\alpha > 0$ and $c \ge 0$. -/
theorem unnormalizedRLIntegral_threeTermPoly_zero {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (a b d : ℕ → ℝ) :
    unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d 0).eval x) c = c ^ α / α := by
  simpa using unnormalizedRLIntegral_const_one hα hc

/-- Degree-$1$ step
$\Psi^\alpha P_1(c) = (a_1 c - b_1) \Psi^\alpha P_0(c) - a_1 \Psi^{\alpha + 1} P_0(c)$
of the fractional three-term recurrence for $\alpha > 0$. -/
theorem unnormalizedRLIntegral_threeTermPoly_one {α : ℝ} (hα : 0 < α)
    (a b d : ℕ → ℝ) (c : ℝ) :
    unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d 1).eval x) c =
      (a 1 * c - b 1) * unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d 0).eval x) c -
        a 1 * unnormalizedRLIntegral (α + 1) (fun x ↦ (threeTermPoly a b d 0).eval x) c := by
  have h1 : (fun x ↦ (threeTermPoly a b d 1).eval x) =
      fun x ↦ (a 1 * (x * (threeTermPoly a b d 0).eval x)) -
        b 1 * (threeTermPoly a b d 0).eval x := by
    ext x
    simp
  have hint_id : RiemannLiouvilleIntegrable α 0
      (fun x ↦ a 1 * (x * (threeTermPoly a b d 0).eval x)) c :=
    ContinuousOn.riemannLiouvilleIntegrable hα (by fun_prop)
  have hint_c : RiemannLiouvilleIntegrable α 0
      (fun x ↦ b 1 * (threeTermPoly a b d 0).eval x) c :=
    ContinuousOn.riemannLiouvilleIntegrable hα (by fun_prop)
  rw [h1, unnormalizedRLIntegral_sub hα hint_id hint_c,
    unnormalizedRLIntegral_const_mul, unnormalizedRLIntegral_const_mul,
    unnormalizedRLIntegral_id_mul_eval_poly hα (threeTermPoly a b d 0) c]
  ring

/-- General step of the fractional three-term recurrence at index $j + 2$ for $\alpha > 0$:
$\Psi^\alpha P_{j + 2}(c) = (a_{j + 2} c - b_{j + 2}) \Psi^\alpha P_{j + 1}(c) -
a_{j + 2} \Psi^{\alpha + 1} P_{j + 1}(c) - d_{j + 2} \Psi^\alpha P_j(c)$. -/
theorem unnormalizedRLIntegral_threeTermPoly_add_two {α : ℝ} (hα : 0 < α)
    (a b d : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d (j + 2)).eval x) c =
      (a (j + 2) * c - b (j + 2)) *
          unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d (j + 1)).eval x) c -
        a (j + 2) *
          unnormalizedRLIntegral (α + 1) (fun x ↦ (threeTermPoly a b d (j + 1)).eval x) c -
        d (j + 2) * unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d j).eval x) c := by
  let p1 := threeTermPoly a b d (j + 1)
  let p0 := threeTermPoly a b d j
  have h1 : (fun x ↦ (threeTermPoly a b d (j + 2)).eval x) =
      fun x ↦ ((a (j + 2) * (x * p1.eval x)) - b (j + 2) * p1.eval x) -
        d (j + 2) * p0.eval x := by
    ext x
    simp only [threeTermPoly_add_two, eval_sub, eval_mul, eval_C, eval_X, p1, p0]
    ring
  have hint_a : RiemannLiouvilleIntegrable α 0 (fun x ↦ a (j + 2) * (x * p1.eval x)) c :=
    ContinuousOn.riemannLiouvilleIntegrable hα
      ((continuous_const.mul (continuous_id.mul p1.continuous)).continuousOn)
  have hint_b : RiemannLiouvilleIntegrable α 0 (fun x ↦ b (j + 2) * p1.eval x) c :=
    ContinuousOn.riemannLiouvilleIntegrable hα
      ((continuous_const.mul p1.continuous).continuousOn)
  have hint_d : RiemannLiouvilleIntegrable α 0 (fun x ↦ d (j + 2) * p0.eval x) c :=
    ContinuousOn.riemannLiouvilleIntegrable hα
      ((continuous_const.mul p0.continuous).continuousOn)
  have hint_ab : RiemannLiouvilleIntegrable α 0
      (fun x ↦ a (j + 2) * (x * p1.eval x) - b (j + 2) * p1.eval x) c :=
    hint_a.sub hint_b
  rw [h1, unnormalizedRLIntegral_sub hα hint_ab hint_d,
    unnormalizedRLIntegral_sub hα hint_a hint_b,
    unnormalizedRLIntegral_const_mul, unnormalizedRLIntegral_const_mul,
    unnormalizedRLIntegral_const_mul,
    unnormalizedRLIntegral_id_mul_eval_poly hα p1 c]
  ring

/-- General step of the fractional three-term recurrence for $j \ge 2$ and $\alpha > 0$:
$\Psi^\alpha P_j(c) = (a_j c - b_j) \Psi^\alpha P_{j - 1}(c) -
a_j \Psi^{\alpha + 1} P_{j - 1}(c) - d_j \Psi^\alpha P_{j - 2}(c)$. -/
theorem unnormalizedRLIntegral_threeTermPoly_of_two_le {α : ℝ} (hα : 0 < α)
    (a b d : ℕ → ℝ) (c : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d j).eval x) c =
      (a j * c - b j) *
          unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d (j - 1)).eval x) c -
        a j *
          unnormalizedRLIntegral (α + 1) (fun x ↦ (threeTermPoly a b d (j - 1)).eval x) c -
        d j * unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d (j - 2)).eval x) c := by
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.mp hj
  exact unnormalizedRLIntegral_threeTermPoly_add_two hα a b d c k

/-- Theorem 1 (`\label{IaPj}`, `\label{it3}`): normalized and unnormalized Riemann–Liouville
fractional integral recurrence for `threeTermPoly a b d` when $\alpha > 0$ and $c \ge 0$. -/
theorem fractionalIntegral_threeTermPoly {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (a b d : ℕ → ℝ) :
    (∀ j, riemannLiouvilleIntegral α 0 (fun x ↦ (threeTermPoly a b d j).eval x) c =
      unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d j).eval x) c / Real.Gamma α) ∧
    unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d 0).eval x) c = c ^ α / α ∧
    unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d 1).eval x) c =
      (a 1 * c - b 1) * unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d 0).eval x) c -
        a 1 * unnormalizedRLIntegral (α + 1) (fun x ↦ (threeTermPoly a b d 0).eval x) c ∧
    ∀ j, 2 ≤ j →
      unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d j).eval x) c =
        (a j * c - b j) *
            unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d (j - 1)).eval x) c -
          a j *
            unnormalizedRLIntegral (α + 1) (fun x ↦ (threeTermPoly a b d (j - 1)).eval x) c -
          d j * unnormalizedRLIntegral α (fun x ↦ (threeTermPoly a b d (j - 2)).eval x) c :=
  ⟨riemannLiouvilleIntegral_threeTermPoly_eq_div a b d α c,
   unnormalizedRLIntegral_threeTermPoly_zero hα hc a b d,
   unnormalizedRLIntegral_threeTermPoly_one hα a b d c,
   fun _ hj ↦ unnormalizedRLIntegral_threeTermPoly_of_two_le hα a b d c hj⟩

/-- Theorem 1 (`\label{IaPj}`, `\label{it3}`) directly for any three-term orthonormal polynomial
system $\{P_j\}_{j \ge 0}$ on $[0, 1]$ with unit total measure $\mu([0, 1]) = 1$ and Jacobi
recurrence parameters $(\alpha_{\mathrm{jac}}, \beta_{\mathrm{jac}})$ when $\alpha > 0$ and
$c \ge 0$. -/
theorem fractionalIntegral_of_isThreeTermOrthonormalSystem {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    {α_jac β_jac : ℕ → ℝ} (hs : IsThreeTermOrthonormalSystem 0 1 μ P α_jac β_jac)
    (hmass : μ.real (Set.Icc 0 1) = 1) {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    (∀ j, riemannLiouvilleIntegral α 0 (fun x ↦ (P j).eval x) c =
      unnormalizedRLIntegral α (fun x ↦ (P j).eval x) c / Real.Gamma α) ∧
    unnormalizedRLIntegral α (fun x ↦ (P 0).eval x) c = c ^ α / α ∧
    unnormalizedRLIntegral α (fun x ↦ (P 1).eval x) c =
      ((β_jac 1)⁻¹ * c - α_jac 0 / β_jac 1) *
          unnormalizedRLIntegral α (fun x ↦ (P 0).eval x) c -
        (β_jac 1)⁻¹ * unnormalizedRLIntegral (α + 1) (fun x ↦ (P 0).eval x) c ∧
    ∀ j, 2 ≤ j →
      unnormalizedRLIntegral α (fun x ↦ (P j).eval x) c =
        ((β_jac j)⁻¹ * c - α_jac (j - 1) / β_jac j) *
            unnormalizedRLIntegral α (fun x ↦ (P (j - 1)).eval x) c -
          (β_jac j)⁻¹ *
            unnormalizedRLIntegral (α + 1) (fun x ↦ (P (j - 1)).eval x) c -
          (β_jac (j - 1) / β_jac j) *
            unnormalizedRLIntegral α (fun x ↦ (P (j - 2)).eval x) c := by
  have hp := eq_threeTermPoly_of_isThreeTermOrthonormalSystem hs hmass
  have hrec := fractionalIntegral_threeTermPoly hα hc (fun k ↦ (β_jac k)⁻¹)
    (fun k ↦ α_jac (k - 1) / β_jac k) (fun k ↦ if k ≤ 1 then 0 else β_jac (k - 1) / β_jac k)
  refine ⟨fun j ↦ ?_, ?_, ?_, fun j hj ↦ ?_⟩
  · simp only [hp]
    exact hrec.1 j
  · simp only [hp]
    exact hrec.2.1
  · simp only [hp]
    exact hrec.2.2.1
  · have h := hrec.2.2.2 j hj
    simp only [hp, show ¬ j ≤ 1 by omega, ↓reduceIte] at h ⊢
    exact h

/-! ### Corollary 1 & Remark 1: Triangular Table and Three-Vector Sliding-Window Algorithm -/

/-- Column-$0$ evaluation of `psiTriangularTable`. -/
@[simp, grind =] theorem psiTriangularTable_zero_right (a b d : ℕ → ℝ) (α c : ℝ) (r : ℕ) :
    psiTriangularTable a b d α c r 0 = c ^ (α + (r : ℝ)) / (α + (r : ℝ)) := by
  rw [psiTriangularTable_def]

/-- Superdiagonal entry `psiTriangularTable a b d α c 0 1 = 0`. -/
@[simp, grind =] theorem psiTriangularTable_zero_one (a b d : ℕ → ℝ) (α c : ℝ) :
    psiTriangularTable a b d α c 0 1 = 0 := by
  rw [psiTriangularTable_def]

/-- Column-$1$ recurrence step of `psiTriangularTable` at row $r + 1$. -/
@[simp, grind =] theorem psiTriangularTable_succ_one (a b d : ℕ → ℝ) (α c : ℝ) (r : ℕ) :
    psiTriangularTable a b d α c (r + 1) 1 =
      (a 1 * c - b 1) * psiTriangularTable a b d α c r 0 -
        a 1 * psiTriangularTable a b d α c (r + 1) 0 := by
  rw [psiTriangularTable_def]

/-- Column-$(j + 2)$ unfolding of `psiTriangularTable`. -/
theorem psiTriangularTable_add_two (a b d : ℕ → ℝ) (α c : ℝ) (r j : ℕ) :
    psiTriangularTable a b d α c r (j + 2) =
      if r < j + 2 then 0
      else
        (a (j + 2) * c - b (j + 2)) * psiTriangularTable a b d α c (r - 1) (j + 1) -
          a (j + 2) * psiTriangularTable a b d α c r (j + 1) -
          d (j + 2) * psiTriangularTable a b d α c (r - 2) j := by
  rw [psiTriangularTable_def]

/-- Lower-triangular recurrence formula for `psiTriangularTable` when $j + 2 \le r$. -/
theorem psiTriangularTable_add_two_of_le (a b d : ℕ → ℝ) (α c : ℝ) {r j : ℕ}
    (hjr : j + 2 ≤ r) :
    psiTriangularTable a b d α c r (j + 2) =
      (a (j + 2) * c - b (j + 2)) * psiTriangularTable a b d α c (r - 1) (j + 1) -
        a (j + 2) * psiTriangularTable a b d α c r (j + 1) -
        d (j + 2) * psiTriangularTable a b d α c (r - 2) j := by
  rw [psiTriangularTable_add_two]
  split_ifs
  · omega
  · rfl

/-- For $\alpha > 0$, $c \ge 0$, and $j \le r$, entry $(r, j)$ of `psiTriangularTable` equals
$\Psi^{\alpha + (r - j)} P_j(c)$. -/
theorem psiTriangularTable_eq_unnormalizedRLIntegral {a b d : ℕ → ℝ} {α c : ℝ}
    (hα : 0 < α) (hc : 0 ≤ c) {r j : ℕ} (hjr : j ≤ r) :
    psiTriangularTable a b d α c r j =
      unnormalizedRLIntegral (α + ((r - j : ℕ) : ℝ))
        (fun x ↦ (threeTermPoly a b d j).eval x) c := by
  induction j using Nat.twoStepInduction generalizing r with
  | zero =>
    rw [Nat.sub_zero, psiTriangularTable_zero_right,
      unnormalizedRLIntegral_threeTermPoly_zero (by positivity) hc a b d]
  | one =>
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hjr
    rw [Nat.add_sub_cancel, psiTriangularTable_succ_one]
    have h0 := unnormalizedRLIntegral_threeTermPoly_zero
      (α := α + (r' : ℝ)) (by positivity) hc a b d
    have h1 := unnormalizedRLIntegral_threeTermPoly_zero
      (α := (α + (r' : ℝ)) + 1) (by positivity) hc a b d
    have hcast : α + ((r' + 1 : ℕ) : ℝ) = (α + (r' : ℝ)) + 1 := by push_cast; ring
    rw [psiTriangularTable_zero_right, psiTriangularTable_zero_right, hcast, ← h0, ← h1,
      ← unnormalizedRLIntegral_threeTermPoly_one (by positivity) a b d c]
  | more k ih0 ih1 =>
    rw [psiTriangularTable_add_two_of_le a b d α c hjr,
      ih1 (by omega : k + 1 ≤ r - 1), ih1 (by omega : k + 1 ≤ r), ih0 (by omega : k ≤ r - 2)]
    have hsub1 : (r - 1) - (k + 1) = r - (k + 2) := by omega
    have hsub2 : α + ((r - (k + 1) : ℕ) : ℝ) = (α + ((r - (k + 2) : ℕ) : ℝ)) + 1 := by
      have hn : r - (k + 1) = (r - (k + 2)) + 1 := by omega
      rw [hn]
      push_cast
      ring
    have hsub3 : (r - 2) - k = r - (k + 2) := by omega
    rw [hsub1, hsub2, hsub3,
      ← unnormalizedRLIntegral_threeTermPoly_add_two (by positivity) a b d c k]

/-- Dividing the diagonal entry `psiTriangularTable a b d α c j j` by $\Gamma(\alpha)$ yields the
normalized Riemann–Liouville fractional integral $I_{0^+}^\alpha P_j(c)$ for $\alpha > 0$ and
$c \ge 0$. -/
theorem psiTriangularTable_diag_div_gamma {a b d : ℕ → ℝ} {α c : ℝ}
    (hα : 0 < α) (hc : 0 ≤ c) (j : ℕ) :
    psiTriangularTable a b d α c j j / Real.Gamma α =
      riemannLiouvilleIntegral α 0 (fun x ↦ (threeTermPoly a b d j).eval x) c := by
  rw [psiTriangularTable_eq_unnormalizedRLIntegral hα hc le_rfl, Nat.sub_self, Nat.cast_zero,
    add_zero, riemannLiouvilleIntegral_threeTermPoly_eq_div]

/-- At horizon $s = 0$, `fracIntThreeVec` evaluates $(c^\alpha / \alpha) / \Gamma(\alpha)$. -/
@[simp, grind =] theorem fracIntThreeVec_zero_horizon (a b d : ℕ → ℝ) (α c : ℝ) (j : Fin 1) :
    fracIntThreeVec a b d 0 α c j = (c ^ α / α) / Real.Gamma α := by
  rw [fracIntThreeVec_def]
  simp

private lemma fracIntThreeVecIter_invariant (a b d : ℕ → ℝ) (s : ℕ) (α c : ℝ) :
    ∀ {n : ℕ}, n + 1 ≤ s →
      (∀ k, k + n ≤ s →
        (fracIntThreeVecIter a b d s α c n).2.1 k =
          psiTriangularTable a b d α c (k + n) n) ∧
      (∀ k, k + (n + 1) ≤ s →
        (fracIntThreeVecIter a b d s α c n).2.2.1 k =
          psiTriangularTable a b d α c (k + (n + 1)) (n + 1)) ∧
      (∀ idx ≤ n + 1,
        (fracIntThreeVecIter a b d s α c n).2.2.2 idx =
          psiTriangularTable a b d α c idx idx)
  | 0, hs => by
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [Nat.add_zero] at hk ⊢
      simp only [fracIntThreeVecIter_zero, psiTriangularTable_zero_right, hk, ↓reduceIte]
    · intro k hk
      have hk0 : k ≤ s := by omega
      rw [Nat.zero_add, Nat.add_zero]
      simp only [fracIntThreeVecIter_zero, psiTriangularTable_succ_one,
        psiTriangularTable_zero_right, hk, hk0, ↓reduceIte]
    · intro idx hidx
      have hs0 : 0 ≤ s := Nat.zero_le s
      rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl
      · simp only [fracIntThreeVecIter_zero, psiTriangularTable_zero_right, hs0, ↓reduceIte]
      · simp only [fracIntThreeVecIter_zero, psiTriangularTable_succ_one,
          psiTriangularTable_zero_right, one_ne_zero, hs, hs0, ↓reduceIte]
  | n + 1, hs => by
    obtain ⟨ih1, ih2, ih3⟩ := fracIntThreeVecIter_invariant a b d s α c (n := n) (by omega)
    have hpsi2 : ∀ k, k + (n + 2) ≤ s →
        (fracIntThreeVecIter a b d s α c (n + 1)).2.2.1 k =
          psiTriangularTable a b d α c (k + (n + 2)) (n + 2) := by
      intro k hk
      have idx1 : k + (n + 2) - 1 = k + (n + 1) := by omega
      have idx2 : k + 1 + (n + 1) = k + (n + 2) := by omega
      have idx3 : k + (n + 2) - 2 = k + n := by omega
      simp only [fracIntThreeVecIter_succ, hk, ↓reduceIte]
      rw [ih2 k (by omega), ih2 (k + 1) (by omega), ih1 k (by omega),
        psiTriangularTable_add_two_of_le a b d α c (r := k + (n + 2)) (j := n) (by omega),
        idx1, idx2, idx3]
    refine ⟨ih2, hpsi2, fun idx hidx ↦ ?_⟩
    by_cases heq : idx = n + 2
    · subst heq
      simp only [fracIntThreeVecIter_succ, Function.update_self]
      simpa using hpsi2 0 (by omega)
    · simp only [fracIntThreeVecIter_succ, Function.update_of_ne heq]
      exact ih3 idx (by omega)

/-- For $\alpha > 0$, $c \ge 0$, and every $j \in \{0, \dots, s\}$, the three-vector sliding-window
algorithm `fracIntThreeVec` evaluates the exact Riemann–Liouville fractional integral
$I_{0^+}^\alpha P_j(c)$. -/
theorem fracIntThreeVec_eq_riemannLiouvilleIntegral {a b d : ℕ → ℝ} {s : ℕ} {α c : ℝ}
    (hα : 0 < α) (hc : 0 ≤ c) (j : Fin (s + 1)) :
    fracIntThreeVec a b d s α c j =
      riemannLiouvilleIntegral α 0 (fun x ↦ (threeTermPoly a b d j).eval x) c := by
  rcases eq_or_ne s 0 with rfl | hs
  · have hj0 : (j : ℕ) = 0 := by omega
    rw [fracIntThreeVec_zero_horizon, hj0, ← psiTriangularTable_diag_div_gamma hα hc 0,
      psiTriangularTable_zero_right, Nat.cast_zero, add_zero]
  · rw [fracIntThreeVec_def]
    split_ifs
    · contradiction
    · have hinv := (fracIntThreeVecIter_invariant a b d s α c (n := s - 1) (by omega)).2.2
        j.1 (by omega)
      dsimp only
      rw [hinv, psiTriangularTable_diag_div_gamma hα hc j.1]

/-! ### Generalized Horner Scheme and Canonical Monomial Expansion -/

/-- Terminal condition $\rho_j = p_j$ of `fractionalHornerRho`. -/
@[simp, grind =] theorem fractionalHornerRho_self (p : ℕ → ℝ) (j : ℕ) (c : ℝ) :
    fractionalHornerRho p j c j = p j := by
  rw [fractionalHornerRho_def]
  split_ifs
  · omega
  · rfl

/-- Step formula $\rho_i = \rho_{i + 1} c + p_i$ for $i < j$. -/
theorem fractionalHornerRho_of_lt (p : ℕ → ℝ) {j i : ℕ} (c : ℝ) (hij : i < j) :
    fractionalHornerRho p j c i = fractionalHornerRho p j c (i + 1) * c + p i := by
  rw [fractionalHornerRho_def]
  split_ifs
  rfl

/-- Backward Horner recurrence step $\rho_{i - 1} = \rho_i c + p_{i - 1}$ for $1 \le i \le j$. -/
theorem fractionalHornerRho_sub_one (p : ℕ → ℝ) {j i : ℕ} (c : ℝ)
    (hi1 : 1 ≤ i) (hij : i ≤ j) :
    fractionalHornerRho p j c (i - 1) = fractionalHornerRho p j c i * c + p (i - 1) := by
  rw [fractionalHornerRho_of_lt p c (by omega : i - 1 < j), Nat.sub_add_cancel hi1]

/-- At evaluation point $c = 0$, `fractionalHorner p j α 0 = 0` for $\alpha > 0$. -/
@[simp, grind =] theorem fractionalHorner_zero_right {α : ℝ} (hα : 0 < α) (p : ℕ → ℝ) (j : ℕ) :
    fractionalHorner p j α 0 = 0 := by
  rw [fractionalHorner_def, Real.zero_rpow hα.ne', mul_zero]

private lemma fractionalHornerRho_sub_eq_sum (p : ℕ → ℝ) (j : ℕ) (c : ℝ) :
    ∀ {k : ℕ}, k ≤ j →
      fractionalHornerRho p j c (j - k) =
        ∑ m ∈ Finset.range (k + 1), p (j - k + m) * c ^ m
  | 0, _ => by simp
  | k + 1, hkj => by
    rw [fractionalHornerRho_of_lt p c (by omega : j - (k + 1) < j),
      show j - (k + 1) + 1 = j - k by omega,
      fractionalHornerRho_sub_eq_sum p j c (k := k) (by omega), Finset.sum_mul,
      Finset.sum_range_succ' _ (k + 1), pow_zero, mul_one, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show j - (k + 1) + (m + 1) = j - k + m by omega, pow_succ, mul_assoc]

/-- At $i = 0$, the Horner accumulator $\rho_0$ equals the polynomial sum
$\sum_{i = 0}^j p_i c^i$. -/
theorem fractionalHornerRho_zero_eq_sum (p : ℕ → ℝ) (j : ℕ) (c : ℝ) :
    fractionalHornerRho p j c 0 = ∑ i ∈ Finset.range (j + 1), p i * c ^ i := by
  simpa using fractionalHornerRho_sub_eq_sum p j c le_rfl

/-- For $\alpha > 0$ and $c \ge 0$, `fractionalHorner p j α c` evaluates the fractional power sum
$\sum_{i = 0}^j p_i c^{i + \alpha}$. -/
theorem fractionalHorner_eq_sum {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (p : ℕ → ℝ) (j : ℕ) :
    fractionalHorner p j α c = ∑ i ∈ Finset.range (j + 1), p i * c ^ ((i : ℝ) + α) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [fractionalHorner_zero_right hα]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hexp : (i : ℝ) + α ≠ 0 := by positivity
    rw [Real.zero_rpow hexp, mul_zero]
  · rw [fractionalHorner_def, fractionalHornerRho_zero_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, ← Real.rpow_natCast c i, ← Real.rpow_add hc_pos]

/-- Whenever the Riemann–Liouville fractional integral of a polynomial $P \in \mathbb{R}[X]$ has
the canonical monomial expansion $I_{0^+}^\alpha P(c) = \sum_{i = 0}^j p_i c^{i + \alpha}$ for
$\alpha > 0$ and $c \ge 0$, `fractionalHorner p j α c` equals $I_{0^+}^\alpha P(c)$. -/
theorem fractionalHorner_eq_riemannLiouvilleIntegral {α c : ℝ} {P : ℝ[X]} {p : ℕ → ℝ} {j : ℕ}
    (hα : 0 < α) (hc : 0 ≤ c)
    (hpol : riemannLiouvilleIntegral α 0 (fun x ↦ P.eval x) c =
      ∑ i ∈ Finset.range (j + 1), p i * c ^ ((i : ℝ) + α)) :
    fractionalHorner p j α c = riemannLiouvilleIntegral α 0 (fun x ↦ P.eval x) c := by
  rw [fractionalHorner_eq_sum hα hc, hpol]

/-- Zero-polynomial specialization of `canonicalFracIntCoeff`. -/
@[simp, grind =] theorem canonicalFracIntCoeff_zero_poly (α : ℝ) (i : ℕ) :
    canonicalFracIntCoeff 0 α i = 0 := by
  simp [canonicalFracIntCoeff_def]

private lemma riemannLiouvilleIntegral_finset_sum {α c : ℝ} (hα : 0 < α) (s : Finset ℕ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (Continuous fun x ↦ ∑ i ∈ s, f i x) ∧ riemannLiouvilleIntegral α 0 (fun x ↦ ∑ i ∈ s, f i x) c =
      ∑ i ∈ s, riemannLiouvilleIntegral α 0 (f i) c := by
  classical induction s using Finset.induction_on with
  | empty => exact ⟨continuous_const, by change riemannLiouvilleIntegral α 0 0 c = 0; simp⟩
  | @insert a s ha ih =>
    have ha_cont : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_cont, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcongr : (fun x ↦ ∑ i ∈ insert a s, f i x) = (f a + fun x ↦ ∑ i ∈ s, f i x) := by
      ext x
      exact Finset.sum_insert ha
    refine ⟨by rw [hcongr]; exact ha_cont.add hs_cont, ?_⟩
    rw [hcongr, riemannLiouvilleIntegral_add
      (ContinuousOn.riemannLiouvilleIntegrable hα ha_cont.continuousOn)
      (ContinuousOn.riemannLiouvilleIntegrable hα hs_cont.continuousOn), Finset.sum_insert ha,
      hs_eq]

/-- Canonical-basis expansion of $I_{0^+}^\alpha P(c)$ for $\mathrm{natDegree}(P) \le j$. -/
theorem riemannLiouvilleIntegral_eval_eq_sum {α c : ℝ} {P : ℝ[X]} {j : ℕ} (hα : 0 < α) (hc : 0 ≤ c)
    (hdeg : P.natDegree ≤ j) : riemannLiouvilleIntegral α 0 (fun x ↦ P.eval x) c =
      ∑ i ∈ Finset.range (j + 1), canonicalFracIntCoeff P α i * c ^ ((i : ℝ) + α) := by
  have heval : (fun x ↦ P.eval x) = fun x ↦ ∑ i ∈ Finset.range (j + 1), P.coeff i * x ^ i := by
    ext x
    exact P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) x
  rw [heval, (riemannLiouvilleIntegral_finset_sum hα (Finset.range (j + 1))
    (fun i x ↦ P.coeff i * x ^ i) (fun i _ ↦ by fun_prop)).2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsmul : (fun x : ℝ ↦ P.coeff i * x ^ i) = P.coeff i • fun x : ℝ ↦ x ^ i := by ext x; simp
  rw [hsmul, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_pow hα i hc, canonicalFracIntCoeff_def, mul_assoc]

/-- Canonical-basis fractional integral expansion up to `P.natDegree`. -/
theorem riemannLiouvilleIntegral_eval_eq_sum_natDegree {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (P : ℝ[X]) : riemannLiouvilleIntegral α 0 (fun x ↦ P.eval x) c =
      ∑ i ∈ Finset.range (P.natDegree + 1), canonicalFracIntCoeff P α i * c ^ ((i : ℝ) + α) :=
  riemannLiouvilleIntegral_eval_eq_sum hα hc le_rfl

/-- Generalized Horner evaluation of `canonicalFracIntCoeff P α` equals $I_{0^+}^\alpha P(c)$. -/
theorem fractionalHorner_canonicalFracIntCoeff_eq {α c : ℝ} {P : ℝ[X]} {j : ℕ} (hα : 0 < α)
    (hc : 0 ≤ c) (hdeg : P.natDegree ≤ j) : fractionalHorner (canonicalFracIntCoeff P α) j α c =
      riemannLiouvilleIntegral α 0 (fun x ↦ P.eval x) c :=
  fractionalHorner_eq_riemannLiouvilleIntegral hα hc
    (riemannLiouvilleIntegral_eval_eq_sum hα hc hdeg)

/-- Equivalence between `fracIntThreeVec` and `fractionalHorner` with `canonicalFracIntCoeff`. -/
theorem fracIntThreeVec_eq_fractionalHorner {a b d : ℕ → ℝ} {s : ℕ} {α c : ℝ} (hα : 0 < α)
    (hc : 0 ≤ c) (j : Fin (s + 1)) : fracIntThreeVec a b d s α c j =
      fractionalHorner (canonicalFracIntCoeff (threeTermPoly a b d j) α) j α c := by
  rw [fracIntThreeVec_eq_riemannLiouvilleIntegral hα hc j,
    fractionalHorner_canonicalFracIntCoeff_eq hα hc (natDegree_threeTermPoly_le a b d j)]

end Papers.arxiv_2205_11182

end
