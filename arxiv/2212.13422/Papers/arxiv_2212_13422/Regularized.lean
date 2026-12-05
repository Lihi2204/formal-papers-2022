module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Lämmel, Vladimir Shikhman,
   "Global aspects of the continuous reformulation for cardinality-constrained optimization
   problems", arXiv:2212.13422, https://arxiv.org/abs/2212.13422. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13422.RegularizedBasic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Regularized Continuous Reformulation: T-Stationarity, T-Index, and Lemma 1

Formalization of T-stationarity, nondegenerate T-stationarity (NDT1–NDT5), T-index, Lemma 1
(structure of auxiliary $y$-variables), and tangent-space collapse for the regularized continuous
reformulation $\mathcal{R}(c, \varepsilon)$ from Section 3 of Lämmel and Shikhman ("Global
aspects of the continuous reformulation for cardinality-constrained optimization problems",
arXiv:2212.13422), all proved in Lean with standard axioms.

## Main declarations

- **T-stationarity and multiplier uniqueness**: `RegMultipliers`,
  `RegMultipliers.toCCOPMultipliers`, `RegMultipliers.toRegBranchMult`, `CCOP.IsTStationaryAt`,
  `CCOP.IsTStationary`, `CCOP.IsTStationaryAt.regBranchNLP_isKKTPoint`,
  `CCOP.IsTStationaryAt.unique_of_hasMPOCLICQ`,
  `CCOP.existsUnique_regMultipliers_of_hasMPOCLICQ`,
  `CCOP.IsTStationaryAt.isMStationaryAt_toCCOP`.
- **Regularized Lagrangian, tangent space, nondegeneracy, and T-index**: `CCOP.regLagrangian`,
  `CCOP.IsTStationaryAt.regLagrangian_eq_regBranchNLP_lagrangian`, `CCOP.regTangentSpace`,
  `CCOP.regHessianBilin`, `CCOP.regHessianRestricted`, `CCOP.IsNondegenerateTStatAt`,
  `CCOP.IsNondegenerateTStat`, `SatisfiesNDT5At`, `CCOP.SatisfiesNDT5`,
  `CCOP.regQuadraticIndex`, `biactiveIndex`, `CCOP.tIndex`,
  `CCOP.regQuadraticIndex_eq_card_neg_eigenvalues`,
  `CCOP.isPosSemidef_regHessianRestricted_iff_regQuadraticIndex_eq_zero`.
- **Structure of auxiliary $y$-variables (Lemma 1) and tangent-space collapse**:
  `CCOP.IsTStationaryAt.mu3_pos_of_isAssump1`, `CCOP.IsTStationaryAt.sum_y_eq_of_isAssump1`,
  `CCOP.IsTStationaryAt.card_a01_eq_of_isAssump1`,
  `CCOP.IsTStationaryAt.card_upperSet_and_unique_middle_of_isAssump1`,
  `CCOP.sndVec_eq_zero_of_mem_regTangentSpace`, `CCOP.regTangentSpaceEquiv`,
  `CCOP.regHessian_nondegenerate_and_quadraticIndex_eq`.

## Source correspondence

- Section 3 (T-stationarity, Definition 6): `RegMultipliers`, `CCOP.IsTStationaryAt`,
  `CCOP.IsTStationary`, `CCOP.IsTStationaryAt.unique_of_hasMPOCLICQ`.
- Section 3 (Lagrangian $L^{\mathcal{R}}$, tangent space
  $\mathcal{T}^{\mathcal{R}}_{(\bar x, \bar y)}$, NDT1–NDT5, T-index, Definitions 7–8):
  `CCOP.regLagrangian`, `CCOP.regTangentSpace`, `CCOP.regHessianRestricted`,
  `CCOP.IsNondegenerateTStatAt`, `CCOP.IsNondegenerateTStat`, `SatisfiesNDT5At`,
  `CCOP.SatisfiesNDT5`, `CCOP.regQuadraticIndex`, `biactiveIndex`, `CCOP.tIndex`.
- Section 3 (Lemma 1, auxiliary $y$-variables): `CCOP.IsTStationaryAt.sum_y_eq_of_isAssump1`,
  `CCOP.IsTStationaryAt.card_a01_eq_of_isAssump1`,
  `CCOP.IsTStationaryAt.card_upperSet_and_unique_middle_of_isAssump1`.
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2212_13422

/-! ### 1. T-Stationarity Multipliers and Uniqueness under MPOC-LICQ -/

section TStationarity

/-- Lagrange multipliers $(\bar\lambda, \bar\mu_1, \bar\mu_2, \bar\mu_3, \bar\sigma_1,
\bar\sigma_2, \bar\varrho_1, \bar\varrho_2)$ for T-stationarity of $\mathcal{R}(c, \varepsilon)$. -/
@[ext]
structure RegMultipliers (n : ℕ) (P Q : Type*) where
  /-- Equality constraint multipliers $\bar\lambda_p$ ($p \in P$). -/
  lam : P → ℝ
  /-- Inequality constraint multipliers $\bar\mu_{1,q}$ ($q \in Q_0(\bar x)$). -/
  mu1 : Q → ℝ
  /-- Upper-bound constraint multipliers $\bar\mu_{2,i}$ ($i \in \mathcal{E}(\bar y)$). -/
  mu2 : Fin n → ℝ
  /-- Cardinality-sum inequality multiplier $\bar\mu_3$. -/
  mu3 : ℝ
  /-- Orthogonality $x$-multipliers $\bar\sigma_{1,i}$ ($i \in a_{01}(\bar x, \bar y)$). -/
  sigma1 : Fin n → ℝ
  /-- Orthogonality $y$-multipliers $\bar\sigma_{2,i}$ ($i \in a_{10}(\bar x, \bar y)$). -/
  sigma2 : Fin n → ℝ
  /-- Biactive $x$-multipliers $\bar\varrho_{1,i}$ ($i \in a_{00}(\bar x, \bar y)$). -/
  rho1 : Fin n → ℝ
  /-- Biactive $y$-multipliers $\bar\varrho_{2,i}$ ($i \in a_{00}(\bar x, \bar y)$). -/
  rho2 : Fin n → ℝ

namespace RegMultipliers
variable {n : ℕ} {P Q : Type*}

/-- Induce CCOP multipliers $(\bar\lambda, \bar\mu, \bar\gamma)$ from T-stationarity multipliers
by setting $\bar\gamma_i = \bar\sigma_{1,i}$ on $a_{01}(x, y)$ and $\bar\varrho_{1,i}$ on
$a_{00}(x, y)$. -/
noncomputable def toCCOPMultipliers (rm : RegMultipliers n P Q)
    (x y : EuclideanSpace ℝ (Fin n)) : CCOPMultipliers n P Q where
  lam := rm.lam
  mu := rm.mu1
  gamma := fun i ↦ if i ∈ a01 x y then rm.sigma1 i else if i ∈ a00 x y then rm.rho1 i else 0

@[simp, grind =] theorem toCCOPMultipliers_lam (rm : RegMultipliers n P Q)
    (x y : EuclideanSpace ℝ (Fin n)) : (rm.toCCOPMultipliers x y).lam = rm.lam := rfl

@[simp, grind =] theorem toCCOPMultipliers_mu (rm : RegMultipliers n P Q)
    (x y : EuclideanSpace ℝ (Fin n)) : (rm.toCCOPMultipliers x y).mu = rm.mu1 := rfl

@[simp, grind =] theorem toCCOPMultipliers_gamma (rm : RegMultipliers n P Q)
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (rm.toCCOPMultipliers x y).gamma i =
      if i ∈ a01 x y then rm.sigma1 i else if i ∈ a00 x y then rm.rho1 i else 0 := rfl

/-- Pack `RegMultipliers` into the equality-multiplier vector of `C.regBranchNLP c eps x y`. -/
noncomputable def toRegBranchMult (rm : RegMultipliers n P Q) [Fintype Q] (C : CCOP n P Q)
    (eps : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    (P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕ {i : Fin n // i ∈ upperSet eps y} ⊕
      {_u : Unit // _u ∈ C.sumActSet y} ⊕
      {i : Fin n // i ∈ a01 x y ∪ a00 x y} ⊕ {i : Fin n // i ∈ a10 x y ∪ a00 x y}) → ℝ :=
  Sum.elim rm.lam
    (Sum.elim (fun q ↦ rm.mu1 q.1)
      (Sum.elim (fun i ↦ rm.mu2 i.1)
        (Sum.elim (fun _ ↦ rm.mu3)
          (Sum.elim (fun i ↦ if i.1 ∈ a01 x y then rm.sigma1 i.1 else rm.rho1 i.1)
            (fun i ↦ if i.1 ∈ a10 x y then rm.sigma2 i.1 else rm.rho2 i.1)))))

@[simp] theorem toRegBranchMult_p (rm : RegMultipliers n P Q) [Fintype Q] (C : CCOP n P Q)
    (eps : ℝ) (x y : EuclideanSpace ℝ (Fin n)) (p : P) :
    rm.toRegBranchMult C eps x y (Sum.inl p) = rm.lam p := rfl

@[simp] theorem toRegBranchMult_q (rm : RegMultipliers n P Q) [Fintype Q] (C : CCOP n P Q)
    (eps : ℝ) (x y : EuclideanSpace ℝ (Fin n)) (q : {q : Q // q ∈ C.activeIneq x}) :
    rm.toRegBranchMult C eps x y (Sum.inr (Sum.inl q)) = rm.mu1 q.1 := rfl

@[simp] theorem toRegBranchMult_upper (rm : RegMultipliers n P Q) [Fintype Q] (C : CCOP n P Q)
    (eps : ℝ) (x y : EuclideanSpace ℝ (Fin n)) (i : {i : Fin n // i ∈ upperSet eps y}) :
    rm.toRegBranchMult C eps x y (Sum.inr (Sum.inr (Sum.inl i))) = rm.mu2 i.1 := rfl

@[simp] theorem toRegBranchMult_sum (rm : RegMultipliers n P Q) [Fintype Q] (C : CCOP n P Q)
    (eps : ℝ) (x y : EuclideanSpace ℝ (Fin n)) (u : {u : Unit // u ∈ C.sumActSet y}) :
    rm.toRegBranchMult C eps x y (Sum.inr (Sum.inr (Sum.inr (Sum.inl u)))) = rm.mu3 := rfl

@[simp] theorem toRegBranchMult_fst (rm : RegMultipliers n P Q) [Fintype Q] (C : CCOP n P Q)
    (eps : ℝ) (x y : EuclideanSpace ℝ (Fin n))
    (i : {i : Fin n // i ∈ a01 x y ∪ a00 x y}) :
    rm.toRegBranchMult C eps x y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) =
      if i.1 ∈ a01 x y then rm.sigma1 i.1 else rm.rho1 i.1 := rfl

@[simp] theorem toRegBranchMult_snd (rm : RegMultipliers n P Q) [Fintype Q] (C : CCOP n P Q)
    (eps : ℝ) (x y : EuclideanSpace ℝ (Fin n))
    (i : {i : Fin n // i ∈ a10 x y ∪ a00 x y}) :
    rm.toRegBranchMult C eps x y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) =
      if i.1 ∈ a10 x y then rm.sigma2 i.1 else rm.rho2 i.1 := rfl

end RegMultipliers

namespace CCOP
section TStatDef
variable {n : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]

/-- T-stationarity of `(x, y)` for $\mathcal{R}(c, \varepsilon)$ with multipliers `rm`
(Definition 6, conditions `(6)`–`(8)`). -/
def IsTStationaryAt (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q) : Prop :=
  C.IsRegFeasible eps x y ∧
    (∀ q, q ∉ C.activeIneq x → rm.mu1 q = 0) ∧
    (∀ i, i ∉ upperSet eps y → rm.mu2 i = 0) ∧
    (∀ i, i ∉ a01 x y → rm.sigma1 i = 0) ∧
    (∀ i, i ∉ a10 x y → rm.sigma2 i = 0) ∧
    (∀ i, i ∉ a00 x y → rm.rho1 i = 0) ∧
    (∀ i, i ∉ a00 x y → rm.rho2 i = 0) ∧
    pairVec (∇ C.f x) c =
      (∑ p : P, rm.lam p • pairVec (∇ (C.h p) x) 0) +
        (∑ q ∈ C.activeIneq x, rm.mu1 q • pairVec (∇ (C.g q) x) 0) -
        (∑ i ∈ upperSet eps y, rm.mu2 i • pairInrVec i) +
        rm.mu3 • pairVec 0 (onesVec n) +
        (∑ i ∈ a01 x y, rm.sigma1 i • pairInlVec i) +
        (∑ i ∈ a10 x y, rm.sigma2 i • pairInrVec i) +
        (∑ i ∈ a00 x y, (rm.rho1 i • pairInlVec i + rm.rho2 i • pairInrVec i)) ∧
    ((∀ q ∈ C.activeIneq x, 0 ≤ rm.mu1 q) ∧
      (∀ i ∈ upperSet eps y, 0 ≤ rm.mu2 i) ∧
      0 ≤ rm.mu3 ∧
      rm.mu3 * ((∑ i : Fin n, y i) - ((n : ℝ) - (C.s : ℝ))) = 0) ∧
    (∀ i ∈ a00 x y, rm.rho1 i = 0 ∨ rm.rho2 i ≤ 0)

theorem isTStationaryAt_def (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q) :
    C.IsTStationaryAt c eps x y rm = (C.IsRegFeasible eps x y ∧
      (∀ q, q ∉ C.activeIneq x → rm.mu1 q = 0) ∧
      (∀ i, i ∉ upperSet eps y → rm.mu2 i = 0) ∧
      (∀ i, i ∉ a01 x y → rm.sigma1 i = 0) ∧
      (∀ i, i ∉ a10 x y → rm.sigma2 i = 0) ∧
      (∀ i, i ∉ a00 x y → rm.rho1 i = 0) ∧
      (∀ i, i ∉ a00 x y → rm.rho2 i = 0) ∧
      pairVec (∇ C.f x) c =
        (∑ p : P, rm.lam p • pairVec (∇ (C.h p) x) 0) +
          (∑ q ∈ C.activeIneq x, rm.mu1 q • pairVec (∇ (C.g q) x) 0) -
          (∑ i ∈ upperSet eps y, rm.mu2 i • pairInrVec i) +
          rm.mu3 • pairVec 0 (onesVec n) +
          (∑ i ∈ a01 x y, rm.sigma1 i • pairInlVec i) +
          (∑ i ∈ a10 x y, rm.sigma2 i • pairInrVec i) +
          (∑ i ∈ a00 x y, (rm.rho1 i • pairInlVec i + rm.rho2 i • pairInrVec i)) ∧
      ((∀ q ∈ C.activeIneq x, 0 ≤ rm.mu1 q) ∧
        (∀ i ∈ upperSet eps y, 0 ≤ rm.mu2 i) ∧
        0 ≤ rm.mu3 ∧
        rm.mu3 * ((∑ i : Fin n, y i) - ((n : ℝ) - (C.s : ℝ))) = 0) ∧
      (∀ i ∈ a00 x y, rm.rho1 i = 0 ∨ rm.rho2 i ≤ 0)) := rfl

theorem IsTStationaryAt.isRegFeasible {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm) : C.IsRegFeasible eps x y := h.1

theorem IsTStationaryAt.mu1_eq_zero_of_not_mem {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm) {q : Q} (hq : q ∉ C.activeIneq x) :
    rm.mu1 q = 0 := h.2.1 q hq

theorem IsTStationaryAt.mu2_eq_zero_of_not_mem {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm) {i : Fin n} (hi : i ∉ upperSet eps y) :
    rm.mu2 i = 0 := h.2.2.1 i hi

theorem IsTStationaryAt.sigma1_eq_zero_of_not_mem {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm) {i : Fin n} (hi : i ∉ a01 x y) :
    rm.sigma1 i = 0 := h.2.2.2.1 i hi

theorem IsTStationaryAt.sigma2_eq_zero_of_not_mem {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm) {i : Fin n} (hi : i ∉ a10 x y) :
    rm.sigma2 i = 0 := h.2.2.2.2.1 i hi

theorem IsTStationaryAt.rho1_eq_zero_of_not_mem {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm) {i : Fin n} (hi : i ∉ a00 x y) :
    rm.rho1 i = 0 := h.2.2.2.2.2.1 i hi

theorem IsTStationaryAt.rho2_eq_zero_of_not_mem {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm) {i : Fin n} (hi : i ∉ a00 x y) :
    rm.rho2 i = 0 := h.2.2.2.2.2.2.1 i hi

theorem IsTStationaryAt.grad_eq {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm) :
    pairVec (∇ C.f x) c =
      (∑ p : P, rm.lam p • pairVec (∇ (C.h p) x) 0) +
        (∑ q ∈ C.activeIneq x, rm.mu1 q • pairVec (∇ (C.g q) x) 0) -
        (∑ i ∈ upperSet eps y, rm.mu2 i • pairInrVec i) +
        rm.mu3 • pairVec 0 (onesVec n) +
        (∑ i ∈ a01 x y, rm.sigma1 i • pairInlVec i) +
        (∑ i ∈ a10 x y, rm.sigma2 i • pairInrVec i) +
        (∑ i ∈ a00 x y, (rm.rho1 i • pairInlVec i + rm.rho2 i • pairInrVec i)) :=
  h.2.2.2.2.2.2.2.1

theorem IsTStationaryAt.mu1_nonneg {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm) {q : Q} (hq : q ∈ C.activeIneq x) :
    0 ≤ rm.mu1 q := h.2.2.2.2.2.2.2.2.1.1 q hq

theorem IsTStationaryAt.mu2_nonneg {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm) {i : Fin n} (hi : i ∈ upperSet eps y) :
    0 ≤ rm.mu2 i := h.2.2.2.2.2.2.2.2.1.2.1 i hi

theorem IsTStationaryAt.mu3_nonneg {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm) : 0 ≤ rm.mu3 :=
  h.2.2.2.2.2.2.2.2.1.2.2.1

theorem IsTStationaryAt.mu3_compl {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm) :
    rm.mu3 * ((∑ i : Fin n, y i) - ((n : ℝ) - (C.s : ℝ))) = 0 :=
  h.2.2.2.2.2.2.2.2.1.2.2.2

theorem IsTStationaryAt.mu3_eq_zero_of_sum_ne {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm)
    (hne : ∑ i : Fin n, y i ≠ (n : ℝ) - (C.s : ℝ)) : rm.mu3 = 0 :=
  (_root_.mul_eq_zero.1 h.mu3_compl).resolve_right (sub_ne_zero.2 hne)

theorem IsTStationaryAt.biactive_compl {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm) {i : Fin n} (hi : i ∈ a00 x y) :
    rm.rho1 i = 0 ∨ rm.rho2 i ≤ 0 := h.2.2.2.2.2.2.2.2.2 i hi

/-- First $n$ rows of `(6)`: gradient equation for $\nabla f(\bar x)$. -/
theorem IsTStationaryAt.fst_grad_eq {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm) :
    ∇ C.f x = (∑ p : P, rm.lam p • ∇ (C.h p) x) +
      (∑ q ∈ C.activeIneq x, rm.mu1 q • ∇ (C.g q) x) +
      (∑ i ∈ a01 x y, rm.sigma1 i • eVec i) +
      (∑ i ∈ a00 x y, rm.rho1 i • eVec i) := by
  have h0 := congr_arg (fstVecL n) h.grad_eq
  simp only [fstVecL_apply, fstVec_pairVec, map_add, map_sub, map_sum, map_smul,
    fstVec_pairInlVec, fstVec_pairInrVec, smul_zero, Finset.sum_const_zero, sub_zero,
    add_zero] at h0
  rw [h0]
  have h1 : (∑ i ∈ a01 x y, rm.sigma1 i • coordVec i) =
      ∑ i ∈ a01 x y, rm.sigma1 i • eVec i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [eVec_def, coordVec_def]
  have h2 : (∑ i ∈ a00 x y, rm.rho1 i • coordVec i) =
      ∑ i ∈ a00 x y, rm.rho1 i • eVec i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [eVec_def, coordVec_def]
  rw [h1, h2]

/-- Induce M-stationarity of `x` from T-stationarity of `(x, y)` (Theorem 3, first part). -/
theorem IsTStationaryAt.isMStationaryAt_toCCOP {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (hs : C.s < n) (heps0 : 0 ≤ eps) (heps : eps ≤ 1 / ((n : ℝ) - (C.s : ℝ)))
    (h : C.IsTStationaryAt c eps x y rm) :
    C.IsMStationaryAt x (rm.toCCOPMultipliers x y) := by
  rw [C.isMStationaryAt_iff_active]
  refine ⟨h.isRegFeasible.isFeasible_ccop hs heps0 heps,
    fun q hq ↦ by simpa using h.mu1_eq_zero_of_not_mem hq, fun i hi ↦ ?_,
    ?_, fun q hq ↦ by simpa using h.mu1_nonneg hq⟩
  · have hnot : i ∉ a01 x y ∪ a00 x y := by
      rwa [a01_union_a00_eq_vanishingSet h.isRegFeasible.y_nonneg]
    rw [Finset.mem_union, not_or] at hnot
    simp [hnot.1, hnot.2]
  · rw [h.fst_grad_eq, ← a01_union_a00_eq_vanishingSet h.isRegFeasible.y_nonneg,
      Finset.sum_union (disjoint_a01_a00 x y), add_assoc]
    congr 2
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        have hnot : i ∉ a01 x y := Finset.disjoint_right.1 (disjoint_a01_a00 x y) hi
        simp [hnot, hi]

/-- $(n + k)$-th row of `(6)`: coordinate relation for $c_k$. -/
theorem IsTStationaryAt.snd_coord_eq {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm) (k : Fin n) :
    c k = -(if k ∈ upperSet eps y then rm.mu2 k else 0) + rm.mu3 +
      (if k ∈ a10 x y then rm.sigma2 k else 0) +
      (if k ∈ a00 x y then rm.rho2 k else 0) := by
  have h0 := congr_arg (fun z : PairSpace n ↦ sndVec z k) h.grad_eq
  have hsum : ∀ (S : Finset (Fin n)) (f : Fin n → ℝ),
      sndVec (∑ i ∈ S, f i • pairInrVec i) k = if k ∈ S then f k else 0 := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp [sndVec_zero]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, sndVec_add, PiLp.add_apply, sndVec_smul, PiLp.smul_apply,
        smul_eq_mul, sndVec_pairInrVec, coordVec_apply, ih]
      split_ifs <;> simp_all
  have hsumL : ∀ (S : Finset (Fin n)) (f : Fin n → ℝ),
      sndVec (∑ i ∈ S, f i • pairInlVec i) k = 0 := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp [sndVec_zero]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, sndVec_add, PiLp.add_apply, sndVec_smul, PiLp.smul_apply,
        sndVec_pairInlVec, PiLp.zero_apply, smul_zero, zero_add, ih]
  have h00 : sndVec (∑ i ∈ a00 x y, (rm.rho1 i • pairInlVec i + rm.rho2 i • pairInrVec i)) k =
      if k ∈ a00 x y then rm.rho2 k else 0 := by
    have hdist : (∑ i ∈ a00 x y, (rm.rho1 i • pairInlVec i + rm.rho2 i • pairInrVec i)) =
        (∑ i ∈ a00 x y, rm.rho1 i • pairInlVec i) +
          (∑ i ∈ a00 x y, rm.rho2 i • pairInrVec i) := Finset.sum_add_distrib
    rw [hdist, sndVec_add, PiLp.add_apply, hsumL, hsum, zero_add]
  have hh : sndVec (∑ p : P, rm.lam p • pairVec (∇ (C.h p) x) 0) k = 0 := by
    have heq : (∑ p : P, rm.lam p • pairVec (∇ (C.h p) x) 0) =
        pairVec (∑ p : P, rm.lam p • ∇ (C.h p) x) 0 := by
      ext t; rcases t with j | j <;> simp [Finset.sum_apply]
    rw [heq, sndVec_pairVec]; rfl
  have hg : sndVec (∑ q ∈ C.activeIneq x, rm.mu1 q • pairVec (∇ (C.g q) x) 0) k = 0 := by
    have heq : (∑ q ∈ C.activeIneq x, rm.mu1 q • pairVec (∇ (C.g q) x) 0) =
        pairVec (∑ q ∈ C.activeIneq x, rm.mu1 q • ∇ (C.g q) x) 0 := by
      ext t; rcases t with j | j <;> simp [Finset.sum_apply]
    rw [heq, sndVec_pairVec]; rfl
  have h1 := hsum (upperSet eps y) rm.mu2
  have h2 := hsumL (a01 x y) rm.sigma1
  have h3 := hsum (a10 x y) rm.sigma2
  simp only [sndVec_pairVec, sndVec_add, sndVec_sub, sndVec_smul, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one, hh, hg, h1, h2, h3, h00, add_zero,
    zero_sub] at h0
  exact h0

/-- A point `(x, y)` is T-stationary for $\mathcal{R}(c, \varepsilon)$ if there exist multipliers
`rm` with `C.IsTStationaryAt c eps x y rm`. -/
def IsTStationary (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ rm : RegMultipliers n P Q, C.IsTStationaryAt c eps x y rm

theorem isTStationary_def (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    C.IsTStationary c eps x y = ∃ rm : RegMultipliers n P Q, C.IsTStationaryAt c eps x y rm :=
  rfl

@[simp, grind =] theorem isTStationary_iff (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    C.IsTStationary c eps x y ↔ ∃ rm : RegMultipliers n P Q, C.IsTStationaryAt c eps x y rm :=
  Iff.rfl

theorem IsTStationaryAt.isTStationary {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsTStationaryAt c eps x y rm) : C.IsTStationary c eps x y := ⟨rm, h⟩

/-- Under MPOC-LICQ, T-stationarity multipliers at `(x, y)` are uniquely determined. -/
theorem IsTStationaryAt.unique_of_hasMPOCLICQ {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm₁ rm₂ : RegMultipliers n P Q}
    (hlicq : C.HasMPOCLICQ eps x y) (h₁ : C.IsTStationaryAt c eps x y rm₁)
    (h₂ : C.IsTStationaryAt c eps x y rm₂) : rm₁ = rm₂ := by
  have hdiff :
      (∑ p : P, (rm₁.lam - rm₂.lam) p • pairVec (∇ (C.h p) x) 0) +
        (∑ q ∈ C.activeIneq x, (rm₁.mu1 - rm₂.mu1) q • pairVec (∇ (C.g q) x) 0) -
        (∑ i ∈ upperSet eps y, (rm₁.mu2 - rm₂.mu2) i • pairInrVec i) +
        (rm₁.mu3 - rm₂.mu3) • pairVec 0 (onesVec n) +
        (∑ i ∈ a01 x y, (rm₁.sigma1 - rm₂.sigma1) i • pairInlVec i) +
        (∑ i ∈ a10 x y, (rm₁.sigma2 - rm₂.sigma2) i • pairInrVec i) +
        (∑ i ∈ a00 x y, ((rm₁.rho1 - rm₂.rho1) i • pairInlVec i +
          (rm₁.rho2 - rm₂.rho2) i • pairInrVec i)) = 0 := by
    have h0 :
        ((∑ p : P, rm₁.lam p • pairVec (∇ (C.h p) x) 0) +
          (∑ q ∈ C.activeIneq x, rm₁.mu1 q • pairVec (∇ (C.g q) x) 0) -
          (∑ i ∈ upperSet eps y, rm₁.mu2 i • pairInrVec i) +
          rm₁.mu3 • pairVec 0 (onesVec n) +
          (∑ i ∈ a01 x y, rm₁.sigma1 i • pairInlVec i) +
          (∑ i ∈ a10 x y, rm₁.sigma2 i • pairInrVec i) +
          (∑ i ∈ a00 x y, (rm₁.rho1 i • pairInlVec i + rm₁.rho2 i • pairInrVec i))) -
        ((∑ p : P, rm₂.lam p • pairVec (∇ (C.h p) x) 0) +
          (∑ q ∈ C.activeIneq x, rm₂.mu1 q • pairVec (∇ (C.g q) x) 0) -
          (∑ i ∈ upperSet eps y, rm₂.mu2 i • pairInrVec i) +
          rm₂.mu3 • pairVec 0 (onesVec n) +
          (∑ i ∈ a01 x y, rm₂.sigma1 i • pairInlVec i) +
          (∑ i ∈ a10 x y, rm₂.sigma2 i • pairInrVec i) +
          (∑ i ∈ a00 x y, (rm₂.rho1 i • pairInlVec i + rm₂.rho2 i • pairInrVec i))) = 0 := by
      rw [← h₁.grad_eq, ← h₂.grad_eq, sub_self]
    simp only [Finset.sum_add_distrib] at h0
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← h0]; abel_nf
  obtain ⟨hl, hm1, hm2, hm3, hs1, hs2, hr1, hr2⟩ :=
    (C.hasMPOCLICQ_iff_forall_sum_eq_zero eps x y).1 hlicq
      (rm₁.lam - rm₂.lam) (rm₁.mu1 - rm₂.mu1) (rm₁.mu2 - rm₂.mu2) (rm₁.mu3 - rm₂.mu3)
      (rm₁.sigma1 - rm₂.sigma1) (rm₁.sigma2 - rm₂.sigma2)
      (rm₁.rho1 - rm₂.rho1) (rm₁.rho2 - rm₂.rho2)
      (fun q hq ↦ by simp [h₁.mu1_eq_zero_of_not_mem hq, h₂.mu1_eq_zero_of_not_mem hq])
      (fun i hi ↦ by simp [h₁.mu2_eq_zero_of_not_mem hi, h₂.mu2_eq_zero_of_not_mem hi])
      (fun hne ↦ by simp [h₁.mu3_eq_zero_of_sum_ne hne, h₂.mu3_eq_zero_of_sum_ne hne])
      (fun i hi ↦ by simp [h₁.sigma1_eq_zero_of_not_mem hi, h₂.sigma1_eq_zero_of_not_mem hi])
      (fun i hi ↦ by simp [h₁.sigma2_eq_zero_of_not_mem hi, h₂.sigma2_eq_zero_of_not_mem hi])
      (fun i hi ↦ by simp [h₁.rho1_eq_zero_of_not_mem hi, h₂.rho1_eq_zero_of_not_mem hi])
      (fun i hi ↦ by simp [h₁.rho2_eq_zero_of_not_mem hi, h₂.rho2_eq_zero_of_not_mem hi])
      hdiff
  exact RegMultipliers.ext (sub_eq_zero.1 hl) (sub_eq_zero.1 hm1) (sub_eq_zero.1 hm2)
    (sub_eq_zero.1 hm3) (sub_eq_zero.1 hs1) (sub_eq_zero.1 hs2)
    (sub_eq_zero.1 hr1) (sub_eq_zero.1 hr2)

theorem existsUnique_regMultipliers_of_hasMPOCLICQ {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hlicq : C.HasMPOCLICQ eps x y) (hstat : C.IsTStationary c eps x y) :
    ∃! rm : RegMultipliers n P Q, C.IsTStationaryAt c eps x y rm := by
  obtain ⟨rm, hm⟩ := hstat; exact ⟨rm, hm, fun rm' hm' ↦ hm'.unique_of_hasMPOCLICQ hlicq hm⟩

omit [Fintype P] [Fintype Q] in
private lemma toDual_pairVec_grad (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.toDual ℝ (PairSpace n) (pairVec (∇ φ x) 0) =
      fderiv ℝ (fun z ↦ φ (fstVec z)) (pairVec x y) := by
  ext w
  rw [InnerProductSpace.toDual_apply_apply, ← pairVec_fstVec_sndVec w, inner_pairVec,
    inner_zero_left, add_zero, show (fun z : PairSpace n ↦ φ (fstVec z)) = φ ∘ fstVec from rfl,
    fderiv_comp_fstVec, ContinuousLinearMap.comp_apply, fstVecL_apply, fstVec_pairVec,
    fstVec_pairVec, ← toDual_gradient, InnerProductSpace.toDual_apply_apply]

omit [Fintype P] [Fintype Q] in
private lemma fderiv_upper_con (eps : ℝ) (i : Fin n) (z : PairSpace n) :
    fderiv ℝ (fun w : PairSpace n ↦ (1 + eps) - sndVec w i) z =
      -InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i) := by
  have h1 : HasFDerivAt (fun w : PairSpace n ↦ sndVec w i)
      (InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) z := by
    rw [← fderiv_snd_apply i z]
    exact ((contDiff_sndVec_apply n 1 i).differentiable one_ne_zero z).hasFDerivAt
  exact (HasFDerivAt.const_sub h1 (1 + eps)).fderiv

omit [Fintype P] [Fintype Q] in
private lemma fderiv_sum_con (a : ℝ) (z : PairSpace n) :
    fderiv ℝ (fun w : PairSpace n ↦ (∑ i : Fin n, sndVec w i) - a) z =
      InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n)) := by
  have h1 : HasFDerivAt (fun w : PairSpace n ↦ ∑ i : Fin n, sndVec w i)
      (InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n))) z := by
    rw [← fderiv_sum_sndVec z]
    exact ((contDiff_sum_sndVec n 1).differentiable one_ne_zero z).hasFDerivAt
  exact (h1.sub_const a).fderiv

/-- Any T-stationary tuple `rm` at `(xBar, yBar)` gives a KKT point of `C.regBranchNLP` with
multipliers `rm.toRegBranchMult C eps xBar yBar`. -/
theorem IsTStationaryAt.regBranchNLP_isKKTPoint {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)}
    {rm : RegMultipliers n P Q} (hSmooth : C.IsSmoothAt xBar)
    (hm : C.IsTStationaryAt c eps xBar yBar rm) :
    (C.regBranchNLP c eps xBar yBar).IsKKTPoint (pairVec xBar yBar)
      (rm.toRegBranchMult C eps xBar yBar) isEmptyElim := by
  classical
  rw [Optimization.NonlinearProgram.isKKTPoint_iff]
  refine ⟨C.regBranchNLP_isFeasible_self hm.isRegFeasible, isEmptyElim, isEmptyElim, ?_⟩
  rw [Fintype.sum_empty (ι := Empty), sub_zero, sub_eq_zero, ← toDual_gradient,
    regBranchNLP_obj,
    C.gradient_regObj c (by simpa only [fstVec_pairVec] using hSmooth.differentiableAt_f),
    fstVec_pairVec, hm.grad_eq]
  simp only [map_add, map_sub, map_sum, map_smul, Fintype.sum_sum_type,
    RegMultipliers.toRegBranchMult, Sum.elim_inl, Sum.elim_inr]
  have hp : ∑ p : P, rm.lam p • fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon (Sum.inl p))
        (pairVec xBar yBar) =
      ∑ p : P, rm.lam p • InnerProductSpace.toDual ℝ (PairSpace n)
        (pairVec (∇ (C.h p) xBar) 0) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [show (C.regBranchNLP c eps xBar yBar).eqCon (Sum.inl p) =
            fun z ↦ C.h p (fstVec z) from rfl, toDual_pairVec_grad]
  have hq : ∑ q : {q : Q // q ∈ C.activeIneq xBar},
        rm.mu1 q.1 • fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon (Sum.inr (Sum.inl q)))
          (pairVec xBar yBar) =
      ∑ q ∈ C.activeIneq xBar, rm.mu1 q • InnerProductSpace.toDual ℝ (PairSpace n)
        (pairVec (∇ (C.g q) xBar) 0) := by
    rw [← Finset.sum_coe_sort (C.activeIneq xBar) (fun q ↦
      rm.mu1 q • InnerProductSpace.toDual ℝ (PairSpace n) (pairVec (∇ (C.g q) xBar) 0))]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [show (C.regBranchNLP c eps xBar yBar).eqCon (Sum.inr (Sum.inl q)) =
            fun z ↦ C.g q.1 (fstVec z) from rfl, toDual_pairVec_grad]
  have he : ∑ i : {i : Fin n // i ∈ upperSet eps yBar},
        rm.mu2 i.1 • fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon
          (Sum.inr (Sum.inr (Sum.inl i)))) (pairVec xBar yBar) =
      -(∑ i ∈ upperSet eps yBar, rm.mu2 i •
        InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) := by
    have hcon : ∀ i : {i : Fin n // i ∈ upperSet eps yBar},
        rm.mu2 i.1 • fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon
          (Sum.inr (Sum.inr (Sum.inl i)))) (pairVec xBar yBar) =
        -(rm.mu2 i.1 • InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i.1)) := fun i ↦ by
      rw [show (C.regBranchNLP c eps xBar yBar).eqCon (Sum.inr (Sum.inr (Sum.inl i))) =
            fun z ↦ (1 + eps) - sndVec z i.1 from rfl, fderiv_upper_con, smul_neg]
    simp_rw [hcon, Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_coe_sort (upperSet eps yBar) (fun i ↦
      rm.mu2 i • InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i))
  have hu : ∑ u : {u : Unit // u ∈ C.sumActSet yBar},
        rm.mu3 • fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl u))))) (pairVec xBar yBar) =
      rm.mu3 • InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n)) := by
    have hcon : ∀ u : {u : Unit // u ∈ C.sumActSet yBar},
        fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl u))))) (pairVec xBar yBar) =
        InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n)) := fun _ ↦ by
      rw [show (C.regBranchNLP c eps xBar yBar).eqCon
            (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) =
            fun z ↦ (∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ)) from rfl, fderiv_sum_con]
    simp_rw [hcon]
    by_cases hact : ∑ i : Fin n, yBar i = (n : ℝ) - (C.s : ℝ)
    · have hun : Unique {u : Unit // u ∈ C.sumActSet yBar} :=
        { default := ⟨(), (C.mem_sumActSet_iff).2 hact⟩, uniq := fun ⟨(), _⟩ ↦ rfl }
      rw [Fintype.sum_unique]
    · have hemp : IsEmpty {u : Unit // u ∈ C.sumActSet yBar} :=
        ⟨fun u ↦ hact ((C.mem_sumActSet_iff).1 u.2)⟩
      rw [Fintype.sum_empty, hm.mu3_eq_zero_of_sum_ne hact, zero_smul]
  have hl : ∑ i : {i : Fin n // i ∈ a01 xBar yBar ∪ a00 xBar yBar},
        (if i.1 ∈ a01 xBar yBar then rm.sigma1 i.1 else rm.rho1 i.1) •
          fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) (pairVec xBar yBar) =
      (∑ i ∈ a01 xBar yBar, rm.sigma1 i •
        InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i)) +
      (∑ i ∈ a00 xBar yBar, rm.rho1 i •
        InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i)) := by
    have hcon : ∀ i : {i : Fin n // i ∈ a01 xBar yBar ∪ a00 xBar yBar},
        fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) (pairVec xBar yBar) =
        InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i.1) := fun i ↦ by
      rw [show (C.regBranchNLP c eps xBar yBar).eqCon
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) =
            fun z ↦ fstVec z i.1 from rfl, fderiv_fst_apply]
    simp_rw [hcon]
    rw [Finset.sum_coe_sort (a01 xBar yBar ∪ a00 xBar yBar)
        (fun i ↦ (if i ∈ a01 xBar yBar then rm.sigma1 i else rm.rho1 i) •
          InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i)),
      Finset.sum_union (disjoint_a01_a00 xBar yBar)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        have hnot : i ∉ a01 xBar yBar := Finset.disjoint_right.1 (disjoint_a01_a00 xBar yBar) hi
        simp only [hnot, ↓reduceIte]
  have hr : ∑ i : {i : Fin n // i ∈ a10 xBar yBar ∪ a00 xBar yBar},
        (if i.1 ∈ a10 xBar yBar then rm.sigma2 i.1 else rm.rho2 i.1) •
          fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) (pairVec xBar yBar) =
      (∑ i ∈ a10 xBar yBar, rm.sigma2 i •
        InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) +
      (∑ i ∈ a00 xBar yBar, rm.rho2 i •
        InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) := by
    have hcon : ∀ i : {i : Fin n // i ∈ a10 xBar yBar ∪ a00 xBar yBar},
        fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) (pairVec xBar yBar) =
        InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i.1) := fun i ↦ by
      rw [show (C.regBranchNLP c eps xBar yBar).eqCon
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) =
            fun z ↦ sndVec z i.1 from rfl, fderiv_snd_apply]
    simp_rw [hcon]
    rw [Finset.sum_coe_sort (a10 xBar yBar ∪ a00 xBar yBar)
        (fun i ↦ (if i ∈ a10 xBar yBar then rm.sigma2 i else rm.rho2 i) •
          InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)),
      Finset.sum_union (disjoint_a10_a00 xBar yBar)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        have hnot : i ∉ a10 xBar yBar := Finset.disjoint_right.1 (disjoint_a10_a00 xBar yBar) hi
        simp only [hnot, ↓reduceIte]
  rw [hp, hq, he, hu, hl, hr, Finset.sum_add_distrib]
  abel

end TStatDef
end CCOP

end TStationarity

/-! ### 2. Regularized Lagrangian, Tangent Space, Nondegeneracy, and T-Index -/

namespace CCOP
section RegLagrangianAndTangent
variable {n : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]

/-- The regularized Lagrangian $L^{\mathcal{R}}(x, y)$ at reference point `(xBar, yBar)` and
multipliers `rm`. -/
noncomputable def regLagrangian (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q)
    (z : PairSpace n) : ℝ :=
  C.regObj c z - (∑ p : P, rm.lam p * C.h p (fstVec z)) -
    (∑ q ∈ C.activeIneq xBar, rm.mu1 q * C.g q (fstVec z)) +
    (∑ i ∈ upperSet eps yBar, rm.mu2 i * (sndVec z i - (1 + eps))) -
    rm.mu3 * ((∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ))) -
    (∑ i ∈ a01 xBar yBar, rm.sigma1 i * fstVec z i) -
    (∑ i ∈ a10 xBar yBar, rm.sigma2 i * sndVec z i) -
    (∑ i ∈ a00 xBar yBar, (rm.rho1 i * fstVec z i + rm.rho2 i * sndVec z i))

theorem regLagrangian_def (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q) :
    C.regLagrangian c eps xBar yBar rm = fun z ↦
      C.regObj c z - (∑ p : P, rm.lam p * C.h p (fstVec z)) -
        (∑ q ∈ C.activeIneq xBar, rm.mu1 q * C.g q (fstVec z)) +
        (∑ i ∈ upperSet eps yBar, rm.mu2 i * (sndVec z i - (1 + eps))) -
        rm.mu3 * ((∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ))) -
        (∑ i ∈ a01 xBar yBar, rm.sigma1 i * fstVec z i) -
        (∑ i ∈ a10 xBar yBar, rm.sigma2 i * sndVec z i) -
        (∑ i ∈ a00 xBar yBar, (rm.rho1 i * fstVec z i + rm.rho2 i * sndVec z i)) := rfl

@[simp, grind =] theorem regLagrangian_apply (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q)
    (z : PairSpace n) :
    C.regLagrangian c eps xBar yBar rm z =
      C.regObj c z - (∑ p : P, rm.lam p * C.h p (fstVec z)) -
        (∑ q ∈ C.activeIneq xBar, rm.mu1 q * C.g q (fstVec z)) +
        (∑ i ∈ upperSet eps yBar, rm.mu2 i * (sndVec z i - (1 + eps))) -
        rm.mu3 * ((∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ))) -
        (∑ i ∈ a01 xBar yBar, rm.sigma1 i * fstVec z i) -
        (∑ i ∈ a10 xBar yBar, rm.sigma2 i * sndVec z i) -
        (∑ i ∈ a00 xBar yBar, (rm.rho1 i * fstVec z i + rm.rho2 i * sndVec z i)) := rfl

/-- Decomposition of `C.regLagrangian` into `C.lagrangian` composed with `fstVec` plus an
explicit affine function on `PairSpace n`. -/
theorem regLagrangian_eq_ccop_add_affine (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q)
    (hy : ∀ i, 0 ≤ yBar i) (z : PairSpace n) :
    C.regLagrangian c eps xBar yBar rm z =
      C.lagrangian xBar (rm.toCCOPMultipliers xBar yBar) (fstVec z) +
        (⟪c, sndVec z⟫_ℝ + (∑ i ∈ upperSet eps yBar, rm.mu2 i * (sndVec z i - (1 + eps))) -
          rm.mu3 * ((∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ))) -
          (∑ i ∈ a10 xBar yBar, rm.sigma2 i * sndVec z i) -
          (∑ i ∈ a00 xBar yBar, rm.rho2 i * sndVec z i)) := by
  rw [regLagrangian_apply, regObj_apply, lagrangian_apply,
    ← a01_union_a00_eq_vanishingSet hy, Finset.sum_union (disjoint_a01_a00 xBar yBar)]
  have h1 : ∑ i ∈ a01 xBar yBar, (rm.toCCOPMultipliers xBar yBar).gamma i * fstVec z i =
      ∑ i ∈ a01 xBar yBar, rm.sigma1 i * fstVec z i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  have h2 : ∑ i ∈ a00 xBar yBar, (rm.toCCOPMultipliers xBar yBar).gamma i * fstVec z i =
      ∑ i ∈ a00 xBar yBar, rm.rho1 i * fstVec z i :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hnot : i ∉ a01 xBar yBar := Finset.disjoint_right.1 (disjoint_a01_a00 xBar yBar) hi
      simp [hnot, hi]
  rw [h1, h2, Finset.sum_add_distrib, RegMultipliers.toCCOPMultipliers_lam,
    RegMultipliers.toCCOPMultipliers_mu]
  ring

private noncomputable def regAffinePart {n : ℕ} {P Q : Type*} (C : CCOP n P Q)
    (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q)
    (z : PairSpace n) : ℝ :=
  ⟪c, sndVec z⟫_ℝ + (∑ i ∈ upperSet eps yBar, rm.mu2 i * (sndVec z i - (1 + eps))) -
    rm.mu3 * ((∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ))) -
    (∑ i ∈ a10 xBar yBar, rm.sigma2 i * sndVec z i) -
    (∑ i ∈ a00 xBar yBar, rm.rho2 i * sndVec z i)

omit [Fintype P] [Fintype Q] in
private lemma hasFDerivAt_regAffinePart {n : ℕ} (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q) :
    ∃ ℓ : StrongDual ℝ (PairSpace n),
      ∀ z, HasFDerivAt (regAffinePart C c eps xBar yBar rm) ℓ z := by
  refine ⟨InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 c) +
      (∑ i ∈ upperSet eps yBar,
        rm.mu2 i • InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) -
      rm.mu3 • InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n)) -
      (∑ i ∈ a10 xBar yBar,
        rm.sigma2 i • InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) -
      (∑ i ∈ a00 xBar yBar,
        rm.rho2 i • InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)),
    fun z ↦ ?_⟩
  exact (((hasFDerivAt_const_inner_sndVec c z).fun_add
      (HasFDerivAt.fun_sum fun i _ ↦
        hasFDerivAt_const_mul_sndVec_sub (rm.mu2 i) (1 + eps) i z)).fun_sub
      (hasFDerivAt_const_mul_sum_sndVec_sub rm.mu3 ((n : ℝ) - (C.s : ℝ)) z)).fun_sub
      (HasFDerivAt.fun_sum fun i _ ↦
        hasFDerivAt_const_mul_sndVec_apply (rm.sigma2 i) i z) |>.fun_sub
      (HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_const_mul_sndVec_apply (rm.rho2 i) i z)

omit [Fintype P] [Fintype Q] in
private lemma contDiff_regAffinePart {n : ℕ} (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q) :
    ContDiff ℝ 2 (regAffinePart C c eps xBar yBar rm) := by
  unfold regAffinePart
  refine ((((contDiff_inner_const_sndVec 2 c).add
    (ContDiff.sum fun i _ ↦ contDiff_const.mul
      ((contDiff_sndVec_apply n 2 i).sub contDiff_const))).sub
    (contDiff_const.mul ((contDiff_sum_sndVec n 2).sub contDiff_const))).sub
    (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_sndVec_apply n 2 i))).sub
    (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_sndVec_apply n 2 i))

theorem contDiffAt_regLagrangian (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q)
    (hy : ∀ i, 0 ≤ yBar i) {z : PairSpace n} (hs : C.IsSmoothAt (fstVec z)) :
    ContDiffAt ℝ 2 (C.regLagrangian c eps xBar yBar rm) z := by
  have heq : C.regLagrangian c eps xBar yBar rm =
      fun w ↦ C.lagrangian xBar (rm.toCCOPMultipliers xBar yBar) (fstVec w) +
        regAffinePart C c eps xBar yBar rm w :=
    funext fun w ↦ by
      simpa only [regAffinePart] using C.regLagrangian_eq_ccop_add_affine c eps xBar yBar rm hy w
  rw [heq]
  exact (contDiffAt_comp_fstVec (C.contDiffAt_lagrangian xBar _ hs)).add
    (contDiff_regAffinePart C c eps xBar yBar rm).contDiffAt

/-- The regularized Lagrangian coincides with the branch NLP Lagrangian evaluated at
`rm.toRegBranchMult C eps xBar yBar`. -/
theorem IsTStationaryAt.regLagrangian_eq_regBranchNLP_lagrangian {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)}
    {rm : RegMultipliers n P Q} (hm : C.IsTStationaryAt c eps xBar yBar rm)
    (z : PairSpace n) :
    C.regLagrangian c eps xBar yBar rm z =
      (C.regBranchNLP c eps xBar yBar).lagrangian z
        (rm.toRegBranchMult C eps xBar yBar) isEmptyElim := by
  classical
  rw [regLagrangian_apply, Optimization.NonlinearProgram.lagrangian_apply,
    Fintype.sum_empty (ι := Empty), sub_zero, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [regBranchNLP_obj, RegMultipliers.toRegBranchMult, Sum.elim_inl, Sum.elim_inr,
    regBranchNLP_eqCon_p, regBranchNLP_eqCon_q, regBranchNLP_eqCon_upper,
    regBranchNLP_eqCon_sum, regBranchNLP_eqCon_fst, regBranchNLP_eqCon_snd]
  have hq : ∑ q : {q : Q // q ∈ C.activeIneq xBar}, rm.mu1 q.1 * C.g q.1 (fstVec z) =
      ∑ q ∈ C.activeIneq xBar, rm.mu1 q * C.g q (fstVec z) :=
    Finset.sum_coe_sort (C.activeIneq xBar) (fun q ↦ rm.mu1 q * C.g q (fstVec z))
  have he : ∑ i : {i : Fin n // i ∈ upperSet eps yBar},
        rm.mu2 i.1 * ((1 + eps) - sndVec z i.1) =
      -(∑ i ∈ upperSet eps yBar, rm.mu2 i * (sndVec z i - (1 + eps))) := by
    rw [Finset.sum_coe_sort (upperSet eps yBar) (fun i ↦ rm.mu2 i * ((1 + eps) - sndVec z i)),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hu : ∑ _u : {u : Unit // u ∈ C.sumActSet yBar},
        rm.mu3 * ((∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ))) =
      rm.mu3 * ((∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ))) := by
    by_cases hact : ∑ i : Fin n, yBar i = (n : ℝ) - (C.s : ℝ)
    · have hun : Unique {u : Unit // u ∈ C.sumActSet yBar} :=
        { default := ⟨(), (C.mem_sumActSet_iff).2 hact⟩, uniq := fun ⟨(), _⟩ ↦ rfl }
      rw [Fintype.sum_unique]
    · have hemp : IsEmpty {u : Unit // u ∈ C.sumActSet yBar} :=
        ⟨fun u ↦ hact ((C.mem_sumActSet_iff).1 u.2)⟩
      rw [Fintype.sum_empty, hm.mu3_eq_zero_of_sum_ne hact, zero_mul]
  have hl : ∑ i : {i : Fin n // i ∈ a01 xBar yBar ∪ a00 xBar yBar},
        (if i.1 ∈ a01 xBar yBar then rm.sigma1 i.1 else rm.rho1 i.1) * fstVec z i.1 =
      (∑ i ∈ a01 xBar yBar, rm.sigma1 i * fstVec z i) +
        (∑ i ∈ a00 xBar yBar, rm.rho1 i * fstVec z i) := by
    rw [Finset.sum_coe_sort (a01 xBar yBar ∪ a00 xBar yBar)
        (fun i ↦ (if i ∈ a01 xBar yBar then rm.sigma1 i else rm.rho1 i) * fstVec z i),
      Finset.sum_union (disjoint_a01_a00 xBar yBar)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        have hnot : i ∉ a01 xBar yBar := Finset.disjoint_right.1 (disjoint_a01_a00 xBar yBar) hi
        simp only [hnot, ↓reduceIte]
  have hr : ∑ i : {i : Fin n // i ∈ a10 xBar yBar ∪ a00 xBar yBar},
        (if i.1 ∈ a10 xBar yBar then rm.sigma2 i.1 else rm.rho2 i.1) * sndVec z i.1 =
      (∑ i ∈ a10 xBar yBar, rm.sigma2 i * sndVec z i) +
        (∑ i ∈ a00 xBar yBar, rm.rho2 i * sndVec z i) := by
    rw [Finset.sum_coe_sort (a10 xBar yBar ∪ a00 xBar yBar)
        (fun i ↦ (if i ∈ a10 xBar yBar then rm.sigma2 i else rm.rho2 i) * sndVec z i),
      Finset.sum_union (disjoint_a10_a00 xBar yBar)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        have hnot : i ∉ a10 xBar yBar := Finset.disjoint_right.1 (disjoint_a10_a00 xBar yBar) hi
        simp only [hnot, ↓reduceIte]
  rw [hq, he, hu, hl, hr, Finset.sum_add_distrib]
  ring

omit [Fintype P] [Fintype Q] in
/-- The tangent space $\mathcal{T}^{\mathcal{R}}_{(\bar x, \bar y)}$ of
$\mathcal{R}(c, \varepsilon)$ at `(xBar, yBar)`. -/
noncomputable def regTangentSpace (C : CCOP n P Q) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) : Submodule ℝ (PairSpace n) where
  carrier := {ξ : PairSpace n |
    (∀ p : P, fderiv ℝ (C.h p) xBar (fstVec ξ) = 0) ∧
    (∀ q : Q, C.g q xBar = 0 → fderiv ℝ (C.g q) xBar (fstVec ξ) = 0) ∧
    (∀ i : Fin n, yBar i = 1 + eps → sndVec ξ i = 0) ∧
    (∑ i : Fin n, yBar i = (n : ℝ) - (C.s : ℝ) → ∑ i : Fin n, sndVec ξ i = 0) ∧
    (∀ i : Fin n, i ∈ a00 xBar yBar ∪ a01 xBar yBar → fstVec ξ i = 0) ∧
    (∀ i : Fin n, i ∈ a00 xBar yBar ∪ a10 xBar yBar → sndVec ξ i = 0)}
  add_mem' {a b} ha hb :=
    have hfa : fstVec (a + b) = fstVec a + fstVec b := by ext i; rfl
    ⟨fun p ↦ by rw [hfa, map_add, ha.1 p, hb.1 p, add_zero],
      fun q hq ↦ by rw [hfa, map_add, ha.2.1 q hq, hb.2.1 q hq, add_zero],
      fun i hi ↦ by
        change a.ofLp (Sum.inr i) + b.ofLp (Sum.inr i) = 0
        rw [show a.ofLp (Sum.inr i) = 0 from ha.2.2.1 i hi,
          show b.ofLp (Sum.inr i) = 0 from hb.2.2.1 i hi, add_zero],
      fun hs ↦ by
        have hsum : (∑ i : Fin n, sndVec (a + b) i) =
            (∑ i : Fin n, sndVec a i) + (∑ i : Fin n, sndVec b i) := by
          rw [← Finset.sum_add_distrib]; rfl
        rw [hsum, ha.2.2.2.1 hs, hb.2.2.2.1 hs, add_zero],
      fun i hi ↦ by
        change a.ofLp (Sum.inl i) + b.ofLp (Sum.inl i) = 0
        rw [show a.ofLp (Sum.inl i) = 0 from ha.2.2.2.2.1 i hi,
          show b.ofLp (Sum.inl i) = 0 from hb.2.2.2.2.1 i hi, add_zero],
      fun i hi ↦ by
        change a.ofLp (Sum.inr i) + b.ofLp (Sum.inr i) = 0
        rw [show a.ofLp (Sum.inr i) = 0 from ha.2.2.2.2.2 i hi,
          show b.ofLp (Sum.inr i) = 0 from hb.2.2.2.2.2 i hi, add_zero]⟩
  zero_mem' := ⟨fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ rfl,
    fun _ ↦ by simp, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  smul_mem' r {a} ha :=
    have hfs : fstVec (r • a) = r • fstVec a := by ext i; rfl
    ⟨fun p ↦ by rw [hfs, map_smul, ha.1 p, smul_zero],
      fun q hq ↦ by rw [hfs, map_smul, ha.2.1 q hq, smul_zero],
      fun i hi ↦ by
        change r * a.ofLp (Sum.inr i) = 0
        rw [show a.ofLp (Sum.inr i) = 0 from ha.2.2.1 i hi, mul_zero],
      fun hs ↦ by
        have hsum : (∑ i : Fin n, sndVec (r • a) i) = r * ∑ i : Fin n, sndVec a i := by
          rw [Finset.mul_sum]; rfl
        rw [hsum, ha.2.2.2.1 hs, mul_zero],
      fun i hi ↦ by
        change r * a.ofLp (Sum.inl i) = 0
        rw [show a.ofLp (Sum.inl i) = 0 from ha.2.2.2.2.1 i hi, mul_zero],
      fun i hi ↦ by
        change r * a.ofLp (Sum.inr i) = 0
        rw [show a.ofLp (Sum.inr i) = 0 from ha.2.2.2.2.2 i hi, mul_zero]⟩

omit [Fintype P] [Fintype Q] in
@[simp, grind =] theorem mem_regTangentSpace_iff (C : CCOP n P Q) (eps : ℝ)
    {xBar yBar : EuclideanSpace ℝ (Fin n)} {ξ : PairSpace n} :
    ξ ∈ C.regTangentSpace eps xBar yBar ↔
      (∀ p : P, fderiv ℝ (C.h p) xBar (fstVec ξ) = 0) ∧
      (∀ q : Q, C.g q xBar = 0 → fderiv ℝ (C.g q) xBar (fstVec ξ) = 0) ∧
      (∀ i : Fin n, yBar i = 1 + eps → sndVec ξ i = 0) ∧
      (∑ i : Fin n, yBar i = (n : ℝ) - (C.s : ℝ) → ∑ i : Fin n, sndVec ξ i = 0) ∧
      (∀ i : Fin n, i ∈ a00 xBar yBar ∪ a01 xBar yBar → fstVec ξ i = 0) ∧
      (∀ i : Fin n, i ∈ a00 xBar yBar ∪ a10 xBar yBar → sndVec ξ i = 0) := Iff.rfl

/-- Ambient second derivative bilinear form of `C.regLagrangian` at `(xBar, yBar)`. -/
noncomputable def regHessianBilin (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q) :
    LinearMap.BilinForm ℝ (PairSpace n) :=
  sndDerivBilin (C.regLagrangian c eps xBar yBar rm) (pairVec xBar yBar)

@[simp, grind =] theorem regHessianBilin_apply (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q)
    (u v : PairSpace n) :
    C.regHessianBilin c eps xBar yBar rm u v =
      fderiv ℝ (fderiv ℝ (C.regLagrangian c eps xBar yBar rm)) (pairVec xBar yBar) u v := rfl

/-- Second derivative of `C.regLagrangian` depends only on the `x`-components and agrees with
`C.hessianBilin`. -/
theorem regHessianBilin_eq_ccop (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q)
    (hy : ∀ i, 0 ≤ yBar i) (hs : C.IsSmoothAt xBar)
    (ξ₁ η₁ ξ₂ η₂ : EuclideanSpace ℝ (Fin n)) :
    C.regHessianBilin c eps xBar yBar rm (pairVec ξ₁ η₁) (pairVec ξ₂ η₂) =
      C.hessianBilin xBar (rm.toCCOPMultipliers xBar yBar) ξ₁ ξ₂ := by
  have heq : C.regLagrangian c eps xBar yBar rm =
      fun w ↦ C.lagrangian xBar (rm.toCCOPMultipliers xBar yBar) (fstVec w) +
        regAffinePart C c eps xBar yBar rm w :=
    funext fun w ↦ by
      simpa only [regAffinePart] using C.regLagrangian_eq_ccop_add_affine c eps xBar yBar rm hy w
  obtain ⟨ℓ, hA⟩ := hasFDerivAt_regAffinePart C c eps xBar yBar rm
  rw [regHessianBilin_apply, heq, hessianBilin_apply]
  exact fderiv_fderiv_comp_fstVec_add_affine (C.contDiffAt_lagrangian xBar _ hs) hA

/-- Restricted second derivative
$D^2 L^{\mathcal{R}}(\bar x, \bar y)\restriction_{\mathcal{T}^{\mathcal{R}}_{(\bar x, \bar y)}}$. -/
noncomputable def regHessianRestricted (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q) :
    LinearMap.BilinForm ℝ (C.regTangentSpace eps xBar yBar) :=
  (C.regHessianBilin c eps xBar yBar rm).restrict (C.regTangentSpace eps xBar yBar)

@[simp, grind =] theorem regHessianRestricted_apply (C : CCOP n P Q)
    (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n))
    (rm : RegMultipliers n P Q) (u v : C.regTangentSpace eps xBar yBar) :
    C.regHessianRestricted c eps xBar yBar rm u v =
      C.regHessianBilin c eps xBar yBar rm u.1 v.1 := rfl

theorem isSymm_regHessianRestricted {C : CCOP n P Q} (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    {xBar yBar : EuclideanSpace ℝ (Fin n)} (rm : RegMultipliers n P Q)
    (hy : ∀ i, 0 ≤ yBar i) (hs : C.IsSmoothAt xBar) :
    (C.regHessianRestricted c eps xBar yBar rm).IsSymm :=
  LinearMap.BilinForm.isSymm_iff.2 ⟨fun u v ↦
    (isSymm_sndDerivBilin (C.contDiffAt_regLagrangian c eps xBar yBar rm hy
      (by simpa only [fstVec_pairVec] using hs))).eq u.1 v.1⟩

/-- Nondegenerate T-stationarity (NDT1–NDT4) at `(x, y, rm)` (Definition 7). -/
def IsNondegenerateTStatAt (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q) : Prop :=
  C.IsTStationaryAt c eps x y rm ∧
    C.HasMPOCLICQ eps x y ∧
    ((∀ q ∈ C.activeIneq x, 0 < rm.mu1 q) ∧
      (∀ i ∈ upperSet eps y, 0 < rm.mu2 i) ∧
      (∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ) → 0 < rm.mu3)) ∧
    (∀ i ∈ a00 x y, rm.rho1 i ≠ 0 ∧ rm.rho2 i < 0) ∧
    (C.regHessianRestricted c eps x y rm).Nondegenerate

theorem isNondegenerateTStatAt_def (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q) :
    C.IsNondegenerateTStatAt c eps x y rm = (C.IsTStationaryAt c eps x y rm ∧
      C.HasMPOCLICQ eps x y ∧
      ((∀ q ∈ C.activeIneq x, 0 < rm.mu1 q) ∧
        (∀ i ∈ upperSet eps y, 0 < rm.mu2 i) ∧
        (∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ) → 0 < rm.mu3)) ∧
      (∀ i ∈ a00 x y, rm.rho1 i ≠ 0 ∧ rm.rho2 i < 0) ∧
      (C.regHessianRestricted c eps x y rm).Nondegenerate) := rfl

theorem IsNondegenerateTStatAt.isTStationaryAt {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsNondegenerateTStatAt c eps x y rm) : C.IsTStationaryAt c eps x y rm := h.1

theorem IsNondegenerateTStatAt.hasMPOCLICQ {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsNondegenerateTStatAt c eps x y rm) : C.HasMPOCLICQ eps x y := h.2.1

theorem IsNondegenerateTStatAt.mu1_pos {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsNondegenerateTStatAt c eps x y rm) {q : Q} (hq : q ∈ C.activeIneq x) :
    0 < rm.mu1 q := h.2.2.1.1 q hq

theorem IsNondegenerateTStatAt.mu2_pos {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsNondegenerateTStatAt c eps x y rm) {i : Fin n} (hi : i ∈ upperSet eps y) :
    0 < rm.mu2 i := h.2.2.1.2.1 i hi

theorem IsNondegenerateTStatAt.mu3_pos {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsNondegenerateTStatAt c eps x y rm)
    (hsum : ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)) : 0 < rm.mu3 := h.2.2.1.2.2 hsum

theorem IsNondegenerateTStatAt.rho_nonzero {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (h : C.IsNondegenerateTStatAt c eps x y rm) {i : Fin n} (hi : i ∈ a00 x y) :
    rm.rho1 i ≠ 0 ∧ rm.rho2 i < 0 := h.2.2.2.1 i hi

theorem IsNondegenerateTStatAt.hessian_nondegenerate {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {rm : RegMultipliers n P Q} (h : C.IsNondegenerateTStatAt c eps x y rm) :
    (C.regHessianRestricted c eps x y rm).Nondegenerate := h.2.2.2.2

/-- A point `(x, y)` is nondegenerate T-stationary for $\mathcal{R}(c, \varepsilon)$ if NDT1–NDT4
hold for some multipliers `rm`. -/
def IsNondegenerateTStat (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ rm : RegMultipliers n P Q, C.IsNondegenerateTStatAt c eps x y rm

theorem isNondegenerateTStat_def (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    C.IsNondegenerateTStat c eps x y =
      ∃ rm : RegMultipliers n P Q, C.IsNondegenerateTStatAt c eps x y rm := rfl

@[simp, grind =] theorem isNondegenerateTStat_iff (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    C.IsNondegenerateTStat c eps x y ↔
      ∃ rm : RegMultipliers n P Q, C.IsNondegenerateTStatAt c eps x y rm := Iff.rfl

theorem IsNondegenerateTStatAt.isNondegenerateTStat {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {rm : RegMultipliers n P Q} (h : C.IsNondegenerateTStatAt c eps x y rm) :
    C.IsNondegenerateTStat c eps x y := ⟨rm, h⟩

theorem IsNondegenerateTStat.isTStationary {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} (h : C.IsNondegenerateTStat c eps x y) :
    C.IsTStationary c eps x y := let ⟨rm, hm⟩ := h; ⟨rm, hm.isTStationaryAt⟩

theorem IsNondegenerateTStat.hasMPOCLICQ {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)} (h : C.IsNondegenerateTStat c eps x y) :
    C.HasMPOCLICQ eps x y := let ⟨_, hm⟩ := h; hm.hasMPOCLICQ

theorem isNondegenerateTStat_iff_of_isTStationaryAt {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {rm : RegMultipliers n P Q} (hm : C.IsTStationaryAt c eps x y rm) :
    C.IsNondegenerateTStat c eps x y ↔ C.IsNondegenerateTStatAt c eps x y rm :=
  ⟨fun ⟨_, hm'⟩ ↦ by rwa [hm.unique_of_hasMPOCLICQ hm'.hasMPOCLICQ hm'.isTStationaryAt],
    fun h ↦ ⟨rm, h⟩⟩

/-- Condition NDT5 (Definition 7): if $a_{00}(x, y) \ne \emptyset$, then $\bar\sigma_{1,i} \ne 0$
for all $i \in a_{01}(x, y)$. -/
def SatisfiesNDT5At {n : ℕ} {P Q : Type*} (x y : EuclideanSpace ℝ (Fin n))
    (rm : RegMultipliers n P Q) : Prop :=
  (a00 x y).Nonempty → ∀ i ∈ a01 x y, rm.sigma1 i ≠ 0

theorem satisfiesNDT5At_def {n : ℕ} {P Q : Type*} (x y : EuclideanSpace ℝ (Fin n))
    (rm : RegMultipliers n P Q) :
    SatisfiesNDT5At x y rm = ((a00 x y).Nonempty → ∀ i ∈ a01 x y, rm.sigma1 i ≠ 0) := rfl

@[simp, grind =] theorem satisfiesNDT5At_iff {n : ℕ} {P Q : Type*}
    (x y : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q) :
    SatisfiesNDT5At x y rm ↔ ((a00 x y).Nonempty → ∀ i ∈ a01 x y, rm.sigma1 i ≠ 0) := Iff.rfl

/-- Point-level NDT5 predicate requiring every T-stationarity multiplier tuple at `(x, y)` to
satisfy `SatisfiesNDT5At`. -/
def SatisfiesNDT5 (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ rm : RegMultipliers n P Q, C.IsTStationaryAt c eps x y rm → SatisfiesNDT5At x y rm

theorem satisfiesNDT5_def (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    C.SatisfiesNDT5 c eps x y =
      ∀ rm : RegMultipliers n P Q, C.IsTStationaryAt c eps x y rm → SatisfiesNDT5At x y rm := rfl

/-- The quadratic index ($QI$) at `(xBar, yBar, rm)` (Definition 8). -/
noncomputable def regQuadraticIndex (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q) : ℕ :=
  _root_.sigNeg (C.regHessianRestricted c eps xBar yBar rm).toQuadraticMap

theorem regQuadraticIndex_def (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q) :
    C.regQuadraticIndex c eps xBar yBar rm =
      _root_.sigNeg (C.regHessianRestricted c eps xBar yBar rm).toQuadraticMap := rfl

/-- The biactive index ($BI$) at `(xBar, yBar)`: cardinality of $a_{00}(\bar x, \bar y)$
(Definition 8). -/
noncomputable def biactiveIndex {n : ℕ} (xBar yBar : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (a00 xBar yBar).card

theorem biactiveIndex_def {n : ℕ} (xBar yBar : EuclideanSpace ℝ (Fin n)) :
    biactiveIndex xBar yBar = (a00 xBar yBar).card := rfl

omit [Fintype P] [Fintype Q] in
/-- The T-index ($TI = QI + BI$) at `(xBar, yBar, rm)` (Definition 8). -/
noncomputable def tIndex (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q) : ℕ :=
  C.regQuadraticIndex c eps xBar yBar rm + biactiveIndex xBar yBar

theorem tIndex_def (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q) :
    C.tIndex c eps xBar yBar rm =
      C.regQuadraticIndex c eps xBar yBar rm + biactiveIndex xBar yBar := rfl

/-- Spectral characterization of `regQuadraticIndex` via negative eigenvalues in any orthonormal
basis of `C.regTangentSpace eps xBar yBar`. -/
theorem regQuadraticIndex_eq_card_neg_eigenvalues {I : Type*} [Fintype I] [DecidableEq I]
    {C : CCOP n P Q} (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    {xBar yBar : EuclideanSpace ℝ (Fin n)} (rm : RegMultipliers n P Q)
    (hy : ∀ i, 0 ≤ yBar i) (hs : C.IsSmoothAt xBar)
    (b : OrthonormalBasis I ℝ (C.regTangentSpace eps xBar yBar)) :
    C.regQuadraticIndex c eps xBar yBar rm =
      (Finset.univ.filter fun i : I ↦
        (isHermitian_toMatrix_restrict
          (isSymm_sndDerivBilin (C.contDiffAt_regLagrangian c eps xBar yBar rm hy
            (z := pairVec xBar yBar) (by simpa only [fstVec_pairVec] using hs)))
          (C.regTangentSpace eps xBar yBar) b).eigenvalues i < 0).card :=
  sigNeg_restrict_eq_card_neg_eigenvalues
    (isSymm_sndDerivBilin (C.contDiffAt_regLagrangian c eps xBar yBar rm hy
      (z := pairVec xBar yBar) (by simpa only [fstVec_pairVec] using hs)))
    (C.regTangentSpace eps xBar yBar) b

theorem isPosSemidef_regHessianRestricted_iff_regQuadraticIndex_eq_zero {C : CCOP n P Q}
    (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ) {xBar yBar : EuclideanSpace ℝ (Fin n)}
    (rm : RegMultipliers n P Q) :
    (∀ u : C.regTangentSpace eps xBar yBar,
      0 ≤ C.regHessianRestricted c eps xBar yBar rm u u) ↔
      C.regQuadraticIndex c eps xBar yBar rm = 0 := by
  simpa [regQuadraticIndex_def, LinearMap.BilinMap.toQuadraticMap_apply] using
    QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero
      (C.regHessianRestricted c eps xBar yBar rm).toQuadraticMap

end RegLagrangianAndTangent
end CCOP

/-! ### 3. Lemma 1 (Auxiliary $y$-Variables) and Tangent-Space Collapse -/

namespace CCOP
section LemmaOneAndCollapse
variable {n : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]

/-- **Lemma 1(a) (positivity of $\bar\mu_3$)**: under Assumption 1, any T-stationary point of
$\mathcal{R}(c, \varepsilon)$ has $\bar\mu_3 > 0$. -/
theorem IsTStationaryAt.mu3_pos_of_isAssump1 {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (hs : C.s < n) (heps0 : 0 ≤ eps) (ha : C.IsAssump1 c eps)
    (hm : C.IsTStationaryAt c eps xBar yBar rm) : 0 < rm.mu3 := by
  by_contra hle
  push Not at hle
  have hmu3 : rm.mu3 = 0 := le_antisymm hle hm.mu3_nonneg
  have ha01_sub : a01 xBar yBar ⊆ upperSet eps yBar := by
    intro k hk
    have hck := hm.snd_coord_eq k
    have hnot10 : k ∉ a10 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a10 xBar yBar) hk
    have hnot00 : k ∉ a00 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a00 xBar yBar) hk
    by_contra hnotE
    simp only [hnotE, hnot10, hnot00, ↓reduceIte, hmu3, neg_zero, add_zero] at hck
    linarith [ha.c_pos k]
  have hE_empty : upperSet eps yBar = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    have hck := hm.snd_coord_eq k
    have hk01 : k ∈ a01 xBar yBar :=
      hm.isRegFeasible.upperSet_subset_a01 (by linarith) hk
    have hnot10 : k ∉ a10 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a10 xBar yBar) hk01
    have hnot00 : k ∉ a00 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a00 xBar yBar) hk01
    simp only [hk, hnot10, hnot00, ↓reduceIte, hmu3, add_zero] at hck
    linarith [ha.c_pos k, hm.mu2_nonneg hk]
  have ha01_empty : a01 xBar yBar = ∅ :=
    Finset.subset_empty.1 (hE_empty ▸ ha01_sub)
  have hsum_zero : ∑ i : Fin n, yBar i = 0 := by
    rw [hm.isRegFeasible.sum_snd_eq_sum_a01, ha01_empty, Finset.sum_empty]
  have hns : (0 : ℝ) < (n : ℝ) - (C.s : ℝ) := by
    have : (C.s : ℝ) < (n : ℝ) := Nat.cast_lt.2 hs
    linarith
  linarith [hm.isRegFeasible.sum_ge]

/-- **Lemma 1(a) (active sum constraint)**: under Assumption 1, any T-stationary point
$(\bar x, \bar y)$ satisfies $\sum_{i=1}^n \bar y_i = n - s$. -/
theorem IsTStationaryAt.sum_y_eq_of_isAssump1 {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (hs : C.s < n) (heps0 : 0 ≤ eps) (ha : C.IsAssump1 c eps)
    (hm : C.IsTStationaryAt c eps xBar yBar rm) :
    ∑ i : Fin n, yBar i = (n : ℝ) - (C.s : ℝ) := by
  have hpos := hm.mu3_pos_of_isAssump1 hs heps0 ha
  have hsub : (∑ i : Fin n, yBar i) - ((n : ℝ) - (C.s : ℝ)) = 0 :=
    (_root_.mul_eq_zero.1 hm.mu3_compl).resolve_left hpos.ne'
  exact sub_eq_zero.1 hsub

/-- **Lemma 1(b)**: under Assumption 1 with $\varepsilon > 0$, any T-stationary point
$(\bar x, \bar y)$ has $|a_{01}(\bar x, \bar y)| = n - s$. -/
theorem IsTStationaryAt.card_a01_eq_of_isAssump1 {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)}
    {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)} {rm : RegMultipliers n P Q}
    (hs : C.s < n) (heps0 : 0 < eps) (ha : C.IsAssump1 c eps)
    (hm : C.IsTStationaryAt c eps xBar yBar rm) :
    (a01 xBar yBar).card = n - C.s := by
  have hns : (0 : ℝ) < (n : ℝ) - (C.s : ℝ) := by
    have : (C.s : ℝ) < (n : ℝ) := Nat.cast_lt.2 hs
    linarith
  have hsum := hm.sum_y_eq_of_isAssump1 hs heps0.le ha
  have hge : n - C.s ≤ (a01 xBar yBar).card := by
    by_contra hlt
    push Not at hlt
    have hle_nat : (a01 xBar yBar).card ≤ n - C.s - 1 := by omega
    have hle_real : ((a01 xBar yBar).card : ℝ) ≤ (n : ℝ) - (C.s : ℝ) - 1 := by
      have hcast : ((a01 xBar yBar).card : ℝ) ≤ ((n - C.s - 1 : ℕ) : ℝ) := Nat.cast_le.2 hle_nat
      have h1 : 1 ≤ n - C.s := by omega
      rw [Nat.cast_sub h1, Nat.cast_sub hs.le, Nat.cast_one] at hcast
      exact hcast
    have hsum_le : ∑ i : Fin n, yBar i ≤ ((a01 xBar yBar).card : ℝ) * (1 + eps) := by
      rw [hm.isRegFeasible.sum_snd_eq_sum_a01]
      calc
        ∑ i ∈ a01 xBar yBar, yBar i ≤ ∑ _i ∈ a01 xBar yBar, (1 + eps) :=
          Finset.sum_le_sum fun i _ ↦ hm.isRegFeasible.y_le i
        _ = ((a01 xBar yBar).card : ℝ) * (1 + eps) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hprod : ((a01 xBar yBar).card : ℝ) * (1 + eps) ≤
        ((n : ℝ) - (C.s : ℝ) - 1) * (1 + 1 / ((n : ℝ) - (C.s : ℝ))) := by
      refine mul_le_mul hle_real (by linarith [ha.eps_le]) (by linarith) ?_
      have : (0 : ℝ) ≤ ((a01 xBar yBar).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hid : ((n : ℝ) - (C.s : ℝ) - 1) * (1 + 1 / ((n : ℝ) - (C.s : ℝ))) =
        (n : ℝ) - (C.s : ℝ) - 1 / ((n : ℝ) - (C.s : ℝ)) := by
      field_simp [hns.ne']; ring
    have hinv : 0 < 1 / ((n : ℝ) - (C.s : ℝ)) := one_div_pos.2 hns
    linarith
  have hle : (a01 xBar yBar).card ≤ n - C.s := by
    by_contra hgt
    push Not at hgt
    have hdiff_le : (a01 xBar yBar \ upperSet eps yBar).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      rw [Finset.mem_sdiff] at hi hj
      have hci : c i = rm.mu3 := by
        have hck := hm.snd_coord_eq i
        have hnot10 : i ∉ a10 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a10 xBar yBar) hi.1
        have hnot00 : i ∉ a00 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a00 xBar yBar) hi.1
        simpa only [hi.2, hnot10, hnot00, ↓reduceIte, neg_zero, zero_add, add_zero] using hck
      have hcj : c j = rm.mu3 := by
        have hck := hm.snd_coord_eq j
        have hnot10 : j ∉ a10 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a10 xBar yBar) hj.1
        have hnot00 : j ∉ a00 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a00 xBar yBar) hj.1
        simpa only [hj.2, hnot10, hnot00, ↓reduceIte, neg_zero, zero_add, add_zero] using hck
      exact ha.c_injective (hci.trans hcj.symm)
    have hsub : upperSet eps yBar ⊆ a01 xBar yBar :=
      hm.isRegFeasible.upperSet_subset_a01 (by linarith)
    have hcard_split : (a01 xBar yBar \ upperSet eps yBar).card + (upperSet eps yBar).card =
        (a01 xBar yBar).card := Finset.card_sdiff_add_card_eq_card hsub
    have hE_ge : n - C.s ≤ (upperSet eps yBar).card := by omega
    have hsum_ge : ((upperSet eps yBar).card : ℝ) * (1 + eps) ≤ ∑ i : Fin n, yBar i := by
      rw [hm.isRegFeasible.sum_snd_eq_sum_a01]
      calc
        ((upperSet eps yBar).card : ℝ) * (1 + eps) = ∑ _i ∈ upperSet eps yBar, (1 + eps) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i ∈ upperSet eps yBar, yBar i :=
          Finset.sum_congr rfl fun i hi ↦ ((mem_upperSet_iff).1 hi).symm
        _ ≤ ∑ i ∈ a01 xBar yBar, yBar i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hm.isRegFeasible.y_nonneg i
    have hcast : (n : ℝ) - (C.s : ℝ) ≤ ((upperSet eps yBar).card : ℝ) := by
      rw [← Nat.cast_sub hs.le]; exact Nat.cast_le.2 hE_ge
    have hprod : ((n : ℝ) - (C.s : ℝ)) * (1 + eps) ≤ ((upperSet eps yBar).card : ℝ) * (1 + eps) :=
      mul_le_mul_of_nonneg_right hcast (by linarith)
    have hpos : 0 < ((n : ℝ) - (C.s : ℝ)) * eps := mul_pos hns heps0
    linarith
  exact le_antisymm hle hge

/-- **Lemma 1(c)**: under Assumption 1 with $\varepsilon > 0$, at any T-stationary point
$(\bar x, \bar y)$, $|\mathcal{E}(\bar y)| = n - s - 1$, there is a unique index
$i^* \in a_{01}(\bar x, \bar y) \setminus \mathcal{E}(\bar y)$ with
$\bar y_{i^*} = 1 - (n - s - 1)\varepsilon$, and $s$ components of $\bar y$ vanish. -/
theorem IsTStationaryAt.card_upperSet_and_unique_middle_of_isAssump1 {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)}
    {rm : RegMultipliers n P Q} (hs : C.s < n) (heps0 : 0 < eps) (ha : C.IsAssump1 c eps)
    (hm : C.IsTStationaryAt c eps xBar yBar rm) :
    (upperSet eps yBar).card = n - C.s - 1 ∧
      ∃! iStar : Fin n, iStar ∈ a01 xBar yBar ∧ iStar ∉ upperSet eps yBar ∧
        yBar iStar = 1 - ((n - C.s - 1 : ℕ) : ℝ) * eps := by
  have hns : (0 : ℝ) < (n : ℝ) - (C.s : ℝ) := by
    have : (C.s : ℝ) < (n : ℝ) := Nat.cast_lt.2 hs
    linarith
  have hsum := hm.sum_y_eq_of_isAssump1 hs heps0.le ha
  have ha01 := hm.card_a01_eq_of_isAssump1 hs heps0 ha
  have hsub : upperSet eps yBar ⊆ a01 xBar yBar :=
    hm.isRegFeasible.upperSet_subset_a01 (by linarith)
  have hdiff_le : (a01 xBar yBar \ upperSet eps yBar).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    rw [Finset.mem_sdiff] at hi hj
    have hci : c i = rm.mu3 := by
      have hck := hm.snd_coord_eq i
      have hnot10 : i ∉ a10 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a10 xBar yBar) hi.1
      have hnot00 : i ∉ a00 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a00 xBar yBar) hi.1
      simpa only [hi.2, hnot10, hnot00, ↓reduceIte, neg_zero, zero_add, add_zero] using hck
    have hcj : c j = rm.mu3 := by
      have hck := hm.snd_coord_eq j
      have hnot10 : j ∉ a10 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a10 xBar yBar) hj.1
      have hnot00 : j ∉ a00 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a00 xBar yBar) hj.1
      simpa only [hj.2, hnot10, hnot00, ↓reduceIte, neg_zero, zero_add, add_zero] using hck
    exact ha.c_injective (hci.trans hcj.symm)
  have hcard_split : (a01 xBar yBar \ upperSet eps yBar).card + (upperSet eps yBar).card =
      (a01 xBar yBar).card := Finset.card_sdiff_add_card_eq_card hsub
  have hE_ne : (upperSet eps yBar).card ≠ n - C.s := by
    intro heq
    have hsum_ge : ((upperSet eps yBar).card : ℝ) * (1 + eps) ≤ ∑ i : Fin n, yBar i := by
      rw [hm.isRegFeasible.sum_snd_eq_sum_a01]
      calc
        ((upperSet eps yBar).card : ℝ) * (1 + eps) = ∑ _i ∈ upperSet eps yBar, (1 + eps) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i ∈ upperSet eps yBar, yBar i :=
          Finset.sum_congr rfl fun i hi ↦ ((mem_upperSet_iff).1 hi).symm
        _ ≤ ∑ i ∈ a01 xBar yBar, yBar i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hm.isRegFeasible.y_nonneg i
    have hcast : ((upperSet eps yBar).card : ℝ) = (n : ℝ) - (C.s : ℝ) := by
      rw [heq, Nat.cast_sub hs.le]
    rw [hcast] at hsum_ge
    have hpos : 0 < ((n : ℝ) - (C.s : ℝ)) * eps := mul_pos hns heps0
    linarith
  have hE_card : (upperSet eps yBar).card = n - C.s - 1 := by omega
  have hdiff_card : (a01 xBar yBar \ upperSet eps yBar).card = 1 := by omega
  obtain ⟨iStar, hiStar⟩ := Finset.card_eq_one.1 hdiff_card
  have hiStar_mem : iStar ∈ a01 xBar yBar ∧ iStar ∉ upperSet eps yBar := by
    rw [← Finset.mem_sdiff, hiStar]; exact Finset.mem_singleton_self iStar
  have hsplit_union : a01 xBar yBar = insert iStar (upperSet eps yBar) := by
    rw [← Finset.singleton_union, ← hiStar, Finset.sdiff_union_of_subset hsub]
  have hyStar : yBar iStar = 1 - ((n - C.s - 1 : ℕ) : ℝ) * eps := by
    have hsum' : ∑ i ∈ a01 xBar yBar, yBar i =
        yBar iStar + ((upperSet eps yBar).card : ℝ) * (1 + eps) := by
      rw [hsplit_union, Finset.sum_insert hiStar_mem.2]
      congr 1
      calc
        ∑ i ∈ upperSet eps yBar, yBar i = ∑ _i ∈ upperSet eps yBar, (1 + eps) :=
          Finset.sum_congr rfl fun i hi ↦ (mem_upperSet_iff).1 hi
        _ = ((upperSet eps yBar).card : ℝ) * (1 + eps) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hm.isRegFeasible.sum_snd_eq_sum_a01, hsum', hE_card] at hsum
    have hcast : ((n - C.s - 1 : ℕ) : ℝ) = (n : ℝ) - (C.s : ℝ) - 1 := by
      have h1 : 1 ≤ n - C.s := by omega
      rw [Nat.cast_sub h1, Nat.cast_sub hs.le, Nat.cast_one]
    linarith
  refine ⟨hE_card, iStar, ⟨hiStar_mem.1, hiStar_mem.2, hyStar⟩, fun j ⟨hj1, hj2, _⟩ ↦ ?_⟩
  have hjmem : j ∈ a01 xBar yBar \ upperSet eps yBar := Finset.mem_sdiff.2 ⟨hj1, hj2⟩
  rw [hiStar, Finset.mem_singleton] at hjmem
  exact hjmem

omit [Fintype P] [Fintype Q] in
/-- Tangent-space collapse in the `y`-coordinates: whenever `(xBar, yBar)` is feasible with
`∑ i, yBar i = n - s` and `a01 xBar yBar \ upperSet eps yBar` is a singleton `{iStar}`, every
tangent vector `ξ ∈ C.regTangentSpace eps xBar yBar` satisfies `sndVec ξ = 0`. -/
theorem sndVec_eq_zero_of_mem_regTangentSpace {C : CCOP n P Q} {eps : ℝ}
    {xBar yBar : EuclideanSpace ℝ (Fin n)} (hf : C.IsRegFeasible eps xBar yBar)
    (hsum : ∑ i : Fin n, yBar i = (n : ℝ) - (C.s : ℝ))
    {iStar : Fin n} (hdiff : a01 xBar yBar \ upperSet eps yBar = {iStar})
    {ξ : PairSpace n} (hξ : ξ ∈ C.regTangentSpace eps xBar yBar) :
    sndVec ξ = 0 := by
  have hξ_sum : ∑ i : Fin n, sndVec ξ i = 0 := hξ.2.2.2.1 hsum
  have hzero_other : ∀ i : Fin n, i ≠ iStar → sndVec ξ i = 0 := by
    intro i hne
    rcases hf.mem_a00_or_a01_or_a10 i with h00 | h01 | h10
    · exact hξ.2.2.2.2.2 i (Finset.mem_union_left _ h00)
    · have hiE : i ∈ upperSet eps yBar := by
        by_contra hnotE
        have hmem : i ∈ a01 xBar yBar \ upperSet eps yBar := Finset.mem_sdiff.2 ⟨h01, hnotE⟩
        rw [hdiff, Finset.mem_singleton] at hmem
        exact hne hmem
      exact hξ.2.2.1 i ((mem_upperSet_iff).1 hiE)
    · exact hξ.2.2.2.2.2 i (Finset.mem_union_right _ h10)
  have hiStar : sndVec ξ iStar = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iStar),
      Finset.sum_eq_zero fun i hi ↦ hzero_other i (Finset.ne_of_mem_erase hi), add_zero] at hξ_sum
    exact hξ_sum
  ext i
  by_cases hi : i = iStar
  · subst hi; exact hiStar
  · exact hzero_other i hi

omit [Fintype P] [Fintype Q] in
/-- Canonical linear isomorphism $\mathcal{T}^{\mathcal{R}}_{(\bar x, \bar y)} \simeq_{\mathbb{R}}
\mathcal{T}_{\bar x}$ projecting `(ξ, 0) ↦ ξ` when `sndVec` vanishes on `regTangentSpace`. -/
noncomputable def regTangentSpaceEquiv (C : CCOP n P Q) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) (hf : C.IsRegFeasible eps xBar yBar)
    (hsum : ∑ i : Fin n, yBar i = (n : ℝ) - (C.s : ℝ))
    {iStar : Fin n} (hdiff : a01 xBar yBar \ upperSet eps yBar = {iStar}) :
    C.regTangentSpace eps xBar yBar ≃ₗ[ℝ] C.tangentSpace xBar where
  toFun ξ := ⟨fstVec ξ.1, by
    rw [C.mem_tangentSpace_iff]
    refine ⟨ξ.2.1, ξ.2.2.1, fun i hi ↦ ?_⟩
    have hvan : i ∈ a00 xBar yBar ∪ a01 xBar yBar := by
      rw [Finset.union_comm, a01_union_a00_eq_vanishingSet hf.y_nonneg]
      exact (mem_vanishingSet_iff).2 hi
    exact ξ.2.2.2.2.2.1 i hvan⟩
  map_add' ξ₁ ξ₂ := Subtype.ext (map_add (fstVecL n) ξ₁.1 ξ₂.1)
  map_smul' r ξ := Subtype.ext (map_smul (fstVecL n) r ξ.1)
  invFun u := ⟨pairVec u.1 0, by
    rw [C.mem_regTangentSpace_iff]
    have hu := C.mem_tangentSpace_iff.1 u.2
    refine ⟨fun p ↦ by simpa only [fstVec_pairVec] using hu.1 p,
      fun q hq ↦ by simpa only [fstVec_pairVec] using hu.2.1 q hq,
      fun _ _ ↦ rfl, fun _ ↦ by simp, fun i hi ↦ ?_, fun _ _ ↦ rfl⟩
    rw [fstVec_pairVec]
    have hvan : i ∈ vanishingSet xBar := by
      rw [← a01_union_a00_eq_vanishingSet hf.y_nonneg, Finset.union_comm]; exact hi
    exact hu.2.2 i ((mem_vanishingSet_iff).1 hvan)⟩
  left_inv ξ := by
    ext k
    have hsnd := C.sndVec_eq_zero_of_mem_regTangentSpace hf hsum hdiff ξ.2
    rcases k with i | i
    · rfl
    · exact (congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hsnd).symm
  right_inv _ := Subtype.ext (fstVec_pairVec _ _)

/-- Equivalence of NDT4 and NDM4 and equality of quadratic indices ($QI$) across
`regTangentSpaceEquiv`. -/
theorem regHessian_nondegenerate_and_quadraticIndex_eq (C : CCOP n P Q)
    (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n))
    (rm : RegMultipliers n P Q) (hf : C.IsRegFeasible eps xBar yBar)
    (hs : C.IsSmoothAt xBar) (hsum : ∑ i : Fin n, yBar i = (n : ℝ) - (C.s : ℝ))
    {iStar : Fin n} (hdiff : a01 xBar yBar \ upperSet eps yBar = {iStar}) :
    ((C.regHessianRestricted c eps xBar yBar rm).Nondegenerate ↔
      (C.hessianRestricted xBar (rm.toCCOPMultipliers xBar yBar)).Nondegenerate) ∧
      C.regQuadraticIndex c eps xBar yBar rm =
        C.quadraticIndex xBar (rm.toCCOPMultipliers xBar yBar) := by
  let e := C.regTangentSpaceEquiv eps xBar yBar hf hsum hdiff
  have he : ∀ u v : C.regTangentSpace eps xBar yBar,
      C.hessianBilin xBar (rm.toCCOPMultipliers xBar yBar) (e u).1 (e v).1 =
        C.regHessianBilin c eps xBar yBar rm u.1 v.1 := by
    intro u v
    have hu_snd := C.sndVec_eq_zero_of_mem_regTangentSpace hf hsum hdiff u.2
    have hv_snd := C.sndVec_eq_zero_of_mem_regTangentSpace hf hsum hdiff v.2
    have hu_eq : u.1 = pairVec (fstVec u.1) 0 := by
      rw [← hu_snd, pairVec_fstVec_sndVec]
    have hv_eq : v.1 = pairVec (fstVec v.1) 0 := by
      rw [← hv_snd, pairVec_fstVec_sndVec]
    dsimp only [e, regTangentSpaceEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    conv_rhs => rw [hu_eq, hv_eq]
    exact (C.regHessianBilin_eq_ccop c eps xBar yBar rm hf.y_nonneg hs
      (fstVec u.1) 0 (fstVec v.1) 0).symm
  exact nondegenerate_and_sigNeg_congr
    (C.regTangentSpace eps xBar yBar) (C.tangentSpace xBar)
    (C.regHessianBilin c eps xBar yBar rm)
    (C.hessianBilin xBar (rm.toCCOPMultipliers xBar yBar)) e he

end LemmaOneAndCollapse
end CCOP

end Papers.arxiv_2212_13422
