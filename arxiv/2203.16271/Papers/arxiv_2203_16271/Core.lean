module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, and Tao Zhang,
   "Alternating direction method of multipliers for convex programming: a lift-and-permute scheme",
   arXiv:2203.16271, https://arxiv.org/abs/2203.16271. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Algebra.Order.Star.Real

import PaperLib.Analysis.Variational.MoreauDecomposition
import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Core Problem Formulations and Balanced Augmented Lagrangian Methods (`arXiv:2203.16271`)

Core definitions, positive-definiteness / invertibility lemmas, subdifferential characterizations,
and concrete intended-domain witnesses for linearly constrained convex optimization
$\min_x \{ f(x) : A x = b \}$ and the Balanced Augmented Lagrangian Method (`BALM`, `\eqref{BALM}` /
`\eqref{BALM-equ}`), Dual-Primal Balanced ALM (`DP-BALM`, `\eqref{311}`), two-block problem
`\eqref{P2}`, and Lagrangian dual problems `\eqref{dual}` / `\eqref{dual22}` of Shiru Li, Yong Xia,
and Tao Zhang, *Alternating direction method of multipliers for convex programming: a lift-and-
permute scheme* (`arXiv:2203.16271`).

## Main declarations

- Convex program & conjugate optimality: `Papers.«arxiv-2203.16271».IsClosedProperConvex`,
  `Papers.«arxiv-2203.16271».primalObj`, `Papers.«arxiv-2203.16271».dualObj`,
  `Papers.«arxiv-2203.16271».mem_subdifferential_iff_mem_subdifferential_conjugate`,
  `Papers.«arxiv-2203.16271».fenchelConjugate_isClosedProperConvex`.
- Positive-definite balanced preconditioners & weighted-norm helpers:
  `Papers.«arxiv-2203.16271».balmPrecond`, `Papers.«arxiv-2203.16271».balmPrecond_posDef`,
  `Papers.«arxiv-2203.16271».balmPrecond_isUnit`, `Papers.«arxiv-2203.16271».balmPrecondInv`,
  `Papers.«arxiv-2203.16271».balmPrecond_mul_inv`,
  `Papers.«arxiv-2203.16271».balmPrecondInv_mul`,
  `Papers.«arxiv-2203.16271».weightedNorm_sq_three_point`,
  `Papers.«arxiv-2203.16271».mul_inner_toEuclideanLin_le_half_weightedNorm_sq`.
- Balanced ALM & Dual-Primal BALM: `Papers.«arxiv-2203.16271».balmStepX`,
  `Papers.«arxiv-2203.16271».balmStepLam`, `Papers.«arxiv-2203.16271».balmStep`,
  `Papers.«arxiv-2203.16271».balmIter`, `Papers.«arxiv-2203.16271».dpBalmStepX`,
  `Papers.«arxiv-2203.16271».dpBalmStepLam`, `Papers.«arxiv-2203.16271».dpBalmStep`,
  `Papers.«arxiv-2203.16271».dpBalmIter`, `Papers.«arxiv-2203.16271».IsBalmStep`,
  `Papers.«arxiv-2203.16271».IsDpBalmStep`, `Papers.«arxiv-2203.16271».balmStep_eq_iff`,
  `Papers.«arxiv-2203.16271».dpBalmStep_eq_iff`,
  `Papers.«arxiv-2203.16271».exists_nontrivial_balm_dpBalm_fin2`.

## Source correspondence

Read against `main.tex` (Section 1):
- `(P)`: `primalFeasible`, `IsPrimalMinimizer`, `IsClosedProperConvex`, `primalObj`.
- `\eqref{BALM}`, `\eqref{BALM-equ}`: `balmPrecond`, `balmPrecondInv`, `balmStepX`, `balmStepLam`,
  `balmStep`, `balmIter`, `IsBalmStep`, `balmStep_eq_iff`.
- `\eqref{311}`: `dpBalmStepX`, `dpBalmStepLam`, `dpBalmStep`, `dpBalmIter`, `IsDpBalmStep`,
  `dpBalmStep_eq_iff`.
- `\eqref{P2}` & `\eqref{dual}` / `\eqref{dual22}`: `twoBlockFeasible`, `twoBlockAugLag`,
  `primalLagrangian`, `primalLagrangianEReal`, `dualObj`, `dualCompactFeasible`.
-/

@[expose] public section

noncomputable section

open Matrix Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2203_16271

section BasicDefs

variable {n m : ℕ}

/-- Standing regularity for an extended-real objective $f : \mathbb{R}^n \to \overline{\mathbb{R}}$
in `(P)`: proper, convex real epigraph, and lower semicontinuous. -/
def IsClosedProperConvex (f : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  VariationalAnalysis.IsProperPotential f ∧
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ p.2} ∧
    LowerSemicontinuous f

/-- Definitional unfolding of `IsClosedProperConvex`. -/
theorem isClosedProperConvex_def (f : EuclideanSpace ℝ (Fin n) → EReal) :
    IsClosedProperConvex f =
      (VariationalAnalysis.IsProperPotential f ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ p.2} ∧
        LowerSemicontinuous f) :=
  rfl

/-- Logical characterization of `IsClosedProperConvex`. -/
@[simp, grind =]
theorem isClosedProperConvex_iff {f : EuclideanSpace ℝ (Fin n) → EReal} :
    IsClosedProperConvex f ↔
      VariationalAnalysis.IsProperPotential f ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ p.2} ∧
        LowerSemicontinuous f :=
  Iff.rfl

/-- Fenchel conjugate of a closed proper convex objective is again closed, proper, and convex. -/
theorem fenchelConjugate_isClosedProperConvex {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) :
    IsClosedProperConvex (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) :=
  VariationalAnalysis.fenchelConjugate_innerₗ_regularity hf.1 hf.2.1 hf.2.2

/-- Fenchel–Rockafellar subgradient reciprocity $u \in \partial f(x) \iff x \in \partial f^*(u)$
for a closed proper convex objective on $\mathbb{R}^n$. -/
theorem mem_subdifferential_iff_mem_subdifferential_conjugate
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (x u : EuclideanSpace ℝ (Fin n)) :
    u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x ↔
      x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) u := by
  have hbiconj : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))).flip
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) x = f x := by
    rw [flip_innerₗ]
    exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hf.2.1 hf.2.2 hf.1.ne_bot) x
  simpa only [flip_innerₗ] using
    (TauCeti.mem_subdifferential_fenchelConjugate_iff
      (innerₗ (EuclideanSpace ℝ (Fin n))) hbiconj).symm

/-- Feasible set $\{x \in \mathbb{R}^n \mid A x = b\}$ of problem `(P)`. -/
def primalFeasible (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | A.toEuclideanLin x = b}

/-- Definitional unfolding of `primalFeasible`. -/
theorem primalFeasible_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    primalFeasible A b = {x | A.toEuclideanLin x = b} :=
  rfl

/-- Membership characterization for `primalFeasible`. -/
@[simp, grind =]
theorem mem_primalFeasible_iff {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ primalFeasible A b ↔ A.toEuclideanLin x = b :=
  Iff.rfl

/-- Primal constrained minimizer predicate for `(P)`: `A x = b` and `f x ≤ f y` on feasible `y`. -/
def IsPrimalMinimizer (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ primalFeasible A b ∧ ∀ y ∈ primalFeasible A b, f x ≤ f y

/-- Definitional unfolding of `IsPrimalMinimizer`. -/
theorem isPrimalMinimizer_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsPrimalMinimizer f A b x = (x ∈ primalFeasible A b ∧ ∀ y ∈ primalFeasible A b, f x ≤ f y) :=
  rfl

/-- Constrained primal objective `f x + δ_{Ax = b}(x)`. -/
def primalObj (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  f x + VariationalAnalysis.charIndicator (primalFeasible A b) x

/-- Definitional unfolding of `primalObj`. -/
theorem primalObj_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    primalObj f A b x = f x + VariationalAnalysis.charIndicator (primalFeasible A b) x :=
  rfl

/-- Lagrangian $f(x) + \langle \lambda, A x - b \rangle$ for `(P)`. -/
def primalLagrangian (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  f x + ⟪lam, A.toEuclideanLin x - b⟫_ℝ

/-- Definitional unfolding of `primalLagrangian`. -/
theorem primalLagrangian_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    primalLagrangian f A b x lam = f x + ⟪lam, A.toEuclideanLin x - b⟫_ℝ :=
  rfl

/-- Extended-real Lagrangian $f(x) + \langle \lambda, A x - b \rangle$ for `(P)`. -/
def primalLagrangianEReal (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) : EReal :=
  f x + ((⟪lam, A.toEuclideanLin x - b⟫_ℝ : ℝ) : EReal)

/-- Definitional unfolding of `primalLagrangianEReal`. -/
theorem primalLagrangianEReal_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    primalLagrangianEReal f A b x lam =
      f x + ((⟪lam, A.toEuclideanLin x - b⟫_ℝ : ℝ) : EReal) :=
  rfl

/-- Dual objective $-f^*(-A^\top \lambda) - \langle \lambda, b \rangle$ in `\eqref{dual}`. -/
def dualObj (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin m)) : EReal :=
  -(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f
      (-Aᵀ.toEuclideanLin lam) + ((⟪lam, b⟫_ℝ : ℝ) : EReal))

/-- Definitional unfolding of `dualObj`. -/
theorem dualObj_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin m)) :
    dualObj f A b lam =
      -(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f
        (-Aᵀ.toEuclideanLin lam) + ((⟪lam, b⟫_ℝ : ℝ) : EReal)) :=
  rfl

/-- Infimum of the Lagrangian in $x$ equals the dual objective `-f*(-Aᵀ λ) - ⟨λ, b⟩` in
`\eqref{dual}`. -/
theorem iInf_primalLagrangianEReal_eq_dualObj (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin m)) :
    (⨅ x : EuclideanSpace ℝ (Fin n), primalLagrangianEReal f A b x lam) =
      dualObj f A b lam := by
  have hterm (x : EuclideanSpace ℝ (Fin n)) :
      -primalLagrangianEReal f A b x lam =
        ((innerₗ (EuclideanSpace ℝ (Fin n)) x (-Aᵀ.toEuclideanLin lam) : ℝ) : EReal) - f x +
          ((⟪lam, b⟫_ℝ : ℝ) : EReal) := by
    have hinner : ⟪x, -Aᵀ.toEuclideanLin lam⟫_ℝ = -⟪lam, A.toEuclideanLin x⟫_ℝ := by
      rw [inner_neg_right, real_inner_comm, Matrix.inner_toEuclideanLin_eq_inner_transpose]
    rw [primalLagrangianEReal_def, innerₗ_apply_apply, inner_sub_right, hinner]
    induction hfx : f x with
    | bot => simp
    | top =>
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.neg_top, EReal.sub_top,
        EReal.bot_add]
    | coe r =>
      simp only [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_neg]
      exact congrArg ((↑) : ℝ → EReal) (by ring)
  rw [dualObj_def]
  apply le_antisymm
  · rw [← EReal.neg_le_neg_iff, neg_neg, TauCeti.fenchelConjugate_apply]
    have hle : ⨆ x : EuclideanSpace ℝ (Fin n),
        ((innerₗ (EuclideanSpace ℝ (Fin n)) x (-Aᵀ.toEuclideanLin lam) : ℝ) : EReal) - f x ≤
        -(⨅ x : EuclideanSpace ℝ (Fin n), primalLagrangianEReal f A b x lam) -
          ((⟪lam, b⟫_ℝ : ℝ) : EReal) := by
      rw [iSup_le_iff]
      intro x
      have h1 : ((innerₗ (EuclideanSpace ℝ (Fin n)) x (-Aᵀ.toEuclideanLin lam) : ℝ) : EReal) -
          f x + ((⟪lam, b⟫_ℝ : ℝ) : EReal) ≤
          -(⨅ z : EuclideanSpace ℝ (Fin n), primalLagrangianEReal f A b z lam) := by
        rw [← hterm x, EReal.neg_le_neg_iff]
        exact iInf_le (fun z ↦ primalLagrangianEReal f A b z lam) x
      exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr h1
    exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mp hle
  · rw [← EReal.neg_le_neg_iff, neg_neg]
    calc
      -(⨅ x : EuclideanSpace ℝ (Fin n), primalLagrangianEReal f A b x lam)
          = ⨆ x : EuclideanSpace ℝ (Fin n), -primalLagrangianEReal f A b x lam := by
            refine le_antisymm ?_ ?_
            · rw [EReal.neg_le, le_iInf_iff]
              intro x
              rw [← EReal.neg_le_neg_iff, neg_neg]
              exact le_iSup (fun z ↦ -primalLagrangianEReal f A b z lam) x
            · rw [iSup_le_iff]
              intro x
              rw [EReal.neg_le_neg_iff]
              exact iInf_le (fun z ↦ primalLagrangianEReal f A b z lam) x
      _ ≤ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f
              (-Aᵀ.toEuclideanLin lam) + ((⟪lam, b⟫_ℝ : ℝ) : EReal) := by
          rw [iSup_le_iff]
          intro x
          rw [hterm x]
          refine add_le_add ?_ le_rfl
          rw [TauCeti.fenchelConjugate_apply]
          exact le_iSup
            (fun z : EuclideanSpace ℝ (Fin n) ↦
              ((innerₗ (EuclideanSpace ℝ (Fin n)) z (-Aᵀ.toEuclideanLin lam) : ℝ) : EReal) - f z) x

/-- Compact dual constraint set $\{(u, \lambda) \mid A^\top \lambda + u = 0\}$ of
`\eqref{dual22}`. -/
def dualCompactFeasible (A : Matrix (Fin m) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {p | Aᵀ.toEuclideanLin p.2 + p.1 = 0}

/-- Definitional unfolding of `dualCompactFeasible`. -/
theorem dualCompactFeasible_def (A : Matrix (Fin m) (Fin n) ℝ) :
    dualCompactFeasible A = {p | Aᵀ.toEuclideanLin p.2 + p.1 = 0} :=
  rfl

/-- Two-block feasible set $\{(x, y) \mid A x + B y = b\}$ of `\eqref{P2}`. -/
def twoBlockFeasible {l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin l) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)) :=
  {p | A.toEuclideanLin p.1 + B.toEuclideanLin p.2 = b}

/-- Definitional unfolding of `twoBlockFeasible`. -/
theorem twoBlockFeasible_def {l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin l) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    twoBlockFeasible A B b = {p | A.toEuclideanLin p.1 + B.toEuclideanLin p.2 = b} :=
  rfl

/-- Augmented Lagrangian $\mathcal{L}_\beta(x, y, \lambda)$ of `\eqref{P2}`. -/
def twoBlockAugLag {l : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (g : EuclideanSpace ℝ (Fin l) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin l) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin l))
    (lam : EuclideanSpace ℝ (Fin m)) : EReal :=
  f x + g y + (((⟪lam, A.toEuclideanLin x + B.toEuclideanLin y - b⟫_ℝ +
    (β / 2) * ‖A.toEuclideanLin x + B.toEuclideanLin y - b‖ ^ 2 : ℝ) : ℝ) : EReal)

/-- Definitional unfolding of `twoBlockAugLag`. -/
theorem twoBlockAugLag_def {l : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (g : EuclideanSpace ℝ (Fin l) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin l) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin l))
    (lam : EuclideanSpace ℝ (Fin m)) :
    twoBlockAugLag f g A B b β x y lam =
      f x + g y + (((⟪lam, A.toEuclideanLin x + B.toEuclideanLin y - b⟫_ℝ +
        (β / 2) * ‖A.toEuclideanLin x + B.toEuclideanLin y - b‖ ^ 2 : ℝ) : ℝ) : EReal) :=
  rfl

end BasicDefs

section Preconditioners

variable {n m : ℕ}

/-- Balanced ALM preconditioner matrix $M(\beta_1, \beta_2) = \beta_1 A A^\top + \beta_2 I_m$
(with $\beta_1 = 1/r$ and $\beta_2 = \delta$ in `\eqref{BALM}` and `\eqref{311}`). -/
def balmPrecond (A : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  β₁ • (A * Aᵀ) + β₂ • (1 : Matrix (Fin m) (Fin m) ℝ)

/-- Definitional unfolding of `balmPrecond`. -/
theorem balmPrecond_def (A : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) :
    balmPrecond A β₁ β₂ = β₁ • (A * Aᵀ) + β₂ • (1 : Matrix (Fin m) (Fin m) ℝ) :=
  rfl

/-- Symmetry of `balmPrecond`. -/
theorem balmPrecond_isSymm (A : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) :
    (balmPrecond A β₁ β₂).IsSymm := by
  rw [balmPrecond_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one]

/-- Positive definiteness of $\beta_1 A A^\top + \beta_2 I_m$ for $\beta_1 \ge 0$ and
$\beta_2 > 0$. -/
theorem balmPrecond_posDef (A : Matrix (Fin m) (Fin n) ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hβ₂ : 0 < β₂) : (balmPrecond A β₁ β₂).PosDef := by
  rw [balmPrecond_def]
  have h1 : (β₁ • (A * Aᵀ)).PosSemidef := by
    have hgram : (A * Aᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
        Matrix.posSemidef_conjTranspose_mul_self Aᵀ
    exact hgram.smul hβ₁
  have h2 : (β₂ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := Matrix.PosDef.one.smul hβ₂
  exact h2.posSemidef_add h1

/-- Invertibility (`IsUnit`) of `balmPrecond A β₁ β₂` for $\beta_1 \ge 0$ and $\beta_2 > 0$. -/
theorem balmPrecond_isUnit (A : Matrix (Fin m) (Fin n) ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hβ₂ : 0 < β₂) : IsUnit (balmPrecond A β₁ β₂) :=
  (balmPrecond_posDef A hβ₁ hβ₂).isUnit

/-- Inverse matrix $(\beta_1 A A^\top + \beta_2 I_m)^{-1}$. -/
def balmPrecondInv (A : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (balmPrecond A β₁ β₂)⁻¹

/-- Definitional unfolding of `balmPrecondInv`. -/
theorem balmPrecondInv_def (A : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) :
    balmPrecondInv A β₁ β₂ = (balmPrecond A β₁ β₂)⁻¹ :=
  rfl

/-- Right inverse identity for `balmPrecond`. -/
theorem balmPrecond_mul_inv (A : Matrix (Fin m) (Fin n) ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hβ₂ : 0 < β₂) : balmPrecond A β₁ β₂ * balmPrecondInv A β₁ β₂ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (balmPrecond_isUnit A hβ₁ hβ₂))

/-- Left inverse identity for `balmPrecond`. -/
theorem balmPrecondInv_mul (A : Matrix (Fin m) (Fin n) ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hβ₂ : 0 < β₂) : balmPrecondInv A β₁ β₂ * balmPrecond A β₁ β₂ = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (balmPrecond_isUnit A hβ₁ hβ₂))

/-- Linear equivalence characterizing $M y = z \iff y = M^{-1} z$ on `EuclideanSpace ℝ (Fin m)`. -/
theorem balmPrecond_toEuclideanLin_eq_iff (A : Matrix (Fin m) (Fin n) ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (y z : EuclideanSpace ℝ (Fin m)) :
    (balmPrecond A β₁ β₂).toEuclideanLin y = z ↔ y = (balmPrecondInv A β₁ β₂).toEuclideanLin z := by
  constructor
  · intro h
    calc
      y = (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin y := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
      _ = (balmPrecondInv A β₁ β₂ * balmPrecond A β₁ β₂).toEuclideanLin y := by
        rw [balmPrecondInv_mul A hβ₁ hβ₂]
      _ = (balmPrecondInv A β₁ β₂).toEuclideanLin ((balmPrecond A β₁ β₂).toEuclideanLin y) :=
        Matrix.mul_toEuclideanLin_apply _ _ y
      _ = (balmPrecondInv A β₁ β₂).toEuclideanLin z := by rw [h]
  · intro h
    calc
      (balmPrecond A β₁ β₂).toEuclideanLin y
          = (balmPrecond A β₁ β₂).toEuclideanLin ((balmPrecondInv A β₁ β₂).toEuclideanLin z) := by
        rw [h]
      _ = (balmPrecond A β₁ β₂ * balmPrecondInv A β₁ β₂).toEuclideanLin z :=
        (Matrix.mul_toEuclideanLin_apply _ _ z).symm
      _ = (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin z := by
        rw [balmPrecond_mul_inv A hβ₁ hβ₂]
      _ = z := by simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

/-- Euclidean action of `balmPrecond A β₁ β₂` written explicitly in terms of `A`, `Aᵀ`, and
`β₁`, `β₂`. -/
theorem balmPrecond_toEuclideanLin_apply (A : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (balmPrecond A β₁ β₂).toEuclideanLin v =
      β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin v) + β₂ • v := by
  rw [balmPrecond_def, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, Matrix.mul_toEuclideanLin_apply]
  congr 1
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

/-- Euclidean quadratic form of `balmPrecond A β₁ β₂`. -/
theorem inner_balmPrecond_toEuclideanLin (A : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ⟪v, (balmPrecond A β₁ β₂).toEuclideanLin v⟫_ℝ =
      β₁ * ‖Aᵀ.toEuclideanLin v‖ ^ 2 + β₂ * ‖v‖ ^ 2 := by
  rw [balmPrecond_toEuclideanLin_apply, inner_add_right, inner_smul_right, inner_smul_right,
    Matrix.inner_toEuclideanLin_eq_inner_transpose, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Positive definiteness of $c \cdot (\beta_1 A A^\top + \beta_2 I_m)$ for $c > 0$,
$\beta_1 \ge 0$, $\beta_2 > 0$. -/
theorem balmPrecond_symm_mulVec_posDef (A : Matrix (Fin m) (Fin n) ℝ) {c β₁ β₂ : ℝ} (hc : 0 < c)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) : (c • balmPrecond A β₁ β₂).PosDef :=
  (balmPrecond_posDef A hβ₁ hβ₂).smul hc

/-- Three-point identity for `Matrix.weightedNorm` of a positive-semidefinite matrix `H`:
$2 \langle u - v, H (v - w) \rangle = \|u - w\|_H^2 - \|u - v\|_H^2 - \|v - w\|_H^2$. -/
theorem weightedNorm_sq_three_point {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosSemidef)
    (u v w : EuclideanSpace ℝ (Fin m)) :
    2 * ⟪u - v, H.toEuclideanLin (v - w)⟫_ℝ =
      Matrix.weightedNorm H (u - w) ^ 2 - Matrix.weightedNorm H (u - v) ^ 2 -
        Matrix.weightedNorm H (v - w) ^ 2 := by
  rw [Matrix.weightedNorm_sq_of_posSemidef hH, Matrix.weightedNorm_sq_of_posSemidef hH,
    Matrix.weightedNorm_sq_of_posSemidef hH]
  have hsplit : u - w = (u - v) + (v - w) := by abel
  have hcomm : ⟪v - w, H.toEuclideanLin (u - v)⟫_ℝ = ⟪u - v, H.toEuclideanLin (v - w)⟫_ℝ := by
    rw [Matrix.inner_toEuclideanLin_eq_inner_transpose,
      show Hᵀ = H from by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq,
      real_inner_comm]
  rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right, hcomm]
  ring

/-- Euclidean three-point identity:
$2 \langle u - v, v - w \rangle = \|u - w\|^2 - \|u - v\|^2 - \|v - w\|^2$. -/
theorem norm_sq_three_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v w : E) :
    2 * ⟪u - v, v - w⟫_ℝ = ‖u - w‖ ^ 2 - ‖u - v‖ ^ 2 - ‖v - w‖ ^ 2 := by
  have hsplit : u - w = (u - v) + (v - w) := by abel
  rw [hsplit, norm_add_sq_real]
  ring

/-- Weighted Young inequality for $H = A A^\top + \delta' I_m$ ($\delta' > 0$):
$\alpha \langle u, A v \rangle \le \frac{1}{2} \|u\|_{AA^\top}^2 + \frac{\alpha^2}{2} \|v\|^2
\le \frac{1}{2} \|u\|_H^2 + \frac{\alpha^2}{2} \|v\|^2$. -/
theorem mul_inner_toEuclideanLin_le_half_weightedNorm_sq (A : Matrix (Fin m) (Fin n) ℝ)
    {δ' : ℝ} (hδ' : 0 < δ') (α : ℝ) (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    α * ⟪u, A.toEuclideanLin v⟫_ℝ ≤
      (1 / 2 : ℝ) * Matrix.weightedNorm (balmPrecond A 1 δ') u ^ 2 +
        (α ^ 2 / 2) * ‖v‖ ^ 2 := by
  have hH : (balmPrecond A 1 δ').PosDef := balmPrecond_posDef A zero_le_one hδ'
  rw [Matrix.weightedNorm_sq_of_posSemidef hH.posSemidef, inner_balmPrecond_toEuclideanLin,
    one_mul, Matrix.inner_toEuclideanLin_eq_inner_transpose]
  have hcs : |α * ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ| ≤ ‖Aᵀ.toEuclideanLin u‖ * (|α| * ‖v‖) := by
    rw [abs_mul]
    calc
      |α| * |⟪Aᵀ.toEuclideanLin u, v⟫_ℝ| ≤ |α| * (‖Aᵀ.toEuclideanLin u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ = ‖Aᵀ.toEuclideanLin u‖ * (|α| * ‖v‖) := by ring
  have hsq : 0 ≤ (‖Aᵀ.toEuclideanLin u‖ - |α| * ‖v‖) ^ 2 := sq_nonneg _
  have hle_abs := le_abs_self (α * ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ)
  have hsq_exp : ‖Aᵀ.toEuclideanLin u‖ * (|α| * ‖v‖) ≤
      (1 / 2 : ℝ) * ‖Aᵀ.toEuclideanLin u‖ ^ 2 + (α ^ 2 / 2) * ‖v‖ ^ 2 := by
    nlinarith [sq_abs α]
  have hδu : 0 ≤ (1 / 2 : ℝ) * (δ' * ‖u‖ ^ 2) := by positivity
  linarith [hle_abs, hcs, hsq_exp, hδu]

end Preconditioners

section BalmAndDpBalm

variable {n m : ℕ}

/-- Single $x$-subproblem update of Balanced ALM (`\eqref{BALM}`):
$\arg\min_x \{ f(x) + \frac{r}{2}\|x - (x^k - \frac{1}{r} A^\top \lambda^k)\|^2 \}$. -/
def balmStepX (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  VariationalAnalysis.proximalOp f (Real.toNNReal r⁻¹) (x - r⁻¹ • Aᵀ.toEuclideanLin lam)

/-- Definitional unfolding of `balmStepX`. -/
theorem balmStepX_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    balmStepX f A r x lam =
      VariationalAnalysis.proximalOp f (Real.toNNReal r⁻¹) (x - r⁻¹ • Aᵀ.toEuclideanLin lam) :=
  rfl

/-- Single $\lambda$-update of Balanced ALM (`\eqref{BALM}` / `\eqref{BALM-equ}`):
$\lambda^{k+1} = \lambda^k + (\frac{1}{r} A A^\top + \delta I_m)^{-1}(A(2 x^{k+1} - x^k) - b)$. -/
def balmStepLam (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (r δ : ℝ) (x xNext : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  lam + (balmPrecondInv A r⁻¹ δ).toEuclideanLin (A.toEuclideanLin ((2 : ℝ) • xNext - x) - b)

/-- Definitional unfolding of `balmStepLam`. -/
theorem balmStepLam_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (r δ : ℝ) (x xNext : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    balmStepLam A b r δ x xNext lam =
      lam + (balmPrecondInv A r⁻¹ δ).toEuclideanLin
        (A.toEuclideanLin ((2 : ℝ) • xNext - x) - b) :=
  rfl

/-- One full iteration step $(x^k, \lambda^k) \mapsto (x^{k+1}, \lambda^{k+1})$ of Balanced ALM
`\eqref{BALM}`. -/
def balmStep (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r δ : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let xNext := balmStepX f A r p.1 p.2
  (xNext, balmStepLam A b r δ p.1 xNext p.2)

/-- Definitional unfolding of `balmStep`. -/
theorem balmStep_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r δ : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    balmStep f A b r δ p =
      (balmStepX f A r p.1 p.2, balmStepLam A b r δ p.1 (balmStepX f A r p.1 p.2) p.2) :=
  rfl

/-- Sequence $\{(x^k, \lambda^k)\}_{k \ge 0}$ generated by Balanced ALM `\eqref{BALM}`. -/
def balmIter (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (lam₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (balmStep f A b r δ)^[k] (x₀, lam₀)

/-- Definitional unfolding of `balmIter`. -/
theorem balmIter_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (lam₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    balmIter f A b r δ x₀ lam₀ k = (balmStep f A b r δ)^[k] (x₀, lam₀) :=
  rfl

@[simp, grind =]
theorem balmIter_zero (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (lam₀ : EuclideanSpace ℝ (Fin m)) :
    balmIter f A b r δ x₀ lam₀ 0 = (x₀, lam₀) :=
  rfl

@[simp, grind =]
theorem balmIter_succ (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (lam₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    balmIter f A b r δ x₀ lam₀ (k + 1) = balmStep f A b r δ (balmIter f A b r δ x₀ lam₀ k) :=
  Function.iterate_succ_apply' (balmStep f A b r δ) k (x₀, lam₀)

/-- Optimality-condition relation characterizing a single step $(x^k, \lambda^k) \mapsto
(x^{k+1}, \lambda^{k+1})$ of Balanced ALM `\eqref{BALM}` / `\eqref{BALM-equ}`. -/
def IsBalmStep (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r δ : ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m)) : Prop :=
  -(r • (xNext - x) + Aᵀ.toEuclideanLin lam) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext ∧
    (balmPrecond A r⁻¹ δ).toEuclideanLin (lamNext - lam) -
      (A.toEuclideanLin ((2 : ℝ) • xNext - x) - b) = 0

/-- Definitional unfolding of `IsBalmStep`. -/
theorem isBalmStep_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r δ : ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    IsBalmStep f A b r δ x xNext lam lamNext ↔
      -(r • (xNext - x) + Aᵀ.toEuclideanLin lam) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext ∧
        (balmPrecond A r⁻¹ δ).toEuclideanLin (lamNext - lam) -
          (A.toEuclideanLin ((2 : ℝ) • xNext - x) - b) = 0 :=
  Iff.rfl

/-- Exact equivalence between the explicit proximal/linear-solve `balmStep` and the
optimality conditions `IsBalmStep` (`0 < r`, `0 < δ`, closed proper convex `f`). -/
theorem balmStep_eq_iff {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (x xNext : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    (xNext, lamNext) = balmStep f A b r δ (x, lam) ↔ IsBalmStep f A b r δ x xNext lam lamNext := by
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  have hτ : (0 : ℝ≥0) < Real.toNNReal r⁻¹ := by simpa [Real.toNNReal_pos] using hr_inv
  have hτ_coe : ((Real.toNNReal r⁻¹ : ℝ≥0) : ℝ) = r⁻¹ := Real.coe_toNNReal r⁻¹ hr_inv.le
  rw [balmStep_def, Prod.mk.injEq, balmStepX_def, balmStepLam_def, isBalmStep_def]
  have hlin : r • ((x - r⁻¹ • Aᵀ.toEuclideanLin lam) - xNext) =
      -(r • (xNext - x) + Aᵀ.toEuclideanLin lam) := by
    rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    module
  constructor
  · rintro ⟨hx, hlam⟩
    have hx_sub :
        ((Real.toNNReal r⁻¹ : ℝ≥0) : ℝ)⁻¹ •
            ((x - r⁻¹ • Aᵀ.toEuclideanLin lam) - xNext) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext := by
      rw [← VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hf.1 hf.2.1 hf.2.2 hτ]
      exact hx
    rw [hτ_coe, inv_inv, hlin] at hx_sub
    refine ⟨hx_sub, ?_⟩
    have hdiff : lamNext - lam =
        (balmPrecondInv A r⁻¹ δ).toEuclideanLin
          (A.toEuclideanLin ((2 : ℝ) • xNext - x) - b) := by
      rw [hlam, ← hx]
      module
    have hpre := (balmPrecond_toEuclideanLin_eq_iff A hr_inv.le hδ (lamNext - lam)
      (A.toEuclideanLin ((2 : ℝ) • xNext - x) - b)).mpr hdiff
    exact sub_eq_zero.mpr hpre
  · rintro ⟨hx_sub, hlam_eq⟩
    have hx_sub' :
        ((Real.toNNReal r⁻¹ : ℝ≥0) : ℝ)⁻¹ •
            ((x - r⁻¹ • Aᵀ.toEuclideanLin lam) - xNext) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext := by
      rw [hτ_coe, inv_inv, hlin]; exact hx_sub
    have hx := (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
      hf.1 hf.2.1 hf.2.2 hτ).mpr hx_sub'
    have hdiff := (balmPrecond_toEuclideanLin_eq_iff A hr_inv.le hδ (lamNext - lam)
      (A.toEuclideanLin ((2 : ℝ) • xNext - x) - b)).mp (sub_eq_zero.mp hlam_eq)
    have hlam : lamNext =
        lam + (balmPrecondInv A r⁻¹ δ).toEuclideanLin
          (A.toEuclideanLin ((2 : ℝ) •
            VariationalAnalysis.proximalOp f (Real.toNNReal r⁻¹)
              (x - r⁻¹ • Aᵀ.toEuclideanLin lam) - x) - b) := by
      rw [← hx, ← hdiff]
      module
    exact ⟨hx, hlam⟩

/-- First-order optimality condition characterization of `balmStepX` for $0 < r$. -/
theorem eq_balmStepX_iff {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (A : Matrix (Fin m) (Fin n) ℝ) {r : ℝ} (hr : 0 < r)
    (x xNext : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    xNext = balmStepX f A r x lam ↔
      -(r • (xNext - x) + Aᵀ.toEuclideanLin lam) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext := by
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  have hτ : (0 : ℝ≥0) < Real.toNNReal r⁻¹ := by simpa [Real.toNNReal_pos] using hr_inv
  have hτ_coe : ((Real.toNNReal r⁻¹ : ℝ≥0) : ℝ) = r⁻¹ := Real.coe_toNNReal r⁻¹ hr_inv.le
  rw [balmStepX_def, VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    hf.1 hf.2.1 hf.2.2 hτ, hτ_coe, inv_inv]
  have hlin : r • ((x - r⁻¹ • Aᵀ.toEuclideanLin lam) - xNext) =
      -(r • (xNext - x) + Aᵀ.toEuclideanLin lam) := by
    rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    module
  rw [hlin]

/-- Single $x$-subproblem update of Dual-Primal Balanced ALM (`\eqref{311}`):
$\arg\min_x \{ f(x) + \frac{r}{2}\|x - (x^k - \frac{1}{r} A^\top(2\lambda^k -
\lambda^{k-1}))\|^2 \}$. -/
def dpBalmStepX (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lamPrev lamCurr : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  VariationalAnalysis.proximalOp f (Real.toNNReal r⁻¹)
    (x - r⁻¹ • Aᵀ.toEuclideanLin ((2 : ℝ) • lamCurr - lamPrev))

/-- Definitional unfolding of `dpBalmStepX`. -/
theorem dpBalmStepX_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lamPrev lamCurr : EuclideanSpace ℝ (Fin m)) :
    dpBalmStepX f A r x lamPrev lamCurr =
      VariationalAnalysis.proximalOp f (Real.toNNReal r⁻¹)
        (x - r⁻¹ • Aᵀ.toEuclideanLin ((2 : ℝ) • lamCurr - lamPrev)) :=
  rfl

/-- Single $\lambda$-update of Dual-Primal Balanced ALM (`\eqref{311}`):
$\lambda^{k+1} = \lambda^k + (\frac{1}{r} A A^\top + \delta I_m)^{-1}(A x^{k+1} - b)$. -/
def dpBalmStepLam (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (r δ : ℝ) (xNext : EuclideanSpace ℝ (Fin n)) (lamCurr : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  lamCurr + (balmPrecondInv A r⁻¹ δ).toEuclideanLin (A.toEuclideanLin xNext - b)

/-- Definitional unfolding of `dpBalmStepLam`. -/
theorem dpBalmStepLam_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (r δ : ℝ) (xNext : EuclideanSpace ℝ (Fin n)) (lamCurr : EuclideanSpace ℝ (Fin m)) :
    dpBalmStepLam A b r δ xNext lamCurr =
      lamCurr + (balmPrecondInv A r⁻¹ δ).toEuclideanLin (A.toEuclideanLin xNext - b) :=
  rfl

/-- State transition $(x^k, \lambda^{k-1}, \lambda^k) \mapsto (x^{k+1}, \lambda^k, \lambda^{k+1})$
for Dual-Primal Balanced ALM `\eqref{311}`. -/
def dpBalmStep (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r δ : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
  let xNext := dpBalmStepX f A r p.1 p.2.1 p.2.2
  (xNext, p.2.2, dpBalmStepLam A b r δ xNext p.2.2)

/-- Definitional unfolding of `dpBalmStep`. -/
theorem dpBalmStep_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r δ : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    dpBalmStep f A b r δ p =
      (dpBalmStepX f A r p.1 p.2.1 p.2.2, p.2.2,
        dpBalmStepLam A b r δ (dpBalmStepX f A r p.1 p.2.1 p.2.2) p.2.2) :=
  rfl

/-- Sequence $\{(x^k, \lambda^{k-1}, \lambda^k)\}_{k \ge 0}$ generated by Dual-Primal BALM
`\eqref{311}` from initial $(x^0, \lambda^{-1}, \lambda^0)$. -/
def dpBalmIter (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (lamNeg1 lam₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
  (dpBalmStep f A b r δ)^[k] (x₀, lamNeg1, lam₀)

/-- Definitional unfolding of `dpBalmIter`. -/
theorem dpBalmIter_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (lamNeg1 lam₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    dpBalmIter f A b r δ x₀ lamNeg1 lam₀ k = (dpBalmStep f A b r δ)^[k] (x₀, lamNeg1, lam₀) :=
  rfl

@[simp, grind =]
theorem dpBalmIter_zero (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (lamNeg1 lam₀ : EuclideanSpace ℝ (Fin m)) :
    dpBalmIter f A b r δ x₀ lamNeg1 lam₀ 0 = (x₀, lamNeg1, lam₀) :=
  rfl

@[simp, grind =]
theorem dpBalmIter_succ (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (lamNeg1 lam₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    dpBalmIter f A b r δ x₀ lamNeg1 lam₀ (k + 1) =
      dpBalmStep f A b r δ (dpBalmIter f A b r δ x₀ lamNeg1 lam₀ k) :=
  Function.iterate_succ_apply' (dpBalmStep f A b r δ) k (x₀, lamNeg1, lam₀)

/-- Optimality-condition relation characterizing a single step
$(x^k, \lambda^{k-1}, \lambda^k) \mapsto (x^{k+1}, \lambda^{k+1})$ of Dual-Primal BALM
`\eqref{311}`. -/
def IsDpBalmStep (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r δ : ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n))
    (lamPrev lamCurr lamNext : EuclideanSpace ℝ (Fin m)) : Prop :=
  -(r • (xNext - x) + Aᵀ.toEuclideanLin ((2 : ℝ) • lamCurr - lamPrev)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext ∧
    (balmPrecond A r⁻¹ δ).toEuclideanLin (lamNext - lamCurr) = A.toEuclideanLin xNext - b

/-- Definitional unfolding of `IsDpBalmStep`. -/
theorem isDpBalmStep_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r δ : ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n))
    (lamPrev lamCurr lamNext : EuclideanSpace ℝ (Fin m)) :
    IsDpBalmStep f A b r δ x xNext lamPrev lamCurr lamNext ↔
      -(r • (xNext - x) + Aᵀ.toEuclideanLin ((2 : ℝ) • lamCurr - lamPrev)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext ∧
        (balmPrecond A r⁻¹ δ).toEuclideanLin (lamNext - lamCurr) = A.toEuclideanLin xNext - b :=
  Iff.rfl

/-- Exact equivalence between the explicit proximal/linear-solve `dpBalmStep` and the
optimality conditions `IsDpBalmStep` (`0 < r`, `0 < δ`, closed proper convex `f`). -/
theorem dpBalmStep_eq_iff {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (x xNext : EuclideanSpace ℝ (Fin n))
    (lamPrev lamCurr lamNext : EuclideanSpace ℝ (Fin m)) :
    (xNext, lamNext) =
        (dpBalmStepX f A r x lamPrev lamCurr, dpBalmStepLam A b r δ xNext lamCurr) ↔
      IsDpBalmStep f A b r δ x xNext lamPrev lamCurr lamNext := by
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  have hτ : (0 : ℝ≥0) < Real.toNNReal r⁻¹ := by simpa [Real.toNNReal_pos] using hr_inv
  have hτ_coe : ((Real.toNNReal r⁻¹ : ℝ≥0) : ℝ) = r⁻¹ := Real.coe_toNNReal r⁻¹ hr_inv.le
  rw [Prod.mk.injEq, dpBalmStepX_def, dpBalmStepLam_def, isDpBalmStep_def]
  have hlin : r • ((x - r⁻¹ • Aᵀ.toEuclideanLin ((2 : ℝ) • lamCurr - lamPrev)) - xNext) =
      -(r • (xNext - x) + Aᵀ.toEuclideanLin ((2 : ℝ) • lamCurr - lamPrev)) := by
    rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    module
  constructor
  · rintro ⟨hx, hlam⟩
    have hx_sub :
        ((Real.toNNReal r⁻¹ : ℝ≥0) : ℝ)⁻¹ •
            ((x - r⁻¹ • Aᵀ.toEuclideanLin ((2 : ℝ) • lamCurr - lamPrev)) - xNext) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext := by
      rw [← VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hf.1 hf.2.1 hf.2.2 hτ]
      exact hx
    rw [hτ_coe, inv_inv, hlin] at hx_sub
    refine ⟨hx_sub, ?_⟩
    have hdiff : lamNext - lamCurr =
        (balmPrecondInv A r⁻¹ δ).toEuclideanLin (A.toEuclideanLin xNext - b) := by
      rw [hlam]
      module
    exact (balmPrecond_toEuclideanLin_eq_iff A hr_inv.le hδ (lamNext - lamCurr)
      (A.toEuclideanLin xNext - b)).mpr hdiff
  · rintro ⟨hx_sub, hlam_eq⟩
    have hx_sub' :
        ((Real.toNNReal r⁻¹ : ℝ≥0) : ℝ)⁻¹ •
            ((x - r⁻¹ • Aᵀ.toEuclideanLin ((2 : ℝ) • lamCurr - lamPrev)) - xNext) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext := by
      rw [hτ_coe, inv_inv, hlin]; exact hx_sub
    have hx := (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
      hf.1 hf.2.1 hf.2.2 hτ).mpr hx_sub'
    have hdiff := (balmPrecond_toEuclideanLin_eq_iff A hr_inv.le hδ (lamNext - lamCurr)
      (A.toEuclideanLin xNext - b)).mp hlam_eq
    have hlam : lamNext =
        lamCurr + (balmPrecondInv A r⁻¹ δ).toEuclideanLin (A.toEuclideanLin xNext - b) := by
      rw [← hdiff]
      module
    exact ⟨hx, hlam⟩

/-- First-order optimality condition characterization of `dpBalmStepX` for $0 < r$. -/
theorem eq_dpBalmStepX_iff {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (A : Matrix (Fin m) (Fin n) ℝ) {r : ℝ} (hr : 0 < r)
    (x xNext : EuclideanSpace ℝ (Fin n)) (lamPrev lamCurr : EuclideanSpace ℝ (Fin m)) :
    xNext = dpBalmStepX f A r x lamPrev lamCurr ↔
      -(r • (xNext - x) + Aᵀ.toEuclideanLin ((2 : ℝ) • lamCurr - lamPrev)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext := by
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  have hτ : (0 : ℝ≥0) < Real.toNNReal r⁻¹ := by simpa [Real.toNNReal_pos] using hr_inv
  have hτ_coe : ((Real.toNNReal r⁻¹ : ℝ≥0) : ℝ) = r⁻¹ := Real.coe_toNNReal r⁻¹ hr_inv.le
  rw [dpBalmStepX_def, VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    hf.1 hf.2.1 hf.2.2 hτ, hτ_coe, inv_inv]
  have hlin : r • ((x - r⁻¹ • Aᵀ.toEuclideanLin ((2 : ℝ) • lamCurr - lamPrev)) - xNext) =
      -(r • (xNext - x) + Aᵀ.toEuclideanLin ((2 : ℝ) • lamCurr - lamPrev)) := by
    rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    module
  rw [hlin]

end BalmAndDpBalm

section IntendedDomainWitness

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `m = 2` (surjective linear map,
non-constant strictly convex quadratic objective `f(x) = ‖x‖² / 2`): shows that the standing
hypotheses (`IsClosedProperConvex`, `0 < r`, `0 < δ`, `IsBalmStep`, `IsDpBalmStep`,
`IsPrimalMinimizer`, `balmPrecond_posDef`, nontrivial dimension `2`) are jointly consistent and
non-degenerate. -/
theorem exists_nontrivial_balm_dpBalm_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EReal) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (r δ : ℝ)
      (x₀ x₁ : EuclideanSpace ℝ (Fin 2)) (lam₀ lam₁ lam₁' : EuclideanSpace ℝ (Fin 2)),
      IsClosedProperConvex f ∧ 0 < r ∧ 0 < δ ∧ (balmPrecond A r⁻¹ δ).PosDef ∧
        IsPrimalMinimizer f A b x₀ ∧
        IsBalmStep f A b r δ x₀ x₁ lam₀ lam₁ ∧
        IsDpBalmStep f A b r δ x₀ x₁ lam₀ lam₀ lam₁' ∧
        x₁ ≠ 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hf_prop : VariationalAnalysis.IsProperPotential f :=
    ⟨TauCeti.isProper_half_norm_sq.ne_bot, TauCeti.isProper_half_norm_sq.exists_ne_top⟩
  have hf_reg : IsClosedProperConvex f :=
    ⟨hf_prop, TauCeti.convex_epigraph_half_norm_sq, TauCeti.lowerSemicontinuous_half_norm_sq⟩
  have hA_one : ∀ z : EuclideanSpace ℝ (Fin 2), A.toEuclideanLin z = z := by
    intro z; simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hAT_one : ∀ z : EuclideanSpace ℝ (Fin 2), Aᵀ.toEuclideanLin z = z := by
    intro z; simp [A, Matrix.transpose_one, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  let lam₀ : EuclideanSpace ℝ (Fin 2) := 0
  let p := balmStep f A b 1 1 (b, lam₀)
  have hbalm_step : IsBalmStep f A b 1 1 b p.1 lam₀ p.2 :=
    (balmStep_eq_iff hf_reg A b one_pos one_pos b p.1 lam₀ p.2).mp rfl
  have hp1_half : p.1 = (1 / 2 : ℝ) • b := by
    have hsub_half : -((1 : ℝ) • ((1 / 2 : ℝ) • b - b) + Aᵀ.toEuclideanLin lam₀) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f ((1 / 2 : ℝ) • b) := by
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro z
      rw [innerₗ_apply_apply, hAT_one]
      have hlam0 : lam₀ = 0 := rfl
      rw [hlam0]
      have hid : ‖(1 / 2 : ℝ) • b‖ ^ 2 / 2 +
          ⟪z - (1 / 2 : ℝ) • b, -((1 : ℝ) • ((1 / 2 : ℝ) • b - b) + 0)⟫_ℝ +
          ‖z - (1 / 2 : ℝ) • b‖ ^ 2 / 2 = ‖z‖ ^ 2 / 2 := by
        rw [show -((1 : ℝ) • ((1 / 2 : ℝ) • b - b) + 0) = (1 / 2 : ℝ) • b by module,
          norm_sub_sq_real z ((1 / 2 : ℝ) • b), inner_sub_left,
          real_inner_self_eq_norm_sq]
        ring
      have hsq : 0 ≤ ‖z - (1 / 2 : ℝ) • b‖ ^ 2 / 2 := by positivity
      linarith
    have hx_balm_self : p.1 = balmStepX f A 1 b lam₀ := rfl
    rw [hx_balm_self]
    exact ((eq_balmStepX_iff hf_reg A one_pos b ((1 / 2 : ℝ) • b) lam₀).mpr hsub_half).symm
  refine ⟨f, A, b, 1, 1, b, p.1, lam₀, p.2, -((1 / 4 : ℝ) • b), hf_reg, one_pos, one_pos,
    balmPrecond_posDef A (by norm_num) one_pos, ?_, hbalm_step, ?_, ?_⟩
  · refine ⟨by simp [hA_one b], fun y hy ↦ ?_⟩
    have hyb : y = b := by simpa [hA_one y] using hy
    rw [hyb]
  · refine ⟨?_, ?_⟩
    · have heq_sub : -((1 : ℝ) • (p.1 - b) + Aᵀ.toEuclideanLin ((2 : ℝ) • lam₀ - lam₀)) =
          (1 / 2 : ℝ) • b := by
        rw [hp1_half, show lam₀ = 0 from rfl]; simp [map_zero]; module
      rw [heq_sub, hp1_half, TauCeti.mem_subdifferential_coe_iff]
      intro z
      rw [innerₗ_apply_apply]
      have hid : ‖(1 / 2 : ℝ) • b‖ ^ 2 / 2 +
          ⟪z - (1 / 2 : ℝ) • b, (1 / 2 : ℝ) • b⟫_ℝ +
          ‖z - (1 / 2 : ℝ) • b‖ ^ 2 / 2 = ‖z‖ ^ 2 / 2 := by
        rw [norm_sub_sq_real z ((1 / 2 : ℝ) • b), inner_sub_left, real_inner_self_eq_norm_sq]
        ring
      have hsq : 0 ≤ ‖z - (1 / 2 : ℝ) • b‖ ^ 2 / 2 := by positivity
      linarith
    · rw [hp1_half, balmPrecond_toEuclideanLin_apply, hA_one, hAT_one, hA_one,
        show lam₀ = 0 from rfl, inv_one, one_smul]
      module
  · intro hp1_zero
    rw [hp1_zero, eq_comm] at hp1_half
    have hb0 : b = 0 := by
      have : (1 / 2 : ℝ) • b = (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) := by
        simpa using hp1_half
      exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (1 / 2 : ℝ) ≠ 0) this
    have hb00 : b 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hb0
    simp [b] at hb00

end IntendedDomainWitness

end Papers.arxiv_2203_16271
