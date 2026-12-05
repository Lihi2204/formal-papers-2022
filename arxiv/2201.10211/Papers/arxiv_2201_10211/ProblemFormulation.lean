module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Jacek Gondzio, and
   Dionysios S. Kalogerias, "An active-set method for sparse approximations. Part I: Separable
   $\ell_1$ terms", arXiv:2201.10211v2, https://arxiv.org/abs/2201.10211. Original paper copyright
   (c) 2022-2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and
   proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.MonotoneOperator.PolyhedralMultifunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Problem Formulation, Separable $\ell_1$ Regularizer, and Lagrangian Weak Duality

This module formalizes under standard Lean axioms the ambient primal-dual Euclidean carriers,
the separable $\ell_1$ regularizer $g(x) = \|D x\|_1$ and its soft-thresholding proximal map,
the primal $\ell_1$-regularized convex quadratic program `(P)`, its Rockafellar–Wets perturbed
Lagrangian $\ell(x, y, z)$, the Fenchel–Lagrangian dual objective `(D)`, and weak duality.

## Main declarations

- **Ambient Euclidean product carriers**: `PrimalDualPair`, `PrimalDualTriple`, `mkPair`, `pairX`,
  `pairY`, `mkTriple`, `tripleX`, `tripleY`, `tripleZ`, with complete projection, extensionality,
  linearity, inner-product, and squared-norm APIs.
- **Separable $\ell_1$ regularizer & soft-thresholding**: `l1Reg`, `l1RegEReal`,
  `l1Reg_eq_sum_diag`, `convexOn_l1Reg`, `continuous_l1Reg`, `lowerSemicontinuous_l1RegEReal`,
  `isProperPotential_l1RegEReal`, `mem_subdifferential_l1RegEReal_iff`, `subdiffL1Proj`,
  `subdiffL1Proj_mem_subdifferential`, `norm_sub_subdiffL1Proj_le`,
  `fenchelConjugate_l1RegEReal`, `softThreshold`, `proximalOp_l1RegEReal_eq_softThreshold`,
  `eq_softThreshold_iff_mem_subdifferential`.
- **Primal problem, Lagrangian & dual formulation**: `quadSmoothObj`, `quadSmoothObj_taylor`,
  `primalObjective`, `IsPrimalFeasible`, `isPrimalFeasible_iff_exists_primalObjective_lt_top`,
  `perturbedPrimalObj`, `lagrangian`, `iInf_perturbedPrimalObj_eq_lagrangian`, `dualObjective`,
  `IsDualFeasible`, `isDualFeasible_iff_zero`, `dualObjective_le_lagrangian`,
  `dualObjective_le_primalObjective`.

## Source correspondence

Anchored to `SSN_PMM_report.tex` (`arXiv:2201.10211v2`):
- Section 1 (`(P)`, `(D)`): `quadSmoothObj`, `l1Reg`, `primalObjective`,
  `IsPrimalFeasible`, `dualObjective`, `IsDualFeasible`.
- Section 2.1 (perturbed objective and Lagrangian derivation): `perturbedPrimalObj`,
  `lagrangian`, `perturbedPrimalObj_zero`, `iInf_perturbedPrimalObj_eq_lagrangian`.
- Section 3 (soft-thresholding proximal formula): `softThreshold`,
  `proximalOp_l1RegEReal_eq_softThreshold`, `eq_softThreshold_iff_mem_subdifferential`.
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2201_10211

/-- Ambient $L^2$ Euclidean product $\mathbb{R}^n \times \mathbb{R}^m$ for primal-equality pairs
`(x, y)`. -/
abbrev PrimalDualPair (n m : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))

/-- Ambient $L^2$ Euclidean product $\mathbb{R}^n \times (\mathbb{R}^m \times \mathbb{R}^n)$ for
primal-dual triples `(x, y, z)`. -/
abbrev PrimalDualTriple (n m : ℕ) : Type :=
  WithLp 2
    (EuclideanSpace ℝ (Fin n) × WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)))

section ProductAPI

variable {n m : ℕ}

/-- Constructs `p : PrimalDualPair n m` from `x` and `y`. -/
def mkPair (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : PrimalDualPair n m :=
  WithLp.toLp 2 (x, y)

/-- Extracts the primal $\mathbb{R}^n$ component of `PrimalDualPair n m`. -/
def pairX (p : PrimalDualPair n m) : EuclideanSpace ℝ (Fin n) := p.ofLp.1

/-- Extracts the equality-multiplier $\mathbb{R}^m$ component of `PrimalDualPair n m`. -/
def pairY (p : PrimalDualPair n m) : EuclideanSpace ℝ (Fin m) := p.ofLp.2

theorem mkPair_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    mkPair x y = WithLp.toLp 2 (x, y) := rfl

theorem pairX_def (p : PrimalDualPair n m) : pairX p = p.ofLp.1 := rfl
theorem pairY_def (p : PrimalDualPair n m) : pairY p = p.ofLp.2 := rfl

@[simp, grind =] theorem pairX_mkPair (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : pairX (mkPair x y) = x := rfl

@[simp, grind =] theorem pairY_mkPair (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : pairY (mkPair x y) = y := rfl

@[simp, grind =] theorem mkPair_eta (p : PrimalDualPair n m) :
    mkPair (pairX p) (pairY p) = p := rfl

theorem PrimalDualPair.ext {p q : PrimalDualPair n m}
    (hx : pairX p = pairX q) (hy : pairY p = pairY q) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext hx hy)

attribute [scoped ext] PrimalDualPair.ext

@[simp, grind =] theorem mkPair_inj {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin m)} : mkPair x₁ y₁ = mkPair x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congrArg pairX h, congrArg pairY h⟩, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

@[simp, grind =] theorem pairX_zero : pairX (0 : PrimalDualPair n m) = 0 := rfl
@[simp, grind =] theorem pairY_zero : pairY (0 : PrimalDualPair n m) = 0 := rfl
@[simp, grind =] theorem mkPair_zero : mkPair (0 : EuclideanSpace ℝ (Fin n))
    (0 : EuclideanSpace ℝ (Fin m)) = 0 := rfl

@[simp, grind =] theorem pairX_add (p q : PrimalDualPair n m) :
    pairX (p + q) = pairX p + pairX q := rfl
@[simp, grind =] theorem pairY_add (p q : PrimalDualPair n m) :
    pairY (p + q) = pairY p + pairY q := rfl
@[simp, grind =] theorem mkPair_add (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    mkPair (x₁ + x₂) (y₁ + y₂) = mkPair x₁ y₁ + mkPair x₂ y₂ := rfl

@[simp, grind =] theorem pairX_sub (p q : PrimalDualPair n m) :
    pairX (p - q) = pairX p - pairX q := rfl
@[simp, grind =] theorem pairY_sub (p q : PrimalDualPair n m) :
    pairY (p - q) = pairY p - pairY q := rfl
@[simp, grind =] theorem mkPair_sub (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    mkPair (x₁ - x₂) (y₁ - y₂) = mkPair x₁ y₁ - mkPair x₂ y₂ := rfl

@[simp, grind =] theorem pairX_neg (p : PrimalDualPair n m) : pairX (-p) = -pairX p := rfl
@[simp, grind =] theorem pairY_neg (p : PrimalDualPair n m) : pairY (-p) = -pairY p := rfl
@[simp, grind =] theorem mkPair_neg (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : mkPair (-x) (-y) = -mkPair x y := rfl

@[simp, grind =] theorem pairX_smul (r : ℝ) (p : PrimalDualPair n m) :
    pairX (r • p) = r • pairX p := rfl
@[simp, grind =] theorem pairY_smul (r : ℝ) (p : PrimalDualPair n m) :
    pairY (r • p) = r • pairY p := rfl
@[simp, grind =] theorem smul_mkPair (r : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : r • mkPair x y = mkPair (r • x) (r • y) := rfl

/-- Real inner product expansion on `PrimalDualPair n m`. -/
theorem inner_primalDualPair (p q : PrimalDualPair n m) :
    ⟪p, q⟫_ℝ = ⟪pairX p, pairX q⟫_ℝ + ⟪pairY p, pairY q⟫_ℝ := by
  rw [WithLp.prod_inner_apply]; rfl

/-- Real inner product of two `mkPair` constructors. -/
@[grind =] theorem inner_mkPair (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    ⟪mkPair x₁ y₁, mkPair x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ :=
  inner_primalDualPair (mkPair x₁ y₁) (mkPair x₂ y₂)

/-- Squared Euclidean norm expansion on `PrimalDualPair n m`. -/
theorem norm_sq_primalDualPair (p : PrimalDualPair n m) :
    ‖p‖ ^ 2 = ‖pairX p‖ ^ 2 + ‖pairY p‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 p

@[simp, grind =] theorem norm_mkPair_sq (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : ‖mkPair x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 :=
  norm_sq_primalDualPair (mkPair x y)

/-- Constructs `p : PrimalDualTriple n m` from `(x, y, z)`. -/
def mkTriple (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) : PrimalDualTriple n m :=
  WithLp.toLp 2 (x, WithLp.toLp 2 (y, z))

/-- Extracts the primal $\mathbb{R}^n$ component of `PrimalDualTriple n m`. -/
def tripleX (p : PrimalDualTriple n m) : EuclideanSpace ℝ (Fin n) := p.ofLp.1

/-- Extracts the equality-multiplier $\mathbb{R}^m$ component of `PrimalDualTriple n m`. -/
def tripleY (p : PrimalDualTriple n m) : EuclideanSpace ℝ (Fin m) := p.ofLp.2.ofLp.1

/-- Extracts the box-multiplier $\mathbb{R}^n$ component of `PrimalDualTriple n m`. -/
def tripleZ (p : PrimalDualTriple n m) : EuclideanSpace ℝ (Fin n) := p.ofLp.2.ofLp.2

theorem mkTriple_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) : mkTriple x y z = WithLp.toLp 2 (x, WithLp.toLp 2 (y, z)) :=
  rfl

theorem tripleX_def (p : PrimalDualTriple n m) : tripleX p = p.ofLp.1 := rfl
theorem tripleY_def (p : PrimalDualTriple n m) : tripleY p = p.ofLp.2.ofLp.1 := rfl
theorem tripleZ_def (p : PrimalDualTriple n m) : tripleZ p = p.ofLp.2.ofLp.2 := rfl

@[simp, grind =] theorem tripleX_mkTriple (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    tripleX (mkTriple x y z) = x := rfl

@[simp, grind =] theorem tripleY_mkTriple (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    tripleY (mkTriple x y z) = y := rfl

@[simp, grind =] theorem tripleZ_mkTriple (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    tripleZ (mkTriple x y z) = z := rfl

@[simp, grind =] theorem mkTriple_eta (p : PrimalDualTriple n m) :
    mkTriple (tripleX p) (tripleY p) (tripleZ p) = p := rfl

theorem PrimalDualTriple.ext {p q : PrimalDualTriple n m}
    (hx : tripleX p = tripleX q) (hy : tripleY p = tripleY q) (hz : tripleZ p = tripleZ q) :
    p = q := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext hx (WithLp.ofLp_injective 2 (Prod.ext hy hz))

attribute [scoped ext] PrimalDualTriple.ext

@[simp, grind =] theorem mkTriple_inj {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin m)} {z₁ z₂ : EuclideanSpace ℝ (Fin n)} :
    mkTriple x₁ y₁ z₁ = mkTriple x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨fun h ↦ ⟨congrArg tripleX h, congrArg tripleY h, congrArg tripleZ h⟩,
    fun ⟨hx, hy, hz⟩ ↦ by rw [hx, hy, hz]⟩

@[simp, grind =] theorem tripleX_zero : tripleX (0 : PrimalDualTriple n m) = 0 := rfl
@[simp, grind =] theorem tripleY_zero : tripleY (0 : PrimalDualTriple n m) = 0 := rfl
@[simp, grind =] theorem tripleZ_zero : tripleZ (0 : PrimalDualTriple n m) = 0 := rfl
@[simp, grind =] theorem mkTriple_zero :
    mkTriple (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin m))
      (0 : EuclideanSpace ℝ (Fin n)) = 0 := rfl

@[simp, grind =] theorem tripleX_add (p q : PrimalDualTriple n m) :
    tripleX (p + q) = tripleX p + tripleX q := rfl
@[simp, grind =] theorem tripleY_add (p q : PrimalDualTriple n m) :
    tripleY (p + q) = tripleY p + tripleY q := rfl
@[simp, grind =] theorem tripleZ_add (p q : PrimalDualTriple n m) :
    tripleZ (p + q) = tripleZ p + tripleZ q := rfl
@[simp, grind =] theorem mkTriple_add (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    mkTriple (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) = mkTriple x₁ y₁ z₁ + mkTriple x₂ y₂ z₂ := rfl

@[simp, grind =] theorem tripleX_sub (p q : PrimalDualTriple n m) :
    tripleX (p - q) = tripleX p - tripleX q := rfl
@[simp, grind =] theorem tripleY_sub (p q : PrimalDualTriple n m) :
    tripleY (p - q) = tripleY p - tripleY q := rfl
@[simp, grind =] theorem tripleZ_sub (p q : PrimalDualTriple n m) :
    tripleZ (p - q) = tripleZ p - tripleZ q := rfl
@[simp, grind =] theorem mkTriple_sub (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    mkTriple (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) = mkTriple x₁ y₁ z₁ - mkTriple x₂ y₂ z₂ := rfl

@[simp, grind =] theorem tripleX_neg (p : PrimalDualTriple n m) :
    tripleX (-p) = -tripleX p := rfl
@[simp, grind =] theorem tripleY_neg (p : PrimalDualTriple n m) :
    tripleY (-p) = -tripleY p := rfl
@[simp, grind =] theorem tripleZ_neg (p : PrimalDualTriple n m) :
    tripleZ (-p) = -tripleZ p := rfl
@[simp, grind =] theorem mkTriple_neg (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    mkTriple (-x) (-y) (-z) = -mkTriple x y z := rfl

@[simp, grind =] theorem tripleX_smul (r : ℝ) (p : PrimalDualTriple n m) :
    tripleX (r • p) = r • tripleX p := rfl
@[simp, grind =] theorem tripleY_smul (r : ℝ) (p : PrimalDualTriple n m) :
    tripleY (r • p) = r • tripleY p := rfl
@[simp, grind =] theorem tripleZ_smul (r : ℝ) (p : PrimalDualTriple n m) :
    tripleZ (r • p) = r • tripleZ p := rfl
@[simp, grind =] theorem smul_mkTriple (r : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    r • mkTriple x y z = mkTriple (r • x) (r • y) (r • z) := rfl

/-- Real inner product expansion on `PrimalDualTriple n m`. -/
theorem inner_primalDualTriple (p q : PrimalDualTriple n m) :
    ⟪p, q⟫_ℝ = ⟪tripleX p, tripleX q⟫_ℝ + ⟪tripleY p, tripleY q⟫_ℝ + ⟪tripleZ p, tripleZ q⟫_ℝ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, ← add_assoc]; rfl

/-- Real inner product of two `mkTriple` constructors. -/
@[grind =] theorem inner_mkTriple (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪mkTriple x₁ y₁ z₁, mkTriple x₂ y₂ z₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ :=
  inner_primalDualTriple (mkTriple x₁ y₁ z₁) (mkTriple x₂ y₂ z₂)

/-- Squared Euclidean norm expansion on `PrimalDualTriple n m`. -/
theorem norm_sq_primalDualTriple (p : PrimalDualTriple n m) :
    ‖p‖ ^ 2 = ‖tripleX p‖ ^ 2 + ‖tripleY p‖ ^ 2 + ‖tripleZ p‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, ← add_assoc]; rfl

@[simp, grind =] theorem norm_mkTriple_sq (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    ‖mkTriple x y z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 :=
  norm_sq_primalDualTriple (mkTriple x y z)

/-- Continuous linear first-slot projection `tripleX` on `PrimalDualTriple n m`. -/
noncomputable def tripleXCLM (n m : ℕ) : PrimalDualTriple n m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

/-- Continuous linear second-slot projection `tripleY` on `PrimalDualTriple n m`. -/
noncomputable def tripleYCLM (n m : ℕ) : PrimalDualTriple n m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.fst ℝ _ _).comp <|
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp <|
      (ContinuousLinearMap.snd ℝ _ _).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

/-- Continuous linear third-slot projection `tripleZ` on `PrimalDualTriple n m`. -/
noncomputable def tripleZCLM (n m : ℕ) : PrimalDualTriple n m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.snd ℝ _ _).comp <|
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp <|
      (ContinuousLinearMap.snd ℝ _ _).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

@[simp, grind =] theorem tripleXCLM_apply (p : PrimalDualTriple n m) :
    tripleXCLM n m p = tripleX p := rfl
@[simp, grind =] theorem tripleYCLM_apply (p : PrimalDualTriple n m) :
    tripleYCLM n m p = tripleY p := rfl
@[simp, grind =] theorem tripleZCLM_apply (p : PrimalDualTriple n m) :
    tripleZCLM n m p = tripleZ p := rfl

end ProductAPI

section MatrixEuclideanHelpers

private lemma toEuclideanLin_apply_coord {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    (A.toEuclideanLin x) j = ∑ i : Fin n, A j i * x i := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Transpose adjointness of `Matrix.toEuclideanLin` with respect to the Euclidean inner product. -/
theorem inner_toEuclideanLin_transpose {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, toEuclideanLin_apply_coord, RCLike.inner_apply, conj_trivial,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Symmetry of the quadratic form induced by a positive semidefinite matrix on `EuclideanSpace`. -/
theorem inner_posSemidef_symm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪Q.toEuclideanLin x, y⟫_ℝ = ⟪x, Q.toEuclideanLin y⟫_ℝ := by
  have hsymm : Qᵀ = Q := hQ.isHermitian
  conv_rhs => rw [← hsymm]
  exact inner_toEuclideanLin_transpose Q x y

/-- Nonnegativity of the quadratic form induced by a positive semidefinite matrix. -/
theorem inner_posSemidef_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ ⟪x, Q.toEuclideanLin x⟫_ℝ := by
  have h := hQ.dotProduct_mulVec_nonneg x.ofLp
  simpa [PiLp.inner_apply, toEuclideanLin_apply_coord, dotProduct, Matrix.mulVec, mul_comm] using h

private lemma inner_posSemidef_eq_zero_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, Q.toEuclideanLin x⟫_ℝ = 0 ↔ Q.toEuclideanLin x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  suffices h : ∀ y, ⟪x, Q.toEuclideanLin y⟫_ℝ = 0 by
    have hself := h (Q.toEuclideanLin x)
    rw [← inner_posSemidef_symm hQ x (Q.toEuclideanLin x), real_inner_self_eq_norm_sq] at hself
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hself)
  intro y
  set s : ℝ := ⟪x, Q.toEuclideanLin y⟫_ℝ
  have hineq (t : ℝ) : 0 ≤ 2 * t * s + t ^ 2 * ⟪y, Q.toEuclideanLin y⟫_ℝ := by
    have hnn := inner_posSemidef_nonneg hQ (x + t • y)
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, hx, zero_add] at hnn
    have hsym : ⟪y, Q.toEuclideanLin x⟫_ℝ = s := by
      rw [real_inner_comm, inner_posSemidef_symm hQ x y]
    have hs_eq : ⟪x, Q.toEuclideanLin y⟫_ℝ = s := rfl
    have hsq : t * ⟪t • y, Q.toEuclideanLin y⟫_ℝ = t ^ 2 * ⟪y, Q.toEuclideanLin y⟫_ℝ := by
      rw [real_inner_smul_left]; ring
    rw [hsym, hs_eq, hsq] at hnn
    linarith
  by_contra hs_ne
  let t : ℝ := -s / (⟪y, Q.toEuclideanLin y⟫_ℝ + 1)
  have hden : 0 < ⟪y, Q.toEuclideanLin y⟫_ℝ + 1 := by linarith [inner_posSemidef_nonneg hQ y]
  have ht := hineq t
  have hmul := mul_nonneg ht (sq_pos_of_pos hden).le
  have hexp : (2 * t * s + t ^ 2 * ⟪y, Q.toEuclideanLin y⟫_ℝ) *
      (⟪y, Q.toEuclideanLin y⟫_ℝ + 1) ^ 2 =
      -s ^ 2 * (⟪y, Q.toEuclideanLin y⟫_ℝ + 2) := by
    dsimp only [t]; field_simp [hden.ne']; ring
  rw [hexp] at hmul
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs_ne
  nlinarith [inner_posSemidef_nonneg hQ y]

end MatrixEuclideanHelpers

/-! ### Separable $\ell_1$ Regularizer, Subdifferential, Conjugate, and Soft-Thresholding -/

section L1Regularizer

variable {n : ℕ}

/-- Separable $\ell_1$ regularizer $g(x) = \|D x\|_1 = \sum_i |(D x)_i|$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def l1Reg (D : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |(D.toEuclideanLin x) i|

/-- Extended-real lift of `l1Reg D` into `EReal`. -/
noncomputable def l1RegEReal (D : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (l1Reg D x : EReal)

theorem l1Reg_def (D : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1Reg D x = ∑ i : Fin n, |(D.toEuclideanLin x) i| := rfl

theorem l1RegEReal_def (D : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1RegEReal D x = (l1Reg D x : EReal) := rfl

@[simp, grind =] theorem l1RegEReal_apply (D : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : l1RegEReal D x = (l1Reg D x : EReal) := rfl

@[simp] theorem l1Reg_zero (D : Matrix (Fin n) (Fin n) ℝ) : l1Reg D 0 = 0 := by
  simp [l1Reg]

theorem l1Reg_nonneg (D : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ l1Reg D x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma toEuclideanLin_diag_apply {D : Matrix (Fin n) (Fin n) ℝ} (hD_diag : D.IsDiag)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (D.toEuclideanLin x) i = D i i * x i := by
  rw [toEuclideanLin_apply_coord, Finset.sum_eq_single i]
  · intro j _ hji; rw [hD_diag hji.symm, zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Coordinatewise diagonal formula $g(x) = \sum_i D_{i,i} |x_i|$ when `D` is positive semidefinite
and diagonal. -/
theorem l1Reg_eq_sum_diag {D : Matrix (Fin n) (Fin n) ℝ} (hD_psd : D.PosSemidef)
    (hD_diag : D.IsDiag) (x : EuclideanSpace ℝ (Fin n)) :
    l1Reg D x = ∑ i : Fin n, D i i * |x i| := by
  rw [l1Reg_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclideanLin_diag_apply hD_diag, abs_mul, abs_of_nonneg hD_psd.diag_nonneg]

/-- Convexity of `l1Reg D` on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_l1Reg (D : Matrix (Fin n) (Fin n) ℝ) : ConvexOn ℝ Set.univ (l1Reg D) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [l1Reg_def, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc |a * (D.toEuclideanLin x) i + b * (D.toEuclideanLin y) i|
      ≤ |a * (D.toEuclideanLin x) i| + |b * (D.toEuclideanLin y) i| := abs_add_le _ _
    _ = a * |(D.toEuclideanLin x) i| + b * |(D.toEuclideanLin y) i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Continuity of `l1Reg D` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_l1Reg (D : Matrix (Fin n) (Fin n) ℝ) : Continuous (l1Reg D) := by
  classical
  have hcomp (i : Fin n) :
      Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ |(D.toEuclideanLin x) i| :=
    continuous_abs.comp ((PiLp.continuous_apply 2 _ i).comp
      D.toEuclideanLin.continuous_of_finiteDimensional)
  have hgen : ∀ s : Finset (Fin n),
      Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, |(D.toEuclideanLin x) i| := by
    intro s
    refine Finset.induction_on s continuous_const fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact (hcomp a).add ih
  simpa only [funext (l1Reg_def D)] using hgen Finset.univ

/-- Convexity of the real epigraph of `l1RegEReal D`. -/
theorem convex_epigraph_l1RegEReal (D : Matrix (Fin n) (Fin n) ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | l1RegEReal D p.1 ≤ (p.2 : EReal)} := by
  convert (convexOn_l1Reg D).convex_epigraph using 1
  ext ⟨x, r⟩; simp [l1RegEReal, EReal.coe_le_coe_iff]

/-- Lower semicontinuity of `l1RegEReal D`. -/
theorem lowerSemicontinuous_l1RegEReal (D : Matrix (Fin n) (Fin n) ℝ) :
    LowerSemicontinuous (l1RegEReal D) :=
  (continuous_coe_real_ereal.comp (continuous_l1Reg D)).lowerSemicontinuous

/-- Properness of `l1RegEReal D` as an extended-real potential. -/
theorem isProperPotential_l1RegEReal (D : Matrix (Fin n) (Fin n) ℝ) :
    VariationalAnalysis.IsProperPotential (l1RegEReal D) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

/-- Coordinatewise characterization of the convex subdifferential of `l1RegEReal D` for positive
semidefinite diagonal `D`. -/
theorem mem_subdifferential_l1RegEReal_iff {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {x w : EuclideanSpace ℝ (Fin n)} :
    w ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) x ↔
      ∀ i : Fin n, |w i| ≤ D i i ∧ w i * x i = D i i * |x i| := by
  have heq : l1RegEReal D = fun z ↦ (l1Reg D z : EReal) := rfl
  rw [heq, TauCeti.mem_subdifferential_coe_iff]
  simp_rw [l1Reg_eq_sum_diag hD_psd hD_diag, innerₗ_apply_apply]
  constructor
  · intro h i
    have hcoord : ∀ t : ℝ, D i i * |x i| + (t - x i) * w i ≤ D i i * |t| := fun t ↦ by
      let x' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update x.ofLp i t)
      have hx' := h x'
      rw [PiLp.inner_apply] at hx'
      have h1 : ∑ j : Fin n, w j * (x' j - x j) = (t - x i) * w i := by
        rw [Finset.sum_eq_single i]
        · simp [x', mul_comm]
        · intro j _ hji; simp [x', Function.update_of_ne hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have h2 : ∑ j : Fin n, D j j * |x' j| - ∑ j : Fin n, D j j * |x j| =
          D i i * |t| - D i i * |x i| := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [x']
        · intro j _ hji; simp [x', Function.update_of_ne hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial] at hx'
      linarith
    have ht0 := hcoord 0
    have ht2 := hcoord (2 * x i)
    rw [abs_zero, mul_zero] at ht0
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht2
    have hwx : w i * x i = D i i * |x i| := by linarith
    have ht1 : w i ≤ D i i := by have := hcoord 1; rw [abs_one, mul_one] at this; linarith
    have htm1 : -w i ≤ D i i := by
      have := hcoord (-1); rw [abs_neg, abs_one, mul_one] at this; linarith
    exact ⟨abs_le.mpr ⟨by linarith, ht1⟩, hwx⟩
  · intro h x'
    rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨hw_abs, hw_eq⟩ := h i
    have hle : w i * x' i ≤ D i i * |x' i| := by
      calc w i * x' i ≤ |w i * x' i| := le_abs_self _
        _ = |w i| * |x' i| := abs_mul _ _
        _ ≤ D i i * |x' i| := mul_le_mul_of_nonneg_right hw_abs (abs_nonneg _)
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    linarith

/-- Sign-split coordinatewise characterization of `∂(l1RegEReal D)(x)` for positive semidefinite
diagonal `D`. -/
theorem mem_subdifferential_l1RegEReal_iff_cases {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {x w : EuclideanSpace ℝ (Fin n)} :
    w ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) x ↔
      ∀ i : Fin n, (0 < x i → w i = D i i) ∧ (x i < 0 → w i = -D i i) ∧
        (x i = 0 → w i ∈ Set.Icc (-D i i) (D i i)) := by
  rw [mem_subdifferential_l1RegEReal_iff hD_psd hD_diag]
  refine forall_congr' fun i ↦ ?_
  have hd : 0 ≤ D i i := hD_psd.diag_nonneg
  rcases lt_trichotomy (x i) 0 with hneg | hzero | hpos
  · have h1 : ¬ 0 < x i := not_lt.mpr hneg.le
    have h2 : x i ≠ 0 := hneg.ne
    simp only [h1, IsEmpty.forall_iff, hneg, forall_const, h2, true_and, and_true]
    rw [abs_of_neg hneg]
    exact ⟨fun ⟨_, heq⟩ ↦ mul_right_cancel₀ h2 (by linarith),
      fun hw ↦ ⟨by rw [hw, abs_neg, abs_of_nonneg hd], by rw [hw]; ring⟩⟩
  · simp [hzero, abs_le]
  · have h1 : ¬ x i < 0 := not_lt.mpr hpos.le
    have h2 : x i ≠ 0 := hpos.ne'
    simp only [hpos, forall_const, h1, IsEmpty.forall_iff, h2, and_true]
    rw [abs_of_pos hpos]
    exact ⟨fun ⟨_, heq⟩ ↦ mul_right_cancel₀ h2 heq,
      fun hw ↦ ⟨by rw [hw, abs_of_nonneg hd], by rw [hw]⟩⟩

/-- Explicit coordinatewise Euclidean projection onto the subdifferential $\partial g(x)$ of
`l1RegEReal D`. -/
noncomputable def subdiffL1Proj (D : Matrix (Fin n) (Fin n) ℝ)
    (x w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    if 0 < x i then D i i else if x i < 0 then -D i i else max (min (w i) (D i i)) (-D i i)

theorem subdiffL1Proj_def (D : Matrix (Fin n) (Fin n) ℝ) (x w : EuclideanSpace ℝ (Fin n)) :
    subdiffL1Proj D x w = WithLp.toLp 2 fun i ↦
      if 0 < x i then D i i else if x i < 0 then -D i i else max (min (w i) (D i i)) (-D i i) :=
  rfl

@[simp, grind =] theorem subdiffL1Proj_apply (D : Matrix (Fin n) (Fin n) ℝ)
    (x w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    subdiffL1Proj D x w i =
      if 0 < x i then D i i else if x i < 0 then -D i i else max (min (w i) (D i i)) (-D i i) :=
  rfl

/-- `subdiffL1Proj D x w` belongs to `∂(l1RegEReal D)(x)` when `D` is positive semidefinite and
diagonal. -/
theorem subdiffL1Proj_mem_subdifferential {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) (x w : EuclideanSpace ℝ (Fin n)) :
    subdiffL1Proj D x w ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) x := by
  rw [mem_subdifferential_l1RegEReal_iff_cases hD_psd hD_diag]
  intro i
  have hd : 0 ≤ D i i := hD_psd.diag_nonneg
  refine ⟨fun hp ↦ by simp [hp], fun hn ↦ by simp [hn, not_lt.mpr hn.le], fun hz ↦ ?_⟩
  simp only [subdiffL1Proj_apply, hz, lt_irrefl, ↓reduceIte, Set.mem_Icc, le_max_iff, max_le_iff,
    min_le_iff]
  exact ⟨Or.inr le_rfl, Or.inr le_rfl, by linarith⟩

/-- Nearest-point optimality of `subdiffL1Proj D x w` on `∂(l1RegEReal D)(x)`. -/
theorem norm_sub_subdiffL1Proj_le {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {x w s : EuclideanSpace ℝ (Fin n)}
    (hs : s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) x) :
    ‖w - subdiffL1Proj D x w‖ ≤ ‖w - s‖ := by
  have hs_cases := (mem_subdifferential_l1RegEReal_iff_cases hD_psd hD_diag).mp hs
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply]
  obtain ⟨hpos_s, hneg_s, hzero_s⟩ := hs_cases i
  rcases lt_trichotomy (x i) 0 with hneg | hzero | hpos
  · rw [subdiffL1Proj_apply, hneg_s hneg]
    simp [hneg, not_lt.mpr hneg.le]
  · have hsi : -D i i ≤ s i ∧ s i ≤ D i i := hzero_s hzero
    have hd : 0 ≤ D i i := hD_psd.diag_nonneg
    simp only [subdiffL1Proj_apply, hzero, lt_irrefl, ↓reduceIte]
    rcases le_total (w i) (-D i i) with hw1 | hw1
    · rw [min_eq_left (by linarith), max_eq_right hw1]
      nlinarith
    · rcases le_total (w i) (D i i) with hw2 | hw2
      · rw [min_eq_left hw2, max_eq_left hw1, sub_self]
        nlinarith [sq_nonneg (w i - s i)]
      · rw [min_eq_right hw2, max_eq_left (by linarith)]
        nlinarith
  · rw [subdiffL1Proj_apply, hpos_s hpos]
    simp [hpos]

/-- Exact infimal-distance formula for `∂(l1RegEReal D)(x)` via `subdiffL1Proj`. -/
theorem infDist_subdifferential_l1RegEReal {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) (x w : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist w
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) x) =
      ‖w - subdiffL1Proj D x w‖ := by
  have hmem := subdiffL1Proj_mem_subdifferential hD_psd hD_diag x w
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hmem).trans_eq (dist_eq_norm _ _)) ?_
  refine (Metric.le_infDist ⟨_, hmem⟩).mpr fun s hs ↦ ?_
  rw [dist_eq_norm]
  exact norm_sub_subdiffL1Proj_le hD_psd hD_diag hs

/-- Fenchel conjugate of `l1RegEReal D`: the characteristic indicator of the weighted $\ell_\infty$
ball $\{u \mid \forall i,\, |u_i| \le D_{i,i}\}$. -/
theorem fenchelConjugate_l1RegEReal {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) (w : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) w =
      VariationalAnalysis.charIndicator {u : EuclideanSpace ℝ (Fin n) | ∀ i, |u i| ≤ D i i} w := by
  by_cases hw : ∀ i : Fin n, |w i| ≤ D i i
  · rw [VariationalAnalysis.charIndicator_of_mem hw]
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun x ↦ ?_) ?_
    · rw [innerₗ_apply_apply, l1RegEReal_apply, ← EReal.coe_sub, EReal.coe_nonpos,
        l1Reg_eq_sum_diag hD_psd hD_diag, PiLp.inner_apply, sub_nonpos]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      calc w i * x i ≤ |w i * x i| := le_abs_self _
        _ = |w i| * |x i| := abs_mul _ _
        _ ≤ D i i * |x i| := mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)
    · simpa [l1RegEReal] using
        TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) 0 w
  · rw [VariationalAnalysis.charIndicator_of_notMem hw, eq_top_iff]
    push Not at hw
    obtain ⟨i, hi⟩ := hw
    have hd : 0 ≤ D i i := hD_psd.diag_nonneg
    have hwi_ne : w i ≠ 0 := fun h0 ↦ by simp [h0] at hi; linarith
    have hδ : 0 < |w i| - D i i := sub_pos.mpr hi
    refine le_of_forall_lt fun c hc ↦ ?_
    rcases eq_or_ne c ⊥ with rfl | hc_bot
    · have h0 : l1RegEReal D 0 ≠ ⊤ := EReal.coe_ne_top _
      exact bot_lt_iff_ne_bot.mpr
        (TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ (Fin n))) h0 w)
    · have hc_top : c ≠ ⊤ := hc.ne
      set r := c.toReal
      have hr : (r : EReal) = c := EReal.coe_toReal hc_top hc_bot
      let t : ℝ := (max r 0 + 1) / (|w i| - D i i)
      have ht_pos : 0 < t := div_pos (by positivity) hδ
      let x : EuclideanSpace ℝ (Fin n) := (t * Real.sign (w i)) • EuclideanSpace.single i (1 : ℝ)
      have hsign_sq : Real.sign (w i) * w i = |w i| := by
        rcases lt_or_gt_of_ne hwi_ne with hn | hp
        · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
        · rw [Real.sign_of_pos hp, abs_of_pos hp]; ring
      have hsign_abs : |Real.sign (w i)| = 1 := by
        rcases lt_or_gt_of_ne hwi_ne with hn | hp
        · simp [Real.sign_of_neg hn]
        · simp [Real.sign_of_pos hp]
      have hx_coord (j : Fin n) : x j = if j = i then t * Real.sign (w i) else 0 := by
        simp [x, EuclideanSpace.single, PiLp.single_apply]
      have hval : ⟪x, w⟫_ℝ - l1Reg D x = max r 0 + 1 := by
        rw [l1Reg_eq_sum_diag hD_psd hD_diag]
        have h1 : ⟪x, w⟫_ℝ = t * |w i| := by
          rw [PiLp.inner_apply, Finset.sum_eq_single i]
          · simp only [hx_coord, ↓reduceIte, RCLike.inner_apply, conj_trivial]
            calc w i * (t * Real.sign (w i)) = t * (Real.sign (w i) * w i) := by ring
              _ = t * |w i| := by rw [hsign_sq]
          · intro j _ hji; simp [hx_coord, hji]
          · intro hmem; exact (hmem (Finset.mem_univ i)).elim
        have h2 : ∑ j : Fin n, D j j * |x j| = t * D i i := by
          rw [Finset.sum_eq_single i]
          · simp only [hx_coord, ↓reduceIte, abs_mul, abs_of_pos ht_pos, hsign_abs, mul_one]
            ring
          · intro j _ hji; simp [hx_coord, hji]
          · intro hmem; exact (hmem (Finset.mem_univ i)).elim
        rw [h1, h2, ← mul_sub]
        dsimp only [t]
        exact div_mul_cancel₀ _ hδ.ne'
      have hle := TauCeti.sub_le_fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) x w
      rw [innerₗ_apply_apply, l1RegEReal_apply, ← EReal.coe_sub, hval] at hle
      refine lt_of_lt_of_le ?_ hle
      rw [← hr, EReal.coe_lt_coe_iff]
      linarith [le_max_left r 0]

/-- Coordinatewise soft-thresholding operator
$(\mathbf{prox}_{\zeta g}(w))_i = \max\{|w_i| - \zeta D_{i,i}, 0\}\,\mathrm{sign}(w_i)$. -/
noncomputable def softThreshold (D : Matrix (Fin n) (Fin n) ℝ) (ζ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ max (|w i| - ζ * D i i) 0 * Real.sign (w i))

theorem softThreshold_def (D : Matrix (Fin n) (Fin n) ℝ) (ζ : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    softThreshold D ζ w = WithLp.toLp 2 (fun i ↦ max (|w i| - ζ * D i i) 0 * Real.sign (w i)) :=
  rfl

@[simp, grind =] theorem softThreshold_apply (D : Matrix (Fin n) (Fin n) ℝ) (ζ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    softThreshold D ζ w i = max (|w i| - ζ * D i i) 0 * Real.sign (w i) := rfl

private lemma sub_softThreshold_mem_subdifferential {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {ζ : ℝ} (hζ : 0 < ζ)
    (w : EuclideanSpace ℝ (Fin n)) :
    (1 / ζ) • (w - softThreshold D ζ w) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (l1RegEReal D) (softThreshold D ζ w) := by
  rw [mem_subdifferential_l1RegEReal_iff hD_psd hD_diag]
  intro i
  have hd : 0 ≤ D i i := hD_psd.diag_nonneg
  simp only [PiLp.smul_apply, PiLp.sub_apply, softThreshold_apply, smul_eq_mul]
  set t := w i
  rcases le_or_gt (|t|) (ζ * D i i) with hle | hgt
  · rw [max_eq_right (sub_nonpos.mpr hle), zero_mul, sub_zero, abs_zero, mul_zero, mul_zero]
    refine ⟨?_, rfl⟩
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hζ)]
    exact (mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hζ.le)).trans_eq
      (by field_simp [hζ.ne'])
  · have ht_ne : t ≠ 0 := fun h0 ↦ by simp [h0] at hgt; nlinarith
    rw [max_eq_left (sub_nonneg.mpr hgt.le)]
    rcases lt_or_gt_of_ne ht_ne with hneg | hpos
    · have hs : (|t| - ζ * D i i) * Real.sign t = t + ζ * D i i := by
        rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
      have hs_neg : t + ζ * D i i < 0 := by rw [abs_of_neg hneg] at hgt; linarith
      rw [hs, show t - (t + ζ * D i i) = -(ζ * D i i) by ring,
        show 1 / ζ * -(ζ * D i i) = -D i i by field_simp [hζ.ne'],
        abs_neg, abs_of_nonneg hd, abs_of_neg hs_neg]
      exact ⟨le_rfl, by ring⟩
    · have hs : (|t| - ζ * D i i) * Real.sign t = t - ζ * D i i := by
        rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring
      have hs_pos : 0 < t - ζ * D i i := by rw [abs_of_pos hpos] at hgt; linarith
      rw [hs, show t - (t - ζ * D i i) = ζ * D i i by ring,
        show 1 / ζ * (ζ * D i i) = D i i by field_simp [hζ.ne'],
        abs_of_nonneg hd, abs_of_pos hs_pos]
      exact ⟨le_rfl, rfl⟩

/-- For `0 < ζ` and positive semidefinite diagonal `D`, the Hilbert-space proximal operator of
`l1RegEReal D` at step size `ζ` coincides with `softThreshold D ζ`. -/
theorem proximalOp_l1RegEReal_eq_softThreshold {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {ζ : ℝ} (hζ : 0 < ζ)
    (w : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.proximalOp (l1RegEReal D) (Real.toNNReal ζ) w = softThreshold D ζ w := by
  have hτ : (0 : ℝ≥0) < Real.toNNReal ζ := Real.toNNReal_pos.mpr hζ
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential (isProperPotential_l1RegEReal D)
    (convex_epigraph_l1RegEReal D) (lowerSemicontinuous_l1RegEReal D) hτ]
  rw [Real.coe_toNNReal ζ hζ.le, ← one_div]
  exact sub_softThreshold_mem_subdifferential hD_psd hD_diag hζ w

/-- Subdifferential resolvent equivalence for `softThreshold D ζ` (`0 < ζ`). -/
theorem eq_softThreshold_iff_mem_subdifferential {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {ζ : ℝ} (hζ : 0 < ζ)
    {u w : EuclideanSpace ℝ (Fin n)} :
    u = softThreshold D ζ w ↔
      (1 / ζ) • (w - u) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) u := by
  have hτ : (0 : ℝ≥0) < Real.toNNReal ζ := Real.toNNReal_pos.mpr hζ
  rw [← proximalOp_l1RegEReal_eq_softThreshold hD_psd hD_diag hζ w,
    VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential (isProperPotential_l1RegEReal D)
      (convex_epigraph_l1RegEReal D) (lowerSemicontinuous_l1RegEReal D) hτ,
    Real.coe_toNNReal ζ hζ.le, one_div]

end L1Regularizer

/-! ### Primal Problem `(P)`, Perturbed Lagrangian, and Dual Problem `(D)` -/

section PrimalDualFormulation

variable {n m : ℕ}

/-- Smooth quadratic term $f(x) = c^\top x + \frac{1}{2} x^\top Q x$. -/
noncomputable def quadSmoothObj (c : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪c, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ

theorem quadSmoothObj_def (c : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadSmoothObj c Q x = ⟪c, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ := rfl

/-- Second-order Taylor expansion of `quadSmoothObj c Q`. -/
theorem quadSmoothObj_taylor {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (c x y : EuclideanSpace ℝ (Fin n)) :
    quadSmoothObj c Q y - quadSmoothObj c Q x - ⟪c + Q.toEuclideanLin x, y - x⟫_ℝ =
      (1 / 2 : ℝ) * ⟪y - x, Q.toEuclideanLin (y - x)⟫_ℝ := by
  simp only [quadSmoothObj_def, map_sub, inner_add_left, inner_sub_left, inner_sub_right]
  have hsym := inner_posSemidef_symm hQ x y
  have hcomm1 := real_inner_comm (Q.toEuclideanLin x) y
  have hcomm2 := real_inner_comm (Q.toEuclideanLin x) x
  linarith

/-- First-order convexity inequality for `quadSmoothObj c Q` when `Q` is positive semidefinite. -/
theorem quadSmoothObj_add_inner_le {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (c x y : EuclideanSpace ℝ (Fin n)) :
    quadSmoothObj c Q x + ⟪c + Q.toEuclideanLin x, y - x⟫_ℝ ≤ quadSmoothObj c Q y := by
  linarith [quadSmoothObj_taylor hQ c x y, inner_posSemidef_nonneg hQ (y - x)]

/-- Fréchet gradient `c + Q.toEuclideanLin x` of `quadSmoothObj c Q` at `x` for positive
semidefinite `Q`. -/
theorem hasGradientAt_quadSmoothObj {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (c x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadSmoothObj c Q) (c + Q.toEuclideanLin x) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let Qclm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Q.toEuclideanLin.toContinuousLinearMap
  let C : ℝ := (1 / 2 : ℝ) * ‖Qclm‖ + 1
  have hC : 0 < C := by positivity
  filter_upwards [Metric.ball_mem_nhds x (div_pos hε hC)] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  rw [Real.norm_eq_abs, quadSmoothObj_taylor hQ c x y, abs_of_nonneg
    (mul_nonneg (by norm_num) (inner_posSemidef_nonneg hQ (y - x)))]
  have hcs : ⟪y - x, Q.toEuclideanLin (y - x)⟫_ℝ ≤ ‖Qclm‖ * ‖y - x‖ ^ 2 := by
    calc ⟪y - x, Q.toEuclideanLin (y - x)⟫_ℝ
        ≤ ‖y - x‖ * ‖Qclm (y - x)‖ := real_inner_le_norm _ _
      _ ≤ ‖y - x‖ * (‖Qclm‖ * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left (Qclm.le_opNorm (y - x)) (norm_nonneg _)
      _ = ‖Qclm‖ * ‖y - x‖ ^ 2 := by ring
  calc (1 / 2 : ℝ) * ⟪y - x, Q.toEuclideanLin (y - x)⟫_ℝ
      ≤ (1 / 2 : ℝ) * (‖Qclm‖ * ‖y - x‖ ^ 2) := by linarith
    _ ≤ (C * ‖y - x‖) * ‖y - x‖ := by
        have : (1 / 2 : ℝ) * ‖Qclm‖ ≤ C := by dsimp [C]; linarith
        nlinarith [sq_nonneg ‖y - x‖]
    _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right ((lt_div_iff₀' hC).mp hy).le (norm_nonneg _)

/-- Extended-real primal objective
$\varphi(x) = c^\top x + \frac{1}{2} x^\top Q x + \|D x\|_1 + \delta_{\mathcal{K}}(x)
+ \delta_{\{0\}}(b - A x)$. -/
noncomputable def primalObjective (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((quadSmoothObj c Q x + l1Reg D x : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u) x +
    VariationalAnalysis.charIndicator {0} (b - A.toEuclideanLin x)

theorem primalObjective_def (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    primalObjective c Q D l u A b x = ((quadSmoothObj c Q x + l1Reg D x : ℝ) : EReal) +
      VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u) x +
      VariationalAnalysis.charIndicator {0} (b - A.toEuclideanLin x) := rfl

/-- Primal feasibility: existence of $x \in \mathcal{K}$ with $A x = b$. -/
def IsPrimalFeasible (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ x ∈ BoxProjection.extendedBox l u, A.toEuclideanLin x = b

theorem isPrimalFeasible_def (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    IsPrimalFeasible l u A b = (∃ x ∈ BoxProjection.extendedBox l u, A.toEuclideanLin x = b) := rfl

@[simp, grind =] theorem isPrimalFeasible_iff {l u : Fin n → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} :
    IsPrimalFeasible l u A b ↔ ∃ x ∈ BoxProjection.extendedBox l u, A.toEuclideanLin x = b :=
  Iff.rfl

theorem primalObjective_of_feasible (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    {l u : Fin n → EReal} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hx_box : x ∈ BoxProjection.extendedBox l u)
    (hx_eq : A.toEuclideanLin x = b) :
    primalObjective c Q D l u A b x = ((quadSmoothObj c Q x + l1Reg D x : ℝ) : EReal) := by
  simp [primalObjective_def, hx_box, hx_eq]

theorem primalObjective_ne_bot (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : primalObjective c Q D l u A b x ≠ ⊥ := by
  rw [primalObjective_def]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr
    ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot _ _⟩,
    VariationalAnalysis.charIndicator_ne_bot _ _⟩

/-- `primalObjective c Q D l u A b x < ⊤` iff `x` satisfies both box and equality constraints. -/
theorem primalObjective_lt_top_iff {c : EuclideanSpace ℝ (Fin n)} {Q D : Matrix (Fin n) (Fin n) ℝ}
    {l u : Fin n → EReal} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    primalObjective c Q D l u A b x < ⊤ ↔
      x ∈ BoxProjection.extendedBox l u ∧ A.toEuclideanLin x = b := by
  rw [lt_top_iff_ne_top]
  by_cases hbox : x ∈ BoxProjection.extendedBox l u
  · by_cases heq : A.toEuclideanLin x = b
    · simp [primalObjective_def, hbox, heq]
    · have hne : b - A.toEuclideanLin x ∉ ({0} : Set (EuclideanSpace ℝ (Fin m))) := fun h0 ↦
        heq (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0)).symm
      rw [primalObjective_def, VariationalAnalysis.charIndicator_of_mem hbox, add_zero,
        VariationalAnalysis.charIndicator_of_notMem hne,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      simp [heq]
  · rw [primalObjective_def, VariationalAnalysis.charIndicator_of_notMem hbox,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
    simp [hbox]

/-- `IsPrimalFeasible l u A b` is equivalent to `primalObjective` having nonempty effective domain.
-/
theorem isPrimalFeasible_iff_exists_primalObjective_lt_top (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    IsPrimalFeasible l u A b ↔ ∃ x, primalObjective c Q D l u A b x < ⊤ := by
  simp_rw [primalObjective_lt_top_iff]; rfl

/-- Rockafellar–Wets perturbed primal objective
$\hat{\varphi}(x, u', w') = c^\top x + \frac{1}{2} x^\top Q x + g(x) + \delta_{\mathcal{K}}(x + w')
+ \delta_{\{0\}}(b - A x + u')$. -/
noncomputable def perturbedPrimalObj (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (u' : EuclideanSpace ℝ (Fin m)) (w' : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((quadSmoothObj c Q x + l1Reg D x : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u) (x + w') +
    VariationalAnalysis.charIndicator {0} (b - A.toEuclideanLin x + u')

theorem perturbedPrimalObj_def (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u' : EuclideanSpace ℝ (Fin m))
    (w' : EuclideanSpace ℝ (Fin n)) :
    perturbedPrimalObj c Q D l u A b x u' w' =
      ((quadSmoothObj c Q x + l1Reg D x : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u) (x + w') +
        VariationalAnalysis.charIndicator {0} (b - A.toEuclideanLin x + u') := rfl

/-- Zero-perturbation specialization $\hat{\varphi}(x, 0, 0) = \varphi(x)$. -/
@[simp] theorem perturbedPrimalObj_zero (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    perturbedPrimalObj c Q D l u A b x 0 0 = primalObjective c Q D l u A b x := by
  simp [perturbedPrimalObj_def, primalObjective_def]

/-- Primal-dual Lagrangian
$\ell(x, y, z) = c^\top x + \frac{1}{2} x^\top Q x + g(x) + z^\top x - \delta_{\mathcal{K}}^*(z)
- y^\top (A x - b)$. -/
noncomputable def lagrangian (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((quadSmoothObj c Q x + l1Reg D x + ⟪z, x⟫_ℝ - ⟪y, A.toEuclideanLin x - b⟫_ℝ : ℝ) : EReal) -
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) z

theorem lagrangian_def (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    lagrangian c Q D l u A b x y z =
      ((quadSmoothObj c Q x + l1Reg D x + ⟪z, x⟫_ℝ -
          ⟪y, A.toEuclideanLin x - b⟫_ℝ : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
          (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) z := rfl

private lemma ereal_neg_iSup {ι : Type*} (f : ι → EReal) : -(⨆ i, f i) = ⨅ i, -f i := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun i ↦ ?_
    rw [EReal.neg_le_neg_iff]
    exact le_iSup f i
  · rw [EReal.le_neg]
    refine iSup_le fun i ↦ ?_
    rw [EReal.le_neg]
    exact iInf_le (fun j ↦ -f j) i

private lemma ereal_coe_sub_iSup {ι : Type*} (r : ℝ) (f : ι → EReal) :
    (r : EReal) - (⨆ i, f i) = ⨅ i, ((r : EReal) - f i) := by
  rw [sub_eq_add_neg, ereal_neg_iSup, add_comm]
  have h := (EReal.iInf_sub_coe (fun i ↦ -f i) (-r)).symm
  simp only [sub_eq_add_neg, ← EReal.coe_neg, neg_neg] at h ⊢
  rw [h]
  exact iInf_congr fun i ↦ add_comm _ _

/-- Rockafellar–Wets perturbation derivation of the Lagrangian:
$\inf_{u', w'} \{\hat{\varphi}(x, u', w') - \langle y, u'\rangle - \langle z, w'\rangle\}
= \ell(x, y, z)$. -/
theorem iInf_perturbedPrimalObj_eq_lagrangian (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    (⨅ u', ⨅ w', (perturbedPrimalObj c Q D l u A b x u' w' -
        ((⟪y, u'⟫_ℝ + ⟪z, w'⟫_ℝ : ℝ) : EReal))) =
      lagrangian c Q D l u A b x y z := by
  set K : Set (EuclideanSpace ℝ (Fin n)) := BoxProjection.extendedBox l u
  have hu_step : ∀ u' : EuclideanSpace ℝ (Fin m), u' ≠ A.toEuclideanLin x - b →
      (⨅ w', (perturbedPrimalObj c Q D l u A b x u' w' -
        ((⟪y, u'⟫_ℝ + ⟪z, w'⟫_ℝ : ℝ) : EReal))) = ⊤ := fun u' hu' ↦ by
    have hmem : b - A.toEuclideanLin x + u' ∉ ({0} : Set (EuclideanSpace ℝ (Fin m))) := by
      rw [Set.mem_singleton_iff]
      intro h0; exact hu' (by rw [← zero_add (A.toEuclideanLin x - b), ← h0]; abel)
    refine eq_top_iff.mpr (le_iInf fun w' ↦ ?_)
    rw [perturbedPrimalObj_def, VariationalAnalysis.charIndicator_of_notMem hmem,
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr
        ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot _ _⟩),
      sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe]
  have hcollapse : (⨅ u', ⨅ w', (perturbedPrimalObj c Q D l u A b x u' w' -
        ((⟪y, u'⟫_ℝ + ⟪z, w'⟫_ℝ : ℝ) : EReal))) =
      ⨅ w', (perturbedPrimalObj c Q D l u A b x (A.toEuclideanLin x - b) w' -
        ((⟪y, A.toEuclideanLin x - b⟫_ℝ + ⟪z, w'⟫_ℝ : ℝ) : EReal)) := by
    refine le_antisymm (iInf_le _ (A.toEuclideanLin x - b)) (le_iInf fun u' ↦ ?_)
    by_cases hu' : u' = A.toEuclideanLin x - b
    · subst hu'; exact le_rfl
    · rw [hu_step u' hu']; exact le_top
  rw [hcollapse, ← (Equiv.subRight x).iInf_comp, lagrangian_def, TauCeti.fenchelConjugate_apply,
    ereal_coe_sub_iSup]
  refine iInf_congr fun k ↦ ?_
  simp only [Equiv.subRight_apply, innerₗ_apply_apply]
  have hsub : b - A.toEuclideanLin x + (A.toEuclideanLin x - b) = 0 := by abel
  have hxk : x + (k - x) = k := by abel
  rw [perturbedPrimalObj_def, hsub, hxk,
    VariationalAnalysis.charIndicator_of_mem (Set.mem_singleton 0), add_zero]
  by_cases hk : k ∈ K
  · rw [VariationalAnalysis.charIndicator_of_mem hk, add_zero, sub_zero, ← EReal.coe_sub,
      ← EReal.coe_sub]
    congr 1
    have hzk : ⟪z, k - x⟫_ℝ = ⟪k, z⟫_ℝ - ⟪z, x⟫_ℝ := by
      rw [inner_sub_right, real_inner_comm z k]
    rw [hzk]
    ring
  · rw [VariationalAnalysis.charIndicator_of_notMem hk,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), sub_eq_add_neg, ← EReal.coe_neg,
      EReal.top_add_coe, EReal.sub_top, sub_eq_add_neg, EReal.neg_bot, EReal.coe_add_top]

/-- Repaired Fenchel–Lagrangian dual maximization objective
$d(x, y, z) = b^\top y - \frac{1}{2} x^\top Q x - \delta_{\mathcal{K}}^*(z)
- g^*(A^\top y - c - Q x - z)$. -/
noncomputable def dualObjective (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((⟪b, y⟫_ℝ - (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ : ℝ) : EReal) -
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) z -
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (l1RegEReal D) (Aᵀ.toEuclideanLin y - c - Q.toEuclideanLin x - z)

theorem dualObjective_def (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    dualObjective c Q D l u A b x y z =
      ((⟪b, y⟫_ℝ - (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
          (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) z -
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
          (l1RegEReal D) (Aᵀ.toEuclideanLin y - c - Q.toEuclideanLin x - z) := rfl

/-- Dual feasibility: existence of a triple `(x, y, z)` at which `dualObjective` exceeds `⊥`. -/
def IsDualFeasible (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ x y z, ⊥ < dualObjective c Q D l u A b x y z

theorem isDualFeasible_def (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    IsDualFeasible c Q D l u A b = ∃ x y z, ⊥ < dualObjective c Q D l u A b x y z := rfl

@[simp, grind =] theorem isDualFeasible_iff {c : EuclideanSpace ℝ (Fin n)}
    {Q D : Matrix (Fin n) (Fin n) ℝ} {l u : Fin n → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} :
    IsDualFeasible c Q D l u A b ↔ ∃ x y z, ⊥ < dualObjective c Q D l u A b x y z := Iff.rfl

private lemma bot_lt_coe_sub_sub_iff (r₁ r₂ : ℝ) (u v : EReal) :
    ⊥ < (r₁ : EReal) - u - v ↔ ⊥ < (r₂ : EReal) - u - v := by
  cases u with
  | bot =>
    cases v with
    | bot => simp [sub_eq_add_neg]
    | coe s => simp [sub_eq_add_neg]
    | top => simp [sub_eq_add_neg]
  | coe s =>
    cases v with
    | bot => simp [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add]
    | coe t => simp [← EReal.coe_sub]
    | top => simp [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add]
  | top =>
    cases v with
    | bot => simp [sub_eq_add_neg]
    | coe s => simp [sub_eq_add_neg]
    | top => simp [sub_eq_add_neg]

/-- Right-hand-side `b`-independence of dual feasibility (`IsDualFeasible`). -/
theorem isDualFeasible_iff_zero (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    IsDualFeasible c Q D l u A b ↔ IsDualFeasible c Q D l u A 0 := by
  simp only [isDualFeasible_iff, dualObjective_def]
  exact exists_congr fun x ↦ exists_congr fun y ↦ exists_congr fun z ↦
    bot_lt_coe_sub_sub_iff _ _ _ _

theorem dualObjective_ne_top (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    dualObjective c Q D l u A b x y z ≠ ⊤ := by
  obtain ⟨k₀, hk₀⟩ := BoxProjection.nonempty_extendedBox_iff.mpr hBox
  have hk_top : VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u) k₀ ≠ ⊤ := by
    simp [hk₀]
  have hk_bot : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) z ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot _ hk_top z
  have hg_top0 : l1RegEReal D 0 ≠ ⊤ := EReal.coe_ne_top (l1Reg D 0)
  have hg_bot : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (l1RegEReal D) (Aᵀ.toEuclideanLin y - c - Q.toEuclideanLin x - z) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot _ hg_top0 _
  rw [dualObjective_def]
  set u₁ := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
    (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) z
  set u₂ := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
    (l1RegEReal D) (Aᵀ.toEuclideanLin y - c - Q.toEuclideanLin x - z)
  cases hu₁ : u₁ with
  | bot => exact (hk_bot hu₁).elim
  | coe s =>
    cases hu₂ : u₂ with
    | bot => exact (hg_bot hu₂).elim
    | coe t => simp [← EReal.coe_sub]
    | top => simp [← EReal.coe_sub]
  | top =>
    cases hu₂ : u₂ with
    | bot => exact (hg_bot hu₂).elim
    | coe t => simp [sub_eq_add_neg]
    | top => simp [sub_eq_add_neg]

/-- Explicit domain characterization of `⊥ < dualObjective c Q D l u A b x y z` for positive
semidefinite diagonal `D` and nonempty box `IsExtendedBox l u`. -/
theorem bot_lt_dualObjective_iff (c : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    ⊥ < dualObjective c Q D l u A b x y z ↔
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
          (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) z < ⊤ ∧
        ∀ i : Fin n, |(Aᵀ.toEuclideanLin y - c - Q.toEuclideanLin x - z) i| ≤ D i i := by
  obtain ⟨k₀, hk₀⟩ := BoxProjection.nonempty_extendedBox_iff.mpr hBox
  have hk_top : VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u) k₀ ≠ ⊤ := by
    simp [hk₀]
  have hk_bot : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) z ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot _ hk_top z
  rw [dualObjective_def, fenchelConjugate_l1RegEReal hD_psd hD_diag]
  set u₁ := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
    (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) z
  by_cases hw : ∀ i : Fin n, |(Aᵀ.toEuclideanLin y - c - Q.toEuclideanLin x - z) i| ≤ D i i
  · rw [VariationalAnalysis.charIndicator_of_mem hw, sub_zero]
    cases hu₁ : u₁ with
    | bot => exact (hk_bot hu₁).elim
    | coe s =>
      simp only [← EReal.coe_sub, EReal.bot_lt_coe, EReal.coe_lt_top, true_and]
      exact ⟨fun _ ↦ hw, fun _ ↦ trivial⟩
    | top => simp [EReal.sub_top]
  · rw [VariationalAnalysis.charIndicator_of_notMem hw]
    cases hu₁ : u₁ with
    | bot => exact (hk_bot hu₁).elim
    | coe s =>
      simp only [← EReal.coe_sub, EReal.sub_top, lt_self_iff_false, false_iff, not_and]
      exact fun _ ↦ hw
    | top => simp [sub_eq_add_neg]

/-- Pointwise Lagrangian bound $\ell(x, y, z) \le \varphi(x)$. -/
theorem lagrangian_le_primalObjective (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    lagrangian c Q D l u A b x y z ≤ primalObjective c Q D l u A b x := by
  by_cases hfeas : x ∈ BoxProjection.extendedBox l u ∧ A.toEuclideanLin x = b
  · rw [primalObjective_of_feasible c Q D hfeas.1 hfeas.2, lagrangian_def, hfeas.2, sub_self,
      inner_zero_right, sub_zero]
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) x z
    rw [VariationalAnalysis.charIndicator_of_mem hfeas.1, sub_zero, innerₗ_apply_apply] at hle
    set u₁ := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) z
    have hle' : ((⟪x, z⟫_ℝ : ℝ) : EReal) ≤ u₁ := hle
    cases hu₁ : u₁ with
    | bot => rw [hu₁] at hle'; exact absurd (le_bot_iff.mp hle') (EReal.coe_ne_bot _)
    | coe s =>
      rw [hu₁, EReal.coe_le_coe_iff] at hle'
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [real_inner_comm x z]
    | top => rw [EReal.sub_top]; exact bot_le
  · have htop : primalObjective c Q D l u A b x = ⊤ := by
      by_contra hne; exact hfeas (primalObjective_lt_top_iff.mp (lt_top_iff_ne_top.mpr hne))
    rw [htop]; exact le_top

/-- Pointwise dual-to-Lagrangian inequality $d(x_d, y, z) \le \ell(x_p, y, z)$ for positive
semidefinite `Q`. -/
theorem dualObjective_le_lagrangian {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ (Fin n)) (D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x_d x_p : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    dualObjective c Q D l u A b x_d y z ≤ lagrangian c Q D l u A b x_p y z := by
  rw [dualObjective_def, lagrangian_def]
  set w' := Aᵀ.toEuclideanLin y - c - Q.toEuclideanLin x_d - z
  set u₁ := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
    (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) z
  set u₂ := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) w'
  have hg_top0 : l1RegEReal D 0 ≠ ⊤ := EReal.coe_ne_top (l1Reg D 0)
  have hu₂_bot : u₂ ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot _ hg_top0 w'
  cases hu₁ : u₁ with
  | bot => simp [sub_eq_add_neg]
  | top => simp [sub_eq_add_neg]
  | coe s =>
    cases hu₂ : u₂ with
    | bot => exact (hu₂_bot hu₂).elim
    | top => rw [← EReal.coe_sub, EReal.sub_top]; exact bot_le
    | coe t =>
      have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (l1RegEReal D) x_p w'
      have hfy' : (((⟪x_p, w'⟫_ℝ - l1Reg D x_p : ℝ) : EReal)) ≤ u₂ := by
        simpa [l1RegEReal_apply, innerₗ_apply_apply, ← EReal.coe_sub] using hfy
      rw [hu₂, EReal.coe_le_coe_iff] at hfy'
      simp only [← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hid : ⟪x_p, w'⟫_ℝ = ⟪y, A.toEuclideanLin x_p⟫_ℝ - ⟪c, x_p⟫_ℝ -
          ⟪x_p, Q.toEuclideanLin x_d⟫_ℝ - ⟪z, x_p⟫_ℝ := by
        dsimp only [w']
        rw [inner_sub_right, inner_sub_right, inner_sub_right, ← inner_toEuclideanLin_transpose,
          real_inner_comm (A.toEuclideanLin x_p) y, real_inner_comm x_p c, real_inner_comm x_p z]
      have hquad : 0 ≤ (1 / 2 : ℝ) * ⟪x_p - x_d, Q.toEuclideanLin (x_p - x_d)⟫_ℝ :=
        mul_nonneg (by norm_num) (inner_posSemidef_nonneg hQ (x_p - x_d))
      have hqexp : ⟪x_p - x_d, Q.toEuclideanLin (x_p - x_d)⟫_ℝ =
          ⟪x_p, Q.toEuclideanLin x_p⟫_ℝ - 2 * ⟪x_p, Q.toEuclideanLin x_d⟫_ℝ +
            ⟪x_d, Q.toEuclideanLin x_d⟫_ℝ := by
        rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
        have hsym2 : ⟪x_d, Q.toEuclideanLin x_p⟫_ℝ = ⟪x_p, Q.toEuclideanLin x_d⟫_ℝ := by
          rw [← inner_posSemidef_symm hQ x_d x_p, real_inner_comm]
        rw [hsym2]
        ring
      have hyb : ⟪y, A.toEuclideanLin x_p - b⟫_ℝ = ⟪y, A.toEuclideanLin x_p⟫_ℝ - ⟪b, y⟫_ℝ := by
        rw [inner_sub_right, real_inner_comm y b]
      rw [quadSmoothObj_def, hyb]
      linarith

/-- **Weak Duality**: for positive semidefinite `Q`, every dual triple `(x_d, y_d, z_d)` bounds
every primal vector `x_p` from below. -/
theorem dualObjective_le_primalObjective {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ (Fin n)) (D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x_d x_p : EuclideanSpace ℝ (Fin n)) (y_d : EuclideanSpace ℝ (Fin m))
    (z_d : EuclideanSpace ℝ (Fin n)) :
    dualObjective c Q D l u A b x_d y_d z_d ≤ primalObjective c Q D l u A b x_p :=
  (dualObjective_le_lagrangian hQ c D l u A b x_d x_p y_d z_d).trans
    (lagrangian_le_primalObjective c Q D l u A b x_p y_d z_d)

end PrimalDualFormulation

end Papers.arxiv_2201_10211
