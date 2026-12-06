module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Ghosh, Soumen Mondal, "Integration
   of Bicomplex Valued Function along Hyperbolic Curve", arXiv:2207.08354,
   https://arxiv.org/abs/2207.08354v1, DOI: https://doi.org/10.11568/kjm.2023.31.3.323. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import Mathlib.Analysis.Complex.Basic

/-!
# Bicomplex and Hyperbolic Foundations

This module formalizes the algebraic, order-theoretic, metric, and topological foundations of
bicomplex numbers $\mathbb{BC}$ and hyperbolic (duplex) numbers $\mathbb{D}$ from Section 2 (and
the hyperbolic-valued metric discussion in Section 3) of Chinmay Ghosh and Soumen Mondal,
*Integration of Bicomplex Valued Function along Hyperbolic Curve* (`arXiv:2207.08354v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_08354.Hyperbolic`, `Papers.arxiv_2207_08354.Bicomplex`,
  `Papers.arxiv_2207_08354.bcI₁`, `Papers.arxiv_2207_08354.bcI₂`,
  `Papers.arxiv_2207_08354.bcJ`, `Papers.arxiv_2207_08354.hypToBicomplex`: canonical carriers,
  units, embedded subalgebras, and zero-divisor sets.
- `Papers.arxiv_2207_08354.dE₁`, `Papers.arxiv_2207_08354.dE₂`,
  `Papers.arxiv_2207_08354.hypIdempEquiv`, `Papers.arxiv_2207_08354.bcE₁`,
  `Papers.arxiv_2207_08354.bcE₂`, `Papers.arxiv_2207_08354.bcIdempEquiv`: idempotent
  coordinates and product algebra isomorphisms.
- `Papers.arxiv_2207_08354.dNonneg`, `Papers.arxiv_2207_08354.dPos`,
  `Papers.arxiv_2207_08354.dStrongPos`, `Papers.arxiv_2207_08354.dHypModulus`,
  `Papers.arxiv_2207_08354.dModulus`, `Papers.arxiv_2207_08354.dSup`,
  `Papers.arxiv_2207_08354.dDist`: partial order, $\mathbb{D}$-modulus, $\mathbb{D}$-supremum,
  and hyperbolic-valued metric.
- `Papers.arxiv_2207_08354.IsDLiteralConvergentTo`,
  `Papers.arxiv_2207_08354.IsDConvergentTo`, `Papers.arxiv_2207_08354.IsDCauchySeq`,
  `Papers.arxiv_2207_08354.IsDSeriesConvergent`, `Papers.arxiv_2207_08354.DPartition`,
  `Papers.arxiv_2207_08354.dMesh`, `Papers.arxiv_2207_08354.IsDContinuousHypOn`,
  `Papers.arxiv_2207_08354.IsDOpen`, `Papers.arxiv_2207_08354.IsDPath`: hyperbolic convergence,
  partitions, product-type functions, $\mathbb{D}$-continuity, $\mathbb{D}$-openness, and paths.

## Source correspondence

- Section 2, algebraic preliminaries (`arXiv:2207.08354v1`, pp. 2–3): `Hyperbolic`, `Bicomplex`,
  `bcI₁`, `bcI₂`, `bcJ`, `complexPlaneI₁`, `complexPlaneI₂`, `hypToBicomplex`,
  `bcZeroDivisorsZero`, `hypZeroDivisorsZero`, `dE₁`, `dE₂`, `hypIdempEquiv`, `bcE₁`, `bcE₂`,
  `bcIdempEquiv`.
- Section 2, nonnegative cone and partial order (`arXiv:2207.08354v1`, p. 3): `dNonneg`,
  `mem_dNonneg_iff_re_im`, `dPos`, `dStrongPos`, `instPartialOrderHyperbolic`,
  `algebraMap_le_algebraMap_iff`.
- Section 2, Definitions 1–3 (`arXiv:2207.08354v1`, pp. 3–4): `dHypModulus`, `dModulus`,
  `IsDBounded`, `hypSetProj₁`, `hypSetProj₂`, `dSup`, `isLUB_dSup`.
- Section 2, Definitions 4–7 (`arXiv:2207.08354v1`, p. 4): `IsDLiteralConvergentTo`,
  `not_isDLiteralConvergentTo_inv_nat`, `IsDConvergentTo`, `IsDCauchySeq`,
  `exists_isDConvergentTo_iff_isDCauchySeq`, `IsDSeriesConvergent`, `IsDSeriesAbsConvergent`,
  `isDSeriesConvergent_of_isDSeriesAbsConvergent`.
- Section 2, Definitions 8–12 and Example 1 (`arXiv:2207.08354v1`, pp. 5–6): `dIcc`, `dIoo`,
  `dIntervalLength`, `IsDegenerateDInterval`, `IsNondegenerateDInterval`, `hypProductSet`,
  `IsProductTypeHypSet`, `DPartition`, `dMesh`, `IsProductTypeHypFunOn`, `IsProductTypeBCFunOn`,
  `IsDContinuousHypOn`, `continuous_non_productType_counterexample`, `IsDPath`.
- Section 3, hyperbolic-valued metric space discussion (`arXiv:2207.08354v1`, p. 20): `dDist`,
  `IsDContinuousBCOn`, `IsDOpen`, `isDOpen_bcProductSet_iff`.

## Formalization Notes

- In Definitions 4–6 of `arXiv:2207.08354v1` (Section 2, p. 4), convergence and Cauchy conditions
  quantify over $\varepsilon \in \mathbb{D}^+ \setminus \{0\}$ (`dPos`). Because
  $\mathbf{e}_1 \in \mathbb{D}^+ \setminus \{0\}$ has zero $\mathbf{e}_2$-coordinate, the condition
  $|\zeta_n - \zeta|_{\mathbb{D}} \prec_{\mathbb{D}} \mathbf{e}_1$ forces the
  $\mathbf{e}_2$-coordinate of $\zeta_n - \zeta$ to vanish, so $\zeta_n = \frac{1}{n+1}$ fails
  literal convergence to $0$ (`not_isDLiteralConvergentTo_inv_nat`). Quantifying over
  $\varepsilon \in \mathbb{D}^+ \setminus \mathbb{O}_0$ (`dStrongPos`) recovers componentwise
  convergence and Cauchy completeness (`IsDConvergentTo`, `IsDCauchySeq`, `IsDSeriesConvergent`).
- In Definitions 11–12 and Example 1 of `arXiv:2207.08354v1` (Section 2, p. 6), every
  $\mathbb{D}$-path (and in Section 3 every $\mathbb{D}$-continuous map
  $\Gamma : [\alpha, \beta]_{\mathbb{D}} \to \mathbb{BC}$) is stated to be of product type. On
  $[0, 1]_{\mathbb{D}}$, $\tau \mapsto \tau_2 \mathbf{e}_1 + \tau_1 \mathbf{e}_2$ is
  $\mathbb{D}$-continuous yet not of product type (`continuous_non_productType_counterexample`).
  `IsDPath` therefore pairs `IsProductTypeHypFunOn` with `IsDContinuousHypOn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08354

open scoped QuadraticAlgebra

/-! ### 1. Canonical carriers, imaginary units, subalgebras, and zero divisors -/

/-- The commutative ring $\mathbb{D}$ of hyperbolic (duplex) numbers $x + \mathbf{j}y$ with
$\mathbf{j}^2 = 1$, realized as `SplitComplex ℝ = QuadraticAlgebra ℝ 1 0`. -/
@[nolint defsWithUnderscore] abbrev Hyperbolic : Type := SplitComplex ℝ
/-- The commutative ring $\mathbb{BC}$ of bicomplex numbers $z_1 + \mathbf{i}_2 z_2$ with
$z_1, z_2 \in \mathbb{C}$ and $\mathbf{i}_2^2 = -1$, realized as `QuadraticAlgebra ℂ (-1) 0`. -/
@[nolint defsWithUnderscore] abbrev Bicomplex : Type := QuadraticAlgebra ℂ (-1 : ℂ) (0 : ℂ)

@[simp] private lemma re_algebraMap_real_bc (r : ℝ) : (algebraMap ℝ Bicomplex r).re = r := rfl
@[simp] private lemma im_algebraMap_real_bc (r : ℝ) : (algebraMap ℝ Bicomplex r).im = 0 := rfl

/-- The first imaginary unit $\mathbf{i}_1 = \langle i, 0 \rangle \in \mathbb{BC}$. -/
@[nolint defsWithUnderscore] def bcI₁ : Bicomplex := ⟨Complex.I, 0⟩
/-- The second imaginary unit $\mathbf{i}_2 = \langle 0, 1 \rangle \in \mathbb{BC}$. -/
@[nolint defsWithUnderscore] def bcI₂ : Bicomplex := ⟨0, 1⟩
/-- The hyperbolic unit $\mathbf{j} = \mathbf{i}_1 \mathbf{i}_2 = \langle 0, i \rangle \in
\mathbb{BC}$. -/
@[nolint defsWithUnderscore] def bcJ : Bicomplex := ⟨0, Complex.I⟩

@[simp] private lemma re_bcI₁ : bcI₁.re = Complex.I := rfl
@[simp] private lemma im_bcI₁ : bcI₁.im = 0 := rfl
@[simp] private lemma re_bcI₂ : bcI₂.re = 0 := rfl
@[simp] private lemma im_bcI₂ : bcI₂.im = 1 := rfl
@[simp] private lemma re_bcJ : bcJ.re = 0 := rfl
@[simp] private lemma im_bcJ : bcJ.im = Complex.I := rfl

/-- The square of $\mathbf{i}_1$ in $\mathbb{BC}$ equals $-1$. -/
@[simp] theorem bcI₁_sq : bcI₁ ^ 2 = -1 := by ext <;> simp [sq]
/-- The square of $\mathbf{i}_2$ in $\mathbb{BC}$ equals $-1$. -/
@[simp] theorem bcI₂_sq : bcI₂ ^ 2 = -1 := by ext <;> simp [sq]
/-- The square of $\mathbf{j}$ in $\mathbb{BC}$ equals $1$. -/
@[simp] theorem bcJ_sq : bcJ ^ 2 = 1 := by ext <;> simp [sq]
/-- Product identity $\mathbf{i}_1 \mathbf{i}_2 = \mathbf{j}$ in $\mathbb{BC}$. -/
@[simp] theorem bcI₁_mul_bcI₂ : bcI₁ * bcI₂ = bcJ := by ext <;> simp
/-- Product identity $\mathbf{i}_2 \mathbf{i}_1 = \mathbf{j}$ in $\mathbb{BC}$. -/
@[simp] theorem bcI₂_mul_bcI₁ : bcI₂ * bcI₁ = bcJ := by ext <;> simp
/-- Product identity $\mathbf{i}_1 \mathbf{j} = -\mathbf{i}_2$ in $\mathbb{BC}$. -/
@[simp] theorem bcI₁_mul_bcJ : bcI₁ * bcJ = -bcI₂ := by ext <;> simp
/-- Product identity $\mathbf{j} \mathbf{i}_1 = -\mathbf{i}_2$ in $\mathbb{BC}$. -/
@[simp] theorem bcJ_mul_bcI₁ : bcJ * bcI₁ = -bcI₂ := by ext <;> simp
/-- Product identity $\mathbf{i}_2 \mathbf{j} = -\mathbf{i}_1$ in $\mathbb{BC}$. -/
@[simp] theorem bcI₂_mul_bcJ : bcI₂ * bcJ = -bcI₁ := by ext <;> simp
/-- Product identity $\mathbf{j} \mathbf{i}_2 = -\mathbf{i}_1$ in $\mathbb{BC}$. -/
@[simp] theorem bcJ_mul_bcI₂ : bcJ * bcI₂ = -bcI₁ := by ext <;> simp
/-- Canonical decomposition $\langle z_1, z_2 \rangle = z_1 + \mathbf{i}_2 z_2$ in $\mathbb{BC}$. -/
theorem mk_eq_add_bcI₂_mul (z₁ z₂ : ℂ) :
    (⟨z₁, z₂⟩ : Bicomplex) = algebraMap ℂ Bicomplex z₁ + bcI₂ * algebraMap ℂ Bicomplex z₂ := by
  ext <;> simp

/-- Canonical $\mathbb{R}$-algebra embedding $\mathbb{C} \hookrightarrow \mathbb{BC}$ onto
$\mathbb{C}(\mathbf{i}_1)$. -/
def complexToBicomplexI₁ : ℂ →ₐ[ℝ] Bicomplex := IsScalarTower.toAlgHom ℝ ℂ Bicomplex
@[simp] private lemma complexToBicomplexI₁_apply (z : ℂ) :
    complexToBicomplexI₁ z = algebraMap ℂ Bicomplex z := rfl

/-- Canonical $\mathbb{R}$-algebra embedding $\mathbb{C} \hookrightarrow \mathbb{BC}$ onto
$\mathbb{C}(\mathbf{i}_2)$. -/
def complexToBicomplexI₂ : ℂ →ₐ[ℝ] Bicomplex where
  toFun z := ⟨(z.re : ℂ), (z.im : ℂ)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp; ring
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp
  commutes' r := by ext <;> simp

@[simp] private lemma re_complexToBicomplexI₂ (z : ℂ) : (complexToBicomplexI₂ z).re = z.re := rfl
@[simp] private lemma im_complexToBicomplexI₂ (z : ℂ) : (complexToBicomplexI₂ z).im = z.im := rfl
/-- Injectivity of `complexToBicomplexI₂`. -/
theorem complexToBicomplexI₂_injective : Function.Injective complexToBicomplexI₂ := fun _ _ h ↦
  Complex.ext (Complex.ofReal_injective (congrArg QuadraticAlgebra.re h))
    (Complex.ofReal_injective (congrArg QuadraticAlgebra.im h))

/-- The first complex plane $\mathbb{C}(\mathbf{i}_1) \subseteq \mathbb{BC}$. -/
def complexPlaneI₁ : Subalgebra ℝ Bicomplex := complexToBicomplexI₁.range
/-- The second complex plane $\mathbb{C}(\mathbf{i}_2) \subseteq \mathbb{BC}$. -/
def complexPlaneI₂ : Subalgebra ℝ Bicomplex := complexToBicomplexI₂.range
/-- Membership criterion for $\mathbb{C}(\mathbf{i}_1)$. -/
theorem mem_complexPlaneI₁_iff (w : Bicomplex) :
    w ∈ complexPlaneI₁ ↔
      ∃ x y : ℝ, w = algebraMap ℝ Bicomplex x + bcI₁ * algebraMap ℝ Bicomplex y := by
  rw [complexPlaneI₁, AlgHom.mem_range]; constructor
  · rintro ⟨z, rfl⟩; refine ⟨z.re, z.im, ?_⟩; ext
    · simpa [mul_comm] using (Complex.re_add_im z).symm
    · simp
  · rintro ⟨x, y, rfl⟩; exact ⟨(x : ℂ) + Complex.I * (y : ℂ), by ext <;> simp⟩
/-- Membership criterion for $\mathbb{C}(\mathbf{i}_2)$. -/
theorem mem_complexPlaneI₂_iff (w : Bicomplex) :
    w ∈ complexPlaneI₂ ↔
      ∃ x y : ℝ, w = algebraMap ℝ Bicomplex x + bcI₂ * algebraMap ℝ Bicomplex y := by
  rw [complexPlaneI₂, AlgHom.mem_range]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.re, z.im, by subst hz; ext <;> simp⟩,
    fun ⟨x, y, hw⟩ ↦ ⟨(x : ℂ) + Complex.I * (y : ℂ), by subst hw; ext <;> simp⟩⟩
/-- Canonical $\mathbb{R}$-algebra isomorphism $\mathbb{C}(\mathbf{i}_1) \simeq \mathbb{C}$. -/
def complexPlaneI₁Equiv : complexPlaneI₁ ≃ₐ[ℝ] ℂ :=
  (AlgEquiv.ofInjective complexToBicomplexI₁ QuadraticAlgebra.algebraMap_injective).symm
/-- Canonical $\mathbb{R}$-algebra isomorphism $\mathbb{C}(\mathbf{i}_2) \simeq \mathbb{C}$. -/
def complexPlaneI₂Equiv : complexPlaneI₂ ≃ₐ[ℝ] ℂ :=
  (AlgEquiv.ofInjective complexToBicomplexI₂ complexToBicomplexI₂_injective).symm

/-- Canonical $\mathbb{R}$-algebra embedding $\mathbb{D} \hookrightarrow \mathbb{BC}$. -/
@[nolint defsWithUnderscore] def hypToBicomplex : Hyperbolic →ₐ[ℝ] Bicomplex where
  toFun ζ := ⟨(ζ.re : ℂ), (ζ.im : ℂ) * Complex.I⟩
  map_one' := by ext <;> simp
  map_mul' ζ η := by
    ext
    · simp; ring_nf; simp [Complex.I_sq]
    · simp; ring
  map_zero' := by ext <;> simp
  map_add' ζ η := by
    ext
    · simp
    · simp; ring
  commutes' r := by ext <;> simp

@[simp] private lemma re_hypToBicomplex (ζ : Hyperbolic) : (hypToBicomplex ζ).re = ζ.re := rfl
@[simp] private lemma im_hypToBicomplex (ζ : Hyperbolic) :
    (hypToBicomplex ζ).im = ζ.im * Complex.I := rfl
/-- Injectivity of `hypToBicomplex`. -/
theorem hypToBicomplex_injective : Function.Injective hypToBicomplex := fun _ _ h ↦
  QuadraticAlgebra.ext (Complex.ofReal_injective (congrArg QuadraticAlgebra.re h))
    (Complex.ofReal_injective
      (mul_right_cancel₀ Complex.I_ne_zero (congrArg QuadraticAlgebra.im h)))
/-- The hyperbolic subalgebra $\{x + y \mathbf{j} : x, y \in \mathbb{R}\} \subseteq \mathbb{BC}$. -/
def hyperbolicSubalgebra : Subalgebra ℝ Bicomplex := hypToBicomplex.range
/-- Membership criterion for `hyperbolicSubalgebra`. -/
theorem mem_hyperbolicSubalgebra_iff (w : Bicomplex) :
    w ∈ hyperbolicSubalgebra ↔
      ∃ x y : ℝ, w = algebraMap ℝ Bicomplex x + algebraMap ℝ Bicomplex y * bcJ := by
  rw [hyperbolicSubalgebra, AlgHom.mem_range]
  exact ⟨fun ⟨ζ, hζ⟩ ↦ ⟨ζ.re, ζ.im, by subst hζ; ext <;> simp⟩,
    fun ⟨x, y, hw⟩ ↦ ⟨⟨x, y⟩, by subst hw; ext <;> simp⟩⟩

/-- Zero divisors together with $0$ in $\mathbb{BC}$. -/
@[nolint defsWithUnderscore] def bcZeroDivisorsZero : Set Bicomplex := {w | w.re ^ 2 + w.im ^ 2 = 0}
/-- Nonzero zero divisors in $\mathbb{BC}$. -/
@[nolint defsWithUnderscore] def bcZeroDivisors : Set Bicomplex := bcZeroDivisorsZero \ {0}
/-- Zero divisors together with $0$ in $\mathbb{D}$. -/
def hypZeroDivisorsZero : Set Hyperbolic := {ζ | ζ.re ^ 2 - ζ.im ^ 2 = 0}
/-- Nonzero zero divisors in $\mathbb{D}$. -/
@[nolint defsWithUnderscore] def hypZeroDivisors : Set Hyperbolic := hypZeroDivisorsZero \ {0}

@[simp] private lemma mem_bcZeroDivisorsZero_iff (w : Bicomplex) :
    w ∈ bcZeroDivisorsZero ↔ w.re ^ 2 + w.im ^ 2 = 0 := Iff.rfl
@[simp] private lemma mem_hypZeroDivisorsZero_iff (ζ : Hyperbolic) :
    ζ ∈ hypZeroDivisorsZero ↔ ζ.re ^ 2 - ζ.im ^ 2 = 0 := Iff.rfl
private lemma bc_norm_eq (w : Bicomplex) : QuadraticAlgebra.norm w = w.re ^ 2 + w.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

/-- An element of $\mathbb{BC}$ belongs to $\mathfrak{O}_0$ if and only if it is not a unit. -/
theorem mem_bcZeroDivisorsZero_iff_not_isUnit (w : Bicomplex) :
    w ∈ bcZeroDivisorsZero ↔ ¬ IsUnit w := by
  rw [mem_bcZeroDivisorsZero_iff, QuadraticAlgebra.isUnit_iff_norm_isUnit, bc_norm_eq,
    isUnit_iff_ne_zero, not_not]
/-- An element of $\mathbb{BC}$ belongs to $\mathfrak{O}$ iff it is a nonzero zero divisor. -/
theorem mem_bcZeroDivisors_iff (w : Bicomplex) :
    w ∈ bcZeroDivisors ↔ w ≠ 0 ∧ ∃ u : Bicomplex, u ≠ 0 ∧ w * u = 0 := by
  rw [bcZeroDivisors, Set.mem_sdiff, Set.mem_singleton_iff, mem_bcZeroDivisorsZero_iff_not_isUnit]
  refine ⟨fun ⟨hnu, hw0⟩ ↦ ⟨hw0, star w, star_ne_zero.mpr hw0, ?_⟩,
    fun ⟨hw0, u, hu0, hwu⟩ ↦ ⟨fun hu ↦ hu0 (hu.mul_right_eq_zero.mp hwu), hw0⟩⟩
  have hnorm : QuadraticAlgebra.norm w = 0 := by
    rwa [QuadraticAlgebra.isUnit_iff_norm_isUnit, isUnit_iff_ne_zero, not_not] at hnu
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnorm, map_zero]
/-- An element of $\mathbb{D}$ belongs to $\mathbb{O}_0$ if and only if it is not a unit. -/
theorem mem_hypZeroDivisorsZero_iff_not_isUnit (ζ : Hyperbolic) :
    ζ ∈ hypZeroDivisorsZero ↔ ¬ IsUnit ζ := by
  rw [mem_hypZeroDivisorsZero_iff, SplitComplex.isUnit_iff_re_sq_sub_im_sq_isUnit,
    isUnit_iff_ne_zero, not_not]
/-- An element of $\mathbb{D}$ belongs to $\mathbb{O}$ iff it is a nonzero zero divisor. -/
theorem mem_hypZeroDivisors_iff (ζ : Hyperbolic) :
    ζ ∈ hypZeroDivisors ↔ ζ ≠ 0 ∧ ∃ η : Hyperbolic, η ≠ 0 ∧ ζ * η = 0 := by
  rw [hypZeroDivisors, Set.mem_sdiff, Set.mem_singleton_iff, mem_hypZeroDivisorsZero_iff_not_isUnit]
  refine ⟨fun ⟨hnu, hζ0⟩ ↦ ⟨hζ0, star ζ, star_ne_zero.mpr hζ0, ?_⟩,
    fun ⟨hζ0, η, hη0, hζη⟩ ↦ ⟨fun hu ↦ hη0 (hu.mul_right_eq_zero.mp hζη), hζ0⟩⟩
  have hnorm : QuadraticAlgebra.norm ζ = 0 := by
    rwa [QuadraticAlgebra.isUnit_iff_norm_isUnit, isUnit_iff_ne_zero, not_not] at hnu
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnorm, map_zero]

/-! ### 2. Idempotent representations of hyperbolic and bicomplex numbers -/

/-- The first hyperbolic orthogonal idempotent $\mathbf{e}_1 = \frac{1 + \mathbf{j}}{2}$. -/
@[nolint defsWithUnderscore] def dE₁ : Hyperbolic := SplitComplex.ePlus
/-- The second hyperbolic orthogonal idempotent $\mathbf{e}_2 = \frac{1 - \mathbf{j}}{2}$. -/
@[nolint defsWithUnderscore] def dE₂ : Hyperbolic := SplitComplex.eMinus
/-- First idempotent coordinate $\nu_1 = x + y$ of $\zeta = x + \mathbf{j}y \in \mathbb{D}$. -/
@[nolint defsWithUnderscore] def hypCoord₁ (ζ : Hyperbolic) : ℝ := ζ.re + ζ.im
/-- Second idempotent coordinate $\nu_2 = x - y$ of $\zeta = x + \mathbf{j}y \in \mathbb{D}$. -/
@[nolint defsWithUnderscore] def hypCoord₂ (ζ : Hyperbolic) : ℝ := ζ.re - ζ.im

private def hc₁ : Hyperbolic →ₐ[ℝ] ℝ := (AlgHom.snd ℝ ℝ ℝ).comp SplitComplex.toNullCoordsAlgHom
private def hc₂ : Hyperbolic →ₐ[ℝ] ℝ := (AlgHom.fst ℝ ℝ ℝ).comp SplitComplex.toNullCoordsAlgHom

/-- Idempotence $\mathbf{e}_1 \mathbf{e}_1 = \mathbf{e}_1$ in $\mathbb{D}$. -/
@[simp] theorem dE₁_mul_dE₁ : dE₁ * dE₁ = dE₁ := SplitComplex.isIdempotentElem_ePlus
/-- Idempotence $\mathbf{e}_2 \mathbf{e}_2 = \mathbf{e}_2$ in $\mathbb{D}$. -/
@[simp] theorem dE₂_mul_dE₂ : dE₂ * dE₂ = dE₂ := SplitComplex.isIdempotentElem_eMinus
/-- Orthogonality $\mathbf{e}_1 \mathbf{e}_2 = 0$ in $\mathbb{D}$. -/
@[simp] theorem dE₁_mul_dE₂ : dE₁ * dE₂ = 0 := SplitComplex.ePlus_mul_eMinus
/-- Orthogonality $\mathbf{e}_2 \mathbf{e}_1 = 0$ in $\mathbb{D}$. -/
@[simp] theorem dE₂_mul_dE₁ : dE₂ * dE₁ = 0 := SplitComplex.eMinus_mul_ePlus
/-- Partition of unity $\mathbf{e}_1 + \mathbf{e}_2 = 1$ in $\mathbb{D}$. -/
@[simp] theorem dE₁_add_dE₂ : dE₁ + dE₂ = 1 := add_comm dE₁ dE₂ ▸ SplitComplex.eMinus_add_ePlus

/-- First coordinate of $\mathbf{e}_1$. -/
@[simp] theorem hypCoord₁_dE₁ : hypCoord₁ dE₁ = 1 := by
  simp [dE₁, hypCoord₁, invOf_eq_inv]; norm_num
/-- First coordinate of $\mathbf{e}_2$. -/
@[simp] theorem hypCoord₁_dE₂ : hypCoord₁ dE₂ = 0 := by simp [dE₂, hypCoord₁]
/-- Second coordinate of $\mathbf{e}_1$. -/
@[simp] theorem hypCoord₂_dE₁ : hypCoord₂ dE₁ = 0 := by simp [dE₁, hypCoord₂]
/-- Second coordinate of $\mathbf{e}_2$. -/
@[simp] theorem hypCoord₂_dE₂ : hypCoord₂ dE₂ = 1 := by
  simp [dE₂, hypCoord₂, invOf_eq_inv]; norm_num
/-- First coordinate of $0 \in \mathbb{D}$. -/
@[simp] theorem hypCoord₁_zero : hypCoord₁ 0 = 0 := hc₁.map_zero
/-- Second coordinate of $0 \in \mathbb{D}$. -/
@[simp] theorem hypCoord₂_zero : hypCoord₂ 0 = 0 := hc₂.map_zero
/-- First coordinate of $1 \in \mathbb{D}$. -/
@[simp] theorem hypCoord₁_one : hypCoord₁ 1 = 1 := hc₁.map_one
/-- Second coordinate of $1 \in \mathbb{D}$. -/
@[simp] theorem hypCoord₂_one : hypCoord₂ 1 = 1 := hc₂.map_one

section HypCoordAPI
variable (ζ η : Hyperbolic) (r : ℝ)
/-- Additivity of `hypCoord₁`. -/
@[simp] theorem hypCoord₁_add : hypCoord₁ (ζ + η) = hypCoord₁ ζ + hypCoord₁ η := hc₁.map_add ζ η
/-- Additivity of `hypCoord₂`. -/
@[simp] theorem hypCoord₂_add : hypCoord₂ (ζ + η) = hypCoord₂ ζ + hypCoord₂ η := hc₂.map_add ζ η
/-- Subtraction formula for `hypCoord₁`. -/
@[simp] theorem hypCoord₁_sub : hypCoord₁ (ζ - η) = hypCoord₁ ζ - hypCoord₁ η := hc₁.map_sub ζ η
/-- Subtraction formula for `hypCoord₂`. -/
@[simp] theorem hypCoord₂_sub : hypCoord₂ (ζ - η) = hypCoord₂ ζ - hypCoord₂ η := hc₂.map_sub ζ η
/-- Negation formula for `hypCoord₁`. -/
@[simp] theorem hypCoord₁_neg : hypCoord₁ (-ζ) = -hypCoord₁ ζ := hc₁.map_neg ζ
/-- Negation formula for `hypCoord₂`. -/
@[simp] theorem hypCoord₂_neg : hypCoord₂ (-ζ) = -hypCoord₂ ζ := hc₂.map_neg ζ
/-- Multiplicativity of `hypCoord₁`. -/
@[simp] theorem hypCoord₁_mul : hypCoord₁ (ζ * η) = hypCoord₁ ζ * hypCoord₁ η := hc₁.map_mul ζ η
/-- Multiplicativity of `hypCoord₂`. -/
@[simp] theorem hypCoord₂_mul : hypCoord₂ (ζ * η) = hypCoord₂ ζ * hypCoord₂ η := hc₂.map_mul ζ η
/-- Real scalar multiplication formula for `hypCoord₁`. -/
@[simp] theorem hypCoord₁_smul : hypCoord₁ (r • ζ) = r * hypCoord₁ ζ := map_smul hc₁ r ζ
/-- Real scalar multiplication formula for `hypCoord₂`. -/
@[simp] theorem hypCoord₂_smul : hypCoord₂ (r • ζ) = r * hypCoord₂ ζ := map_smul hc₂ r ζ
/-- First coordinate of an embedded real scalar. -/
@[simp] theorem hypCoord₁_algebraMap : hypCoord₁ (algebraMap ℝ Hyperbolic r) = r := hc₁.commutes r
/-- Second coordinate of an embedded real scalar. -/
@[simp] theorem hypCoord₂_algebraMap : hypCoord₂ (algebraMap ℝ Hyperbolic r) = r := hc₂.commutes r
end HypCoordAPI

/-- Finite sum formula for `hypCoord₁`. -/
@[simp] theorem hypCoord₁_sum {ι : Type*} (s : Finset ι) (f : ι → Hyperbolic) :
    hypCoord₁ (∑ i ∈ s, f i) = ∑ i ∈ s, hypCoord₁ (f i) := map_sum hc₁ f s
/-- Finite sum formula for `hypCoord₂`. -/
@[simp] theorem hypCoord₂_sum {ι : Type*} (s : Finset ι) (f : ι → Hyperbolic) :
    hypCoord₂ (∑ i ∈ s, f i) = ∑ i ∈ s, hypCoord₂ (f i) := map_sum hc₂ f s
private lemma hypCoord₁_smul_dE₁_add_smul_dE₂ (x y : ℝ) : hypCoord₁ (x • dE₁ + y • dE₂) = x := by
  simp
private lemma hypCoord₂_smul_dE₁_add_smul_dE₂ (x y : ℝ) : hypCoord₂ (x • dE₁ + y • dE₂) = y := by
  simp
/-- Idempotent decomposition $\zeta = \nu_1 \mathbf{e}_1 + \nu_2 \mathbf{e}_2$ in $\mathbb{D}$. -/
theorem hypCoord_decomp (ζ : Hyperbolic) : hypCoord₁ ζ • dE₁ + hypCoord₂ ζ • dE₂ = ζ :=
  add_comm (hypCoord₁ ζ • dE₁) _ ▸ (SplitComplex.eq_smul_eMinus_add_smul_ePlus ζ).symm
/-- Extensionality of hyperbolic numbers via their idempotent coordinates. -/
theorem ext_hypCoord {ζ₁ ζ₂ : Hyperbolic}
    (h₁ : hypCoord₁ ζ₁ = hypCoord₁ ζ₂) (h₂ : hypCoord₂ ζ₁ = hypCoord₂ ζ₂) : ζ₁ = ζ₂ := by
  rw [← hypCoord_decomp ζ₁, ← hypCoord_decomp ζ₂, h₁, h₂]

/-- The $\mathbb{R}$-algebra isomorphism $\mathbb{D} \simeq \mathbb{R} \times \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore] def hypIdempEquiv : Hyperbolic ≃ₐ[ℝ] ℝ × ℝ where
  toFun ζ := (hypCoord₁ ζ, hypCoord₂ ζ)
  invFun p := p.1 • dE₁ + p.2 • dE₂
  left_inv ζ := by exact hypCoord_decomp ζ
  right_inv p := by ext <;> simp
  map_mul' ζ η := by ext <;> simp
  map_add' ζ η := by ext <;> simp
  commutes' r := by ext <;> simp

/-- Forward evaluation of `hypIdempEquiv`. -/
lemma hypIdempEquiv_apply (ζ : Hyperbolic) : hypIdempEquiv ζ = (hypCoord₁ ζ, hypCoord₂ ζ) := rfl
/-- Inverse evaluation of `hypIdempEquiv`. -/
lemma hypIdempEquiv_symm_apply (p : ℝ × ℝ) : hypIdempEquiv.symm p = p.1 • dE₁ + p.2 • dE₂ := rfl

@[simp] private lemma fst_hypIdempEquiv (ζ : Hyperbolic) : (hypIdempEquiv ζ).1 = hypCoord₁ ζ := rfl
@[simp] private lemma snd_hypIdempEquiv (ζ : Hyperbolic) : (hypIdempEquiv ζ).2 = hypCoord₂ ζ := rfl
@[simp] private lemma hypCoord₁_hypIdempEquiv_symm (p : ℝ × ℝ) :
    hypCoord₁ (hypIdempEquiv.symm p) = p.1 := by simp [hypIdempEquiv_symm_apply]
@[simp] private lemma hypCoord₂_hypIdempEquiv_symm (p : ℝ × ℝ) :
    hypCoord₂ (hypIdempEquiv.symm p) = p.2 := by simp [hypIdempEquiv_symm_apply]

/-- Zero-divisor criterion in $\mathbb{D}$ via idempotent coordinates. -/
theorem mem_hypZeroDivisorsZero_iff_coords (ζ : Hyperbolic) :
    ζ ∈ hypZeroDivisorsZero ↔ hypCoord₁ ζ = 0 ∨ hypCoord₂ ζ = 0 := by
  have hfac : ζ.re ^ 2 - ζ.im ^ 2 = hypCoord₁ ζ * hypCoord₂ ζ := by
    simp [hypCoord₁, hypCoord₂]; ring
  rw [mem_hypZeroDivisorsZero_iff, hfac, mul_eq_zero]

/-- The first bicomplex orthogonal idempotent $\mathbf{e}_1 \in \mathbb{BC}$. -/
@[nolint defsWithUnderscore] def bcE₁ : Bicomplex := hypToBicomplex dE₁
/-- The second bicomplex orthogonal idempotent $\mathbf{e}_2 \in \mathbb{BC}$. -/
@[nolint defsWithUnderscore] def bcE₂ : Bicomplex := hypToBicomplex dE₂
/-- Explicit formula $\mathbf{e}_1 = 2^{-1}(1 + \mathbf{j})$ in $\mathbb{BC}$. -/
theorem bcE₁_eq : bcE₁ = (2 : ℂ)⁻¹ • (1 + bcJ) := by ext <;> simp [bcE₁, dE₁, invOf_eq_inv]
/-- Explicit formula $\mathbf{e}_2 = 2^{-1}(1 - \mathbf{j})$ in $\mathbb{BC}$. -/
theorem bcE₂_eq : bcE₂ = (2 : ℂ)⁻¹ • (1 - bcJ) := by ext <;> simp [bcE₂, dE₂, invOf_eq_inv]
/-- Idempotence $\mathbf{e}_1 \mathbf{e}_1 = \mathbf{e}_1$ in $\mathbb{BC}$. -/
@[simp] theorem bcE₁_mul_bcE₁ : bcE₁ * bcE₁ = bcE₁ := by rw [bcE₁, ← map_mul, dE₁_mul_dE₁]
/-- Idempotence $\mathbf{e}_2 \mathbf{e}_2 = \mathbf{e}_2$ in $\mathbb{BC}$. -/
@[simp] theorem bcE₂_mul_bcE₂ : bcE₂ * bcE₂ = bcE₂ := by rw [bcE₂, ← map_mul, dE₂_mul_dE₂]
/-- Orthogonality $\mathbf{e}_1 \mathbf{e}_2 = 0$ in $\mathbb{BC}$. -/
@[simp] theorem bcE₁_mul_bcE₂ : bcE₁ * bcE₂ = 0 := by
  rw [bcE₁, bcE₂, ← map_mul, dE₁_mul_dE₂, map_zero]
/-- Orthogonality $\mathbf{e}_2 \mathbf{e}_1 = 0$ in $\mathbb{BC}$. -/
@[simp] theorem bcE₂_mul_bcE₁ : bcE₂ * bcE₁ = 0 := by
  rw [bcE₁, bcE₂, ← map_mul, dE₂_mul_dE₁, map_zero]
/-- Partition of unity $\mathbf{e}_1 + \mathbf{e}_2 = 1$ in $\mathbb{BC}$. -/
@[simp] theorem bcE₁_add_bcE₂ : bcE₁ + bcE₂ = 1 := by
  rw [bcE₁, bcE₂, ← map_add, dE₁_add_dE₂, map_one]

/-- First complex idempotent coordinate $w_1 = z_1 - i z_2$ of $w \in \mathbb{BC}$. -/
@[expose, nolint defsWithUnderscore] def bcCoord₁ (w : Bicomplex) : ℂ := w.re - Complex.I * w.im
/-- Unfolding formula for `bcCoord₁`. -/
theorem bcCoord₁_def (w : Bicomplex) : bcCoord₁ w = w.re - Complex.I * w.im := rfl
/-- Second complex idempotent coordinate $w_2 = z_1 + i z_2$ of $w \in \mathbb{BC}$. -/
@[expose, nolint defsWithUnderscore] def bcCoord₂ (w : Bicomplex) : ℂ := w.re + Complex.I * w.im
/-- Unfolding formula for `bcCoord₂`. -/
theorem bcCoord₂_def (w : Bicomplex) : bcCoord₂ w = w.re + Complex.I * w.im := rfl

/-- First coordinate of $\mathbf{e}_1 \in \mathbb{BC}$. -/
@[simp] theorem bcCoord₁_bcE₁ : bcCoord₁ bcE₁ = 1 := by
  simp [bcCoord₁, bcE₁, dE₁, invOf_eq_inv]; ring_nf; simp [Complex.I_sq]; norm_num
/-- First coordinate of $\mathbf{e}_2 \in \mathbb{BC}$. -/
@[simp] theorem bcCoord₁_bcE₂ : bcCoord₁ bcE₂ = 0 := by
  simp [bcCoord₁, bcE₂, dE₂, invOf_eq_inv]; ring_nf; simp [Complex.I_sq]
/-- Second coordinate of $\mathbf{e}_1 \in \mathbb{BC}$. -/
@[simp] theorem bcCoord₂_bcE₁ : bcCoord₂ bcE₁ = 0 := by
  simp [bcCoord₂, bcE₁, dE₁, invOf_eq_inv]; ring_nf; simp [Complex.I_sq]
/-- Second coordinate of $\mathbf{e}_2 \in \mathbb{BC}$. -/
@[simp] theorem bcCoord₂_bcE₂ : bcCoord₂ bcE₂ = 1 := by
  simp [bcCoord₂, bcE₂, dE₂, invOf_eq_inv]; ring_nf; simp [Complex.I_sq]; norm_num
/-- First coordinate of $0 \in \mathbb{BC}$. -/
@[simp] theorem bcCoord₁_zero : bcCoord₁ 0 = 0 := by simp [bcCoord₁]
/-- Second coordinate of $0 \in \mathbb{BC}$. -/
@[simp] theorem bcCoord₂_zero : bcCoord₂ 0 = 0 := by simp [bcCoord₂]
/-- First coordinate of $1 \in \mathbb{BC}$. -/
@[simp] theorem bcCoord₁_one : bcCoord₁ 1 = 1 := by simp [bcCoord₁]
/-- Second coordinate of $1 \in \mathbb{BC}$. -/
@[simp] theorem bcCoord₂_one : bcCoord₂ 1 = 1 := by simp [bcCoord₂]

/-- Idempotent decomposition $w = w_1 \mathbf{e}_1 + w_2 \mathbf{e}_2$ in $\mathbb{BC}$. -/
theorem bcCoord_decomp (w : Bicomplex) : bcCoord₁ w • bcE₁ + bcCoord₂ w • bcE₂ = w := by
  ext
  · simp [bcCoord₁, bcCoord₂, bcE₁, bcE₂, dE₁, dE₂, invOf_eq_inv]; ring
  · simp [bcCoord₁, bcCoord₂, bcE₁, bcE₂, dE₁, dE₂, invOf_eq_inv]; ring_nf; simp [Complex.I_sq]

/-- Extensionality of bicomplex numbers via their idempotent coordinates. -/
theorem ext_bcCoord {w₁ w₂ : Bicomplex}
    (h₁ : bcCoord₁ w₁ = bcCoord₁ w₂) (h₂ : bcCoord₂ w₁ = bcCoord₂ w₂) : w₁ = w₂ := by
  rw [← bcCoord_decomp w₁, ← bcCoord_decomp w₂, h₁, h₂]

/-- The $\mathbb{C}$-algebra isomorphism $\mathbb{BC} \simeq \mathbb{C} \times \mathbb{C}$. -/
@[expose, nolint defsWithUnderscore] def bcIdempEquiv : Bicomplex ≃ₐ[ℂ] ℂ × ℂ where
  toFun w := (bcCoord₁ w, bcCoord₂ w)
  invFun p := p.1 • bcE₁ + p.2 • bcE₂
  left_inv w := by exact bcCoord_decomp w
  right_inv p := by
    ext
    · simp [bcCoord₁, bcE₁, bcE₂, dE₁, dE₂, invOf_eq_inv]; ring_nf; simp [Complex.I_sq]; ring
    · simp [bcCoord₂, bcE₁, bcE₂, dE₁, dE₂, invOf_eq_inv]; ring_nf; simp [Complex.I_sq]; ring
  map_mul' w z := by ext <;> (simp [bcCoord₁, bcCoord₂]; ring_nf; simp [Complex.I_sq]; ring)
  map_add' w z := by ext <;> (simp [bcCoord₁, bcCoord₂]; ring)
  commutes' c := by ext <;> simp [bcCoord₁, bcCoord₂]

private def bcc₁ : Bicomplex →ₐ[ℂ] ℂ := (AlgHom.fst ℂ ℂ ℂ).comp bcIdempEquiv.toAlgHom
private def bcc₂ : Bicomplex →ₐ[ℂ] ℂ := (AlgHom.snd ℂ ℂ ℂ).comp bcIdempEquiv.toAlgHom

section BCCoordAPI
variable (w z : Bicomplex) (c : ℂ) (r : ℝ) (ζ : Hyperbolic)
/-- Additivity of `bcCoord₁`. -/
@[simp] theorem bcCoord₁_add : bcCoord₁ (w + z) = bcCoord₁ w + bcCoord₁ z := bcc₁.map_add w z
/-- Additivity of `bcCoord₂`. -/
@[simp] theorem bcCoord₂_add : bcCoord₂ (w + z) = bcCoord₂ w + bcCoord₂ z := bcc₂.map_add w z
/-- Subtraction formula for `bcCoord₁`. -/
@[simp] theorem bcCoord₁_sub : bcCoord₁ (w - z) = bcCoord₁ w - bcCoord₁ z := bcc₁.map_sub w z
/-- Subtraction formula for `bcCoord₂`. -/
@[simp] theorem bcCoord₂_sub : bcCoord₂ (w - z) = bcCoord₂ w - bcCoord₂ z := bcc₂.map_sub w z
/-- Negation formula for `bcCoord₁`. -/
@[simp] theorem bcCoord₁_neg : bcCoord₁ (-w) = -bcCoord₁ w := bcc₁.map_neg w
/-- Negation formula for `bcCoord₂`. -/
@[simp] theorem bcCoord₂_neg : bcCoord₂ (-w) = -bcCoord₂ w := bcc₂.map_neg w
/-- Multiplicativity of `bcCoord₁`. -/
@[simp] theorem bcCoord₁_mul : bcCoord₁ (w * z) = bcCoord₁ w * bcCoord₁ z := bcc₁.map_mul w z
/-- Multiplicativity of `bcCoord₂`. -/
@[simp] theorem bcCoord₂_mul : bcCoord₂ (w * z) = bcCoord₂ w * bcCoord₂ z := bcc₂.map_mul w z
/-- Complex scalar multiplication formula for `bcCoord₁`. -/
@[simp] theorem bcCoord₁_smul : bcCoord₁ (c • w) = c * bcCoord₁ w := map_smul bcc₁ c w
/-- Complex scalar multiplication formula for `bcCoord₂`. -/
@[simp] theorem bcCoord₂_smul : bcCoord₂ (c • w) = c * bcCoord₂ w := map_smul bcc₂ c w
/-- Real scalar multiplication formula for `bcCoord₁`. -/
@[simp] theorem bcCoord₁_real_smul : bcCoord₁ (r • w) = (r : ℂ) * bcCoord₁ w := by
  rw [← Complex.coe_smul, bcCoord₁_smul]
/-- Real scalar multiplication formula for `bcCoord₂`. -/
@[simp] theorem bcCoord₂_real_smul : bcCoord₂ (r • w) = (r : ℂ) * bcCoord₂ w := by
  rw [← Complex.coe_smul, bcCoord₂_smul]
/-- First coordinate of an embedded complex scalar. -/
@[simp] theorem bcCoord₁_algebraMap : bcCoord₁ (algebraMap ℂ Bicomplex c) = c := bcc₁.commutes c
/-- Second coordinate of an embedded complex scalar. -/
@[simp] theorem bcCoord₂_algebraMap : bcCoord₂ (algebraMap ℂ Bicomplex c) = c := bcc₂.commutes c
/-- Compatibility of `bcCoord₁` with `hypToBicomplex`. -/
@[simp] theorem bcCoord₁_hypToBicomplex : bcCoord₁ (hypToBicomplex ζ) = (hypCoord₁ ζ : ℂ) := by
  simp [bcCoord₁, hypCoord₁]; ring_nf; simp [Complex.I_sq]
/-- Compatibility of `bcCoord₂` with `hypToBicomplex`. -/
@[simp] theorem bcCoord₂_hypToBicomplex : bcCoord₂ (hypToBicomplex ζ) = (hypCoord₂ ζ : ℂ) := by
  simp [bcCoord₂, hypCoord₂]; ring_nf; simp [Complex.I_sq]; ring
end BCCoordAPI

/-- Finite sum formula for `bcCoord₁`. -/
@[simp] theorem bcCoord₁_sum {ι : Type*} (s : Finset ι) (f : ι → Bicomplex) :
    bcCoord₁ (∑ i ∈ s, f i) = ∑ i ∈ s, bcCoord₁ (f i) := map_sum bcc₁ f s
/-- Finite sum formula for `bcCoord₂`. -/
@[simp] theorem bcCoord₂_sum {ι : Type*} (s : Finset ι) (f : ι → Bicomplex) :
    bcCoord₂ (∑ i ∈ s, f i) = ∑ i ∈ s, bcCoord₂ (f i) := map_sum bcc₂ f s
private lemma bcCoord₁_smul_bcE₁_add_smul_bcE₂ (z₁ z₂ : ℂ) :
    bcCoord₁ (z₁ • bcE₁ + z₂ • bcE₂) = z₁ := by simp
private lemma bcCoord₂_smul_bcE₁_add_smul_bcE₂ (z₁ z₂ : ℂ) :
    bcCoord₂ (z₁ • bcE₁ + z₂ • bcE₂) = z₂ := by simp
/-- Forward evaluation of `bcIdempEquiv`. -/
lemma bcIdempEquiv_apply (w : Bicomplex) : bcIdempEquiv w = (bcCoord₁ w, bcCoord₂ w) := rfl
/-- Inverse evaluation of `bcIdempEquiv`. -/
lemma bcIdempEquiv_symm_apply (p : ℂ × ℂ) : bcIdempEquiv.symm p = p.1 • bcE₁ + p.2 • bcE₂ := rfl

@[simp] private lemma fst_bcIdempEquiv (w : Bicomplex) : (bcIdempEquiv w).1 = bcCoord₁ w := rfl
@[simp] private lemma snd_bcIdempEquiv (w : Bicomplex) : (bcIdempEquiv w).2 = bcCoord₂ w := rfl
@[simp] private lemma bcCoord₁_bcIdempEquiv_symm (p : ℂ × ℂ) :
    bcCoord₁ (bcIdempEquiv.symm p) = p.1 := by simp [bcIdempEquiv_symm_apply]
@[simp] private lemma bcCoord₂_bcIdempEquiv_symm (p : ℂ × ℂ) :
    bcCoord₂ (bcIdempEquiv.symm p) = p.2 := by simp [bcIdempEquiv_symm_apply]

/-- Zero-divisor criterion in $\mathbb{BC}$ via idempotent coordinates. -/
theorem mem_bcZeroDivisorsZero_iff_coords (w : Bicomplex) :
    w ∈ bcZeroDivisorsZero ↔ bcCoord₁ w = 0 ∨ bcCoord₂ w = 0 := by
  have hfac : w.re ^ 2 + w.im ^ 2 = bcCoord₁ w * bcCoord₂ w := by
    simp [bcCoord₁, bcCoord₂]; ring_nf; simp [Complex.I_sq]
  rw [mem_bcZeroDivisorsZero_iff, hfac, mul_eq_zero]

/-! ### 3. Nonnegative cone and partial order on hyperbolic numbers -/

/-- The cone $\mathbb{D}^+ = \{\nu_1 \mathbf{e}_1 + \nu_2 \mathbf{e}_2 : \nu_1, \nu_2 \ge 0\}$ of
nonnegative hyperbolic numbers. -/
@[nolint defsWithUnderscore] def dNonneg : Set Hyperbolic := {ζ | 0 ≤ hypCoord₁ ζ ∧ 0 ≤ hypCoord₂ ζ}
/-- Coordinate criterion for membership in $\mathbb{D}^+$. -/
@[simp] theorem mem_dNonneg_iff (ζ : Hyperbolic) :
    ζ ∈ dNonneg ↔ 0 ≤ hypCoord₁ ζ ∧ 0 ≤ hypCoord₂ ζ := Iff.rfl
/-- Characterization of $\mathbb{D}^+$ via real-imaginary coordinates. -/
theorem mem_dNonneg_iff_re_im (ζ : Hyperbolic) :
    ζ ∈ dNonneg ↔ 0 ≤ ζ.re ^ 2 - ζ.im ^ 2 ∧ 0 ≤ ζ.re := by
  rw [mem_dNonneg_iff]; simp only [hypCoord₁, hypCoord₂]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by nlinarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
/-- The set $\mathbb{D}^+ \setminus \{0\}$ of nonzero nonnegative hyperbolic numbers. -/
@[nolint defsWithUnderscore] def dPos : Set Hyperbolic := dNonneg \ {0}
/-- Membership criterion for `dPos`. -/
@[simp] theorem mem_dPos_iff (ζ : Hyperbolic) : ζ ∈ dPos ↔ ζ ∈ dNonneg ∧ ζ ≠ 0 := Iff.rfl
/-- The cone $\mathbb{D}^+ \setminus \mathbb{O}_0$ of strongly positive hyperbolic numbers. -/
@[nolint defsWithUnderscore] def dStrongPos : Set Hyperbolic := dNonneg \ hypZeroDivisorsZero
/-- Coordinate characterization of $\mathbb{D}^+ \setminus \mathbb{O}_0$. -/
@[simp] theorem mem_dStrongPos_iff (ζ : Hyperbolic) :
    ζ ∈ dStrongPos ↔ 0 < hypCoord₁ ζ ∧ 0 < hypCoord₂ ζ := by
  rw [dStrongPos, Set.mem_sdiff, mem_dNonneg_iff, mem_hypZeroDivisorsZero_iff_coords, not_or]
  exact ⟨fun ⟨⟨h₁, h₂⟩, hne₁, hne₂⟩ ↦ ⟨lt_of_le_of_ne h₁ (Ne.symm hne₁),
      lt_of_le_of_ne h₂ (Ne.symm hne₂)⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁.le, h₂.le⟩, h₁.ne', h₂.ne'⟩⟩
/-- Every strongly positive hyperbolic number belongs to `dPos`. -/
theorem dStrongPos_subset_dPos : dStrongPos ⊆ dPos := fun ζ hζ ↦ by
  rw [mem_dStrongPos_iff] at hζ
  exact ⟨⟨hζ.1.le, hζ.2.le⟩, fun h0 ↦ by subst h0; simp at hζ⟩

/-- Partial order $\preceq_{\mathbb{D}}$ on $\mathbb{D}$ induced by the cone $\mathbb{D}^+$. -/
scoped instance instPartialOrderHyperbolic : PartialOrder Hyperbolic where
  le ζ₁ ζ₂ := ζ₂ - ζ₁ ∈ dNonneg
  lt ζ₁ ζ₂ := ζ₂ - ζ₁ ∈ dNonneg ∧ ζ₁ ≠ ζ₂
  le_refl ζ := by simp
  le_trans _ _ _ h₁₂ h₂₃ := by
    simp only [mem_dNonneg_iff, hypCoord₁_sub, hypCoord₂_sub, sub_nonneg] at h₁₂ h₂₃ ⊢
    exact ⟨le_trans h₁₂.1 h₂₃.1, le_trans h₁₂.2 h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := by
    simp only [mem_dNonneg_iff, hypCoord₁_sub, hypCoord₂_sub, sub_nonneg] at h₁₂ h₂₁
    exact ext_hypCoord (le_antisymm h₁₂.1 h₂₁.1) (le_antisymm h₁₂.2 h₂₁.2)
  lt_iff_le_not_ge _ _ := by
    refine ⟨fun ⟨hle, hne⟩ ↦ ⟨hle, fun hge ↦ hne ?_⟩,
      fun ⟨hle, hnge⟩ ↦ ⟨hle, fun heq ↦ hnge (heq ▸ by simp)⟩⟩
    simp only [mem_dNonneg_iff, hypCoord₁_sub, hypCoord₂_sub, sub_nonneg] at hle hge
    exact ext_hypCoord (le_antisymm hle.1 hge.1) (le_antisymm hle.2 hge.2)

/-- Coordinate characterization of $\zeta_1 \preceq_{\mathbb{D}} \zeta_2$. -/
@[simp] theorem le_iff_hypCoord (ζ₁ ζ₂ : Hyperbolic) :
    ζ₁ ≤ ζ₂ ↔ hypCoord₁ ζ₁ ≤ hypCoord₁ ζ₂ ∧ hypCoord₂ ζ₁ ≤ hypCoord₂ ζ₂ := by
  change ζ₂ - ζ₁ ∈ dNonneg ↔ _; simp [sub_nonneg]
/-- Nonnegativity $0 \preceq_{\mathbb{D}} \zeta$ coincides with membership in $\mathbb{D}^+$. -/
theorem zero_le_iff_mem_dNonneg (ζ : Hyperbolic) : 0 ≤ ζ ↔ ζ ∈ dNonneg := by simp
/-- Strict positivity $0 \prec_{\mathbb{D}} \zeta$ coincides with membership in
$\mathbb{D}^+ \setminus \{0\}$. -/
theorem zero_lt_iff_mem_dPos (ζ : Hyperbolic) : 0 < ζ ↔ ζ ∈ dPos := by
  change (ζ - 0 ∈ dNonneg ∧ 0 ≠ ζ) ↔ ζ ∈ dNonneg ∧ ζ ≠ 0; simp [ne_comm]
/-- The partial order $\preceq_{\mathbb{D}}$ extends the usual order on $\mathbb{R}$. -/
theorem algebraMap_le_algebraMap_iff (x y : ℝ) :
    algebraMap ℝ Hyperbolic x ≤ algebraMap ℝ Hyperbolic y ↔ x ≤ y := by simp

/-- Ordered additive monoid structure on $\mathbb{D}$. -/
scoped instance instIsOrderedAddMonoidHyperbolic : IsOrderedAddMonoid Hyperbolic where
  add_le_add_left _ _ h _ := by rw [le_iff_hypCoord] at h ⊢; simp [h.1, h.2]

/-- Nonnegativity of $1$ in $\mathbb{D}$. -/
scoped instance instZeroLEOneClassHyperbolic : ZeroLEOneClass Hyperbolic :=
  ⟨by exact (le_iff_hypCoord 0 1).mpr ⟨by simp, by simp⟩⟩

/-- Ordered commutative ring structure on $\mathbb{D}$. -/
scoped instance instIsOrderedRingHyperbolic : IsOrderedRing Hyperbolic :=
  IsOrderedRing.of_mul_nonneg fun _ _ h₁ h₂ ↦ by
    rw [le_iff_hypCoord] at h₁ h₂ ⊢
    simp only [hypCoord₁_zero, hypCoord₂_zero, hypCoord₁_mul, hypCoord₂_mul] at h₁ h₂ ⊢
    exact ⟨mul_nonneg h₁.1 h₂.1, mul_nonneg h₁.2 h₂.2⟩

namespace Hyperbolic

/-- Monotonicity of addition with respect to $\preceq_{\mathbb{D}}$. -/
theorem add_le_add {ζ₁ ζ₂ η₁ η₂ : Hyperbolic} (h₁ : ζ₁ ≤ ζ₂) (h₂ : η₁ ≤ η₂) :
    ζ₁ + η₁ ≤ ζ₂ + η₂ := _root_.add_le_add h₁ h₂
/-- Left multiplication by a $\mathbb{D}$-nonnegative hyperbolic number preserves
$\preceq_{\mathbb{D}}$. -/
theorem mul_le_mul_of_nonneg_left {c ζ₁ ζ₂ : Hyperbolic} (h : ζ₁ ≤ ζ₂) (hc : 0 ≤ c) :
    c * ζ₁ ≤ c * ζ₂ := _root_.mul_le_mul_of_nonneg_left h hc

end Hyperbolic

/-! ### 4. Hyperbolic modulus, boundedness, supremum, metric, and product topology -/

/-- The $\mathbb{D}$-modulus $|\zeta|_{\mathbb{D}} = |\nu_1|\mathbf{e}_1 + |\nu_2|\mathbf{e}_2$ of
$\zeta \in \mathbb{D}$. -/
def dHypModulus (ζ : Hyperbolic) : Hyperbolic := |hypCoord₁ ζ| • dE₁ + |hypCoord₂ ζ| • dE₂
/-- The $\mathbb{D}$-modulus $|w|_{\mathbb{D}} = \|w_1\|\mathbf{e}_1 + \|w_2\|\mathbf{e}_2 \in
\mathbb{D}^+$ of $w \in \mathbb{BC}$. -/
def dModulus (w : Bicomplex) : Hyperbolic := ‖bcCoord₁ w‖ • dE₁ + ‖bcCoord₂ w‖ • dE₂

/-- First coordinate of `dHypModulus ζ`. -/
@[simp] theorem hypCoord₁_dHypModulus (ζ : Hyperbolic) :
    hypCoord₁ (dHypModulus ζ) = |hypCoord₁ ζ| := by simp [dHypModulus]
/-- Second coordinate of `dHypModulus ζ`. -/
@[simp] theorem hypCoord₂_dHypModulus (ζ : Hyperbolic) :
    hypCoord₂ (dHypModulus ζ) = |hypCoord₂ ζ| := by simp [dHypModulus]
/-- First coordinate of `dModulus w`. -/
@[simp] theorem hypCoord₁_dModulus (w : Bicomplex) :
    hypCoord₁ (dModulus w) = ‖bcCoord₁ w‖ := by simp [dModulus]
/-- Second coordinate of `dModulus w`. -/
@[simp] theorem hypCoord₂_dModulus (w : Bicomplex) :
    hypCoord₂ (dModulus w) = ‖bcCoord₂ w‖ := by simp [dModulus]
/-- Restricting the bicomplex $\mathbb{D}$-modulus along `hypToBicomplex` recovers `dHypModulus`. -/
@[simp] theorem dModulus_hypToBicomplex (ζ : Hyperbolic) :
    dModulus (hypToBicomplex ζ) = dHypModulus ζ := by apply ext_hypCoord <;> simp
/-- Nonnegativity $0 \preceq_{\mathbb{D}} |\zeta|_{\mathbb{D}}$. -/
theorem dHypModulus_nonneg (ζ : Hyperbolic) : 0 ≤ dHypModulus ζ := by simp [abs_nonneg]
/-- Membership $|\zeta|_{\mathbb{D}} \in \mathbb{D}^+$. -/
theorem dHypModulus_mem_dNonneg (ζ : Hyperbolic) : dHypModulus ζ ∈ dNonneg := by simp [abs_nonneg]

/-- $|\zeta|_{\mathbb{D}} = 0$ if and only if $\zeta = 0$. -/
@[simp] theorem dHypModulus_eq_zero_iff (ζ : Hyperbolic) : dHypModulus ζ = 0 ↔ ζ = 0 := by
  refine ⟨fun h ↦ ext_hypCoord ?_ ?_, fun h ↦ by subst h; apply ext_hypCoord <;> simp⟩
  · simpa using abs_eq_zero.mp (by simpa using congrArg hypCoord₁ h)
  · simpa using abs_eq_zero.mp (by simpa using congrArg hypCoord₂ h)

/-- $|0|_{\mathbb{D}} = 0$ in $\mathbb{D}$. -/
@[simp] theorem dHypModulus_zero : dHypModulus 0 = 0 := by simp
/-- Symmetry $|-\zeta|_{\mathbb{D}} = |\zeta|_{\mathbb{D}}$. -/
@[simp] theorem dHypModulus_neg (ζ : Hyperbolic) : dHypModulus (-ζ) = dHypModulus ζ := by
  apply ext_hypCoord <;> simp
/-- Multiplicativity $|\zeta \eta|_{\mathbb{D}} = |\zeta|_{\mathbb{D}} |\eta|_{\mathbb{D}}$. -/
@[simp] theorem dHypModulus_mul (ζ η : Hyperbolic) :
    dHypModulus (ζ * η) = dHypModulus ζ * dHypModulus η := by apply ext_hypCoord <;> simp [abs_mul]
/-- For $\zeta \ge 0$, $|\zeta|_{\mathbb{D}} = \zeta$. -/
theorem dHypModulus_of_nonneg {ζ : Hyperbolic} (h : 0 ≤ ζ) : dHypModulus ζ = ζ := by
  rw [le_iff_hypCoord, hypCoord₁_zero, hypCoord₂_zero] at h
  exact ext_hypCoord (by simpa using abs_of_nonneg h.1) (by simpa using abs_of_nonneg h.2)
/-- Upper bound $\zeta \preceq_{\mathbb{D}} |\zeta|_{\mathbb{D}}$. -/
theorem le_dHypModulus (ζ : Hyperbolic) : ζ ≤ dHypModulus ζ := by
  rw [le_iff_hypCoord]
  exact ⟨by simpa using le_abs_self (hypCoord₁ ζ), by simpa using le_abs_self (hypCoord₂ ζ)⟩
/-- Triangle inequality for `dHypModulus`. -/
theorem dHypModulus_add_le (ζ η : Hyperbolic) :
    dHypModulus (ζ + η) ≤ dHypModulus ζ + dHypModulus η := by
  rw [le_iff_hypCoord]
  simpa using ⟨abs_add_le (hypCoord₁ ζ) (hypCoord₁ η), abs_add_le (hypCoord₂ ζ) (hypCoord₂ η)⟩
/-- Difference bound for `dHypModulus`. -/
theorem dHypModulus_sub_le (ζ η : Hyperbolic) :
    dHypModulus (ζ - η) ≤ dHypModulus ζ + dHypModulus η := by
  simpa [sub_eq_add_neg] using dHypModulus_add_le ζ (-η)
/-- Finite-sum triangle inequality for `dHypModulus`. -/
theorem dHypModulus_sum_le {ι : Type*} (s : Finset ι) (f : ι → Hyperbolic) :
    dHypModulus (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dHypModulus (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih =>
    simpa [Finset.sum_insert ha] using
      le_trans (dHypModulus_add_le _ _) (_root_.add_le_add le_rfl ih)

/-- Nonnegativity $0 \preceq_{\mathbb{D}} |w|_{\mathbb{D}}$ for $w \in \mathbb{BC}$. -/
theorem dModulus_nonneg (w : Bicomplex) : 0 ≤ dModulus w := by simp [norm_nonneg]
/-- Membership $|w|_{\mathbb{D}} \in \mathbb{D}^+$ for $w \in \mathbb{BC}$. -/
theorem dModulus_mem_dNonneg (w : Bicomplex) : dModulus w ∈ dNonneg := by simp [norm_nonneg]
/-- $|w|_{\mathbb{D}} = 0$ if and only if $w = 0$. -/
@[simp] theorem dModulus_eq_zero_iff (w : Bicomplex) : dModulus w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ext_bcCoord ?_ ?_, fun h ↦ by subst h; apply ext_hypCoord <;> simp⟩
  · simpa using norm_eq_zero.mp (by simpa using congrArg hypCoord₁ h)
  · simpa using norm_eq_zero.mp (by simpa using congrArg hypCoord₂ h)
/-- $|0|_{\mathbb{D}} = 0$ in $\mathbb{BC}$. -/
@[simp] theorem dModulus_zero : dModulus 0 = 0 := by simp
/-- Symmetry $|-w|_{\mathbb{D}} = |w|_{\mathbb{D}}$ in $\mathbb{BC}$. -/
@[simp] theorem dModulus_neg (w : Bicomplex) : dModulus (-w) = dModulus w := by
  apply ext_hypCoord <;> simp
/-- Multiplicativity $|wz|_{\mathbb{D}} = |w|_{\mathbb{D}} |z|_{\mathbb{D}}$ in $\mathbb{BC}$. -/
@[simp] theorem dModulus_mul (w z : Bicomplex) : dModulus (w * z) = dModulus w * dModulus z := by
  apply ext_hypCoord <;> simp
/-- Triangle inequality for `dModulus`. -/
theorem dModulus_add_le (w z : Bicomplex) : dModulus (w + z) ≤ dModulus w + dModulus z := by
  rw [le_iff_hypCoord]
  simpa using ⟨norm_add_le (bcCoord₁ w) (bcCoord₁ z), norm_add_le (bcCoord₂ w) (bcCoord₂ z)⟩
/-- Difference bound for `dModulus`. -/
theorem dModulus_sub_le (w z : Bicomplex) : dModulus (w - z) ≤ dModulus w + dModulus z := by
  simpa [sub_eq_add_neg] using dModulus_add_le w (-z)
/-- Finite-sum triangle inequality for `dModulus`. -/
theorem dModulus_sum_le {ι : Type*} (s : Finset ι) (f : ι → Bicomplex) :
    dModulus (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dModulus (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih =>
    simpa [Finset.sum_insert ha] using le_trans (dModulus_add_le _ _) (_root_.add_le_add le_rfl ih)

/-- $\mathbb{D}$-boundedness predicate on subsets of $\mathbb{D}$. -/
def IsDBounded (A : Set Hyperbolic) : Prop := ∃ M ∈ dNonneg, ∀ ζ ∈ A, dHypModulus ζ ≤ M
/-- First idempotent projection $A_1 \subseteq \mathbb{R}$ of $A \subseteq \mathbb{D}$. -/
def hypSetProj₁ (A : Set Hyperbolic) : Set ℝ := {x | ∃ y : ℝ, x • dE₁ + y • dE₂ ∈ A}
/-- Second idempotent projection $A_2 \subseteq \mathbb{R}$ of $A \subseteq \mathbb{D}$. -/
def hypSetProj₂ (A : Set Hyperbolic) : Set ℝ := {y | ∃ x : ℝ, x • dE₁ + y • dE₂ ∈ A}
/-- Identification of `hypSetProj₁ A` with `hypCoord₁ '' A`. -/
theorem hypSetProj₁_eq_image (A : Set Hyperbolic) : hypSetProj₁ A = hypCoord₁ '' A := by
  ext x; exact ⟨fun ⟨y, h⟩ ↦ ⟨x • dE₁ + y • dE₂, h, by simp⟩,
    fun ⟨ζ, hζ, hx⟩ ↦ ⟨hypCoord₂ ζ, by rwa [← hx, hypCoord_decomp]⟩⟩
/-- Identification of `hypSetProj₂ A` with `hypCoord₂ '' A`. -/
theorem hypSetProj₂_eq_image (A : Set Hyperbolic) : hypSetProj₂ A = hypCoord₂ '' A := by
  ext y; exact ⟨fun ⟨x, h⟩ ↦ ⟨x • dE₁ + y • dE₂, h, by simp⟩,
    fun ⟨ζ, hζ, hy⟩ ↦ ⟨hypCoord₁ ζ, by rwa [← hy, hypCoord_decomp]⟩⟩
/-- If $A \subseteq \mathbb{D}$ is $\mathbb{D}$-bounded, $A_1$ is metrically bounded. -/
theorem IsDBounded.isBounded_proj₁ {A : Set Hyperbolic} (hA : IsDBounded A) :
    Bornology.IsBounded (hypSetProj₁ A) := by
  rcases hA with ⟨M, _, hM⟩
  rw [Metric.isBounded_iff_subset_closedBall 0, hypSetProj₁_eq_image]
  refine ⟨hypCoord₁ M, fun _ ⟨ζ, hζ, hx⟩ ↦ ?_⟩
  subst hx; simpa [Metric.mem_closedBall, Real.dist_eq] using ((le_iff_hypCoord _ _).mp (hM ζ hζ)).1
/-- If $A \subseteq \mathbb{D}$ is $\mathbb{D}$-bounded, $A_2$ is metrically bounded. -/
theorem IsDBounded.isBounded_proj₂ {A : Set Hyperbolic} (hA : IsDBounded A) :
    Bornology.IsBounded (hypSetProj₂ A) := by
  rcases hA with ⟨M, _, hM⟩
  rw [Metric.isBounded_iff_subset_closedBall 0, hypSetProj₂_eq_image]
  refine ⟨hypCoord₂ M, fun _ ⟨ζ, hζ, hy⟩ ↦ ?_⟩
  subst hy; simpa [Metric.mem_closedBall, Real.dist_eq] using ((le_iff_hypCoord _ _).mp (hM ζ hζ)).2

/-- If $A \subseteq \mathbb{D}$ is $\mathbb{D}$-bounded, $A_1$ is bounded above in $\mathbb{R}$. -/
theorem IsDBounded.bddAbove_proj₁ {A : Set Hyperbolic} (hA : IsDBounded A) :
    BddAbove (hypSetProj₁ A) := hA.isBounded_proj₁.bddAbove
/-- If $A \subseteq \mathbb{D}$ is $\mathbb{D}$-bounded, $A_2$ is bounded above in $\mathbb{R}$. -/
theorem IsDBounded.bddAbove_proj₂ {A : Set Hyperbolic} (hA : IsDBounded A) :
    BddAbove (hypSetProj₂ A) := hA.isBounded_proj₂.bddAbove

/-- The hyperbolic supremum $\sup_{\mathbb{D}} A = (\sup A_1)\mathbf{e}_1 + (\sup A_2)\mathbf{e}_2$
of $A \subseteq \mathbb{D}$. -/
@[expose, nolint defsWithUnderscore] def dSup (A : Set Hyperbolic) : Hyperbolic :=
  sSup (hypSetProj₁ A) • dE₁ + sSup (hypSetProj₂ A) • dE₂
/-- Unfolding formula for `dSup`. -/
theorem dSup_def (A : Set Hyperbolic) :
    dSup A = sSup (hypSetProj₁ A) • dE₁ + sSup (hypSetProj₂ A) • dE₂ := rfl
/-- First coordinate of `dSup A`. -/
@[simp] theorem hypCoord₁_dSup (A : Set Hyperbolic) : hypCoord₁ (dSup A) = sSup (hypSetProj₁ A) :=
  by simp [dSup]
/-- Second coordinate of `dSup A`. -/
@[simp] theorem hypCoord₂_dSup (A : Set Hyperbolic) : hypCoord₂ (dSup A) = sSup (hypSetProj₂ A) :=
  by simp [dSup]

/-- Upper-bound property of `dSup A` when $A_1, A_2$ are bounded above. -/
theorem le_dSup {A : Set Hyperbolic} {ζ : Hyperbolic}
    (h₁ : BddAbove (hypSetProj₁ A)) (h₂ : BddAbove (hypSetProj₂ A)) (hζ : ζ ∈ A) :
    ζ ≤ dSup A := by
  rw [le_iff_hypCoord, hypCoord₁_dSup, hypCoord₂_dSup]
  exact ⟨le_csSup h₁ (hypSetProj₁_eq_image A ▸ ⟨ζ, hζ, rfl⟩),
    le_csSup h₂ (hypSetProj₂_eq_image A ▸ ⟨ζ, hζ, rfl⟩)⟩

/-- Least-upper-bound inequality for `dSup A` on nonempty $A \subseteq \mathbb{D}$. -/
theorem dSup_le {A : Set Hyperbolic} {M : Hyperbolic}
    (hA : A.Nonempty) (hM : ∀ ζ ∈ A, ζ ≤ M) : dSup A ≤ M := by
  rw [le_iff_hypCoord, hypCoord₁_dSup, hypCoord₂_dSup, hypSetProj₁_eq_image, hypSetProj₂_eq_image]
  refine ⟨csSup_le (hA.image _) ?_, csSup_le (hA.image _) ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩; exact ((le_iff_hypCoord _ _).mp (hM ζ hζ)).1
  · rintro _ ⟨ζ, hζ, rfl⟩; exact ((le_iff_hypCoord _ _).mp (hM ζ hζ)).2

/-- For nonempty $A \subseteq \mathbb{D}$ with bounded-above projections, `dSup A` is a least upper
bound in $(\mathbb{D}, \preceq_{\mathbb{D}})$. -/
theorem isLUB_dSup {A : Set Hyperbolic}
    (hA : A.Nonempty) (h₁ : BddAbove (hypSetProj₁ A)) (h₂ : BddAbove (hypSetProj₂ A)) :
    IsLUB A (dSup A) := ⟨fun _ hζ ↦ le_dSup h₁ h₂ hζ, fun _ hM ↦ dSup_le hA hM⟩

/-- The hyperbolic-valued distance $d_{\mathbb{D}}(x, y) = |x - y|_{\mathbb{D}}$ on
$\mathbb{BC}$. -/
@[nolint defsWithUnderscore] def dDist (x y : Bicomplex) : Hyperbolic := dModulus (x - y)
/-- Coordinate formula $d_{\mathbb{D}}(x, y) = \mathrm{dist}(x_1, y_1)\mathbf{e}_1 +
\mathrm{dist}(x_2, y_2)\mathbf{e}_2$. -/
theorem dDist_eq_coords (x y : Bicomplex) :
    dDist x y = dist (bcCoord₁ x) (bcCoord₁ y) • dE₁ + dist (bcCoord₂ x) (bcCoord₂ y) • dE₂ := by
  simp [dDist, dModulus, dist_eq_norm]
/-- First coordinate of `dDist x y`. -/
@[simp] theorem hypCoord₁_dDist (x y : Bicomplex) :
    hypCoord₁ (dDist x y) = dist (bcCoord₁ x) (bcCoord₁ y) := by rw [dDist_eq_coords]; simp
/-- Second coordinate of `dDist x y`. -/
@[simp] theorem hypCoord₂_dDist (x y : Bicomplex) :
    hypCoord₂ (dDist x y) = dist (bcCoord₂ x) (bcCoord₂ y) := by rw [dDist_eq_coords]; simp
/-- Nonnegativity $0 \preceq_{\mathbb{D}} d_{\mathbb{D}}(x, y)$. -/
theorem dDist_nonneg (x y : Bicomplex) : 0 ≤ dDist x y := dModulus_nonneg (x - y)
/-- Identity of indiscernibles $d_{\mathbb{D}}(x, y) = 0 \iff x = y$. -/
@[simp] theorem dDist_eq_zero_iff (x y : Bicomplex) : dDist x y = 0 ↔ x = y := by
  rw [dDist, dModulus_eq_zero_iff, sub_eq_zero]
/-- Self-distance $d_{\mathbb{D}}(x, x) = 0$. -/
@[simp] theorem dDist_self (x : Bicomplex) : dDist x x = 0 := by simp
/-- Symmetry $d_{\mathbb{D}}(x, y) = d_{\mathbb{D}}(y, x)$. -/
theorem dDist_comm (x y : Bicomplex) : dDist x y = dDist y x := by
  apply ext_hypCoord <;> simp [dist_comm]
/-- Hyperbolic triangle inequality
$d_{\mathbb{D}}(x, z) \preceq_{\mathbb{D}} d_{\mathbb{D}}(x, y) + d_{\mathbb{D}}(y, z)$. -/
theorem dDist_triangle (x y z : Bicomplex) : dDist x z ≤ dDist x y + dDist y z := by
  rw [le_iff_hypCoord]
  simpa using ⟨dist_triangle (bcCoord₁ x) (bcCoord₁ y) (bcCoord₁ z),
    dist_triangle (bcCoord₂ x) (bcCoord₂ y) (bcCoord₂ z)⟩

/-- Topology on $\mathbb{D}$ induced from $\mathbb{R} \times \mathbb{R}$ via `hypIdempEquiv`. -/
scoped instance instTopologicalSpaceHyperbolic : TopologicalSpace Hyperbolic :=
  TopologicalSpace.induced hypIdempEquiv inferInstance
/-- Topology on $\mathbb{BC}$ induced from $\mathbb{C} \times \mathbb{C}$ via `bcIdempEquiv`. -/
scoped instance instTopologicalSpaceBicomplex : TopologicalSpace Bicomplex :=
  TopologicalSpace.induced bcIdempEquiv inferInstance

/-- Continuity of `hypIdempEquiv`. -/
theorem continuous_hypIdempEquiv : Continuous hypIdempEquiv := continuous_induced_dom
/-- Continuity of `bcIdempEquiv`. -/
theorem continuous_bcIdempEquiv : Continuous bcIdempEquiv := continuous_induced_dom

/-- Homeomorphism $\mathbb{D} \simeq_t \mathbb{R} \times \mathbb{R}$ induced by `hypIdempEquiv`. -/
@[nolint defsWithUnderscore] def homeomorph_hypIdempEquiv : Hyperbolic ≃ₜ ℝ × ℝ where
  toEquiv := hypIdempEquiv.toEquiv
  continuous_toFun := by exact continuous_hypIdempEquiv
  continuous_invFun := by
    have hcomp : hypIdempEquiv ∘ hypIdempEquiv.toEquiv.symm = id :=
      funext hypIdempEquiv.apply_symm_apply
    exact continuous_induced_rng.mpr (hcomp ▸ continuous_id)

/-- Homeomorphism $\mathbb{BC} \simeq_t \mathbb{C} \times \mathbb{C}$ induced by `bcIdempEquiv`. -/
@[expose, nolint defsWithUnderscore] def homeomorph_bcIdempEquiv : Bicomplex ≃ₜ ℂ × ℂ where
  toEquiv := bcIdempEquiv.toEquiv
  continuous_toFun := by exact continuous_bcIdempEquiv
  continuous_invFun := by
    have hcomp : bcIdempEquiv ∘ bcIdempEquiv.toEquiv.symm = id :=
      funext bcIdempEquiv.apply_symm_apply
    exact continuous_induced_rng.mpr (hcomp ▸ continuous_id)
/-- Inverse evaluation of `homeomorph_bcIdempEquiv`. -/
theorem homeomorph_bcIdempEquiv_symm_apply (p : ℂ × ℂ) :
    homeomorph_bcIdempEquiv.symm p = p.1 • bcE₁ + p.2 • bcE₂ := rfl

/-- Continuity of `hypCoord₁`. -/
theorem continuous_hypCoord₁ : Continuous hypCoord₁ := continuous_fst.comp continuous_hypIdempEquiv
/-- Continuity of `hypCoord₂`. -/
theorem continuous_hypCoord₂ : Continuous hypCoord₂ := continuous_snd.comp continuous_hypIdempEquiv
/-- Continuity of `bcCoord₁`. -/
theorem continuous_bcCoord₁ : Continuous bcCoord₁ := continuous_fst.comp continuous_bcIdempEquiv
/-- Continuity of `bcCoord₂`. -/
theorem continuous_bcCoord₂ : Continuous bcCoord₂ := continuous_snd.comp continuous_bcIdempEquiv

private lemma continuous_hypIdempEquiv_symm : Continuous hypIdempEquiv.symm :=
  homeomorph_hypIdempEquiv.symm.continuous
private lemma continuous_bcIdempEquiv_symm : Continuous bcIdempEquiv.symm :=
  homeomorph_bcIdempEquiv.symm.continuous

/-! ### 5. Hyperbolic sequences and series -/

/-- Literal convergence condition quantifying over all $\varepsilon \in \mathbb{D}^+ \setminus
\{0\}$ (`dPos`). -/
def IsDLiteralConvergentTo (u : ℕ → Hyperbolic) (ζ : Hyperbolic) : Prop :=
  ∀ ε ∈ dPos, ∃ N : ℕ, ∀ n ≥ N, dHypModulus (u n - ζ) < ε

/-- The sequence $u_n = \frac{1}{n+1} \in \mathbb{D}$ fails `IsDLiteralConvergentTo` at $0$. -/
theorem not_isDLiteralConvergentTo_inv_nat :
    ¬ IsDLiteralConvergentTo (fun n ↦ algebraMap ℝ Hyperbolic (1 / ((n : ℝ) + 1))) 0 := by
  intro hconv
  have hdE₁ : dE₁ ∈ dPos := ⟨⟨by simp, by simp⟩, fun h0 ↦ by
    have : (1 : ℝ) = 0 := by simpa using congrArg hypCoord₁ h0
    norm_num at this⟩
  rcases hconv dE₁ hdE₁ with ⟨N, hN⟩
  have hle := ((le_iff_hypCoord _ _).mp (hN N le_rfl).le).2
  rw [sub_zero, hypCoord₂_dHypModulus, hypCoord₂_algebraMap, hypCoord₂_dE₁,
    abs_of_pos (by positivity)] at hle
  have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  linarith

private lemma smul_dE₁_add_smul_dE₂_mem_dStrongPos {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    r₁ • dE₁ + r₂ • dE₂ ∈ dStrongPos := by simp [h₁, h₂]

private lemma lt_of_coord_lt {ζ ε : Hyperbolic}
    (h₁ : hypCoord₁ ζ < hypCoord₁ ε) (h₂ : hypCoord₂ ζ < hypCoord₂ ε) : ζ < ε :=
  lt_of_le_of_ne ((le_iff_hypCoord _ _).mpr ⟨h₁.le, h₂.le⟩)
    fun heq ↦ h₁.ne (congrArg hypCoord₁ heq)

private lemma coord_abs_lt_of_dHypModulus_lt {ζ : Hyperbolic} {r : ℝ} (hr : 0 < r)
    (h : dHypModulus ζ < (r / 2) • dE₁ + (r / 2) • dE₂) :
    |hypCoord₁ ζ| < r ∧ |hypCoord₂ ζ| < r := by
  have hle := (le_iff_hypCoord _ _).mp h.le
  have h₁ := hle.1; have h₂ := hle.2
  rw [hypCoord₁_dHypModulus, hypCoord₁_smul_dE₁_add_smul_dE₂] at h₁
  rw [hypCoord₂_dHypModulus, hypCoord₂_smul_dE₁_add_smul_dE₂] at h₂
  exact ⟨by linarith, by linarith⟩

/-- Hyperbolic sequence convergence to $\zeta \in \mathbb{D}$, quantified over
$\varepsilon \in \mathbb{D}^+ \setminus \mathbb{O}_0$. -/
@[nolint defsWithUnderscore] def IsDConvergentTo (u : ℕ → Hyperbolic) (ζ : Hyperbolic) : Prop :=
  ∀ ε ∈ dStrongPos, ∃ N : ℕ, ∀ n ≥ N, dHypModulus (u n - ζ) < ε

/-- Equivalence between `IsDConvergentTo` and coordinatewise convergence in $\mathbb{R}$. -/
theorem isDConvergentTo_iff_coords (u : ℕ → Hyperbolic) (ζ : Hyperbolic) :
    IsDConvergentTo u ζ ↔
      Filter.Tendsto (fun n ↦ hypCoord₁ (u n)) Filter.atTop (nhds (hypCoord₁ ζ)) ∧
        Filter.Tendsto (fun n ↦ hypCoord₂ (u n)) Filter.atTop (nhds (hypCoord₂ ζ)) := by
  rw [Metric.tendsto_atTop, Metric.tendsto_atTop]
  constructor
  · intro h
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rcases h _ (smul_dE₁_add_smul_dE₂_mem_dStrongPos (half_pos hr) (half_pos hr)) with ⟨N, hN⟩
      exact ⟨N, fun n hn ↦ by
        simpa [Real.dist_eq] using (coord_abs_lt_of_dHypModulus_lt hr (hN n hn)).1⟩
    · rcases h _ (smul_dE₁_add_smul_dE₂_mem_dStrongPos (half_pos hr) (half_pos hr)) with ⟨N, hN⟩
      exact ⟨N, fun n hn ↦ by
        simpa [Real.dist_eq] using (coord_abs_lt_of_dHypModulus_lt hr (hN n hn)).2⟩
  · rintro ⟨h₁, h₂⟩ ε hε; rw [mem_dStrongPos_iff] at hε
    rcases h₁ (hypCoord₁ ε) hε.1 with ⟨N₁, hN₁⟩
    rcases h₂ (hypCoord₂ ε) hε.2 with ⟨N₂, hN₂⟩
    exact ⟨max N₁ N₂, fun n hn ↦ lt_of_coord_lt
      (by simpa [Real.dist_eq] using hN₁ n (le_of_max_le_left hn))
      (by simpa [Real.dist_eq] using hN₂ n (le_of_max_le_right hn))⟩

/-- Equivalence between `IsDConvergentTo` and topological convergence in $\mathbb{D}$. -/
theorem isDConvergentTo_iff_tendsto (u : ℕ → Hyperbolic) (ζ : Hyperbolic) :
    IsDConvergentTo u ζ ↔ Filter.Tendsto u Filter.atTop (nhds ζ) := by
  rw [isDConvergentTo_iff_coords, nhds_induced, Filter.tendsto_comap_iff, hypIdempEquiv_apply,
    Prod.tendsto_iff]
  rfl

/-- $\mathbb{D}$-Cauchy sequence predicate on $\mathbb{D}$. -/
@[nolint defsWithUnderscore] def IsDCauchySeq (u : ℕ → Hyperbolic) : Prop :=
  ∀ ε ∈ dStrongPos, ∃ N : ℕ, ∀ m : ℕ, 1 ≤ m → dHypModulus (u (N + m) - u N) < ε

private lemma real_cauchySeq_of_inc {a : ℕ → ℝ}
    (h : ∀ r > 0, ∃ N : ℕ, ∀ m : ℕ, 1 ≤ m → |a (N + m) - a N| < r) : CauchySeq a := by
  rw [Metric.cauchySeq_iff']; intro r hr; rcases h r hr with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simpa using hr
  · simpa [Real.dist_eq, Nat.add_sub_of_le hn] using hN (n - N) (Nat.sub_pos_of_lt hlt)

/-- Equivalence between `IsDCauchySeq` and componentwise `CauchySeq` in $\mathbb{R}$. -/
theorem isDCauchySeq_iff_coords (u : ℕ → Hyperbolic) :
    IsDCauchySeq u ↔
      CauchySeq (fun n ↦ hypCoord₁ (u n)) ∧ CauchySeq (fun n ↦ hypCoord₂ (u n)) := by
  constructor
  · intro h
    refine ⟨real_cauchySeq_of_inc fun r hr ↦ ?_, real_cauchySeq_of_inc fun r hr ↦ ?_⟩
    · rcases h _ (smul_dE₁_add_smul_dE₂_mem_dStrongPos (half_pos hr) (half_pos hr)) with ⟨N, hN⟩
      exact ⟨N, fun m hm ↦ by
        simpa using (coord_abs_lt_of_dHypModulus_lt hr (hN m hm)).1⟩
    · rcases h _ (smul_dE₁_add_smul_dE₂_mem_dStrongPos (half_pos hr) (half_pos hr)) with ⟨N, hN⟩
      exact ⟨N, fun m hm ↦ by
        simpa using (coord_abs_lt_of_dHypModulus_lt hr (hN m hm)).2⟩
  · rintro ⟨hc₁, hc₂⟩ ε hε; rw [mem_dStrongPos_iff] at hε
    rcases Metric.cauchySeq_iff.mp hc₁ (hypCoord₁ ε) hε.1 with ⟨N₁, hN₁⟩
    rcases Metric.cauchySeq_iff.mp hc₂ (hypCoord₂ ε) hε.2 with ⟨N₂, hN₂⟩
    exact ⟨max N₁ N₂, fun m _ ↦ lt_of_coord_lt
      (by simpa [Real.dist_eq] using hN₁ (max N₁ N₂ + m) (by omega) (max N₁ N₂) (le_max_left _ _))
      (by simpa [Real.dist_eq] using hN₂ (max N₁ N₂ + m) (by omega) (max N₁ N₂) (le_max_right _ _))⟩

/-- Cauchy completeness of $\mathbb{D}$. -/
theorem exists_isDConvergentTo_iff_isDCauchySeq (u : ℕ → Hyperbolic) :
    (∃ ζ, IsDConvergentTo u ζ) ↔ IsDCauchySeq u := by
  rw [isDCauchySeq_iff_coords]; simp_rw [isDConvergentTo_iff_coords]
  refine ⟨fun ⟨_, h₁, h₂⟩ ↦ ⟨h₁.cauchySeq, h₂.cauchySeq⟩, fun ⟨hc₁, hc₂⟩ ↦ ?_⟩
  rcases cauchySeq_tendsto_of_complete hc₁ with ⟨x₁, hx₁⟩
  rcases cauchySeq_tendsto_of_complete hc₂ with ⟨x₂, hx₂⟩
  exact ⟨x₁ • dE₁ + x₂ • dE₂, by simpa using hx₁, by simpa using hx₂⟩

/-- Convergence of a hyperbolic series $\sum_n u_n$ via the $\mathbb{D}$-Cauchy tail criterion. -/
@[nolint defsWithUnderscore] def IsDSeriesConvergent (u : ℕ → Hyperbolic) : Prop :=
  ∀ ε ∈ dStrongPos, ∃ N : ℕ, ∀ m : ℕ, 1 ≤ m →
    dHypModulus (∑ k ∈ Finset.Icc 1 m, u (N + k)) < ε

private lemma sum_range_add_sub_sum_range {α : Type*} [AddCommGroup α] (u : ℕ → α) (N m : ℕ) :
    (∑ k ∈ Finset.range (N + m + 1), u k) - (∑ k ∈ Finset.range (N + 1), u k) =
      ∑ k ∈ Finset.Icc 1 m, u (N + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hEq : N + (m + 1) + 1 = (N + m + 1) + 1 := by omega
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hEq, Finset.sum_range_succ, add_sub_right_comm, ih, hIcc,
      Finset.sum_insert (by simp), add_comm, Nat.add_assoc]

/-- A hyperbolic series converges iff its partial sums form a $\mathbb{D}$-Cauchy sequence. -/
theorem isDSeriesConvergent_iff_isDCauchySeq (u : ℕ → Hyperbolic) :
    IsDSeriesConvergent u ↔ IsDCauchySeq (fun n ↦ ∑ k ∈ Finset.range (n + 1), u k) := by
  simp only [IsDSeriesConvergent, IsDCauchySeq, sum_range_add_sub_sum_range]

/-- A hyperbolic series converges iff its partial sums converge in $\mathbb{D}$. -/
theorem isDSeriesConvergent_iff_exists_sum (u : ℕ → Hyperbolic) :
    IsDSeriesConvergent u ↔ ∃ S, IsDConvergentTo (fun n ↦ ∑ k ∈ Finset.range n, u k) S := by
  rw [isDSeriesConvergent_iff_isDCauchySeq, ← exists_isDConvergentTo_iff_isDCauchySeq]
  refine exists_congr fun S ↦ ?_
  rw [isDConvergentTo_iff_tendsto, isDConvergentTo_iff_tendsto]
  exact Filter.tendsto_add_atTop_iff_nat (f := fun n ↦ ∑ k ∈ Finset.range n, u k) 1

/-- $\mathbb{D}$-absolute convergence of a hyperbolic series $\sum_n u_n$. -/
@[nolint defsWithUnderscore] def IsDSeriesAbsConvergent (u : ℕ → Hyperbolic) : Prop :=
  IsDSeriesConvergent (fun n ↦ dHypModulus (u n))

/-- Every $\mathbb{D}$-absolutely convergent hyperbolic series is convergent. -/
theorem isDSeriesConvergent_of_isDSeriesAbsConvergent {u : ℕ → Hyperbolic}
    (hu : IsDSeriesAbsConvergent u) : IsDSeriesConvergent u := fun ε hε ↦ by
  rcases hu ε hε with ⟨N, hN⟩
  refine ⟨N, fun m hm ↦ lt_of_le_of_lt ?_ (hN m hm)⟩
  rw [dHypModulus_of_nonneg (Finset.sum_nonneg fun _ _ ↦ dHypModulus_nonneg _)]
  exact dHypModulus_sum_le _ _

/-! ### 6. Intervals, partitions, product-type sets and functions, continuity, and paths -/

/-- Closed hyperbolic interval $[\alpha, \beta]_{\mathbb{D}}$. -/
@[expose, nolint defsWithUnderscore] def dIcc (α β : Hyperbolic) : Set Hyperbolic := Set.Icc α β
/-- Open hyperbolic interval $(\alpha, \beta)_{\mathbb{D}}$. -/
@[expose, nolint defsWithUnderscore] def dIoo (α β : Hyperbolic) : Set Hyperbolic := Set.Ioo α β
/-- Hyperbolic interval length $l_{\mathbb{D}}([\alpha, \beta]_{\mathbb{D}}) = \beta - \alpha$. -/
@[nolint defsWithUnderscore] def dIntervalLength (α β : Hyperbolic) : Hyperbolic := β - α

/-- Membership in `dIcc α β`. -/
@[simp] theorem mem_dIcc_iff (α β ζ : Hyperbolic) : ζ ∈ dIcc α β ↔ α ≤ ζ ∧ ζ ≤ β := Iff.rfl
/-- Membership in `dIoo α β`. -/
@[simp] theorem mem_dIoo_iff (α β ζ : Hyperbolic) : ζ ∈ dIoo α β ↔ α < ζ ∧ ζ < β := Iff.rfl
/-- First coordinate of `dIntervalLength α β`. -/
@[simp] theorem hypCoord₁_dIntervalLength (α β : Hyperbolic) :
    hypCoord₁ (dIntervalLength α β) = hypCoord₁ β - hypCoord₁ α := by simp [dIntervalLength]
/-- Second coordinate of `dIntervalLength α β`. -/
@[simp] theorem hypCoord₂_dIntervalLength (α β : Hyperbolic) :
    hypCoord₂ (dIntervalLength α β) = hypCoord₂ β - hypCoord₂ α := by simp [dIntervalLength]

/-- Degenerate closed $\mathbb{D}$-interval predicate. -/
@[nolint defsWithUnderscore] def IsDegenerateDInterval (α β : Hyperbolic) : Prop :=
  α ≤ β ∧ β - α ∈ dNonneg ∩ hypZeroDivisorsZero
/-- Nondegenerate closed $\mathbb{D}$-interval predicate $\beta - \alpha \in \mathbb{D}^+ \setminus
\mathbb{O}_0$. -/
def IsNondegenerateDInterval (α β : Hyperbolic) : Prop := β - α ∈ dStrongPos
/-- Coordinate characterization of nondegenerate closed $\mathbb{D}$-intervals. -/
@[simp] theorem isNondegenerateDInterval_iff (α β : Hyperbolic) :
    IsNondegenerateDInterval α β ↔ hypCoord₁ α < hypCoord₁ β ∧ hypCoord₂ α < hypCoord₂ β := by
  simp [IsNondegenerateDInterval, sub_pos]
/-- Every nondegenerate closed $\mathbb{D}$-interval satisfies $\alpha \preceq_{\mathbb{D}}
\beta$. -/
theorem IsNondegenerateDInterval.le {α β : Hyperbolic} (h : IsNondegenerateDInterval α β) :
    α ≤ β := by
  rw [isNondegenerateDInterval_iff] at h; exact (le_iff_hypCoord _ _).mpr ⟨h.1.le, h.2.le⟩

/-- Product-type subset $A_1 \mathbf{e}_1 + A_2 \mathbf{e}_2 \subseteq \mathbb{D}$. -/
@[expose, nolint defsWithUnderscore] def hypProductSet (A₁ A₂ : Set ℝ) : Set Hyperbolic :=
  {ζ | hypCoord₁ ζ ∈ A₁ ∧ hypCoord₂ ζ ∈ A₂}
/-- Membership in `hypProductSet A₁ A₂`. -/
@[simp] theorem mem_hypProductSet_iff (A₁ A₂ : Set ℝ) (ζ : Hyperbolic) :
    ζ ∈ hypProductSet A₁ A₂ ↔ hypCoord₁ ζ ∈ A₁ ∧ hypCoord₂ ζ ∈ A₂ := Iff.rfl
/-- Product-type subset predicate on $\mathbb{D}$. -/
@[expose, nolint defsWithUnderscore] def IsProductTypeHypSet (A : Set Hyperbolic) : Prop :=
  ∃ A₁ A₂ : Set ℝ, A = hypProductSet A₁ A₂
/-- Closed hyperbolic intervals are product sets of real closed intervals. -/
theorem dIcc_eq_hypProductSet (α β : Hyperbolic) :
    dIcc α β = hypProductSet (Set.Icc (hypCoord₁ α) (hypCoord₁ β))
      (Set.Icc (hypCoord₂ α) (hypCoord₂ β)) := by ext ζ; simp [and_left_comm, and_assoc]

/-- Product-type subset $E_1 \mathbf{e}_1 + E_2 \mathbf{e}_2 \subseteq \mathbb{BC}$. -/
@[expose, nolint defsWithUnderscore] def bcProductSet (E₁ E₂ : Set ℂ) : Set Bicomplex :=
  {w | bcCoord₁ w ∈ E₁ ∧ bcCoord₂ w ∈ E₂}
/-- Membership in `bcProductSet E₁ E₂`. -/
@[simp] theorem mem_bcProductSet_iff (E₁ E₂ : Set ℂ) (w : Bicomplex) :
    w ∈ bcProductSet E₁ E₂ ↔ bcCoord₁ w ∈ E₁ ∧ bcCoord₂ w ∈ E₂ := Iff.rfl
/-- Product-type subset predicate on $\mathbb{BC}$. -/
@[expose, nolint defsWithUnderscore] def IsProductTypeBCSet (E : Set Bicomplex) : Prop :=
  ∃ E₁ E₂ : Set ℂ, E = bcProductSet E₁ E₂

/-- A partition $P = \{\zeta_0, \zeta_1, \dots, \zeta_n\}$ of $[\alpha, \beta]_{\mathbb{D}}$ with
strongly positive steps $\zeta_k - \zeta_{k-1} \in \mathbb{D}^+ \setminus \mathbb{O}_0$. -/
structure DPartition (α β : Hyperbolic) where
  /-- Number of subintervals $n \ge 1$. -/
  n : ℕ
  /-- Positivity of the subinterval count. -/
  hn : 1 ≤ n
  /-- Ordered tuple of $n + 1$ partition points. -/
  pts : Fin (n + 1) → Hyperbolic
  /-- Initial endpoint $\zeta_0 = \alpha$. -/
  pts_zero : pts 0 = α
  /-- Terminal endpoint $\zeta_n = \beta$. -/
  pts_last : pts (Fin.last n) = β
  /-- Strongly positive increments $\zeta_k - \zeta_{k-1} \in \mathbb{D}^+ \setminus
  \mathbb{O}_0$. -/
  step_mem_dStrongPos : ∀ k : Fin n, pts k.succ - pts k.castSucc ∈ dStrongPos

namespace DPartition

variable {α β : Hyperbolic}

/-- Finite point set $\{\zeta_0, \dots, \zeta_n\} \subseteq \mathbb{D}$ of a partition. -/
@[expose] def support (P : DPartition α β) : Finset Hyperbolic := Finset.univ.image P.pts

/-- First coordinates of partition points are strictly increasing. -/
theorem strictMono_coord₁ (P : DPartition α β) : StrictMono (fun i ↦ hypCoord₁ (P.pts i)) :=
  Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
    have hk := (mem_dStrongPos_iff _).mp (P.step_mem_dStrongPos k)
    linarith [hypCoord₁_sub (P.pts k.succ) (P.pts k.castSucc), hk.1]

/-- Second coordinates of partition points are strictly increasing. -/
theorem strictMono_coord₂ (P : DPartition α β) : StrictMono (fun i ↦ hypCoord₂ (P.pts i)) :=
  Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
    have hk := (mem_dStrongPos_iff _).mp (P.step_mem_dStrongPos k)
    linarith [hypCoord₂_sub (P.pts k.succ) (P.pts k.castSucc), hk.2]

/-- Partition points lie inside $[\alpha, \beta]_{\mathbb{D}}$. -/
theorem pts_mem_dIcc (P : DPartition α β) (i : Fin (P.n + 1)) : P.pts i ∈ dIcc α β := by
  have h₀ : P.pts 0 ≤ P.pts i := (le_iff_hypCoord _ _).mpr
    ⟨P.strictMono_coord₁.monotone (Fin.zero_le i), P.strictMono_coord₂.monotone (Fin.zero_le i)⟩
  have h₁ : P.pts i ≤ P.pts (Fin.last P.n) := (le_iff_hypCoord _ _).mpr
    ⟨P.strictMono_coord₁.monotone (Fin.le_last i), P.strictMono_coord₂.monotone (Fin.le_last i)⟩
  rw [P.pts_zero] at h₀; rw [P.pts_last] at h₁; exact ⟨h₀, h₁⟩

/-- Existence of a partition implies $[\alpha, \beta]_{\mathbb{D}}$ is nondegenerate. -/
theorem isNondegenerateDInterval (P : DPartition α β) : IsNondegenerateDInterval α β := by
  have hlt : (0 : Fin (P.n + 1)) < Fin.last P.n := Fin.lt_def.mpr P.hn
  have h₁ : hypCoord₁ (P.pts 0) < hypCoord₁ (P.pts (Fin.last P.n)) := P.strictMono_coord₁ hlt
  have h₂ : hypCoord₂ (P.pts 0) < hypCoord₂ (P.pts (Fin.last P.n)) := P.strictMono_coord₂ hlt
  rw [P.pts_zero, P.pts_last] at h₁ h₂
  exact (isNondegenerateDInterval_iff _ _).mpr ⟨h₁, h₂⟩

/-- The two-point partition $\{\alpha, \beta\}$ of a nondegenerate closed $\mathbb{D}$-interval. -/
@[nolint defsWithUnderscore] def twoPoint (h : IsNondegenerateDInterval α β) : DPartition α β where
  n := 1
  hn := by omega
  pts := ![α, β]
  pts_zero := by rfl
  pts_last := by rfl
  step_mem_dStrongPos := by intro k; fin_cases k; exact h

/-- Injectivity of `P.pts`. -/
theorem pts_injective (P : DPartition α β) : Function.Injective P.pts :=
  fun _ _ h ↦ P.strictMono_coord₁.injective (congrArg hypCoord₁ h)

private lemma fin_strictMono_eq_id {m : ℕ} {σ : Fin m → Fin m} (hσ : StrictMono σ) :
    ∀ i : Fin m, σ i = i := by
  have hle : ∀ k : ℕ, (hk : k < m) → k ≤ (σ ⟨k, hk⟩).val := by
    intro k; induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk; have hk' := Nat.lt_of_succ_lt hk
      have hlt : (σ ⟨k, hk'⟩).val < (σ ⟨k + 1, hk⟩).val := hσ (by simp [Fin.lt_def])
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hk') hlt)
  have hge : ∀ d : ℕ, (hd : d < m) → (σ ⟨m - 1 - d, by omega⟩).val ≤ m - 1 - d := by
    intro d; induction d with
    | zero => intro hd; have := (σ ⟨m - 1 - 0, by omega⟩).isLt; omega
    | succ d ih =>
      intro hd; have hd' := Nat.lt_of_succ_lt hd
      have hlt : (σ ⟨m - 1 - (d + 1), by omega⟩).val < (σ ⟨m - 1 - d, by omega⟩).val :=
        hσ (by simp [Fin.lt_def]; omega)
      have := ih hd'; omega
  intro i; apply Fin.ext
  have h₁ := hle i.val i.isLt
  have h₂ := hge (m - 1 - i.val) (by omega)
  have heq : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := by ext; simp; omega
  rw [Fin.eta] at h₁
  rw [heq] at h₂
  have hi := i.isLt
  omega

/-- Two partitions of $[\alpha, \beta]_{\mathbb{D}}$ with the same support point set are equal. -/
theorem ext_support {P Q : DPartition α β} (h : P.support = Q.support) : P = Q := by
  have hcard : P.support.card = Q.support.card := congrArg Finset.card h
  rw [support, Finset.card_image_of_injective _ P.pts_injective, Finset.card_fin,
    support, Finset.card_image_of_injective _ Q.pts_injective, Finset.card_fin] at hcard
  have hn_eq : P.n = Q.n := by omega
  have hPmono : StrictMono (fun i ↦ hypCoord₁ (P.pts i)) := P.strictMono_coord₁
  have hQmono : StrictMono (fun i ↦ hypCoord₁ (Q.pts i)) := Q.strictMono_coord₁
  cases P with
  | mk nP hnP ptsP zP lP sP =>
    cases Q with
    | mk nQ hnQ ptsQ zQ lQ sQ =>
      dsimp [support] at hn_eq h hPmono hQmono
      subst hn_eq; congr
      have hex : ∀ i : Fin (nP + 1), ∃ j : Fin (nP + 1), ptsP i = ptsQ j := fun i ↦ by
        rcases Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem ptsP (Finset.mem_univ i)) with
          ⟨j, _, hj⟩
        exact ⟨j, hj.symm⟩
      choose σ hσ using hex
      have hσ_mono : StrictMono σ := fun i₁ i₂ hi ↦ by
        by_contra hnot
        have hcoord := hQmono.monotone (le_of_not_gt hnot)
        rw [← hσ i₁, ← hσ i₂] at hcoord
        exact not_lt_of_ge hcoord (hPmono hi)
      funext i; rw [hσ i, fin_strictMono_eq_id hσ_mono i]

end DPartition

/-- The hyperbolic mesh $\|P\|_{\mathbb{D}}$ of a partition $P$. -/
@[nolint defsWithUnderscore] def dMesh {α β : Hyperbolic} (P : DPartition α β) : Hyperbolic :=
  dSup (Set.range fun k : Fin P.n ↦ dIntervalLength (P.pts k.castSucc) (P.pts k.succ))
/-- First coordinate of `dMesh P`. -/
theorem hypCoord₁_dMesh {α β : Hyperbolic} (P : DPartition α β) :
    hypCoord₁ (dMesh P) =
      ⨆ k : Fin P.n, (hypCoord₁ (P.pts k.succ) - hypCoord₁ (P.pts k.castSucc)) := by
  rw [dMesh, hypCoord₁_dSup, hypSetProj₁_eq_image, ← Set.range_comp]; simp [iSup, Function.comp_def]
/-- Second coordinate of `dMesh P`. -/
theorem hypCoord₂_dMesh {α β : Hyperbolic} (P : DPartition α β) :
    hypCoord₂ (dMesh P) =
      ⨆ k : Fin P.n, (hypCoord₂ (P.pts k.succ) - hypCoord₂ (P.pts k.castSucc)) := by
  rw [dMesh, hypCoord₂_dSup, hypSetProj₂_eq_image, ← Set.range_comp]; simp [iSup, Function.comp_def]
/-- Every subinterval length of $P$ is bounded above by `dMesh P`. -/
theorem dIntervalLength_le_dMesh {α β : Hyperbolic} (P : DPartition α β) (k : Fin P.n) :
    dIntervalLength (P.pts k.castSucc) (P.pts k.succ) ≤ dMesh P :=
  le_dSup (hypSetProj₁_eq_image _ ▸ ((Set.finite_range _).image _).bddAbove)
    (hypSetProj₂_eq_image _ ▸ ((Set.finite_range _).image _).bddAbove) ⟨k, rfl⟩

/-- Product-type function $\Gamma(\tau) = \gamma_1(\tau_1)\mathbf{e}_1 +
\gamma_2(\tau_2)\mathbf{e}_2$ from $\mathbb{D}$ to $\mathbb{BC}$. -/
@[expose, nolint defsWithUnderscore] def mkProductHypFun (γ₁ γ₂ : ℝ → ℂ)
    (τ : Hyperbolic) : Bicomplex :=
  γ₁ (hypCoord₁ τ) • bcE₁ + γ₂ (hypCoord₂ τ) • bcE₂
/-- First coordinate of `mkProductHypFun γ₁ γ₂ τ`. -/
@[simp] theorem bcCoord₁_mkProductHypFun (γ₁ γ₂ : ℝ → ℂ) (τ : Hyperbolic) :
    bcCoord₁ (mkProductHypFun γ₁ γ₂ τ) = γ₁ (hypCoord₁ τ) := by simp [mkProductHypFun]
/-- Second coordinate of `mkProductHypFun γ₁ γ₂ τ`. -/
@[simp] theorem bcCoord₂_mkProductHypFun (γ₁ γ₂ : ℝ → ℂ) (τ : Hyperbolic) :
    bcCoord₂ (mkProductHypFun γ₁ γ₂ τ) = γ₂ (hypCoord₂ τ) := by simp [mkProductHypFun]

/-- Product-type function $f(w) = f_1(w_1)\mathbf{e}_1 + f_2(w_2)\mathbf{e}_2$ on $\mathbb{BC}$. -/
@[expose, nolint defsWithUnderscore] def mkProductBCFun (f₁ f₂ : ℂ → ℂ)
    (w : Bicomplex) : Bicomplex :=
  f₁ (bcCoord₁ w) • bcE₁ + f₂ (bcCoord₂ w) • bcE₂
/-- First coordinate of `mkProductBCFun f₁ f₂ w`. -/
@[simp] theorem bcCoord₁_mkProductBCFun (f₁ f₂ : ℂ → ℂ) (w : Bicomplex) :
    bcCoord₁ (mkProductBCFun f₁ f₂ w) = f₁ (bcCoord₁ w) := by simp [mkProductBCFun]
/-- Second coordinate of `mkProductBCFun f₁ f₂ w`. -/
@[simp] theorem bcCoord₂_mkProductBCFun (f₁ f₂ : ℂ → ℂ) (w : Bicomplex) :
    bcCoord₂ (mkProductBCFun f₁ f₂ w) = f₂ (bcCoord₂ w) := by simp [mkProductBCFun]

/-- Product-type function predicate for $\Gamma : \mathbb{D} \to \mathbb{BC}$ on $A$. -/
@[expose] def IsProductTypeHypFunOn (Γ : Hyperbolic → Bicomplex) (A : Set Hyperbolic) : Prop :=
  ∃ γ₁ γ₂ : ℝ → ℂ, Set.EqOn Γ (mkProductHypFun γ₁ γ₂) A
/-- Product-type function predicate for $f : \mathbb{BC} \to \mathbb{BC}$ on $E$. -/
@[expose] def IsProductTypeBCFunOn (f : Bicomplex → Bicomplex) (E : Set Bicomplex) : Prop :=
  ∃ f₁ f₂ : ℂ → ℂ, Set.EqOn f (mkProductBCFun f₁ f₂) E

private lemma dist_hypIdempEquiv_lt {η τ : Hyperbolic} {s : ℝ} (hs : 0 < s)
    (hlt : dHypModulus (η - τ) < (s / 2) • dE₁ + (s / 2) • dE₂) :
    dist (hypIdempEquiv η) (hypIdempEquiv τ) < s := by
  have hc := coord_abs_lt_of_dHypModulus_lt hs hlt
  simpa [Prod.dist_eq, max_lt_iff, Real.dist_eq] using hc

private lemma dist_bcIdempEquiv_lt {w z : Bicomplex} {s : ℝ} (hs : 0 < s)
    (hlt : dDist w z < (s / 2) • dE₁ + (s / 2) • dE₂) :
    dist (bcIdempEquiv w) (bcIdempEquiv z) < s := by
  have hle := (le_iff_hypCoord _ _).mp hlt.le
  have h₁ := hle.1; have h₂ := hle.2
  rw [hypCoord₁_dDist, hypCoord₁_smul_dE₁_add_smul_dE₂] at h₁
  rw [hypCoord₂_dDist, hypCoord₂_smul_dE₁_add_smul_dE₂] at h₂
  rw [Prod.dist_eq, max_lt_iff, fst_bcIdempEquiv, fst_bcIdempEquiv, snd_bcIdempEquiv,
    snd_bcIdempEquiv]
  exact ⟨by linarith, by linarith⟩

private lemma dHypModulus_lt_of_dist_lt {η τ δ : Hyperbolic}
    (h : dist (hypIdempEquiv η) (hypIdempEquiv τ) < min (hypCoord₁ δ) (hypCoord₂ δ)) :
    dHypModulus (η - τ) < δ := by
  rw [Prod.dist_eq, max_lt_iff] at h
  exact lt_of_coord_lt
    (by simpa [Real.dist_eq] using lt_of_lt_of_le h.1 (min_le_left _ _))
    (by simpa [Real.dist_eq] using lt_of_lt_of_le h.2 (min_le_right _ _))

private lemma dDist_lt_of_dist_lt {w z : Bicomplex} {δ : Hyperbolic}
    (h : dist (bcIdempEquiv w) (bcIdempEquiv z) < min (hypCoord₁ δ) (hypCoord₂ δ)) :
    dDist w z < δ := by
  rw [Prod.dist_eq, max_lt_iff] at h
  exact lt_of_coord_lt
    (by simpa using lt_of_lt_of_le h.1 (min_le_left _ _))
    (by simpa using lt_of_lt_of_le h.2 (min_le_right _ _))

/-- $\mathbb{D}$-continuity of $\Gamma : \mathbb{D} \to \mathbb{BC}$ on $A \subseteq \mathbb{D}$. -/
def IsDContinuousHypOn (Γ : Hyperbolic → Bicomplex) (A : Set Hyperbolic) : Prop :=
  ∀ τ ∈ A, ∀ ε ∈ dStrongPos, ∃ δ ∈ dStrongPos,
    ∀ η ∈ A, dHypModulus (η - τ) < δ → dModulus (Γ η - Γ τ) < ε

/-- Equivalence between `IsDContinuousHypOn` and `ContinuousOn`. -/
@[simp] theorem isDContinuousHypOn_iff_continuousOn (Γ : Hyperbolic → Bicomplex)
    (A : Set Hyperbolic) : IsDContinuousHypOn Γ A ↔ ContinuousOn Γ A := by
  have hhomeo : ContinuousOn Γ A ↔
      ContinuousOn (fun p : ℝ × ℝ ↦ bcIdempEquiv (Γ (hypIdempEquiv.symm p)))
        (hypIdempEquiv '' A) :=
    ⟨fun hΓ ↦ continuous_bcIdempEquiv.comp_continuousOn
      (hΓ.comp continuous_hypIdempEquiv_symm.continuousOn fun _ ⟨τ, hτ, hp⟩ ↦ by
        subst hp; simpa using hτ),
     fun hΦ ↦ (continuous_bcIdempEquiv_symm.comp_continuousOn
      (hΦ.comp continuous_hypIdempEquiv.continuousOn (Set.mapsTo_image _ _))).congr
      fun _ _ ↦ by simp⟩
  rw [hhomeo, Metric.continuousOn_iff]
  constructor
  · intro h p hp r hr; rcases hp with ⟨τ, hτ, rfl⟩
    rcases h τ hτ _ (smul_dE₁_add_smul_dE₂_mem_dStrongPos (half_pos hr) (half_pos hr)) with
      ⟨δ, hδ, hδp⟩
    rw [mem_dStrongPos_iff] at hδ
    refine ⟨min (hypCoord₁ δ) (hypCoord₂ δ), lt_min hδ.1 hδ.2, fun q hq hdist ↦ ?_⟩
    rcases hq with ⟨η, hη, rfl⟩
    simpa [dDist, AlgEquiv.symm_apply_apply] using
      dist_bcIdempEquiv_lt hr (hδp η hη (dHypModulus_lt_of_dist_lt hdist))
  · intro h τ hτ ε hε; rw [mem_dStrongPos_iff] at hε
    rcases h (hypIdempEquiv τ) ⟨τ, hτ, rfl⟩ _ (lt_min hε.1 hε.2) with ⟨s, hs, hsp⟩
    refine ⟨(s / 2) • dE₁ + (s / 2) • dE₂,
      smul_dE₁_add_smul_dE₂_mem_dStrongPos (half_pos hs) (half_pos hs), fun η hη hlt ↦ ?_⟩
    have hout := hsp (hypIdempEquiv η) ⟨η, hη, rfl⟩ (dist_hypIdempEquiv_lt hs hlt)
    simp only [AlgEquiv.symm_apply_apply] at hout
    exact dDist_lt_of_dist_lt hout

/-- Componentwise characterization of `IsDContinuousHypOn` on nonempty product sets. -/
theorem isDContinuousHypOn_mkProductHypFun_iff {γ₁ γ₂ : ℝ → ℂ} {A₁ A₂ : Set ℝ}
    (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) :
    IsDContinuousHypOn (mkProductHypFun γ₁ γ₂) (hypProductSet A₁ A₂) ↔
      ContinuousOn γ₁ A₁ ∧ ContinuousOn γ₂ A₂ := by
  rw [isDContinuousHypOn_iff_continuousOn]
  constructor
  · intro hcont; rcases h₁ with ⟨x₀, hx₀⟩; rcases h₂ with ⟨y₀, hy₀⟩
    refine ⟨?_, ?_⟩
    · let ι₁ : ℝ → Hyperbolic := fun x ↦ hypIdempEquiv.symm (x, y₀)
      have hι₁ : ContinuousOn ι₁ A₁ :=
        (continuous_hypIdempEquiv_symm.comp (Continuous.prodMk_left y₀)).continuousOn
      exact (continuous_bcCoord₁.comp_continuousOn
        (hcont.comp hι₁ fun x hx ↦ by simp [ι₁, hx, hy₀])).congr
        fun x _ ↦ by simp [ι₁, Function.comp_def]
    · let ι₂ : ℝ → Hyperbolic := fun y ↦ hypIdempEquiv.symm (x₀, y)
      have hι₂ : ContinuousOn ι₂ A₂ :=
        (continuous_hypIdempEquiv_symm.comp (Continuous.prodMk_right x₀)).continuousOn
      exact (continuous_bcCoord₂.comp_continuousOn
        (hcont.comp hι₂ fun y hy ↦ by simp [ι₂, hx₀, hy])).congr
        fun y _ ↦ by simp [ι₂, Function.comp_def]
  · rintro ⟨hc₁, hc₂⟩
    have hprod : ContinuousOn (fun τ : Hyperbolic ↦ (γ₁ (hypCoord₁ τ), γ₂ (hypCoord₂ τ)))
        (hypProductSet A₁ A₂) :=
      (hc₁.comp continuous_hypCoord₁.continuousOn
        fun _ (hτ : _ ∈ hypProductSet A₁ A₂) ↦ hτ.1).prodMk
      (hc₂.comp continuous_hypCoord₂.continuousOn
        fun _ (hτ : _ ∈ hypProductSet A₁ A₂) ↦ hτ.2)
    exact (continuous_bcIdempEquiv_symm.comp_continuousOn hprod).congr fun _ _ ↦ rfl

/-- $\mathbb{D}$-continuity of $f : \mathbb{BC} \to \mathbb{BC}$ on $E \subseteq \mathbb{BC}$. -/
def IsDContinuousBCOn (f : Bicomplex → Bicomplex) (E : Set Bicomplex) : Prop :=
  ∀ z ∈ E, ∀ ε ∈ dStrongPos, ∃ δ ∈ dStrongPos,
    ∀ w ∈ E, dDist w z < δ → dDist (f w) (f z) < ε

/-- Equivalence between `IsDContinuousBCOn` and `ContinuousOn` on $\mathbb{BC}$. -/
@[simp] theorem isDContinuousBCOn_iff_continuousOn (f : Bicomplex → Bicomplex) (E : Set Bicomplex) :
    IsDContinuousBCOn f E ↔ ContinuousOn f E := by
  have hhomeo : ContinuousOn f E ↔
      ContinuousOn (fun p : ℂ × ℂ ↦ bcIdempEquiv (f (bcIdempEquiv.symm p)))
        (bcIdempEquiv '' E) :=
    ⟨fun hf ↦ continuous_bcIdempEquiv.comp_continuousOn
      (hf.comp continuous_bcIdempEquiv_symm.continuousOn fun _ ⟨z, hz, hp⟩ ↦ by
        subst hp; simpa using hz),
     fun hΦ ↦ (continuous_bcIdempEquiv_symm.comp_continuousOn
      (hΦ.comp continuous_bcIdempEquiv.continuousOn (Set.mapsTo_image _ _))).congr
      fun _ _ ↦ by simp⟩
  rw [hhomeo, Metric.continuousOn_iff]
  constructor
  · intro h p hp r hr; rcases hp with ⟨z, hz, rfl⟩
    rcases h z hz _ (smul_dE₁_add_smul_dE₂_mem_dStrongPos (half_pos hr) (half_pos hr)) with
      ⟨δ, hδ, hδp⟩
    rw [mem_dStrongPos_iff] at hδ
    refine ⟨min (hypCoord₁ δ) (hypCoord₂ δ), lt_min hδ.1 hδ.2, fun q hq hdist ↦ ?_⟩
    rcases hq with ⟨w, hw, rfl⟩
    simpa [AlgEquiv.symm_apply_apply] using
      dist_bcIdempEquiv_lt hr (hδp w hw (dDist_lt_of_dist_lt hdist))
  · intro h z hz ε hε; rw [mem_dStrongPos_iff] at hε
    rcases h (bcIdempEquiv z) ⟨z, hz, rfl⟩ _ (lt_min hε.1 hε.2) with ⟨s, hs, hsp⟩
    refine ⟨(s / 2) • dE₁ + (s / 2) • dE₂,
      smul_dE₁_add_smul_dE₂_mem_dStrongPos (half_pos hs) (half_pos hs), fun w hw hlt ↦ ?_⟩
    have hout := hsp (bcIdempEquiv w) ⟨w, hw, rfl⟩ (dist_bcIdempEquiv_lt hs hlt)
    simp only [AlgEquiv.symm_apply_apply] at hout
    exact dDist_lt_of_dist_lt hout

/-- Openness predicate in the hyperbolic-valued metric space $(\mathbb{BC}, d_{\mathbb{D}})$. -/
@[expose, nolint defsWithUnderscore] def IsDOpen (G : Set Bicomplex) : Prop :=
  ∀ z ∈ G, ∃ r ∈ dStrongPos, ∀ w : Bicomplex, dDist w z < r → w ∈ G

/-- Equivalence between `IsDOpen` and `IsOpen` on $\mathbb{BC}$. -/
@[simp] theorem isDOpen_iff_isOpen (G : Set Bicomplex) : IsDOpen G ↔ IsOpen G := by
  have hhomeo : IsOpen G ↔ IsOpen (bcIdempEquiv '' G) :=
    ⟨fun hG ↦ homeomorph_bcIdempEquiv.isOpenMap G hG, fun h ↦ by
      simpa [Set.preimage_image_eq _ bcIdempEquiv.injective] using
        h.preimage continuous_bcIdempEquiv⟩
  rw [hhomeo, Metric.isOpen_iff]
  constructor
  · intro h p hp; rcases hp with ⟨z, hz, rfl⟩
    rcases h z hz with ⟨r, hr, hrp⟩; rw [mem_dStrongPos_iff] at hr
    refine ⟨min (hypCoord₁ r) (hypCoord₂ r), lt_min hr.1 hr.2, fun q hq ↦
      ⟨bcIdempEquiv.symm q, hrp _ (dDist_lt_of_dist_lt ?_), bcIdempEquiv.apply_symm_apply q⟩⟩
    simpa [Metric.mem_ball, bcIdempEquiv.apply_symm_apply] using hq
  · intro h z hz
    rcases h (bcIdempEquiv z) ⟨z, hz, rfl⟩ with ⟨s, hs, hsp⟩
    refine ⟨(s / 2) • dE₁ + (s / 2) • dE₂,
      smul_dE₁_add_smul_dE₂_mem_dStrongPos (half_pos hs) (half_pos hs), fun w hlt ↦ ?_⟩
    rcases hsp (Metric.mem_ball.mpr (dist_bcIdempEquiv_lt hs hlt)) with ⟨u, hu, heq⟩
    rwa [← bcIdempEquiv.injective heq]

/-- For nonempty $G_1, G_2 \subseteq \mathbb{C}$, $G_1 \mathbf{e}_1 + G_2 \mathbf{e}_2$ is open in
$(\mathbb{BC}, d_{\mathbb{D}})$ if and only if $G_1$ and $G_2$ are open in $\mathbb{C}$. -/
theorem isDOpen_bcProductSet_iff {G₁ G₂ : Set ℂ} (h₁ : G₁.Nonempty) (h₂ : G₂.Nonempty) :
    IsDOpen (bcProductSet G₁ G₂) ↔ IsOpen G₁ ∧ IsOpen G₂ := by
  rw [isDOpen_iff_isOpen]
  have himg : (homeomorph_bcIdempEquiv : Bicomplex → ℂ × ℂ) '' bcProductSet G₁ G₂ = G₁ ×ˢ G₂ := by
    ext ⟨z₁, z₂⟩
    exact ⟨fun ⟨w, hw, heq⟩ ↦ ⟨congrArg Prod.fst heq ▸ hw.1, congrArg Prod.snd heq ▸ hw.2⟩,
      fun ⟨hz₁, hz₂⟩ ↦ ⟨bcIdempEquiv.symm (z₁, z₂), by simp [hz₁, hz₂],
        bcIdempEquiv.apply_symm_apply _⟩⟩
  have hhomeo : IsOpen (bcProductSet G₁ G₂) ↔ IsOpen (G₁ ×ˢ G₂) :=
    ⟨fun h ↦ himg ▸ homeomorph_bcIdempEquiv.isOpenMap _ h,
      fun h ↦ h.preimage continuous_bcIdempEquiv⟩
  rw [hhomeo, isOpen_prod_iff']; simp [h₁.ne_empty, h₂.ne_empty]

/-- Counterexample showing that a $\mathbb{D}$-continuous map on $[0, 1]_{\mathbb{D}}$ need not be
of product type. -/
theorem continuous_non_productType_counterexample :
    IsDContinuousHypOn
        (fun τ : Hyperbolic ↦ (hypCoord₂ τ : ℂ) • bcE₁ + (hypCoord₁ τ : ℂ) • bcE₂) (dIcc 0 1) ∧
      ¬ IsProductTypeHypFunOn
        (fun τ : Hyperbolic ↦ (hypCoord₂ τ : ℂ) • bcE₁ + (hypCoord₁ τ : ℂ) • bcE₂) (dIcc 0 1) := by
  refine ⟨(isDContinuousHypOn_iff_continuousOn _ _).mpr ?_, fun ⟨γ₁, γ₂, heq⟩ ↦ ?_⟩
  · exact (continuous_bcIdempEquiv_symm.comp
      ((Complex.continuous_ofReal.comp continuous_hypCoord₂).prodMk
        (Complex.continuous_ofReal.comp continuous_hypCoord₁))).continuousOn
  · have h0 := congrArg bcCoord₁ (heq (by simp : (0 : Hyperbolic) ∈ dIcc 0 1))
    have hdE₂ := congrArg bcCoord₁ (heq (by simp : dE₂ ∈ dIcc 0 1))
    simp only [bcCoord₁_smul_bcE₁_add_smul_bcE₂, bcCoord₁_mkProductHypFun, hypCoord₁_zero,
      hypCoord₂_zero, hypCoord₁_dE₂, hypCoord₂_dE₂, Complex.ofReal_zero,
      Complex.ofReal_one] at h0 hdE₂
    exact zero_ne_one (h0.trans hdE₂.symm)

/-- A hyperbolic path ($\mathbb{D}$-path) on $[\alpha, \beta]_{\mathbb{D}}$ is a product-type
$\mathbb{D}$-continuous map $\Gamma : [\alpha, \beta]_{\mathbb{D}} \to \mathbb{BC}$. -/
@[expose] def IsDPath (Γ : Hyperbolic → Bicomplex) (α β : Hyperbolic) : Prop :=
  IsProductTypeHypFunOn Γ (dIcc α β) ∧ IsDContinuousHypOn Γ (dIcc α β)
/-- Every $\mathbb{D}$-path on $[\alpha, \beta]_{\mathbb{D}}$ is a product-type function. -/
theorem IsDPath.isProductTypeHypFunOn {Γ : Hyperbolic → Bicomplex} {α β : Hyperbolic}
    (h : IsDPath Γ α β) : IsProductTypeHypFunOn Γ (dIcc α β) := h.1
/-- Every $\mathbb{D}$-path on $[\alpha, \beta]_{\mathbb{D}}$ is $\mathbb{D}$-continuous. -/
theorem IsDPath.isDContinuousHypOn {Γ : Hyperbolic → Bicomplex} {α β : Hyperbolic}
    (h : IsDPath Γ α β) : IsDContinuousHypOn Γ (dIcc α β) := h.2

/-- Componentwise path characterization for $\alpha \preceq_{\mathbb{D}} \beta$. -/
theorem isDPath_iff_exists_continuousOn {Γ : Hyperbolic → Bicomplex} {α β : Hyperbolic}
    (hαβ : α ≤ β) :
    IsDPath Γ α β ↔
      ∃ γ₁ γ₂ : ℝ → ℂ,
        ContinuousOn γ₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) ∧
          ContinuousOn γ₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β)) ∧
            Set.EqOn Γ (mkProductHypFun γ₁ γ₂) (dIcc α β) := by
  have hle := (le_iff_hypCoord _ _).mp hαβ
  have hne₁ := Set.nonempty_Icc.mpr hle.1; have hne₂ := Set.nonempty_Icc.mpr hle.2
  constructor
  · rintro ⟨⟨γ₁, γ₂, heq⟩, hcont⟩; rw [isDContinuousHypOn_iff_continuousOn] at hcont
    have hcont' : IsDContinuousHypOn (mkProductHypFun γ₁ γ₂) (dIcc α β) :=
      (isDContinuousHypOn_iff_continuousOn _ _).mpr (hcont.congr fun _ hτ ↦ (heq hτ).symm)
    rw [dIcc_eq_hypProductSet, isDContinuousHypOn_mkProductHypFun_iff hne₁ hne₂] at hcont'
    exact ⟨γ₁, γ₂, hcont'.1, hcont'.2, heq⟩
  · rintro ⟨γ₁, γ₂, hc₁, hc₂, heq⟩
    have hcont' : IsDContinuousHypOn (mkProductHypFun γ₁ γ₂) (dIcc α β) := by
      rw [dIcc_eq_hypProductSet, isDContinuousHypOn_mkProductHypFun_iff hne₁ hne₂]; exact ⟨hc₁, hc₂⟩
    exact ⟨⟨γ₁, γ₂, heq⟩, (isDContinuousHypOn_iff_continuousOn _ _).mpr
      (((isDContinuousHypOn_iff_continuousOn _ _).mp hcont').congr heq)⟩

attribute [nolint defsWithUnderscore] complexToBicomplexI₁ complexToBicomplexI₂ complexPlaneI₁
  complexPlaneI₂ complexPlaneI₁Equiv complexPlaneI₂Equiv hypZeroDivisorsZero dHypModulus dModulus
  instPartialOrderHyperbolic IsDBounded hypSetProj₁ hypSetProj₂ instTopologicalSpaceHyperbolic
  instTopologicalSpaceBicomplex IsDLiteralConvergentTo DPartition.n DPartition.pts
  DPartition.support IsProductTypeHypFunOn IsProductTypeBCFunOn IsDContinuousHypOn
  IsDContinuousBCOn IsDPath hyperbolicSubalgebra IsNondegenerateDInterval

end Papers.arxiv_2207_08354

end
