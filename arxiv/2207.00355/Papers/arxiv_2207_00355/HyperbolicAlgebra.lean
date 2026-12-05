module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayed Kossentini,
   "Radix form in Hyperbolic and Dual numbers", arXiv:2207.00355 (v1),
   https://arxiv.org/abs/2207.00355. Original paper copyright (c) 2022
   Sayed Kossentini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import PaperLib.Algebra.VectorLattice.FAlgebra
public import PaperLib.Analysis.Normed.BanachLattice.LatticeAlgebra
public import PaperLib.Analysis.Complex.SplitComplex.Basic

/-!
# Hyperbolic Numbers: Spectral Coordinates, Archimedean $f$-Algebra, and Banach Lattice Norm

This module formalizes the algebraic, order-theoretic, metric, and topological foundations of the
hyperbolic numbers $\mathbb{D} = \mathrm{SplitComplex}\,\mathbb{R}$ from Section 2 and Subsection
2.1 (together with the Euclidean plane homeomorphism used in Section 5) of Sayed Kossentini,
*Radix form in Hyperbolic and Dual numbers* (`arXiv:2207.00355v1`), proved under standard Lean
axioms.

On `SplitComplex ℝ` itself, we retain the canonical two-dimensional Euclidean Hilbert-space norm
and topology from `PaperLib.Analysis.SplitComplex.Basic` without any metric or topological
diamond, equipping `SplitComplex ℝ` only with `scoped instance`s for the hyperbolic cone lattice,
Archimedean lattice-ordered group, vector lattice algebra, and $f$-algebra structures. The
Banach-lattice supremum norm $\|z\|_{\mathbb{D}} = \max\{|\pi_1(z)|, |\pi_2(z)|\}$ is defined as
`hyperbolicNorm` and bundled on the dedicated type synonym `RieszSplitComplex` (symmetric with
`Dual.RieszDualNumber`), together with uniform and topological equivalences proving that
`hyperbolicNorm` induces the exact same Euclidean topology on `SplitComplex ℝ`.

## Main declarations

- `Papers.arxiv_2207_00355.Hyperbolic.pi1RingHom`,
  `Papers.arxiv_2207_00355.Hyperbolic.pi2RingHom`,
  `Papers.arxiv_2207_00355.Hyperbolic.reImHomeomorph`: spectral coordinate ring homomorphisms
  $\pi_1(x + \mathbf{j}y) = x + y$ and $\pi_2(x + \mathbf{j}y) = x - y$, idempotent basis and
  unit/inverse formulas, and Euclidean coordinate homeomorphism `SplitComplex ℝ ≃ₜ ℝ × ℝ` from
  `SplitComplex.equivRealProdCLM.toHomeomorph`.
- `Papers.arxiv_2207_00355.Hyperbolic.instLatticeReal`,
  `Papers.arxiv_2207_00355.Hyperbolic.instIsOrderedAddMonoidReal`,
  `Papers.arxiv_2207_00355.Hyperbolic.instPosSMulMonoReal`,
  `Papers.arxiv_2207_00355.Hyperbolic.instZeroLEOneClassReal`,
  `Papers.arxiv_2207_00355.Hyperbolic.instIsArchimedeanLatticeGroupReal`,
  `Papers.arxiv_2207_00355.Hyperbolic.instIsVectorLatticeAlgebraReal`,
  `Papers.arxiv_2207_00355.Hyperbolic.instIsFAlgebraReal`: scoped Archimedean Riesz-algebra and
  $f$-algebra instances on `SplitComplex ℝ`.
- `Papers.arxiv_2207_00355.Hyperbolic.hyperbolicNorm`,
  `Papers.arxiv_2207_00355.Hyperbolic.algebraMap_hyperbolicNorm_eq_abs_sup_star_abs`,
  `Papers.arxiv_2207_00355.Hyperbolic.isLeast_hyperbolicNorm_of_abs_le`,
  `Papers.arxiv_2207_00355.Hyperbolic.hyperbolicNorm_ringInverse_le_half_of_le_neg_two`,
  `Papers.arxiv_2207_00355.Hyperbolic.hyperbolicNorm_ringInverse_lt_one_of_le_neg_two`:
  Banach-lattice norm $\|z\|_{\mathbb{D}} = \max\{|x + y|, |x - y|\}$, order-theoretic identities
  $\|z\|_{\mathbb{D}} = |z| \vee \overline{|z|}$ and
  $\|z\|_{\mathbb{D}} = \min\{\alpha \ge 0 : |z| \le \alpha\}$, and contraction bounds
  $(q \le -2) \Rightarrow \|q^{-1}\|_{\mathbb{D}} \le 1/2 < 1$.
- `Papers.arxiv_2207_00355.Hyperbolic.RieszSplitComplex`,
  `Papers.arxiv_2207_00355.Hyperbolic.RieszSplitComplex.ofSplitComplex`,
  `Papers.arxiv_2207_00355.Hyperbolic.RieszSplitComplex.instIsAMSpaceWithUnit`,
  `Papers.arxiv_2207_00355.Hyperbolic.RieszSplitComplex.toNullCoordsIsometryEquiv`,
  `Papers.arxiv_2207_00355.Hyperbolic.RieszSplitComplex.ofSplitComplexUniformEquiv`,
  `Papers.arxiv_2207_00355.Hyperbolic.RieszSplitComplex.ofSplitComplexHomeomorph`: complete
  solid Banach lattice $f$-algebra and AM-space with unit
  $(\mathbb{D}, P^1_{-1}, \|\cdot\|_{\mathbb{D}})$ and its uniform/topological identification with
  Euclidean `SplitComplex ℝ`.

## Source correspondence

Source: `main.tex` (`arXiv:2207.00355v1`), Section 2 & Subsection
2.1 (lines 98–133) and Section 5 Euclidean plane topology (line 376):

-  (eq. 2.1): `ePlus_sq`, `eMinus_sq`, `ePlus_add_eMinus`, `ePlus_sub_eMinus`,
  `idempotent_basis_identities`.
-  (eq. 2.2): `pi1RingHom`, `pi2RingHom`,
  `eq_pi1_smul_ePlus_add_pi2_smul_eMinus`, `pow_eq_pi1_smul_ePlus_add_pi2_smul_eMinus`,
  `norm_eq_pi1_mul_pi2`, `pi1RingHom_star`, `pi2RingHom_star`, `isUnit_real_iff_norm_ne_zero`,
  `isUnit_real_iff_pi1_ne_zero_and_pi2_ne_zero`, `pi1RingHom_ringInverse`,
  `pi2RingHom_ringInverse`, `ringInverse_eq_pi1_inv_ePlus_add_pi2_inv_eMinus`.
-  &  (eqs. 1.1 & 2.3): `instLatticeReal`,
  `le_iff_pi1_le_and_pi2_le`, `nonneg_iff_re_and_im`, `nonneg_ePlus`, `nonneg_eMinus`,
  `ePlus_inf_eMinus`, `instIsArchimedeanLatticeGroupReal`, `instIsVectorLatticeAlgebraReal`,
  `instIsFAlgebraReal`.
-  (display, line 130) & Euclidean topology (line 376): `reImHomeomorph`,
  `hyperbolicNorm`, `hyperbolicNorm_def_max`, `hyperbolicNorm_star`,
  `algebraMap_hyperbolicNorm_eq_abs_sup_star_abs`, `isLeast_hyperbolicNorm_of_abs_le`,
  `pi1_and_pi2_le_neg_two`, `isUnit_of_le_neg_two`,
  `hyperbolicNorm_ringInverse_le_half_of_le_neg_two`,
  `hyperbolicNorm_ringInverse_lt_one_of_le_neg_two`, `RieszSplitComplex`,
  `RieszSplitComplex.instIsAMSpaceWithUnit`, `RieszSplitComplex.toNullCoordsIsometryEquiv`,
  `RieszSplitComplex.ofSplitComplexUniformEquiv`, `RieszSplitComplex.ofSplitComplexHomeomorph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_00355.Hyperbolic

open PaperLib SplitComplex
open scoped QuadraticAlgebra

/-! ### 1. Idempotent basis, spectral coordinates, and Euclidean plane homeomorphism -/

section SpectralCoords

variable {R : Type*} [CommRing R]

/-- First spectral coordinate homomorphism $\pi_1 : \mathrm{SplitComplex}\,R \to R$ sending
$x + \omega y \mapsto x + y$ (paired with $\mathbf{e}_1 = \mathrm{ePlus}$). -/
def pi1RingHom : SplitComplex R →+* R where
  toFun z := z.re + z.im
  map_one' := by simp
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul, zero_mul, add_zero]
    ring
  map_zero' := by simp
  map_add' z w := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring

/-- Second spectral coordinate homomorphism $\pi_2 : \mathrm{SplitComplex}\,R \to R$ sending
$x + \omega y \mapsto x - y$ (paired with $\mathbf{e}_2 = \mathrm{eMinus}$). -/
def pi2RingHom : SplitComplex R →+* R where
  toFun z := z.re - z.im
  map_one' := by simp
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul, zero_mul, add_zero]
    ring
  map_zero' := by simp
  map_add' z w := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring

/-- Explicit coordinate definition of `pi1RingHom`. -/
lemma pi1_def (z : SplitComplex R) : pi1RingHom z = z.re + z.im := rfl

/-- Explicit coordinate definition of `pi2RingHom`. -/
lemma pi2_def (z : SplitComplex R) : pi2RingHom z = z.re - z.im := rfl

@[grind =] lemma pi1RingHom_apply (z : SplitComplex R) : pi1RingHom z = z.re + z.im := rfl

@[grind =] lemma pi2RingHom_apply (z : SplitComplex R) : pi2RingHom z = z.re - z.im := rfl

@[simp, grind =] lemma pi1RingHom_mk (x y : R) :
    pi1RingHom (⟨x, y⟩ : SplitComplex R) = x + y := rfl

@[simp, grind =] lemma pi2RingHom_mk (x y : R) :
    pi2RingHom (⟨x, y⟩ : SplitComplex R) = x - y := rfl

lemma pi1RingHom_one : pi1RingHom (1 : SplitComplex R) = 1 := map_one pi1RingHom

lemma pi2RingHom_one : pi2RingHom (1 : SplitComplex R) = 1 := map_one pi2RingHom

@[simp, grind =] lemma pi1RingHom_omega :
    pi1RingHom (QuadraticAlgebra.omega : SplitComplex R) = 1 := by simp [pi1_def]

@[simp, grind =] lemma pi2RingHom_omega :
    pi2RingHom (QuadraticAlgebra.omega : SplitComplex R) = -1 := by simp [pi2_def]

@[simp, grind =] lemma pi1RingHom_algebraMap (r : R) :
    pi1RingHom (algebraMap R (SplitComplex R) r) = r := by simp [pi1_def]

@[simp, grind =] lemma pi2RingHom_algebraMap (r : R) :
    pi2RingHom (algebraMap R (SplitComplex R) r) = r := by simp [pi2_def]

@[simp, grind =] lemma pi1RingHom_smul (r : R) (z : SplitComplex R) :
    pi1RingHom (r • z) = r * pi1RingHom z := by
  simp only [pi1_def, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul, mul_add]

@[simp, grind =] lemma pi2RingHom_smul (r : R) (z : SplitComplex R) :
    pi2RingHom (r • z) = r * pi2RingHom z := by
  simp only [pi2_def, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul, mul_sub]

/-- Split-complex conjugation sends $\pi_1(z^*)$ to $\pi_2(z)$. -/
@[simp, grind =] theorem pi1RingHom_star (z : SplitComplex R) :
    pi1RingHom (star z) = pi2RingHom z := by simp [pi1_def, pi2_def, sub_eq_add_neg]

/-- Split-complex conjugation sends $\pi_2(z^*)$ to $\pi_1(z)$. -/
@[simp, grind =] theorem pi2RingHom_star (z : SplitComplex R) :
    pi2RingHom (star z) = pi1RingHom z := by simp [pi1_def, pi2_def]

/-- The quadratic norm factors as $\pi_1(z)\,\pi_2(z)$. -/
theorem norm_eq_pi1_mul_pi2 (z : SplitComplex R) :
    QuadraticAlgebra.norm z = pi1RingHom z * pi2RingHom z := by
  rw [norm_eq_sub_mul_add, pi1_def, pi2_def, mul_comm]

lemma toNullCoordsAlgHom_eq_pi2_prod_pi1 (z : SplitComplex R) :
    toNullCoordsAlgHom z = (pi2RingHom z, pi1RingHom z) := rfl

lemma two_mul_re_eq_pi1_add_pi2 (z : SplitComplex R) :
    2 * z.re = pi1RingHom z + pi2RingHom z := by rw [pi1_def, pi2_def]; ring

lemma two_mul_im_eq_pi1_sub_pi2 (z : SplitComplex R) :
    2 * z.im = pi1RingHom z - pi2RingHom z := by rw [pi1_def, pi2_def]; ring

/-- Twice the imaginary part of $z^n$ equals $\pi_1(z)^n - \pi_2(z)^n$. -/
theorem two_mul_im_pow (z : SplitComplex R) (n : ℕ) :
    2 * (z ^ n).im = pi1RingHom z ^ n - pi2RingHom z ^ n := by
  rw [two_mul_im_eq_pi1_sub_pi2, map_pow, map_pow]

/-- Over any commutative ring $R$, every $z \in \mathrm{SplitComplex}\,R$ satisfies the
characteristic quadratic equation $z^2 - (2\,\mathrm{re}\,z)\cdot z + N(z) = 0$. -/
theorem sq_sub_two_mul_re_smul_add_norm (z : SplitComplex R) :
    z ^ 2 - (2 * z.re) • z + algebraMap R (SplitComplex R) (QuadraticAlgebra.norm z) = 0 := by
  rw [norm_eq_re_sq_sub_im_sq]; ext <;> simp [sq] <;> ring

section InvertibleTwo

variable [Invertible (2 : R)]

@[simp, grind =] lemma pi1RingHom_ePlus : pi1RingHom (ePlus : SplitComplex R) = 1 := by
  simp only [pi1_def, re_ePlus, im_ePlus, ← two_mul, mul_invOf_self]

@[simp, grind =] lemma pi2RingHom_ePlus : pi2RingHom (ePlus : SplitComplex R) = 0 := by
  simp [pi2_def]

@[simp, grind =] lemma pi1RingHom_eMinus : pi1RingHom (eMinus : SplitComplex R) = 0 := by
  simp [pi1_def]

@[simp, grind =] lemma pi2RingHom_eMinus : pi2RingHom (eMinus : SplitComplex R) = 1 := by
  simp only [pi2_def, re_eMinus, im_eMinus, sub_neg_eq_add, ← two_mul, mul_invOf_self]

lemma toNullCoordsAlgEquiv_eq_pi2_prod_pi1 (z : SplitComplex R) :
    toNullCoordsAlgEquiv z = (pi2RingHom z, pi1RingHom z) := rfl

/-- Two split-complex elements over a ring with $2$ invertible are equal when their $\pi_1$ and
$\pi_2$ coordinates agree. -/
theorem ext_pi1_pi2 {z w : SplitComplex R} (h1 : pi1RingHom z = pi1RingHom w)
    (h2 : pi2RingHom z = pi2RingHom w) : z = w :=
  toNullCoordsAlgEquiv.injective (Prod.ext h2 h1)

/-- The positive idempotent $\mathbf{e}_1 = \mathrm{ePlus}$ satisfies
$\mathbf{e}_1^2 = \mathbf{e}_1$. -/
theorem ePlus_sq : (ePlus : SplitComplex R) ^ 2 = ePlus := by
  rw [sq]; exact isIdempotentElem_ePlus

/-- The negative idempotent $\mathbf{e}_2 = \mathrm{eMinus}$ satisfies
$\mathbf{e}_2^2 = \mathbf{e}_2$. -/
theorem eMinus_sq : (eMinus : SplitComplex R) ^ 2 = eMinus := by
  rw [sq]; exact isIdempotentElem_eMinus

/-- The orthogonal idempotents sum to $1$: $\mathbf{e}_1 + \mathbf{e}_2 = 1$. -/
theorem ePlus_add_eMinus : (ePlus : SplitComplex R) + eMinus = 1 := by
  rw [add_comm, eMinus_add_ePlus]

/-- Difference of the orthogonal idempotents: $\mathbf{e}_1 - \mathbf{e}_2 = \mathbf{j}$. -/
theorem ePlus_sub_eMinus : (ePlus : SplitComplex R) - eMinus = QuadraticAlgebra.omega := by
  apply ext_pi1_pi2 <;> simp

/-- Combined idempotent basis relations: $\mathbf{e}_1^2 = \mathbf{e}_1$,
$\mathbf{e}_2^2 = \mathbf{e}_2$, $\mathbf{e}_1 + \mathbf{e}_2 = 1$, and
$\mathbf{e}_1\mathbf{e}_2 = 0$. -/
theorem idempotent_basis_identities :
    (ePlus : SplitComplex R) ^ 2 = ePlus ∧ (eMinus : SplitComplex R) ^ 2 = eMinus ∧
      (ePlus : SplitComplex R) + eMinus = 1 ∧ (ePlus : SplitComplex R) * eMinus = 0 :=
  ⟨ePlus_sq, eMinus_sq, ePlus_add_eMinus, ePlus_mul_eMinus⟩

/-- Spectral decomposition $z = \pi_1(z)\mathbf{e}_1 + \pi_2(z)\mathbf{e}_2$. -/
theorem eq_pi1_smul_ePlus_add_pi2_smul_eMinus (z : SplitComplex R) :
    z = pi1RingHom z • ePlus + pi2RingHom z • eMinus := by
  rw [add_comm]; exact eq_smul_eMinus_add_smul_ePlus z

/-- Power formula in the spectral basis:
$z^n = \pi_1(z)^n \mathbf{e}_1 + \pi_2(z)^n \mathbf{e}_2$. -/
theorem pow_eq_pi1_smul_ePlus_add_pi2_smul_eMinus (z : SplitComplex R) (n : ℕ) :
    z ^ n = pi1RingHom z ^ n • ePlus + pi2RingHom z ^ n • eMinus := by
  rw [add_comm]; exact pow_eq_smul_eMinus_add_smul_ePlus z n

/-- Uniqueness of the spectral decomposition along $\mathbf{e}_1 = \mathrm{ePlus}$ and
$\mathbf{e}_2 = \mathrm{eMinus}$. -/
theorem smul_ePlus_add_smul_eMinus_eq_iff (u v : R) (z : SplitComplex R) :
    u • (ePlus : SplitComplex R) + v • eMinus = z ↔ u = pi1RingHom z ∧ v = pi2RingHom z := by
  rw [add_comm, smul_eMinus_add_smul_ePlus_eq_iff, and_comm, pi1_def, pi2_def]

end InvertibleTwo

/-- A real hyperbolic number $z \in \mathrm{SplitComplex}\,\mathbb{R}$ is a unit iff its quadratic
norm $N_{\mathbb{D}}(z) = z\bar{z}$ is nonzero. -/
theorem isUnit_real_iff_norm_ne_zero (z : SplitComplex ℝ) :
    IsUnit z ↔ QuadraticAlgebra.norm z ≠ 0 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, isUnit_iff_ne_zero]

/-- A real hyperbolic number $z \in \mathrm{SplitComplex}\,\mathbb{R}$ is a unit iff both spectral
coordinates $\pi_1(z)$ and $\pi_2(z)$ are nonzero. -/
theorem isUnit_real_iff_pi1_ne_zero_and_pi2_ne_zero (z : SplitComplex ℝ) :
    IsUnit z ↔ pi1RingHom z ≠ 0 ∧ pi2RingHom z ≠ 0 := by
  rw [isUnit_real_iff_norm_ne_zero, norm_eq_pi1_mul_pi2, mul_ne_zero_iff]

/-- First spectral coordinate of `Ring.inverse q` for a unit
$q \in \mathrm{SplitComplex}\,\mathbb{R}$. -/
theorem pi1RingHom_ringInverse {q : SplitComplex ℝ} (hq : IsUnit q) :
    pi1RingHom (Ring.inverse q) = (pi1RingHom q)⁻¹ := by
  have hmul : pi1RingHom (Ring.inverse q) * pi1RingHom q = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel q hq, map_one]
  exact eq_inv_of_mul_eq_one_left hmul

/-- Second spectral coordinate of `Ring.inverse q` for a unit
$q \in \mathrm{SplitComplex}\,\mathbb{R}$. -/
theorem pi2RingHom_ringInverse {q : SplitComplex ℝ} (hq : IsUnit q) :
    pi2RingHom (Ring.inverse q) = (pi2RingHom q)⁻¹ := by
  have hmul : pi2RingHom (Ring.inverse q) * pi2RingHom q = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel q hq, map_one]
  exact eq_inv_of_mul_eq_one_left hmul

/-- Spectral decomposition of `Ring.inverse q` for a unit
$q \in \mathrm{SplitComplex}\,\mathbb{R}$:
$q^{-1} = \pi_1(q)^{-1}\mathbf{e}_1 + \pi_2(q)^{-1}\mathbf{e}_2$. -/
theorem ringInverse_eq_pi1_inv_ePlus_add_pi2_inv_eMinus {q : SplitComplex ℝ} (hq : IsUnit q) :
    Ring.inverse q = (pi1RingHom q)⁻¹ • ePlus + (pi2RingHom q)⁻¹ • eMinus := by
  rw [← pi1RingHom_ringInverse hq, ← pi2RingHom_ringInverse hq,
    ← eq_pi1_smul_ePlus_add_pi2_smul_eMinus (Ring.inverse q)]

/-- Coordinate homeomorphism $x + \mathbf{j}y \mapsto (x, y)$ identifying `SplitComplex ℝ` under
its canonical Euclidean topology with $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def reImHomeomorph : SplitComplex ℝ ≃ₜ ℝ × ℝ :=
  SplitComplex.equivRealProdCLM.toHomeomorph

/-- Definitional unfolding of `reImHomeomorph`. -/
lemma reImHomeomorph_def :
    reImHomeomorph = SplitComplex.equivRealProdCLM.toHomeomorph := rfl

@[simp, grind =] lemma reImHomeomorph_apply (z : SplitComplex ℝ) :
    reImHomeomorph z = (z.re, z.im) :=
  SplitComplex.equivRealProdCLM_apply z

@[simp, grind =] lemma reImHomeomorph_symm_apply (p : ℝ × ℝ) :
    reImHomeomorph.symm p = ⟨p.1, p.2⟩ :=
  SplitComplex.equivRealProdCLM_symm_apply p

end SpectralCoords

/-! ### 2. Scoped hyperbolic cone order, Riesz algebra, and $f$-algebra on `SplitComplex ℝ` -/

section RealHyperbolicOrder

/-- Coordinatewise lattice structure on `SplitComplex ℝ` induced by the spectral basis
$(\mathbf{e}_1, \mathbf{e}_2)$: $z \le w \iff \pi_1(z) \le \pi_1(w) \land \pi_2(z) \le \pi_2(w)$. -/
noncomputable scoped instance instLatticeReal : Lattice (SplitComplex ℝ) where
  le z w := pi1RingHom z ≤ pi1RingHom w ∧ pi2RingHom z ≤ pi2RingHom w
  lt z w := (pi1RingHom z ≤ pi1RingHom w ∧ pi2RingHom z ≤ pi2RingHom w) ∧
    ¬(pi1RingHom w ≤ pi1RingHom z ∧ pi2RingHom w ≤ pi2RingHom z)
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h1 h2 := ext_pi1_pi2 (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2)
  sup z w :=
    max (pi1RingHom z) (pi1RingHom w) • ePlus + max (pi2RingHom z) (pi2RingHom w) • eMinus
  le_sup_left _ _ := by constructor <;> simp
  le_sup_right _ _ := by constructor <;> simp
  sup_le _ _ _ h1 h2 := by constructor <;> simp [h1.1, h1.2, h2.1, h2.2]
  inf z w :=
    min (pi1RingHom z) (pi1RingHom w) • ePlus + min (pi2RingHom z) (pi2RingHom w) • eMinus
  inf_le_left _ _ := by constructor <;> simp
  inf_le_right _ _ := by constructor <;> simp
  le_inf _ _ _ h1 h2 := by constructor <;> simp [h1.1, h1.2, h2.1, h2.2]

/-- Spectral coordinate characterization of the partial order on `SplitComplex ℝ`. -/
@[scoped simp, scoped grind =]
theorem le_iff_pi1_le_and_pi2_le (z w : SplitComplex ℝ) :
    z ≤ w ↔ pi1RingHom z ≤ pi1RingHom w ∧ pi2RingHom z ≤ pi2RingHom w := Iff.rfl

@[scoped simp, scoped grind =]
lemma pi1RingHom_sup (z w : SplitComplex ℝ) :
    pi1RingHom (z ⊔ w) = max (pi1RingHom z) (pi1RingHom w) := by
  change pi1RingHom
    (max (pi1RingHom z) (pi1RingHom w) • ePlus + max (pi2RingHom z) (pi2RingHom w) • eMinus) = _
  simp

@[scoped simp, scoped grind =]
lemma pi2RingHom_sup (z w : SplitComplex ℝ) :
    pi2RingHom (z ⊔ w) = max (pi2RingHom z) (pi2RingHom w) := by
  change pi2RingHom
    (max (pi1RingHom z) (pi1RingHom w) • ePlus + max (pi2RingHom z) (pi2RingHom w) • eMinus) = _
  simp

@[scoped simp, scoped grind =]
lemma pi1RingHom_inf (z w : SplitComplex ℝ) :
    pi1RingHom (z ⊓ w) = min (pi1RingHom z) (pi1RingHom w) := by
  change pi1RingHom
    (min (pi1RingHom z) (pi1RingHom w) • ePlus + min (pi2RingHom z) (pi2RingHom w) • eMinus) = _
  simp

@[scoped simp, scoped grind =]
lemma pi2RingHom_inf (z w : SplitComplex ℝ) :
    pi2RingHom (z ⊓ w) = min (pi2RingHom z) (pi2RingHom w) := by
  change pi2RingHom
    (min (pi1RingHom z) (pi1RingHom w) • ePlus + min (pi2RingHom z) (pi2RingHom w) • eMinus) = _
  simp

/-- Translation-invariance of the hyperbolic cone order on `SplitComplex ℝ`. -/
scoped instance instIsOrderedAddMonoidReal : IsOrderedAddMonoid (SplitComplex ℝ) where
  add_le_add_left _ _ h c := by
    rw [le_iff_pi1_le_and_pi2_le] at h ⊢
    simp only [map_add]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

@[scoped simp, scoped grind =]
lemma pi1RingHom_abs (z : SplitComplex ℝ) : pi1RingHom |z| = |pi1RingHom z| := by
  change pi1RingHom (z ⊔ -z) = pi1RingHom z ⊔ -pi1RingHom z
  rw [pi1RingHom_sup, map_neg]

@[scoped simp, scoped grind =]
lemma pi2RingHom_abs (z : SplitComplex ℝ) : pi2RingHom |z| = |pi2RingHom z| := by
  change pi2RingHom (z ⊔ -z) = pi2RingHom z ⊔ -pi2RingHom z
  rw [pi2RingHom_sup, map_neg]

/-- Positive cone characterization $\mathbb{D}^+ = \{x + \mathbf{j}y : x \ge 0,\,-x \le y \le x\}$
matching the cone $P^1_{-1}$ in $\mathbb{R}^2$. -/
theorem nonneg_iff_re_and_im (z : SplitComplex ℝ) :
    0 ≤ z ↔ 0 ≤ z.re ∧ -z.re ≤ z.im ∧ z.im ≤ z.re := by
  rw [le_iff_pi1_le_and_pi2_le, map_zero, map_zero, pi1_def, pi2_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨_, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- The positive idempotent $\mathbf{e}_1$ lies in the positive cone $\mathbb{D}^+$. -/
theorem nonneg_ePlus : (0 : SplitComplex ℝ) ≤ ePlus := by
  rw [le_iff_pi1_le_and_pi2_le]; simp

/-- The negative idempotent $\mathbf{e}_2$ lies in the positive cone $\mathbb{D}^+$. -/
theorem nonneg_eMinus : (0 : SplitComplex ℝ) ≤ eMinus := by
  rw [le_iff_pi1_le_and_pi2_le]; simp

/-- The orthogonal idempotents are lattice-disjoint: $\mathbf{e}_1 \wedge \mathbf{e}_2 = 0$. -/
theorem ePlus_inf_eMinus : (ePlus : SplitComplex ℝ) ⊓ eMinus = 0 := by
  apply ext_pi1_pi2 <;> simp

/-- Conjugation commutes with the lattice modulus: $\overline{|z|} = |\bar{z}|$. -/
theorem star_abs (z : SplitComplex ℝ) : star |z| = |star z| := by
  apply ext_pi1_pi2 <;> simp

/-- Nonnegative real scalar multiplication preserves the hyperbolic order on `SplitComplex ℝ`. -/
scoped instance instPosSMulMonoReal : PosSMulMono ℝ (SplitComplex ℝ) where
  smul_le_smul_of_nonneg_left _ ha _ _ hzw := by
    rw [le_iff_pi1_le_and_pi2_le] at hzw ⊢
    simp only [pi1RingHom_smul, pi2RingHom_smul]
    exact ⟨mul_le_mul_of_nonneg_left hzw.1 ha, mul_le_mul_of_nonneg_left hzw.2 ha⟩

/-- In `SplitComplex ℝ`, $0 \le 1$. -/
scoped instance instZeroLEOneClassReal : ZeroLEOneClass (SplitComplex ℝ) where
  zero_le_one := by simp

/-- `SplitComplex ℝ` is an Archimedean lattice-ordered group. -/
scoped instance instIsArchimedeanLatticeGroupReal : IsArchimedeanLatticeGroup (SplitComplex ℝ) where
  eq_zero_of_forall_nsmul_le z w hz hw hbound := by
    rw [le_iff_pi1_le_and_pi2_le, map_zero, map_zero] at hz hw
    have h1 : pi1RingHom z = 0 :=
      IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hz.1 hw.1 fun n ↦ by
        simpa using (hbound n).1
    have h2 : pi2RingHom z = 0 :=
      IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hz.2 hw.2 fun n ↦ by
        simpa using (hbound n).2
    exact ext_pi1_pi2 (by simpa using h1) (by simpa using h2)

/-- `SplitComplex ℝ` is a vector lattice algebra (Riesz algebra) under its hyperbolic cone
ordering. -/
scoped instance instIsVectorLatticeAlgebraReal :
    BanachLattice.IsVectorLatticeAlgebra (SplitComplex ℝ) where
  mul_nonneg z w hz hw := by
    rw [le_iff_pi1_le_and_pi2_le, map_zero, map_zero] at hz hw ⊢
    simp only [map_mul]
    exact ⟨mul_nonneg hz.1 hw.1, mul_nonneg hz.2 hw.2⟩

/-- `SplitComplex ℝ` is an $f$-algebra under its hyperbolic cone ordering. -/
scoped instance instIsFAlgebraReal : VectorLattice.IsFAlgebra (SplitComplex ℝ) where
  mul_nonneg z w hz hw := by
    rw [le_iff_pi1_le_and_pi2_le, map_zero, map_zero] at hz hw ⊢
    simp only [map_mul]
    exact ⟨mul_nonneg hz.1 hw.1, mul_nonneg hz.2 hw.2⟩
  mul_left_inf_eq_zero x y z hxy hz := by
    rw [le_iff_pi1_le_and_pi2_le, map_zero, map_zero] at hz
    apply ext_pi1_pi2
    · have h1 : min (pi1RingHom x) (pi1RingHom y) = 0 := by simpa using congrArg pi1RingHom hxy
      simpa using VectorLattice.IsFAlgebra.mul_left_inf_eq_zero h1 hz.1
    · have h2 : min (pi2RingHom x) (pi2RingHom y) = 0 := by simpa using congrArg pi2RingHom hxy
      simpa using VectorLattice.IsFAlgebra.mul_left_inf_eq_zero h2 hz.2
  mul_right_inf_eq_zero x y z hxy hz := by
    rw [le_iff_pi1_le_and_pi2_le, map_zero, map_zero] at hz
    apply ext_pi1_pi2
    · have h1 : min (pi1RingHom x) (pi1RingHom y) = 0 := by simpa using congrArg pi1RingHom hxy
      simpa using VectorLattice.IsFAlgebra.mul_right_inf_eq_zero h1 hz.1
    · have h2 : min (pi2RingHom x) (pi2RingHom y) = 0 := by simpa using congrArg pi2RingHom hxy
      simpa using VectorLattice.IsFAlgebra.mul_right_inf_eq_zero h2 hz.2

end RealHyperbolicOrder

/-! ### 3. Hyperbolic Banach-lattice norm (`hyperbolicNorm`) and contraction bounds -/

section HyperbolicNorm

/-- Banach-lattice-algebra supremum norm $\|z\|_{\mathbb{D}} := \max\{|\pi_1(z)|, |\pi_2(z)|\}$ on
`SplitComplex ℝ`. -/
noncomputable def hyperbolicNorm (z : SplitComplex ℝ) : ℝ :=
  max |pi1RingHom z| |pi2RingHom z|

/-- Definitional unfolding of `hyperbolicNorm` in spectral coordinates. -/
theorem hyperbolicNorm_def (z : SplitComplex ℝ) :
    hyperbolicNorm z = max |pi1RingHom z| |pi2RingHom z| := rfl

/-- In the standard basis $(1, \omega)$, the hyperbolic Banach-lattice norm is
$\|x + \omega y\|_{\mathbb{D}} = \max\{|x + y|, |x - y|\}$. -/
theorem hyperbolicNorm_def_max (z : SplitComplex ℝ) :
    hyperbolicNorm z = max |z.re + z.im| |z.re - z.im| := rfl

/-- `hyperbolicNorm z` equals the supremum norm of `toNullCoordsAlgEquiv z` in
$\mathbb{R} \times \mathbb{R}$. -/
theorem hyperbolicNorm_eq_norm_toNullCoordsAlgEquiv (z : SplitComplex ℝ) :
    hyperbolicNorm z = ‖toNullCoordsAlgEquiv z‖ := by
  rw [hyperbolicNorm_def, toNullCoordsAlgEquiv_eq_pi2_prod_pi1, Prod.norm_def, Real.norm_eq_abs,
    Real.norm_eq_abs, max_comm]

/-- `hyperbolicNorm` is nonnegative for every $z \in \mathrm{SplitComplex}\,\mathbb{R}$. -/
theorem hyperbolicNorm_nonneg (z : SplitComplex ℝ) : 0 ≤ hyperbolicNorm z :=
  le_max_of_le_left (abs_nonneg _)

@[simp, grind =] theorem hyperbolicNorm_zero : hyperbolicNorm 0 = 0 := by
  simp [hyperbolicNorm_def]

@[simp, grind =] theorem hyperbolicNorm_one : hyperbolicNorm 1 = 1 := by
  simp [hyperbolicNorm_def]

@[simp, grind =] theorem hyperbolicNorm_neg (z : SplitComplex ℝ) :
    hyperbolicNorm (-z) = hyperbolicNorm z := by
  simp [hyperbolicNorm_def]

theorem hyperbolicNorm_smul (r : ℝ) (z : SplitComplex ℝ) :
    hyperbolicNorm (r • z) = |r| * hyperbolicNorm z := by
  rw [hyperbolicNorm_eq_norm_toNullCoordsAlgEquiv, map_smul, norm_smul, Real.norm_eq_abs,
    ← hyperbolicNorm_eq_norm_toNullCoordsAlgEquiv]

theorem hyperbolicNorm_add_le (z w : SplitComplex ℝ) :
    hyperbolicNorm (z + w) ≤ hyperbolicNorm z + hyperbolicNorm w := by
  rw [hyperbolicNorm_eq_norm_toNullCoordsAlgEquiv, hyperbolicNorm_eq_norm_toNullCoordsAlgEquiv,
    hyperbolicNorm_eq_norm_toNullCoordsAlgEquiv, map_add]
  exact norm_add_le _ _

theorem hyperbolicNorm_mul_le (z w : SplitComplex ℝ) :
    hyperbolicNorm (z * w) ≤ hyperbolicNorm z * hyperbolicNorm w := by
  rw [hyperbolicNorm_eq_norm_toNullCoordsAlgEquiv, hyperbolicNorm_eq_norm_toNullCoordsAlgEquiv,
    hyperbolicNorm_eq_norm_toNullCoordsAlgEquiv, map_mul]
  exact norm_mul_le _ _

/-- Split-complex conjugation is an isometry for `hyperbolicNorm`. -/
@[simp, grind =] theorem hyperbolicNorm_star (z : SplitComplex ℝ) :
    hyperbolicNorm (star z) = hyperbolicNorm z := by
  rw [hyperbolicNorm_def, hyperbolicNorm_def, pi1RingHom_star, pi2RingHom_star, max_comm]

/-- The positive idempotent $\mathbf{e}_1$ has `hyperbolicNorm` equal to $1$. -/
@[simp, grind =] theorem hyperbolicNorm_ePlus : hyperbolicNorm ePlus = 1 := by
  simp [hyperbolicNorm_def]

/-- The negative idempotent $\mathbf{e}_2$ has `hyperbolicNorm` equal to $1$. -/
@[simp, grind =] theorem hyperbolicNorm_eMinus : hyperbolicNorm eMinus = 1 := by
  simp [hyperbolicNorm_def]

/-- The split-imaginary unit $\mathbf{j}$ has `hyperbolicNorm` equal to $1$. -/
@[simp, grind =] theorem hyperbolicNorm_omega :
    hyperbolicNorm (QuadraticAlgebra.omega : SplitComplex ℝ) = 1 := by
  simp [hyperbolicNorm_def]

@[simp, grind =] theorem hyperbolicNorm_eq_zero_iff (z : SplitComplex ℝ) :
    hyperbolicNorm z = 0 ↔ z = 0 := by
  rw [hyperbolicNorm_eq_norm_toNullCoordsAlgEquiv, norm_eq_zero,
    map_eq_zero_iff toNullCoordsAlgEquiv toNullCoordsAlgEquiv.injective]

/-- Solidity of `hyperbolicNorm` with respect to the hyperbolic cone modulus:
$|z| \le |w| \implies \|z\|_{\mathbb{D}} \le \|w\|_{\mathbb{D}}$. -/
theorem hyperbolicNorm_mono_of_abs_le {z w : SplitComplex ℝ} (h : |z| ≤ |w|) :
    hyperbolicNorm z ≤ hyperbolicNorm w := by
  rw [le_iff_pi1_le_and_pi2_le, pi1RingHom_abs, pi1RingHom_abs, pi2RingHom_abs,
    pi2RingHom_abs] at h
  exact max_le_max h.1 h.2

/-- Embedded as a scalar in `SplitComplex ℝ`, the norm $\|z\|_{\mathbb{D}}$ equals the lattice
supremum $|z| \vee \overline{|z|}$. -/
theorem algebraMap_hyperbolicNorm_eq_abs_sup_star_abs (z : SplitComplex ℝ) :
    algebraMap ℝ (SplitComplex ℝ) (hyperbolicNorm z) = |z| ⊔ star |z| := by
  apply ext_pi1_pi2
  · rw [pi1RingHom_algebraMap, hyperbolicNorm_def, pi1RingHom_sup, pi1RingHom_star,
      pi1RingHom_abs, pi2RingHom_abs]
  · rw [pi2RingHom_algebraMap, hyperbolicNorm_def, pi2RingHom_sup, pi2RingHom_star,
      pi2RingHom_abs, pi1RingHom_abs, max_comm]

/-- Order-unit norm characterization: $\|z\|_{\mathbb{D}}$ is the least nonnegative real scalar
$\alpha$ satisfying $|z| \le \alpha$ in `SplitComplex ℝ`. -/
theorem isLeast_hyperbolicNorm_of_abs_le (z : SplitComplex ℝ) :
    IsLeast {α : ℝ | 0 ≤ α ∧ |z| ≤ algebraMap ℝ (SplitComplex ℝ) α} (hyperbolicNorm z) := by
  refine ⟨⟨hyperbolicNorm_nonneg z, ?_⟩, ?_⟩
  · rw [le_iff_pi1_le_and_pi2_le, pi1RingHom_abs, pi2RingHom_abs, pi1RingHom_algebraMap,
      pi2RingHom_algebraMap, hyperbolicNorm_def]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  · rintro α ⟨_, hle⟩
    rw [le_iff_pi1_le_and_pi2_le, pi1RingHom_abs, pi2RingHom_abs, pi1RingHom_algebraMap,
      pi2RingHom_algebraMap] at hle
    exact max_le hle.1 hle.2

/-- Both spectral coordinates of $q \le -2$ in `SplitComplex ℝ` are at most $-2$. -/
theorem pi1_and_pi2_le_neg_two {q : SplitComplex ℝ} (hq : q ≤ -2) :
    pi1RingHom q ≤ -2 ∧ pi2RingHom q ≤ -2 := by
  rw [le_iff_pi1_le_and_pi2_le] at hq
  have h1 : pi1RingHom (-2 : SplitComplex ℝ) = -2 := by rw [map_neg, map_ofNat]
  have h2 : pi2RingHom (-2 : SplitComplex ℝ) = -2 := by rw [map_neg, map_ofNat]
  exact ⟨h1 ▸ hq.1, h2 ▸ hq.2⟩

/-- Every hyperbolic number $q \le -2$ in `SplitComplex ℝ` is a unit. -/
theorem isUnit_of_le_neg_two {q : SplitComplex ℝ} (hq : q ≤ -2) : IsUnit q := by
  obtain ⟨hq1, hq2⟩ := pi1_and_pi2_le_neg_two hq
  rw [isUnit_real_iff_norm_ne_zero, norm_eq_pi1_mul_pi2]
  exact mul_ne_zero (by linarith) (by linarith)

/-- Contraction bound: if $q \le -2$ in `SplitComplex ℝ`, then
$\|q^{-1}\|_{\mathbb{D}} \le 1/2$. -/
theorem hyperbolicNorm_ringInverse_le_half_of_le_neg_two {q : SplitComplex ℝ} (hq : q ≤ -2) :
    hyperbolicNorm (Ring.inverse q) ≤ 1 / 2 := by
  have hu : IsUnit q := isUnit_of_le_neg_two hq
  obtain ⟨hq1, hq2⟩ := pi1_and_pi2_le_neg_two hq
  rw [hyperbolicNorm_def, pi1RingHom_ringInverse hu, pi2RingHom_ringInverse hu, abs_inv, abs_inv]
  have h1 : |pi1RingHom q|⁻¹ ≤ 1 / 2 := by
    rw [abs_of_neg (by linarith), one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have h2 : |pi2RingHom q|⁻¹ ≤ 1 / 2 := by
    rw [abs_of_neg (by linarith), one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  exact max_le h1 h2

/-- Strict contraction bound: if $q \le -2$ in `SplitComplex ℝ`, then
$\|q^{-1}\|_{\mathbb{D}} < 1$. -/
theorem hyperbolicNorm_ringInverse_lt_one_of_le_neg_two {q : SplitComplex ℝ} (hq : q ≤ -2) :
    hyperbolicNorm (Ring.inverse q) < 1 :=
  (hyperbolicNorm_ringInverse_le_half_of_le_neg_two hq).trans_lt (by norm_num)

end HyperbolicNorm

/-! ### 4. Banach lattice $f$-algebra and AM-space-with-unit (`RieszSplitComplex`) -/

/-- Type synonym for `SplitComplex ℝ` carrying the complete solid Banach lattice $f$-algebra and
AM-space-with-unit structure $(\mathbb{D}, P^1_{-1}, \|\cdot\|_{\mathbb{D}})$ with norm
`hyperbolicNorm`, kept separate from the canonical Euclidean Hilbert-space norm on `SplitComplex ℝ`
from `PaperLib.Analysis.SplitComplex.Basic`. -/
def RieszSplitComplex : Type := SplitComplex ℝ

namespace RieszSplitComplex

/-- Normed commutative ring structure on `RieszSplitComplex` with norm `hyperbolicNorm` and metric
induced by `toNullCoordsAlgEquiv`. -/
noncomputable instance instNormedCommRing : NormedCommRing RieszSplitComplex where
  norm := hyperbolicNorm
  __ : CommRing (SplitComplex ℝ) := inferInstance
  __ : MetricSpace RieszSplitComplex :=
    MetricSpace.induced (toNullCoordsAlgEquiv : SplitComplex ℝ → _)
      toNullCoordsAlgEquiv.injective inferInstance
  dist_eq x y := by
    let z₁ : SplitComplex ℝ := x; let z₂ : SplitComplex ℝ := y
    change dist (toNullCoordsAlgEquiv z₁) (toNullCoordsAlgEquiv z₂) =
      hyperbolicNorm (-z₁ + z₂)
    rw [dist_eq_norm_neg_add, ← map_neg, ← map_add, ← hyperbolicNorm_eq_norm_toNullCoordsAlgEquiv]
  norm_mul_le := hyperbolicNorm_mul_le

/-- `ℝ`-Banach-algebra compatibility (`NormedAlgebra ℝ RieszSplitComplex`). -/
noncomputable instance instNormedAlgebra : NormedAlgebra ℝ RieszSplitComplex where
  __ : Algebra ℝ (SplitComplex ℝ) := inferInstance
  norm_smul_le r u := (hyperbolicNorm_smul r u).le

/-- Canonical `ℝ`-algebra isomorphism `SplitComplex ℝ ≃ₐ[ℝ] RieszSplitComplex`. -/
def ofSplitComplex : SplitComplex ℝ ≃ₐ[ℝ] RieszSplitComplex where
  toFun z := z
  invFun u := u
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp, grind =] theorem ofSplitComplex_symm_ofSplitComplex (z : SplitComplex ℝ) :
    ofSplitComplex.symm (ofSplitComplex z) = z := rfl

@[simp, grind =] theorem ofSplitComplex_ofSplitComplex_symm (u : RieszSplitComplex) :
    ofSplitComplex (ofSplitComplex.symm u) = u := rfl

/-- Hyperbolic cone `Lattice` structure on `RieszSplitComplex`. -/
noncomputable instance instLattice : Lattice RieszSplitComplex :=
  inferInstanceAs (Lattice (SplitComplex ℝ))

/-- Translation monotonicity on `RieszSplitComplex`. -/
instance instIsOrderedAddMonoid :
    @IsOrderedAddMonoid RieszSplitComplex
      instNormedCommRing.toAddCommGroup.toAddCommMonoid
      instLattice.toPreorder where
  add_le_add_left u v huv w := by
    change (ofSplitComplex.symm u) ≤ (ofSplitComplex.symm v) at huv
    change (ofSplitComplex.symm (u + w)) ≤ (ofSplitComplex.symm (v + w))
    rw [le_iff_pi1_le_and_pi2_le] at huv
    rw [map_add, map_add, le_iff_pi1_le_and_pi2_le]
    simp only [map_add]
    exact ⟨by linarith [huv.1], by linarith [huv.2]⟩

/-- Nonnegative real scalar multiplication is monotone on `RieszSplitComplex`. -/
instance instPosSMulMono :
    @PosSMulMono ℝ RieszSplitComplex
      instNormedAlgebra.toModule.toSMul
      inferInstance
      instLattice.toPreorder
      (inferInstance : Zero ℝ) where
  smul_le_smul_of_nonneg_left r hr u v huv := by
    change (ofSplitComplex.symm u) ≤ (ofSplitComplex.symm v) at huv
    change (ofSplitComplex.symm (r • u)) ≤ (ofSplitComplex.symm (r • v))
    rw [le_iff_pi1_le_and_pi2_le] at huv
    rw [map_smul, map_smul, le_iff_pi1_le_and_pi2_le]
    simp only [pi1RingHom_smul, pi2RingHom_smul]
    exact ⟨mul_le_mul_of_nonneg_left huv.1 hr, mul_le_mul_of_nonneg_left huv.2 hr⟩

/-- `0 ≤ (1 : RieszSplitComplex)`. -/
instance instZeroLEOneClass : ZeroLEOneClass RieszSplitComplex :=
  inferInstanceAs (ZeroLEOneClass (SplitComplex ℝ))

/-- `RieszSplitComplex` is an Archimedean lattice-ordered abelian group. -/
instance instIsArchimedeanLatticeGroup : IsArchimedeanLatticeGroup RieszSplitComplex :=
  inferInstanceAs (IsArchimedeanLatticeGroup (SplitComplex ℝ))

/-- `RieszSplitComplex` is a vector lattice algebra (Riesz algebra). -/
instance instIsVectorLatticeAlgebra :
    BanachLattice.IsVectorLatticeAlgebra RieszSplitComplex :=
  inferInstanceAs (BanachLattice.IsVectorLatticeAlgebra (SplitComplex ℝ))

/-- `RieszSplitComplex` is an $f$-algebra. -/
instance instIsFAlgebra : VectorLattice.IsFAlgebra RieszSplitComplex :=
  inferInstanceAs (VectorLattice.IsFAlgebra (SplitComplex ℝ))

@[simp, grind =] theorem ofSplitComplex_le_iff (z w : SplitComplex ℝ) :
    ofSplitComplex z ≤ ofSplitComplex w ↔ z ≤ w := Iff.rfl

@[simp, grind =] theorem nonneg_ofSplitComplex_iff (z : SplitComplex ℝ) :
    0 ≤ ofSplitComplex z ↔ 0 ≤ z := Iff.rfl

@[simp, grind =] theorem sup_ofSplitComplex (z w : SplitComplex ℝ) :
    ofSplitComplex z ⊔ ofSplitComplex w = ofSplitComplex (z ⊔ w) := rfl

@[simp, grind =] theorem inf_ofSplitComplex (z w : SplitComplex ℝ) :
    ofSplitComplex z ⊓ ofSplitComplex w = ofSplitComplex (z ⊓ w) := rfl

@[simp, grind =] theorem abs_ofSplitComplex (z : SplitComplex ℝ) :
    |ofSplitComplex z| = ofSplitComplex |z| := rfl

/-- Norm of `u : RieszSplitComplex` in terms of `hyperbolicNorm`. -/
theorem norm_def (u : RieszSplitComplex) : ‖u‖ = hyperbolicNorm (ofSplitComplex.symm u) := rfl

@[simp, grind =] theorem norm_ofSplitComplex (z : SplitComplex ℝ) :
    ‖ofSplitComplex z‖ = hyperbolicNorm z := rfl

/-- Unital norm normalization `‖(1 : RieszSplitComplex)‖ = 1`. -/
instance instNormOneClass : NormOneClass RieszSplitComplex where
  norm_one := by rw [← map_one ofSplitComplex, norm_ofSplitComplex, hyperbolicNorm_one]

/-- `RieszSplitComplex` has a solid Banach-lattice norm (`|u| ≤ |v| → ‖u‖ ≤ ‖v‖`). -/
instance instHasSolidNorm : HasSolidNorm RieszSplitComplex where
  solid _ _ huv := hyperbolicNorm_mono_of_abs_le huv

/-- `RieszSplitComplex` is an AM-space with order unit `1`, linking the abstract Banach-lattice
order-unit gauge `sInf {r > 0 | |u| ≤ r • 1}` directly to `isLeast_hyperbolicNorm_of_abs_le`. -/
instance instIsAMSpaceWithUnit : BanachLattice.IsAMSpaceWithUnit RieszSplitComplex 1 where
  nonneg_unit := zero_le_one
  norm_eq_sInf u := by
    let z : SplitComplex ℝ := ofSplitComplex.symm u
    have hleast := isLeast_hyperbolicNorm_of_abs_le z
    have hmem_iff (r : ℝ) :
        (|u| ≤ r • (1 : RieszSplitComplex)) ↔ |z| ≤ algebraMap ℝ (SplitComplex ℝ) r := by
      rw [Algebra.algebraMap_eq_smul_one]; rfl
    have hle : ∀ r ∈ {r : ℝ | 0 < r ∧ |u| ≤ r • (1 : RieszSplitComplex)}, ‖u‖ ≤ r :=
      fun r ⟨hr0, hru⟩ ↦ hleast.2 ⟨hr0.le, (hmem_iff r).mp hru⟩
    by_cases hu0 : ‖u‖ = 0
    · have hset : {r : ℝ | 0 < r ∧ |u| ≤ r • (1 : RieszSplitComplex)} = Set.Ioi 0 := by
        ext r; refine ⟨fun hr ↦ hr.1, fun hr ↦ ⟨hr, ?_⟩⟩
        rw [norm_eq_zero.mp hu0, ← map_one ofSplitComplex, ← map_smul]
        change |(0 : SplitComplex ℝ)| ≤ r • 1
        rw [abs_zero]
        exact smul_nonneg hr.le zero_le_one
      rw [hu0, hset, csInf_Ioi]
    · have hupos : 0 < ‖u‖ := (norm_nonneg u).lt_of_ne' hu0
      have hmem : ‖u‖ ∈ {r : ℝ | 0 < r ∧ |u| ≤ r • (1 : RieszSplitComplex)} :=
        ⟨hupos, (hmem_iff ‖u‖).mpr hleast.1.2⟩
      exact le_antisymm (le_csInf ⟨‖u‖, hmem⟩ hle)
        (csInf_le ⟨0, fun _ (hr : _ ∧ _) ↦ hr.1.le⟩ hmem)

/-- Abstract `M`-norm instance on `RieszSplitComplex` (`‖u ⊔ v‖ = max ‖u‖ ‖v‖` for `0 ≤ u, v`). -/
instance instHasAMNorm : HasAMNorm RieszSplitComplex :=
  BanachLattice.hasAMNorm_of_isAMSpaceWithUnit instIsAMSpaceWithUnit

/-- Isometric bijection between `RieszSplitComplex` and $\mathbb{R} \times \mathbb{R}$ via null
coordinates. -/
noncomputable def toNullCoordsIsometryEquiv : RieszSplitComplex ≃ᵢ ℝ × ℝ where
  toEquiv := ofSplitComplex.symm.toEquiv.trans (toNullCoordsAlgEquiv (R := ℝ)).toEquiv
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Underlying equivalence unfolding of `toNullCoordsIsometryEquiv`. -/
lemma toNullCoordsIsometryEquiv_def :
    toNullCoordsIsometryEquiv.toEquiv =
      ofSplitComplex.symm.toEquiv.trans (toNullCoordsAlgEquiv (R := ℝ)).toEquiv := rfl

@[simp, grind =] theorem toNullCoordsIsometryEquiv_apply (u : RieszSplitComplex) :
    toNullCoordsIsometryEquiv u = toNullCoordsAlgEquiv (ofSplitComplex.symm u) := rfl

@[simp, grind =] theorem toNullCoordsIsometryEquiv_symm_apply (p : ℝ × ℝ) :
    toNullCoordsIsometryEquiv.symm p = ofSplitComplex (toNullCoordsAlgEquiv.symm p) := rfl

/-- `RieszSplitComplex` is complete under its Banach-lattice norm. -/
instance instCompleteSpace : CompleteSpace RieszSplitComplex :=
  toNullCoordsIsometryEquiv.completeSpace

/-- Uniform equivalence `SplitComplex ℝ ≃ᵤ RieszSplitComplex` proving that `hyperbolicNorm` induces
the exact same uniform structure as the canonical Euclidean Hilbert-space norm on
`SplitComplex ℝ`. -/
noncomputable def ofSplitComplexUniformEquiv : SplitComplex ℝ ≃ᵤ RieszSplitComplex where
  toEquiv := ofSplitComplex.toEquiv
  uniformContinuous_toFun := by
    have heq : (⇑ofSplitComplex : SplitComplex ℝ → RieszSplitComplex) =
        toNullCoordsIsometryEquiv.symm ∘ SplitComplex.toNullCoordsCLE := by
      funext z
      dsimp only [Function.comp_apply, toNullCoordsIsometryEquiv_symm_apply]
      rw [SplitComplex.toNullCoordsCLE_apply, ← toNullCoordsAlgEquiv_apply,
        AlgEquiv.symm_apply_apply]
    change UniformContinuous ⇑ofSplitComplex
    rw [heq]
    exact toNullCoordsIsometryEquiv.symm.isometry.uniformContinuous.comp
      SplitComplex.toNullCoordsCLE.toContinuousLinearMap.uniformContinuous
  uniformContinuous_invFun := by
    change UniformContinuous ⇑ofSplitComplex.symm
    have heq : (⇑ofSplitComplex.symm : RieszSplitComplex → SplitComplex ℝ) =
        SplitComplex.toNullCoordsCLE.symm ∘ toNullCoordsIsometryEquiv := by
      funext u
      dsimp only [Function.comp_apply, toNullCoordsIsometryEquiv_apply]
      rw [toNullCoordsAlgEquiv_apply, ← SplitComplex.toNullCoordsCLE_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [heq]
    exact SplitComplex.toNullCoordsCLE.symm.toContinuousLinearMap.uniformContinuous.comp
      toNullCoordsIsometryEquiv.isometry.uniformContinuous

/-- Underlying equivalence unfolding of `ofSplitComplexUniformEquiv`. -/
lemma ofSplitComplexUniformEquiv_def :
    ofSplitComplexUniformEquiv.toEquiv = ofSplitComplex.toEquiv := rfl

@[simp, grind =] theorem ofSplitComplexUniformEquiv_apply (z : SplitComplex ℝ) :
    ofSplitComplexUniformEquiv z = ofSplitComplex z := rfl

@[simp, grind =] theorem ofSplitComplexUniformEquiv_symm_apply (u : RieszSplitComplex) :
    ofSplitComplexUniformEquiv.symm u = ofSplitComplex.symm u := rfl

/-- Homeomorphism `SplitComplex ℝ ≃ₜ RieszSplitComplex` proving that the Banach-lattice supremum
norm on `RieszSplitComplex` induces the exact same Euclidean topology on `SplitComplex ℝ` as
`PaperLib.Analysis.SplitComplex.Basic`. -/
noncomputable def ofSplitComplexHomeomorph : SplitComplex ℝ ≃ₜ RieszSplitComplex :=
  ofSplitComplexUniformEquiv.toHomeomorph

/-- Definitional unfolding of `ofSplitComplexHomeomorph`. -/
lemma ofSplitComplexHomeomorph_def :
    ofSplitComplexHomeomorph = ofSplitComplexUniformEquiv.toHomeomorph := rfl

@[simp, grind =] theorem ofSplitComplexHomeomorph_apply (z : SplitComplex ℝ) :
    ofSplitComplexHomeomorph z = ofSplitComplex z := rfl

@[simp, grind =] theorem ofSplitComplexHomeomorph_symm_apply (u : RieszSplitComplex) :
    ofSplitComplexHomeomorph.symm u = ofSplitComplex.symm u := rfl

/-- Every element $u \le -2$ in `RieszSplitComplex` is a unit. -/
theorem isUnit_of_le_neg_two {u : RieszSplitComplex} (hu : u ≤ -2) : IsUnit u :=
  Hyperbolic.isUnit_of_le_neg_two hu

/-- Contraction bound in `RieszSplitComplex`: if $u \le -2$, then $\|u^{-1}\| \le 1/2$. -/
theorem norm_ringInverse_le_half_of_le_neg_two {u : RieszSplitComplex} (hu : u ≤ -2) :
    ‖Ring.inverse u‖ ≤ 1 / 2 :=
  hyperbolicNorm_ringInverse_le_half_of_le_neg_two hu

/-- Strict contraction bound in `RieszSplitComplex`: if $u \le -2$, then $\|u^{-1}\| < 1$. -/
theorem norm_ringInverse_lt_one_of_le_neg_two {u : RieszSplitComplex} (hu : u ≤ -2) :
    ‖Ring.inverse u‖ < 1 :=
  hyperbolicNorm_ringInverse_lt_one_of_le_neg_two hu

end RieszSplitComplex

end Papers.arxiv_2207_00355.Hyperbolic
