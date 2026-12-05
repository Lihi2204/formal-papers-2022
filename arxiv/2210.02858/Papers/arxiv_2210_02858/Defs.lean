module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expressions for the exact curved surface area of a hemiellipsoid via
   Mellin-Barnes type contour integration", arXiv:2210.02858 (v1),
   https://arxiv.org/abs/2210.02858. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Appell
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss

/-!
# Appell's First Double Hypergeometric Function $F_1$ and Ellipsoid Surface-Area Definitions

This module sets up the special-function identities and geometric definitions used in
M. A. Pathan, M. I. Qureshi, and Javid Majid,
*Analytical expressions for the exact curved surface area of a hemiellipsoid via Mellin-Barnes
type contour integration* (`arXiv:2210.02858v1`), built directly on the canonical
`Hypergeometric.appellF1` / `Hypergeometric.appellF1Coeff` carriers from
`PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1`:

1. **Appell's double hypergeometric function of the first kind $F_1(a; b_1, b_2; c; x, y)$**:
   ratio form of `Hypergeometric.appellF1Coeff`, identification with the Kampé de Fériet series
   `Hypergeometric.kampeDeFeriet ![a] ![b₁] ![b₂] ![c] ![] ![] x y`, iterated single-variable
   ${}_2F_1$ expansions over `[RCLike 𝕂]`, and polynomial termination when `a = -(L : ℂ)` or
   `b₁ = -(M : ℂ)`, `b₂ = -(N : ℂ)`.
2. **Curved surface area of a graph $z = f(x, y)$ and hemiellipsoids**:
   defined via the canonical Fréchet derivative `fderiv` and Bochner Lebesgue integral over the
   open elliptical projection domains in $\mathbb{R}^2$ for hemiellipsoids aligned along the
   positive $z$-, $y$-, and $x$-axes, together with the three Appell $F_1$ closed-form expressions
   `ellipsoidAreaFormS1`, `ellipsoidAreaFormS2`, and `ellipsoidAreaFormS3`.

## Main declarations

* `Papers.arxiv_2210_02858.appellF1Coeff_eq_div`,
  `Papers.arxiv_2210_02858.appellF1Coeff_eq_kampeDeFerietCoeff`,
  `Papers.arxiv_2210_02858.appellF1_eq_kampeDeFeriet`,
  `Papers.arxiv_2210_02858.appellF1_eq_tsum_ordinaryHypergeometric_right`,
  `Papers.arxiv_2210_02858.appellF1_eq_tsum_ordinaryHypergeometric_left`,
  `Papers.arxiv_2210_02858.appellF1_neg_natCast_first`,
  `Papers.arxiv_2210_02858.appellF1_neg_natCast_second_third`.
* `Papers.arxiv_2210_02858.graphSurfaceArea`, `Papers.arxiv_2210_02858.openEllipseDisk`,
  `Papers.arxiv_2210_02858.openUnitDisk`, `Papers.arxiv_2210_02858.hemiellipsoidZ`,
  `Papers.arxiv_2210_02858.hemiellipsoidY`, `Papers.arxiv_2210_02858.hemiellipsoidX`,
  `Papers.arxiv_2210_02858.hemiellipsoidAreaZ`, `Papers.arxiv_2210_02858.hemiellipsoidAreaY`,
  `Papers.arxiv_2210_02858.hemiellipsoidAreaX`, `Papers.arxiv_2210_02858.ellipsoidTotalArea`.
* `Papers.arxiv_2210_02858.ellipsoidAreaFormS1`, `Papers.arxiv_2210_02858.ellipsoidAreaFormS2`,
  `Papers.arxiv_2210_02858.ellipsoidAreaFormS3`.

## Source correspondence

Corresponds to `ellipsoid.tex` (`arXiv:2210.02858v1`):
* ,  (Section 1): `appellF1Coeff_eq_div`,
  `appellF1_eq_kampeDeFeriet`, `appellF1_eq_tsum_ordinaryHypergeometric_right`,
  `appellF1_eq_tsum_ordinaryHypergeometric_left`.
* Convergence conditions (iv) and (v) (Section 1): `appellF1_neg_natCast_first`,
  `appellF1_neg_natCast_second_third`.
* , ,  (Section 1): `openEllipseDisk`,
  `graphSurfaceArea`.
* , , , , ,
   (Section 3): `hemiellipsoidZ`, `hemiellipsoidY`, `hemiellipsoidX`,
  `hemiellipsoidAreaZ`, `hemiellipsoidAreaY`, `hemiellipsoidAreaX`, `ellipsoidAreaFormS1`,
  `ellipsoidAreaFormS2`, `ellipsoidAreaFormS3`.
*  (Section 4(i)): `ellipsoidTotalArea`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_02858

open Finset MeasureTheory Polynomial Set
open scoped Nat

/-! ### 1. Appell's First Double Hypergeometric Function $F_1$ -/

section AppellF1

/-- Quotient form of `Hypergeometric.appellF1Coeff` over any field `K`. -/
theorem appellF1Coeff_eq_div {K : Type*} [Field K] (a b₁ b₂ c : K) (m n : ℕ) :
    Hypergeometric.appellF1Coeff a b₁ b₂ c m n =
      ((ascPochhammer K (m + n)).eval a * (ascPochhammer K m).eval b₁ *
        (ascPochhammer K n).eval b₂) /
        ((ascPochhammer K (m + n)).eval c * ((m ! : K) * (n ! : K))) := by
  rw [Hypergeometric.appellF1Coeff_apply, div_eq_mul_inv, mul_inv, mul_inv]
  ring

/-- Identification of `Hypergeometric.appellF1Coeff` with the Kampé de Fériet coefficient
`Hypergeometric.kampeDeFerietCoeff ![a] ![b₁] ![b₂] ![c] ![] ![]`. -/
theorem appellF1Coeff_eq_kampeDeFerietCoeff {K : Type*} [Field K] (a b₁ b₂ c : K) (m n : ℕ) :
    Hypergeometric.appellF1Coeff a b₁ b₂ c m n =
      Hypergeometric.kampeDeFerietCoeff ![a] ![b₁] ![b₂] ![c] ![] ![] m n := by
  rw [appellF1Coeff_eq_div, Hypergeometric.kampeDeFerietCoeff_def]
  simp

/-- Identification of Appell's $F_1$ with the Kampé de Fériet bivariate series
`F^{1:1;1}_{1:0;0}`. -/
theorem appellF1_eq_kampeDeFeriet (a b₁ b₂ c x y : ℂ) :
    Hypergeometric.appellF1 a b₁ b₂ c x y =
      Hypergeometric.kampeDeFeriet ![a] ![b₁] ![b₂] ![c] ![] ![] x y := by
  rw [Hypergeometric.appellF1_eq_tsum_prod, Hypergeometric.kampeDeFeriet_def]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  rw [appellF1Coeff_eq_kampeDeFerietCoeff]

private lemma ascPochhammer_eval_add_nat_local {R : Type*} [CommSemiring R] (m n : ℕ) (a : R) :
    (ascPochhammer R (m + n)).eval a =
      (ascPochhammer R m).eval a * (ascPochhammer R n).eval (a + m) := by
  have h1 : (X + (m : R[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ R) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]
  simp

private lemma appellF1Coeff_eq_mul_ordinaryHypergeometricCoefficient {K : Type*} [Field K]
    [CharZero K] (a b₁ b₂ : K) {c : K} (hc : ∀ n : ℕ, c + n ≠ 0) (m n : ℕ) :
    Hypergeometric.appellF1Coeff a b₁ b₂ c m n =
      ((ascPochhammer K m).eval a * (ascPochhammer K m).eval b₁ /
        ((ascPochhammer K m).eval c * (m ! : K))) *
      ordinaryHypergeometricCoefficient (a + m) b₂ (c + m) n := by
  have hcm_ne : (ascPochhammer K m).eval c ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, hkc⟩
    exact hc k (by linear_combination hkc)
  have hcn_ne : (ascPochhammer K n).eval (c + m) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, hkc⟩
    exact hc (m + k) (by push_cast; linear_combination hkc)
  have hm_ne : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hn_ne : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [appellF1Coeff_eq_div, ordinaryHypergeometricCoefficient,
    ascPochhammer_eval_add_nat_local]
  field_simp [hcm_ne, hcn_ne, hm_ne, hn_ne]

/-- Iterated Gauss ${}_2F_1$ expansion of `Hypergeometric.appellF1` with inner variable `y`:
for `‖x‖ < 1`, `‖y‖ < 1`, and `c + n ≠ 0`,
`F₁(a; b₁, b₂; c; x, y) = ∑' m, ((a)_m (b₁)_m / ((c)_m m!)) * x^m * ₂F₁(a + m, b₂; c + m; y)`. -/
theorem appellF1_eq_tsum_ordinaryHypergeometric_right {𝕂 : Type*} [RCLike 𝕂]
    (a b₁ b₂ : 𝕂) {c : 𝕂} (hc : ∀ n : ℕ, c + n ≠ 0) {x y : 𝕂} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Hypergeometric.appellF1 a b₁ b₂ c x y =
      ∑' m : ℕ,
        ((ascPochhammer 𝕂 m).eval a * (ascPochhammer 𝕂 m).eval b₁ /
          ((ascPochhammer 𝕂 m).eval c * (m ! : 𝕂))) * x ^ m *
        ordinaryHypergeometric (a + m) b₂ (c + m) y := by
  rw [Hypergeometric.appellF1_eq_tsum_tsum a b₁ b₂ c hx hy]
  refine tsum_congr fun m ↦ ?_
  have h2f1 := (hasSum_ordinaryHypergeometric (a + m) b₂ (c + m) hy).tsum_eq
  rw [← h2f1, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [appellF1Coeff_eq_mul_ordinaryHypergeometricCoefficient a b₁ b₂ hc m n]
  ring

/-- Iterated Gauss ${}_2F_1$ expansion of `Hypergeometric.appellF1` with inner variable `x`:
for `‖x‖ < 1`, `‖y‖ < 1`, and `c + n ≠ 0`,
`F₁(a; b₁, b₂; c; x, y) = ∑' n, ((a)_n (b₂)_n / ((c)_n n!)) * y^n * ₂F₁(a + n, b₁; c + n; x)`. -/
theorem appellF1_eq_tsum_ordinaryHypergeometric_left {𝕂 : Type*} [RCLike 𝕂]
    (a b₁ b₂ : 𝕂) {c : 𝕂} (hc : ∀ n : ℕ, c + n ≠ 0) {x y : 𝕂} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Hypergeometric.appellF1 a b₁ b₂ c x y =
      ∑' n : ℕ,
        ((ascPochhammer 𝕂 n).eval a * (ascPochhammer 𝕂 n).eval b₂ /
          ((ascPochhammer 𝕂 n).eval c * (n ! : 𝕂))) * y ^ n *
        ordinaryHypergeometric (a + n) b₁ (c + n) x := by
  rw [Hypergeometric.appellF1_symm]
  exact appellF1_eq_tsum_ordinaryHypergeometric_right a b₂ b₁ hc hy hx

/-- Polynomial termination of `Hypergeometric.appellF1` when the first parameter is a nonpositive
integer `a = -(L : ℂ)`: the double series collapses to a finite sum over
`range (L + 1) × range (L + 1)` for all `x, y : ℂ`. -/
theorem appellF1_neg_natCast_first (L : ℕ) (b₁ b₂ c x y : ℂ) :
    Hypergeometric.appellF1 (-(L : ℂ)) b₁ b₂ c x y =
      ∑ m ∈ range (L + 1), ∑ n ∈ range (L + 1),
        Hypergeometric.appellF1Coeff (-(L : ℂ)) b₁ b₂ c m n * x ^ m * y ^ n := by
  rw [appellF1_eq_kampeDeFeriet,
    Hypergeometric.kampeDeFeriet_eq_sum_of_a_neg_natCast (k₀ := 0) (L := L)
      ![b₁] ![b₂] ![c] ![] ![] (by simp) x y]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
  rw [appellF1Coeff_eq_kampeDeFerietCoeff]

/-- Polynomial termination of `Hypergeometric.appellF1` when the second and third parameters are
nonpositive integers `b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)`: the double series collapses to a finite
sum over `range (M + 1) × range (N + 1)` for all `x, y : ℂ`. -/
theorem appellF1_neg_natCast_second_third (a : ℂ) (M N : ℕ) (c x y : ℂ) :
    Hypergeometric.appellF1 a (-(M : ℂ)) (-(N : ℂ)) c x y =
      ∑ m ∈ range (M + 1), ∑ n ∈ range (N + 1),
        Hypergeometric.appellF1Coeff a (-(M : ℂ)) (-(N : ℂ)) c m n * x ^ m * y ^ n := by
  rw [appellF1_eq_kampeDeFeriet,
    Hypergeometric.kampeDeFeriet_eq_sum_of_b_c_neg_natCast (i₀ := 0) (j₀ := 0) (M := M) (N := N)
      ![a] ![c] ![] ![] (by simp) (by simp) x y]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
  rw [appellF1Coeff_eq_kampeDeFerietCoeff]

end AppellF1

/-! ### 2. Curved Surface Area of Graph Surfaces and Hemiellipsoids -/

section GeometryDefs

/-- Curved surface area of a graph $w = f(u, v)$ over a planar projection domain
$\Omega \subseteq \mathbb{R}^2$, given by
$\iint_{\Omega} \sqrt{1 + (\partial_1 f)^2 + (\partial_2 f)^2}\,du\,dv$. -/
def graphSurfaceArea (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p in Ω, Real.sqrt (1 + (fderiv ℝ f p (1, 0)) ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2)

/-- Open elliptical disk $\{(u, v) \in \mathbb{R}^2 : (u/a)^2 + (v/b)^2 < 1\}$. -/
def openEllipseDisk (a b : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 / a) ^ 2 + (p.2 / b) ^ 2 < 1}

/-- Definitional unfolding of `openEllipseDisk`. -/
theorem openEllipseDisk_def (a b : ℝ) :
    openEllipseDisk a b = {p : ℝ × ℝ | (p.1 / a) ^ 2 + (p.2 / b) ^ 2 < 1} := rfl

/-- Open unit disk $\{(u, v) \in \mathbb{R}^2 : u^2 + v^2 < 1\}$. -/
def openUnitDisk : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}

/-- Definitional unfolding of `openUnitDisk`. -/
theorem openUnitDisk_def :
    openUnitDisk = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} := rfl

/-- Upper hemiellipsoid height function $z(x, y) = c\sqrt{1 - x^2/a^2 - y^2/b^2}$ above the
$x$-$y$ plane (axis along $+z$). -/
def hemiellipsoidZ (a b c : ℝ) (p : ℝ × ℝ) : ℝ :=
  c * Real.sqrt (1 - (p.1 / a) ^ 2 - (p.2 / b) ^ 2)

/-- Upper hemiellipsoid graph function $y(x, z) = b\sqrt{1 - x^2/a^2 - z^2/c^2}$ above the
$x$-$z$ plane (axis along $+y$). -/
def hemiellipsoidY (a b c : ℝ) (p : ℝ × ℝ) : ℝ :=
  b * Real.sqrt (1 - (p.1 / a) ^ 2 - (p.2 / c) ^ 2)

/-- Upper hemiellipsoid graph function $x(y, z) = a\sqrt{1 - y^2/b^2 - z^2/c^2}$ above the
$y$-$z$ plane (axis along $+x$). -/
def hemiellipsoidX (a b c : ℝ) (p : ℝ × ℝ) : ℝ :=
  a * Real.sqrt (1 - (p.1 / b) ^ 2 - (p.2 / c) ^ 2)

/-- Curved surface area of the hemiellipsoid $z = c\sqrt{1 - x^2/a^2 - y^2/b^2}$ above the
$x$-$y$ plane. -/
def hemiellipsoidAreaZ (a b c : ℝ) : ℝ :=
  graphSurfaceArea (openEllipseDisk a b) (hemiellipsoidZ a b c)

/-- Curved surface area of the hemiellipsoid $y = b\sqrt{1 - x^2/a^2 - z^2/c^2}$ above the
$x$-$z$ plane. -/
def hemiellipsoidAreaY (a b c : ℝ) : ℝ :=
  graphSurfaceArea (openEllipseDisk a c) (hemiellipsoidY a b c)

/-- Curved surface area of the hemiellipsoid $x = a\sqrt{1 - y^2/b^2 - z^2/c^2}$ above the
$y$-$z$ plane. -/
def hemiellipsoidAreaX (a b c : ℝ) : ℝ :=
  graphSurfaceArea (openEllipseDisk b c) (hemiellipsoidX a b c)

/-- Definitional unfolding of `hemiellipsoidAreaX`. -/
theorem hemiellipsoidAreaX_def (a b c : ℝ) :
    hemiellipsoidAreaX a b c = graphSurfaceArea (openEllipseDisk b c) (hemiellipsoidX a b c) := rfl

/-- Total curved surface area of the complete ellipsoid $x^2/a^2 + y^2/b^2 + z^2/c^2 = 1$,
equal to twice the curved surface area of the upper hemiellipsoid. -/
def ellipsoidTotalArea (a b c : ℝ) : ℝ :=
  2 * hemiellipsoidAreaZ a b c

/-- Definitional unfolding of `ellipsoidTotalArea`. -/
theorem ellipsoidTotalArea_def (a b c : ℝ) :
    ellipsoidTotalArea a b c = 2 * hemiellipsoidAreaZ a b c := rfl

/-- First Appell $F_1$ closed-form expression for the curved surface area of a hemiellipsoid:
$\frac{2\pi b^2 c^2}{a^2} F_1(2; \frac{1}{2}, \frac{1}{2}; \frac{3}{2}; 1 - b^2/a^2, 1 - c^2/a^2)$.
-/
def ellipsoidAreaFormS1 (a b c : ℝ) : ℝ :=
  (2 * Real.pi * b ^ 2 * c ^ 2 / a ^ 2) *
    Hypergeometric.appellF1 2 (1 / 2) (1 / 2) (3 / 2)
      (1 - b ^ 2 / a ^ 2) (1 - c ^ 2 / a ^ 2)

/-- Definitional unfolding of `ellipsoidAreaFormS1`. -/
theorem ellipsoidAreaFormS1_def (a b c : ℝ) :
    ellipsoidAreaFormS1 a b c =
      (2 * Real.pi * b ^ 2 * c ^ 2 / a ^ 2) *
        Hypergeometric.appellF1 2 (1 / 2) (1 / 2) (3 / 2)
          (1 - b ^ 2 / a ^ 2) (1 - c ^ 2 / a ^ 2) := rfl

/-- Second Appell $F_1$ closed-form expression for the curved surface area of a hemiellipsoid:
$\frac{2\pi a^2 c^2}{b^2} F_1(2; \frac{1}{2}, \frac{1}{2}; \frac{3}{2}; 1 - c^2/b^2, 1 - a^2/b^2)$.
-/
def ellipsoidAreaFormS2 (a b c : ℝ) : ℝ :=
  (2 * Real.pi * a ^ 2 * c ^ 2 / b ^ 2) *
    Hypergeometric.appellF1 2 (1 / 2) (1 / 2) (3 / 2)
      (1 - c ^ 2 / b ^ 2) (1 - a ^ 2 / b ^ 2)

/-- Definitional unfolding of `ellipsoidAreaFormS2`. -/
theorem ellipsoidAreaFormS2_def (a b c : ℝ) :
    ellipsoidAreaFormS2 a b c =
      (2 * Real.pi * a ^ 2 * c ^ 2 / b ^ 2) *
        Hypergeometric.appellF1 2 (1 / 2) (1 / 2) (3 / 2)
          (1 - c ^ 2 / b ^ 2) (1 - a ^ 2 / b ^ 2) := rfl

/-- Third Appell $F_1$ closed-form expression for the curved surface area of a hemiellipsoid:
$\frac{\pi^2 a^2 c^2}{2b\sqrt{a^2 - b^2}}
F_1(\frac{1}{2}; \frac{3}{2}, \frac{1}{2}; 1; \frac{b^2 - c^2}{b^2}, \frac{b^2 - c^2}{b^2 - a^2})
- \frac{2\pi a^2 b^2 c^2}{3(a^2 - b^2)^2}
F_1(2; \frac{3}{2}, \frac{1}{2}; \frac{5}{2}; \frac{b^2}{b^2 - a^2}, \frac{b^2 - c^2}{b^2 - a^2})$.
-/
def ellipsoidAreaFormS3 (a b c : ℝ) : ℝ :=
  (Real.pi ^ 2 * a ^ 2 * c ^ 2 / (2 * b * Real.sqrt (a ^ 2 - b ^ 2))) *
    Hypergeometric.appellF1 (1 / 2) (3 / 2) (1 / 2) 1
      ((b ^ 2 - c ^ 2) / b ^ 2) ((b ^ 2 - c ^ 2) / (b ^ 2 - a ^ 2)) -
  (2 * Real.pi * a ^ 2 * b ^ 2 * c ^ 2 / (3 * (a ^ 2 - b ^ 2) ^ 2)) *
    Hypergeometric.appellF1 2 (3 / 2) (1 / 2) (5 / 2)
      (b ^ 2 / (b ^ 2 - a ^ 2)) ((b ^ 2 - c ^ 2) / (b ^ 2 - a ^ 2))

/-- Definitional unfolding of `ellipsoidAreaFormS3`. -/
theorem ellipsoidAreaFormS3_def (a b c : ℝ) :
    ellipsoidAreaFormS3 a b c =
      (Real.pi ^ 2 * a ^ 2 * c ^ 2 / (2 * b * Real.sqrt (a ^ 2 - b ^ 2))) *
        Hypergeometric.appellF1 (1 / 2) (3 / 2) (1 / 2) 1
          ((b ^ 2 - c ^ 2) / b ^ 2) ((b ^ 2 - c ^ 2) / (b ^ 2 - a ^ 2)) -
      (2 * Real.pi * a ^ 2 * b ^ 2 * c ^ 2 / (3 * (a ^ 2 - b ^ 2) ^ 2)) *
        Hypergeometric.appellF1 2 (3 / 2) (1 / 2) (5 / 2)
          (b ^ 2 / (b ^ 2 - a ^ 2)) ((b ^ 2 - c ^ 2) / (b ^ 2 - a ^ 2)) := rfl

end GeometryDefs

end Papers.arxiv_2210_02858
