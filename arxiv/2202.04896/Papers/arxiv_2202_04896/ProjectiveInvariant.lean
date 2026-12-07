module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gora Adj, Jesús-Javier Chi-Domínguez,
   Víctor Mateu, Francisco Rodríguez-Henríquez, "Faulty isogenies: a new kind of leakage",
   arXiv:2202.04896v2, https://arxiv.org/abs/2202.04896. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Coordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Ring

/-!
# An $\mathbb{F}_p$-Invariant on Projective Representations of Montgomery Curves

This module formalizes the quadratic extension $\mathbb{F}_{p^2} = \mathbb{F}_p[i]/(i^2 + 1)$
as `QuadraticAlgebra K (-1) 0` (working over any base field $K$ in which $-1$ is not a square
and $\mathrm{char}(K) \neq 2$, in particular $\mathbb{F}_p$ with $p \equiv 3 \pmod{4}$), the
projective Montgomery curve-coefficient representation
$(\alpha : \beta) = (\tilde{A} + 2C : \tilde{A} - 2C)$ where $A = \tilde{A}/C$, the affine
expansion formula, the characterization of affine $A$-coefficients in the base field, the
real-part projection invariance (`Lemma 1` / `lemma:curve`), its extension to projective
$x$-coordinates of points (`Remark 1` / `remark:point`), and explicit counterexamples showing
where the paper's stated equivalence requires non-degeneracy side conditions ($a \neq c$ in
`lemma:curve` and $z_0 \neq 0$ in `remark:point`), as well as the Montgomery $j$-invariant
formula (`eq:jinvariant`).

## Main declarations

* `QuadExt`: the quadratic extension $K[i]/(i^2 + 1)$ realized as
  `QuadraticAlgebra K (-1) 0`.
* `isBaseField`: predicate asserting that an element of `QuadExt K` lies in the
  base field $K$ (equivalently, its imaginary part is zero).
* `projCoeffToAffine`: the affine Montgomery $A$-coefficient
  $2(\alpha + \beta) / (\alpha - \beta)$ associated to a projective curve coefficient
  $(\alpha : \beta) = (\tilde{A} + 2C : \tilde{A} - 2C)$.
* `projCoeffToAffine_eq_real_imag`: expanded real/imaginary formula corresponding to
  Equation (6) (`eqs:coeffs:three`).
* `isBaseField_projCoeffToAffine_iff`: $A \in K \iff 4(ad - bc) = 0 \iff ad = bc$.
* `projCoeffToAffine_realPart_eq`: `lemma:curve` — when $A \in K$ and $a \neq c$,
  zeroing the imaginary parts $(a + ib : c + id) \mapsto (a : c)$ preserves the affine
  $A$-coefficient.
* `projCoeffToAffine_realPart_eq_iff`: exact biconditional equivalence
  (matching the proof of `lemma:curve`) under $a \neq c$.
* `projCoeffToAffine_realPart_counterexample_eq`: counterexample showing that when
  $a = c$ (with $b \neq d$), $(a + ib : c + id)$ can represent an affine coefficient in
  $\mathbb{F}_p$ while $(a : c)$ degenerates ($a - c = 0$, representing $C = 0$).
* `projPoint_realPart_eq_iff`: `remark:point` — for projective $x$-coordinates
  $(x_0 + ix_1 : z_0 + iz_1)$ with $z_0 \neq 0$, equality of affine $x$-coordinates with
  $(x_0 : z_0)$ holds iff $x_0 z_1 = z_0 x_1$.
* `model_j_eq`: the Montgomery $j$-invariant is $256(A^2 - 3)^3 / (A^2 - 4)$
  (with `j_invariant_typo_counterexample` against `eq:jinvariant`).

## Source correspondence

* `preliminaries.tex` (`eq:jinvariant`): `model_j_eq`,
  `model_six_j_eq`, `j_invariant_typo_counterexample`.
* `analysis.tex` (`eqs:coeffs:three`): `projCoeffToAffine_eq_real_imag`,
  `isBaseField_projCoeffToAffine_iff`.
* `analysis.tex` (`lemma:curve`): `projCoeffToAffine_realPart_eq`,
  `projCoeffToAffine_realPart_eq_iff`,
  `projCoeffToAffine_realPart_counterexample_eq`.
* `analysis.tex` (`remark:point`): `projPoint_realPart_eq_iff`,
  `isBaseField_projPoint_div_iff`,
  `projPoint_realPart_counterexample_z0_zero`.
-/

public section

namespace Papers.arxiv_2202_04896

open QuadraticAlgebra WeierstrassCurve TauCeti.Montgomery

/-! ### Quadratic extension `K[i]/(i^2 + 1)` -/

/-- The quadratic extension `K[i] / (i² + 1)` over a commutative ring `K`, realized as
Mathlib's `QuadraticAlgebra K (-1) 0`. When `K` is a field with `[Fact (¬ IsSquare (-1 : K))]`
(in particular `𝔽_p` for any prime `p ≡ 3 (mod 4)`), Mathlib automatically synthesizes
`Field (QuadExt K)`. -/
@[nolint defsWithUnderscore]
abbrev QuadExt (K : Type*) [CommRing K] : Type _ :=
  QuadraticAlgebra K (-1) 0

section QuadExtBasic

variable {K : Type*} [Field K]

/-- An element `z : QuadExt K` lies in the base field `K` iff its imaginary part vanishes. -/
@[nolint defsWithUnderscore]
def isBaseField (z : QuadExt K) : Prop :=
  z.im = 0

/-- Unfolding lemma for `isBaseField`. -/
theorem isBaseField_def (z : QuadExt K) : isBaseField z ↔ z.im = 0 :=
  Iff.rfl

/-- An element of `QuadExt K` satisfies `isBaseField` iff it lies in the range of
`algebraMap K (QuadExt K)`. -/
theorem isBaseField_iff_mem_range (z : QuadExt K) :
    isBaseField z ↔ z ∈ Set.range (algebraMap K (QuadExt K)) := by
  constructor
  · intro hz
    refine ⟨z.re, ?_⟩
    ext
    · simp
    · simpa [isBaseField] using hz.symm
  · rintro ⟨r, rfl⟩
    simp [isBaseField]

/-- Every base-field scalar embedded via `algebraMap` lies in the base field. -/
@[simp]
theorem isBaseField_algebraMap (r : K) : isBaseField (algebraMap K (QuadExt K) r) := by
  simp [isBaseField]

/-- The norm on `QuadExt K` is `re² + im²`. -/
theorem norm_eq_sq_add_sq (z : QuadExt K) :
    QuadraticAlgebra.norm z = z.re ^ 2 + z.im ^ 2 := by
  simp [QuadraticAlgebra.norm_def]
  ring

/-- In a field `K` where `-1` is not a square, `x² + y² = 0` iff `x = 0 ∧ y = 0`. -/
theorem sq_add_sq_eq_zero_iff (hnsq : ¬ IsSquare (-1 : K)) {x y : K} :
    x ^ 2 + y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    by_cases hy : y = 0
    · subst hy
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        sq_eq_zero_iff] at h
      exact ⟨h, rfl⟩
    · exfalso
      apply hnsq
      refine ⟨x / y, ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hy)]
      linear_combination -h
  · rintro ⟨rfl, rfl⟩
    ring

/-- The imaginary-part zeroing projection `(a + ib) ↦ a` as a map `QuadExt K → QuadExt K`. -/
@[nolint defsWithUnderscore]
def zeroImag (z : QuadExt K) : QuadExt K :=
  ⟨z.re, 0⟩

/-- Unfolding lemma for `zeroImag`. -/
theorem zeroImag_def (z : QuadExt K) : zeroImag z = ⟨z.re, 0⟩ := by
  rfl

@[simp, grind =]
theorem re_zeroImag (z : QuadExt K) : (zeroImag z).re = z.re := by
  rw [zeroImag_def]

@[simp, grind =]
theorem im_zeroImag (z : QuadExt K) : (zeroImag z).im = 0 := by
  rw [zeroImag_def]

@[simp]
theorem isBaseField_zeroImag (z : QuadExt K) : isBaseField (zeroImag z) := by
  rw [isBaseField_def, im_zeroImag]

@[simp]
theorem zeroImag_eq_self_iff (z : QuadExt K) : zeroImag z = z ↔ isBaseField z := by
  constructor
  · intro h
    have := congr_arg QuadraticAlgebra.im h
    simpa [isBaseField] using this.symm
  · intro h
    ext
    · simp
    · rw [im_zeroImag]
      exact (isBaseField_def z |>.mp h).symm

end QuadExtBasic

/-! ### Projective Montgomery curve-coefficient representation (`subsec:projective`) -/

section ProjectiveCoeff

/-- Given a projective curve coefficient `(α : β) = (Ã + 2C : Ã - 2C)` over a field `L`,
the associated affine Montgomery `A`-coefficient is `A = Ã / C = 2(α + β) / (α - β)`. -/
@[nolint defsWithUnderscore]
def projCoeffToAffine {L : Type*} [Field L] (α β : L) : L :=
  2 * (α + β) / (α - β)

/-- Unfolding lemma for `projCoeffToAffine`. -/
theorem projCoeffToAffine_def {L : Type*} [Field L] (α β : L) :
    projCoeffToAffine α β = 2 * (α + β) / (α - β) := by
  rfl

/-- Recovering `A = Ã / C` from `(Ã + 2C, Ã - 2C)` when `2 ≠ 0` and `C ≠ 0`. -/
theorem projCoeffToAffine_add_two_sub_two {L : Type*} [Field L]
    (h2 : (2 : L) ≠ 0) {A_tilde C : L} (hC : C ≠ 0) :
    projCoeffToAffine (A_tilde + 2 * C) (A_tilde - 2 * C) = A_tilde / C := by
  rw [projCoeffToAffine_def]
  have hden : (A_tilde + 2 * C) - (A_tilde - 2 * C) = 4 * C := by ring
  have hnum : 2 * ((A_tilde + 2 * C) + (A_tilde - 2 * C)) = 4 * A_tilde := by ring
  rw [hden, hnum]
  have h4 : (4 : L) ≠ 0 := by
    have : (4 : L) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  field_simp [h4, hC]

/-- Scaling invariance of the projective representation `(α : β)` by any nonzero `λ`. -/
@[simp]
theorem projCoeffToAffine_mul_left {L : Type*} [Field L] {lam : L} (hlam : lam ≠ 0) (α β : L) :
    projCoeffToAffine (lam * α) (lam * β) = projCoeffToAffine α β := by
  rw [projCoeffToAffine_def, projCoeffToAffine_def]
  have h1 : 2 * (lam * α + lam * β) = lam * (2 * (α + β)) := by ring
  have h2 : lam * α - lam * β = lam * (α - β) := by ring
  rw [h1, h2, mul_div_mul_left _ _ hlam]

section QuadExtField

variable {K : Type*} [Field K]

/-- **Equation (6) (`eqs:coeffs:three`)**: for `α = a + ib` and `β = c + id` in `QuadExt K`
with `α ≠ β` and `-1` not a square in `K`, the affine Montgomery `A`-coefficient is
`((2(a² + b²) - 2(c² + d²)) + 4(ad - bc)i) / ((a - c)² + (b - d)²)`. -/
theorem projCoeffToAffine_eq_real_imag
    (a b c d : K) [Fact (¬ IsSquare (-1 : K))] (hne : (⟨a, b⟩ : QuadExt K) ≠ ⟨c, d⟩) :
    projCoeffToAffine (⟨a, b⟩ : QuadExt K) ⟨c, d⟩ =
      ⟨(2 * (a ^ 2 + b ^ 2) - 2 * (c ^ 2 + d ^ 2)) / ((a - c) ^ 2 + (b - d) ^ 2),
       (4 * (a * d - b * c)) / ((a - c) ^ 2 + (b - d) ^ 2)⟩ := by
  have hnsq : ¬ IsSquare (-1 : K) := Fact.out
  have hsub : (⟨a, b⟩ : QuadExt K) - ⟨c, d⟩ ≠ 0 := sub_ne_zero.mpr hne
  have hden : (a - c) ^ 2 + (b - d) ^ 2 ≠ 0 := by
    intro h0
    obtain ⟨hac, hbd⟩ := (sq_add_sq_eq_zero_iff hnsq).mp h0
    apply hne
    ext
    · exact sub_eq_zero.mp hac
    · exact sub_eq_zero.mp hbd
  rw [projCoeffToAffine_def, div_eq_iff hsub]
  ext
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat]
    field_simp [hden]
    ring
  · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat]
    field_simp [hden]
    ring

/-- **Base-field criterion (consequence of Equation (6))**: for `α = a + ib ≠ c + id = β`
in `QuadExt K` with `2 ≠ 0` and `-1` not a square in `K`, the affine Montgomery coefficient
`projCoeffToAffine α β` lies in the base field `K` if and only if `4(ad - bc) = 0`, equivalently
`ad = bc`. -/
theorem isBaseField_projCoeffToAffine_iff
    (a b c d : K) [Fact (¬ IsSquare (-1 : K))] (h2 : (2 : K) ≠ 0)
    (hne : (⟨a, b⟩ : QuadExt K) ≠ ⟨c, d⟩) :
    isBaseField (projCoeffToAffine (⟨a, b⟩ : QuadExt K) ⟨c, d⟩) ↔ a * d = b * c := by
  have hnsq : ¬ IsSquare (-1 : K) := Fact.out
  have hden : (a - c) ^ 2 + (b - d) ^ 2 ≠ 0 := by
    intro h0
    obtain ⟨hac, hbd⟩ := (sq_add_sq_eq_zero_iff hnsq).mp h0
    exact hne (by ext <;> exact sub_eq_zero.mp ‹_›)
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  rw [projCoeffToAffine_eq_real_imag a b c d hne, isBaseField_def]
  simp only [div_eq_zero_iff, hden, or_false, mul_eq_zero, h4, false_or, sub_eq_zero]

/-- **Lemma 1 (`lemma:curve`)**: if a projective curve coefficient `(a + ib : c + id)` defines
an affine Montgomery `A`-coefficient in `K` and `a ≠ c` (so that `(a : c)` is a valid projective
coefficient with nonzero denominator), then zeroing the imaginary parts to `(a : c)` produces the
exact same affine Montgomery `A`-coefficient. -/
theorem projCoeffToAffine_realPart_eq
    (a b c d : K) [Fact (¬ IsSquare (-1 : K))] (h2 : (2 : K) ≠ 0) (hac : a ≠ c)
    (hbase : isBaseField (projCoeffToAffine (⟨a, b⟩ : QuadExt K) ⟨c, d⟩)) :
    projCoeffToAffine (zeroImag (⟨a, b⟩ : QuadExt K)) (zeroImag ⟨c, d⟩) =
      projCoeffToAffine (⟨a, b⟩ : QuadExt K) ⟨c, d⟩ := by
  have hnsq : ¬ IsSquare (-1 : K) := Fact.out
  have hne : (⟨a, b⟩ : QuadExt K) ≠ ⟨c, d⟩ := fun h ↦
    hac (congr_arg QuadraticAlgebra.re h)
  have hne0 : (zeroImag (⟨a, b⟩ : QuadExt K)) ≠ zeroImag ⟨c, d⟩ := fun h ↦
    hac (congr_arg QuadraticAlgebra.re h)
  have had : a * d = b * c :=
    (isBaseField_projCoeffToAffine_iff a b c d h2 hne).mp hbase
  have hden : (a - c) ^ 2 + (b - d) ^ 2 ≠ 0 := by
    intro h0
    exact hac (sub_eq_zero.mp ((sq_add_sq_eq_zero_iff hnsq).mp h0).1)
  have hac_sub : a - c ≠ 0 := sub_ne_zero.mpr hac
  rw [zeroImag_def, zeroImag_def,
    projCoeffToAffine_eq_real_imag a 0 c 0 hne0,
    projCoeffToAffine_eq_real_imag a b c d hne]
  ext
  · change (2 * (a ^ 2 + 0 ^ 2) - 2 * (c ^ 2 + 0 ^ 2)) / ((a - c) ^ 2 + (0 - 0) ^ 2) =
      (2 * (a ^ 2 + b ^ 2) - 2 * (c ^ 2 + d ^ 2)) / ((a - c) ^ 2 + (b - d) ^ 2)
    have hden0 : (a - c) ^ 2 + (0 - 0 : K) ^ 2 ≠ 0 := by
      simpa using pow_ne_zero 2 hac_sub
    field_simp [hden0, hden]
    linear_combination -2 * (a - c) * (b - d) * had
  · change (4 * (a * 0 - 0 * c)) / ((a - c) ^ 2 + (0 - 0) ^ 2) =
      (4 * (a * d - b * c)) / ((a - c) ^ 2 + (b - d) ^ 2)
    rw [had]
    ring

/-- **Biconditional form of Lemma 1 (`lemma:curve`)**: when `a ≠ c`, the affine coefficient of
`(a : c)` equals the affine coefficient of `(a + ib : c + id)` if and only if `a * d = b * c`
(equivalently, the affine coefficient lies in `K`). -/
theorem projCoeffToAffine_realPart_eq_iff
    (a b c d : K) [Fact (¬ IsSquare (-1 : K))] (h2 : (2 : K) ≠ 0) (hac : a ≠ c) :
    projCoeffToAffine (zeroImag (⟨a, b⟩ : QuadExt K)) (zeroImag ⟨c, d⟩) =
      projCoeffToAffine (⟨a, b⟩ : QuadExt K) ⟨c, d⟩ ↔ a * d = b * c := by
  have hne : (⟨a, b⟩ : QuadExt K) ≠ ⟨c, d⟩ := fun h ↦
    hac (congr_arg QuadraticAlgebra.re h)
  constructor
  · intro heq
    have hbase : isBaseField (projCoeffToAffine (⟨a, b⟩ : QuadExt K) ⟨c, d⟩) := by
      rw [← heq]
      have hne0 : (zeroImag (⟨a, b⟩ : QuadExt K)) ≠ zeroImag ⟨c, d⟩ := fun h ↦
        hac (congr_arg QuadraticAlgebra.re h)
      rw [zeroImag_def, zeroImag_def,
        projCoeffToAffine_eq_real_imag a 0 c 0 hne0, isBaseField_def]
      simp
    exact (isBaseField_projCoeffToAffine_iff a b c d h2 hne).mp hbase
  · intro had
    exact projCoeffToAffine_realPart_eq a b c d h2 hac
      ((isBaseField_projCoeffToAffine_iff a b c d h2 hne).mpr had)

/-- **Fault-detection contrapositive of Lemma 1**: if `a ≠ c` and `projCoeffToAffine (a+ib) (c+id)`
does not lie in `K`, then zeroing the imaginary parts strictly changes the affine Montgomery
`A`-coefficient. -/
theorem projCoeffToAffine_realPart_ne_of_not_isBaseField
    (a b c d : K) [Fact (¬ IsSquare (-1 : K))] (h2 : (2 : K) ≠ 0) (hac : a ≠ c)
    (hnot : ¬ isBaseField (projCoeffToAffine (⟨a, b⟩ : QuadExt K) ⟨c, d⟩)) :
    projCoeffToAffine (zeroImag (⟨a, b⟩ : QuadExt K)) (zeroImag ⟨c, d⟩) ≠
      projCoeffToAffine (⟨a, b⟩ : QuadExt K) ⟨c, d⟩ := by
  intro heq
  have hne : (⟨a, b⟩ : QuadExt K) ≠ ⟨c, d⟩ := fun h ↦
    hac (congr_arg QuadraticAlgebra.re h)
  have had := (projCoeffToAffine_realPart_eq_iff a b c d h2 hac).mp heq
  exact hnot ((isBaseField_projCoeffToAffine_iff a b c d h2 hne).mpr had)

/-! ### Projective point `x`-coordinates (`remark:point`) -/

/-- **Remark 1 (`remark:point`)**: for a projective point `(x₀ + ix₁ : z₀ + iz₁)` over `QuadExt K`
with `z₀ ≠ 0` and `-1` not a square in `K`, the affine `x`-coordinate `x₀ / z₀` of `(x₀ : z₀)`
equals `(x₀ + ix₁) / (z₀ + iz₁)` if and only if `x₀ z₁ = z₀ x₁`. -/
theorem projPoint_realPart_eq_iff
    (x₀ x₁ z₀ z₁ : K) [Fact (¬ IsSquare (-1 : K))] (hz₀ : z₀ ≠ 0) :
    (⟨x₀, 0⟩ : QuadExt K) / ⟨z₀, 0⟩ = (⟨x₀, x₁⟩ : QuadExt K) / ⟨z₀, z₁⟩ ↔
      x₀ * z₁ = z₀ * x₁ := by
  have hz_ne : (⟨z₀, z₁⟩ : QuadExt K) ≠ 0 := fun h ↦
    hz₀ (congr_arg QuadraticAlgebra.re h)
  have hz0_ne : (⟨z₀, 0⟩ : QuadExt K) ≠ 0 := fun h ↦
    hz₀ (congr_arg QuadraticAlgebra.re h)
  rw [div_eq_div_iff hz0_ne hz_ne]
  constructor
  · intro h
    have him := congr_arg QuadraticAlgebra.im h
    simpa [QuadraticAlgebra.im_mul, mul_comm] using him
  · intro h
    ext
    · simp [QuadraticAlgebra.re_mul]
    · simp only [QuadraticAlgebra.im_mul, zero_mul, mul_zero, add_zero, zero_add]
      linear_combination h

/-- **Remark 1 (`remark:point`), base-field equivalence**: for `z₀ + iz₁ ≠ 0` and `-1` not a
square in `K`, `(x₀ + ix₁) / (z₀ + iz₁)` lies in `K` if and only if `x₀ z₁ = z₀ x₁`. -/
theorem isBaseField_projPoint_div_iff
    (x₀ x₁ z₀ z₁ : K) [Fact (¬ IsSquare (-1 : K))] (hz : (⟨z₀, z₁⟩ : QuadExt K) ≠ 0) :
    isBaseField ((⟨x₀, x₁⟩ : QuadExt K) / ⟨z₀, z₁⟩) ↔ x₀ * z₁ = z₀ * x₁ := by
  have hnsq : ¬ IsSquare (-1 : K) := Fact.out
  have hden : z₀ ^ 2 + z₁ ^ 2 ≠ 0 := by
    intro h0
    obtain ⟨h1, h2⟩ := (sq_add_sq_eq_zero_iff hnsq).mp h0
    exact hz (by ext <;> assumption)
  have hdiv : (⟨x₀, x₁⟩ : QuadExt K) / ⟨z₀, z₁⟩ =
      ⟨(x₀ * z₀ + x₁ * z₁) / (z₀ ^ 2 + z₁ ^ 2),
       (x₁ * z₀ - x₀ * z₁) / (z₀ ^ 2 + z₁ ^ 2)⟩ := by
    rw [div_eq_iff hz]
    ext
    · simp only [QuadraticAlgebra.re_mul]
      field_simp [hden]
      ring
    · simp only [QuadraticAlgebra.im_mul]
      field_simp [hden]
      ring
  rw [hdiv, isBaseField_def]
  simp only [div_eq_zero_iff, hden, or_false, sub_eq_zero]
  constructor <;> intro h <;> linear_combination -h

end QuadExtField

end ProjectiveCoeff

section PairCross

variable {K : Type*} [Field K]

/-- **Connection to `TauCeti.Montgomery.Pair`**: for a `Pair (QuadExt K)`, zeroing the
imaginary parts of both coordinates preserves the projective `x`-coordinate whenever the
cross-determinant `p.x.re * p.z.im = p.z.re * p.x.im` vanishes. -/
theorem pair_realPart_cross_eq_zero_iff (p : Pair (QuadExt K)) :
    (Pair.mk (zeroImag p.x) (zeroImag p.z)).cross p = 0 ↔
      p.x.re * p.z.im = p.z.re * p.x.im := by
  rw [Pair.cross_def]
  constructor
  · intro h
    have him := congr_arg QuadraticAlgebra.im h
    simp only [zeroImag, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.im_zero, zero_mul, mul_zero, add_zero, sub_eq_zero] at him
    linear_combination him
  · intro h
    ext
    · simp only [zeroImag, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.re_zero, mul_zero, zero_mul, add_zero, sub_eq_zero]
    · simp only [zeroImag, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.im_zero, zero_mul, mul_zero, add_zero, sub_eq_zero]
      linear_combination h

end PairCross

/-! ### Montgomery $j$-invariant (`eq:jinvariant`) -/

section JInvariant

/-- **The true $j$-invariant of a Montgomery curve** `B y² = x³ + A x² + x` (represented via
`TauCeti.Montgomery.model A B`): `j(E) = 256 (A² - 3)³ / (A² - 4)`. -/
theorem model_j_eq {K : Type*} [Field K] (A B : K) [(model A B).IsElliptic] :
    (model A B).j = 256 * (A ^ 2 - 3) ^ 3 / (A ^ 2 - 4) := by
  have hB : B ≠ 0 := ((isElliptic_model_iff_ne_zero (A := A) (B := B)).mp inferInstance).2.1
  have h2 : (2 : K) ≠ 0 := ((isElliptic_model_iff_ne_zero (A := A) (B := B)).mp inferInstance).1
  have hA : A ^ 2 - 4 ≠ 0 := sub_ne_zero.mpr
    ((isElliptic_model_iff_ne_zero (A := A) (B := B)).mp inferInstance).2.2
  have hΔ : (model A B).Δ ≠ 0 := by
    rw [model_Δ]
    have h16 : (16 : K) ≠ 0 := by
      have : (16 : K) = 2 ^ 4 := by norm_num
      rw [this]
      exact pow_ne_zero 4 h2
    exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 6 hB)) hA
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
  simp only [model_c₄, model_Δ] at hΔ ⊢
  field_simp [h2, hB, hA]
  ring

/-- For the SIDH starting curve `E : y² = x³ + 6x² + x` (`A = 6, B = 1`), the $j$-invariant is
`287496` whenever `E` is elliptic (in particular over `𝔽_p` and `𝔽_{p²}` for `p > 3`). -/
theorem model_six_j_eq (K : Type*) [Field K] [(model (6 : K) 1).IsElliptic] :
    (model (6 : K) 1).j = 287496 := by
  have hA : ((6 : K) ^ 2 - 4) ≠ 0 := sub_ne_zero.mpr
    ((isElliptic_model_iff_ne_zero (A := (6 : K)) (B := (1 : K))).mp inferInstance).2.2
  rw [model_j_eq, div_eq_iff hA]
  norm_num

end JInvariant

/-! ### Counterexamples documenting exact side conditions in `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- `11` is prime (smallest SIDH prime `11 = 2² · 3 - 1`). -/
local instance instFactNatPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- `-1` is not a square in `ZMod 11` (the smallest SIDH prime `p = 2² · 3 - 1 = 11`). -/
local instance instFactNotIsSquareNegOneZMod11 : Fact (¬ IsSquare (-1 : ZMod 11)) :=
  ⟨by decide⟩

/-- **Counterexample to `eq:jinvariant` (`preliminaries.tex`)**: on the paper's own starting curve
`E : y² = x³ + 6x² + x` over `𝔽₁₁` (where `11 = 2² · 3 - 1 > 3` is an SIDH prime),
`model 6 1` is elliptic with `j = 287496 ≡ 0 (mod 11)`, whereas the printed formula
`256 (A² - 2)³ / (A² - 4)` evaluates to `314432 ≡ 8 (mod 11) ≠ 0 (mod 11)`. -/
theorem j_invariant_typo_counterexample :
    ∃ (hEll : (model (6 : ZMod 11) 1).IsElliptic),
      @WeierstrassCurve.j _ _ (model (6 : ZMod 11) 1) hEll ≠
        256 * ((6 : ZMod 11) ^ 2 - 2) ^ 3 / ((6 : ZMod 11) ^ 2 - 4) := by
  have hEll : (model (6 : ZMod 11) 1).IsElliptic := by
    rw [isElliptic_model_iff_ne_zero]
    decide
  refine ⟨hEll, ?_⟩
  rw [@model_j_eq (ZMod 11) _ 6 1 hEll]
  intro h
  have hden : ((6 : ZMod 11) ^ 2 - 4) ≠ 0 := by decide
  rw [div_eq_div_iff hden hden] at h
  revert h
  decide

/-- **Counterexample showing `a ≠ c` is needed in `lemma:curve` (`analysis.tex`)**: over `𝔽₁₁`
(`p = 2² · 3 - 1`), the projective pair `(0 + 2i : 0 + 1i) = (2i : i)` is a valid projective
representation of the paper's own starting curve `E : y² = x³ + 6x² + x` (`A = 6 ∈ 𝔽₁₁`),
since `2(2i + i)/(2i - i) = 6i/i = 6`, yet its real-part projection `(a : c) = (0 : 0)` has
`a = c` and is not a valid projective curve coefficient (its denominator `a - c = 0`, so
`projCoeffToAffine 0 0 = 0 ≠ 6`). -/
theorem projCoeffToAffine_realPart_counterexample_eq :
    let α : QuadExt (ZMod 11) := ⟨0, 2⟩
    let β : QuadExt (ZMod 11) := ⟨0, 1⟩
    α ≠ β ∧
    projCoeffToAffine α β = algebraMap (ZMod 11) (QuadExt (ZMod 11)) 6 ∧
    isBaseField (projCoeffToAffine α β) ∧
    zeroImag α = zeroImag β ∧
    projCoeffToAffine (zeroImag α) (zeroImag β) ≠ projCoeffToAffine α β := by
  have hne : (⟨0, 2⟩ : QuadExt (ZMod 11)) ≠ ⟨0, 1⟩ := by decide
  have hval : projCoeffToAffine (⟨0, 2⟩ : QuadExt (ZMod 11)) ⟨0, 1⟩ =
      algebraMap (ZMod 11) (QuadExt (ZMod 11)) 6 := by
    rw [projCoeffToAffine_def, div_eq_iff (sub_ne_zero.mpr hne)]
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub,
        QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im]
      decide
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub,
        QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im]
      decide
  refine ⟨hne, hval, ?_, rfl, ?_⟩
  · rw [hval]
    exact isBaseField_algebraMap 6
  · rw [hval, zeroImag_def, zeroImag_def, projCoeffToAffine_def, sub_self, div_zero]
    intro h
    have hre := congr_arg QuadraticAlgebra.re h
    simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.algebraMap_re] at hre
    revert hre
    decide

/-- **Counterexample showing `z₀ ≠ 0` is needed in `remark:point` (`analysis.tex`)**: over `𝔽₁₁`,
the projective point `(2i : i)` represents the affine `x`-coordinate `2 ∈ 𝔽₁₁` and satisfies
`x₀ z₁ = 0 = z₀ x₁`, yet its real-part projection `(x₀ : z₀) = (0 : 0)` is invalid (`z₀ = 0`). -/
theorem projPoint_realPart_counterexample_z0_zero :
    let X : QuadExt (ZMod 11) := ⟨0, 2⟩
    let Z : QuadExt (ZMod 11) := ⟨0, 1⟩
    Z ≠ 0 ∧
    X / Z = algebraMap (ZMod 11) (QuadExt (ZMod 11)) 2 ∧
    X.re * Z.im = Z.re * X.im ∧
    zeroImag Z = 0 ∧
    zeroImag X / zeroImag Z ≠ X / Z := by
  have hZ : (⟨0, 1⟩ : QuadExt (ZMod 11)) ≠ 0 := by decide
  have hdiv : (⟨0, 2⟩ : QuadExt (ZMod 11)) / ⟨0, 1⟩ =
      algebraMap (ZMod 11) (QuadExt (ZMod 11)) 2 := by
    rw [div_eq_iff hZ]
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
        QuadraticAlgebra.algebraMap_im]
      decide
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
        QuadraticAlgebra.algebraMap_im]
      decide
  refine ⟨hZ, hdiv, by decide, rfl, ?_⟩
  rw [hdiv, zeroImag_def, zeroImag_def, show (⟨0, 0⟩ : QuadExt (ZMod 11)) = 0 from rfl, div_zero]
  intro h
  have hre := congr_arg QuadraticAlgebra.re h
  simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.algebraMap_re] at hre
  revert hre
  decide

end ErrataCounterexamples

end Papers.arxiv_2202_04896
