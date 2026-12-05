module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "Modular Bourgain-Tzafriri Restricted Invertibility Conjectures and Johnson-Lindenstrauss
   Flattening Conjecture", arXiv:2208.05223 (v1), https://arxiv.org/abs/2208.05223. Original
   paper copyright (c) 2022 K. Mahesh Krishna, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions

/-!
# Standard Left Hilbert $C^*$-Modules and Canonical Orthonormal Basis

This module formalizes the standard left Hilbert $C^*$-module $\mathcal{A}^d$ over a complex
$C^*$-algebra $\mathcal{A}$ (`C⋆ᵐᵒᵈ(A, Fin d → A)`), its left-linear, right-conjugate-linear
modular $\mathcal{A}$-valued inner product $\langle x, y \rangle = \sum_{j=1}^d x_j y_j^*$, the
induced Hilbert $C^*$-module norm, and the canonical orthonormal basis $\{e_j\}_{j=1}^d$.

## Main declarations

- `Papers.«arxiv-2208.05223».stdMod_sum_apply`, `Papers.«arxiv-2208.05223».stdMod_smul_apply`,
  `Papers.«arxiv-2208.05223».stdMod_add_smul`, `Papers.«arxiv-2208.05223».stdMod_mul_smul`,
  `Papers.«arxiv-2208.05223».stdMod_one_smul`, `Papers.«arxiv-2208.05223».stdMod_zero_smul`:
  coordinate access and left $\mathcal{A}$-module operations on `C⋆ᵐᵒᵈ(A, Fin d → A)`.
- `Papers.«arxiv-2208.05223».modularInner`, `Papers.«arxiv-2208.05223».modularInner_def`,
  `Papers.«arxiv-2208.05223».modularInner_eq_sum`,
  `Papers.«arxiv-2208.05223».norm_eq_sqrt_norm_sum`,
  `Papers.«arxiv-2208.05223».norm_sq_eq_norm_modularInner_self`,
  `Papers.«arxiv-2208.05223».norm_modularInner_le`,
  `Papers.«arxiv-2208.05223».modularInner_sum_smul`: the modular $\mathcal{A}$-inner product on
  `C⋆ᵐᵒᵈ(A, Fin d → A)` and its associated norm and Cauchy–Schwarz identities.
- `Papers.«arxiv-2208.05223».stdBasis`, `Papers.«arxiv-2208.05223».stdBasis_def`,
  `Papers.«arxiv-2208.05223».stdBasis_apply`,
  `Papers.«arxiv-2208.05223».modularInner_stdBasis_self`,
  `Papers.«arxiv-2208.05223».modularInner_stdBasis_of_ne`,
  `Papers.«arxiv-2208.05223».modularInner_stdBasis`,
  `Papers.«arxiv-2208.05223».norm_stdBasis`,
  `Papers.«arxiv-2208.05223».modularInner_stdBasis_right`,
  `Papers.«arxiv-2208.05223».modularInner_stdBasis_left`,
  `Papers.«arxiv-2208.05223».eq_sum_smul_stdBasis`: the canonical orthonormal basis
  $\{e_j\}_{j=1}^d$ and coordinate expansion.

## Source correspondence

`RESTRICTED.tex` (`arXiv:2208.05223v1`), Section 1 (lines 108–116):
standard left Hilbert $C^*$-module $\mathcal{A}^d$, modular $\mathcal{A}$-inner product
$\langle (x_j)_{j=1}^d, (y_j)_{j=1}^d \rangle = \sum_{j=1}^d x_j y_j^*$, norm formula, and
canonical orthonormal basis $\{e_j\}_{j=1}^d$.

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder WithCStarModule

namespace Papers.arxiv_2208_05223

/-! ### Coordinate Access and Left Module Operations on `C⋆ᵐᵒᵈ(A, Fin d → A)` -/

section StdModCoords

variable {A : Type*} {d : ℕ}

/-- Coordinate evaluation of a finite sum in `C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
theorem stdMod_sum_apply [AddCommGroup A] {ι : Type*} (s : Finset ι)
    (f : ι → C⋆ᵐᵒᵈ(A, Fin d → A)) (k : Fin d) :
    (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k := by
  change WithCStarModule.addEquiv A (Fin d → A) (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k
  rw [map_sum, Finset.sum_apply]
  rfl

/-- Coordinate evaluation of the left `A`-scalar action on `C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
theorem stdMod_smul_apply [Mul A] (a : A) (x : C⋆ᵐᵒᵈ(A, Fin d → A)) (j : Fin d) :
    (a • x) j = a * x j :=
  rfl

/-- Right distributivity `(a + b) • x = a • x + b • x` on `C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
theorem stdMod_add_smul [NonUnitalNonAssocSemiring A] (a b : A) (x : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    (a + b) • x = a • x + b • x := by
  ext j
  change (a + b) * x j = a * x j + b * x j
  exact add_mul a b (x j)

/-- Multiplicative associativity `(a * b) • x = a • (b • x)` on `C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
theorem stdMod_mul_smul [Semigroup A] (a b : A) (x : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    (a * b) • x = a • (b • x) := by
  ext j
  change (a * b) * x j = a * (b * x j)
  exact mul_assoc a b (x j)

/-- Unitality `(1 : A) • x = x` of the left `A`-action on `C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
theorem stdMod_one_smul [Monoid A] (x : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    (1 : A) • x = x := by
  ext j
  change (1 : A) * x j = x j
  exact one_mul (x j)

/-- Annihilation `(0 : A) • x = 0` of the left `A`-action on `C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
theorem stdMod_zero_smul [MulZeroClass A] (x : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    (0 : A) • x = 0 := by
  ext j
  change (0 : A) * x j = 0
  exact zero_mul (x j)

end StdModCoords

/-! ### Modular `A`-Inner Product on `C⋆ᵐᵒᵈ(A, Fin d → A)` -/

section ModularInner

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {d : ℕ}

/-- The left-linear, right-conjugate-linear modular `A`-valued inner product
$\langle (x_j)_{j=1}^d, (y_j)_{j=1}^d \rangle = \sum_{j=1}^d x_j y_j^*$ on
`C⋆ᵐᵒᵈ(A, Fin d → A)`, obtained by flipping Mathlib's right-linear `CStarModule` inner
product. -/
noncomputable def modularInner (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) : A :=
  inner A y x

/-- Definitional identity `modularInner x y = inner A y x`. -/
theorem modularInner_def (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner x y = inner A y x :=
  rfl

/-- Explicit sum formula $\langle x, y \rangle = \sum_{j} x_j y_j^*$ for `modularInner`. -/
@[simp, grind =]
theorem modularInner_eq_sum (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner x y = ∑ j : Fin d, x j * star (y j) :=
  rfl

/-- Additivity of `modularInner` in its first argument. -/
@[grind =]
theorem modularInner_add_left (x y z : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner (x + y) z = modularInner x z + modularInner y z := by
  simp only [modularInner_def, CStarModule.inner_add_right]

/-- Left `A`-linearity `modularInner (a • x) y = a * modularInner x y`. -/
@[grind =]
theorem modularInner_smul_left (a : A) (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner (a • x) y = a * modularInner x y := by
  simp only [modularInner_def, CStarModule.inner_op_smul_right]

/-- Complex linearity of `modularInner` in its first argument. -/
@[grind =]
theorem modularInner_smul_left_complex (c : ℂ) (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner (c • x) y = c • modularInner x y := by
  simp only [modularInner_def, CStarModule.inner_smul_right_complex]

/-- Real linearity of `modularInner` in its first argument. -/
@[grind =]
theorem modularInner_smul_left_real (r : ℝ) (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner (r • x) y = r • modularInner x y := by
  simp only [modularInner_eq_sum, WithCStarModule.smul_apply, smul_mul_assoc, Finset.smul_sum]

/-- Left zero vanishing of `modularInner`. -/
@[grind =]
theorem modularInner_zero_left (y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner (0 : C⋆ᵐᵒᵈ(A, Fin d → A)) y = 0 := by
  simp only [modularInner_def, CStarModule.inner_zero_right]

/-- Left negation compatibility of `modularInner`. -/
@[grind =]
theorem modularInner_neg_left (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner (-x) y = -modularInner x y := by
  simp only [modularInner_def, CStarModule.inner_neg_right]

/-- Left subtraction compatibility of `modularInner`. -/
@[grind =]
theorem modularInner_sub_left (x y z : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner (x - y) z = modularInner x z - modularInner y z := by
  simp only [modularInner_def, CStarModule.inner_sub_right]

/-- Additivity of `modularInner` over finite sums in its first argument. -/
theorem modularInner_sum_left {ι : Type*} (s : Finset ι)
    (x : ι → C⋆ᵐᵒᵈ(A, Fin d → A)) (y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner (∑ i ∈ s, x i) y = ∑ i ∈ s, modularInner (x i) y := by
  simp only [modularInner_def, CStarModule.inner_sum_right]

/-- Additivity of `modularInner` in its second argument. -/
@[grind =]
theorem modularInner_add_right (x y z : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner x (y + z) = modularInner x y + modularInner x z := by
  simp only [modularInner_def, CStarModule.inner_add_left]

/-- Right `A`-conjugate-linearity `modularInner x (a • y) = modularInner x y * star a`. -/
@[grind =]
theorem modularInner_smul_right (a : A) (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner x (a • y) = modularInner x y * star a := by
  simp only [modularInner_def, CStarModule.inner_op_smul_left]

/-- Complex conjugate-linearity of `modularInner` in its second argument. -/
@[grind =]
theorem modularInner_smul_right_complex (c : ℂ) (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner x (c • y) = star c • modularInner x y := by
  simp only [modularInner_def, CStarModule.inner_smul_left_complex]

/-- Real linearity of `modularInner` in its second argument. -/
@[grind =]
theorem modularInner_smul_right_real (r : ℝ) (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner x (r • y) = r • modularInner x y := by
  simp only [modularInner_eq_sum, WithCStarModule.smul_apply, star_smul, star_trivial,
    mul_smul_comm, Finset.smul_sum]

/-- Right zero vanishing of `modularInner`. -/
@[grind =]
theorem modularInner_zero_right (x : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner x (0 : C⋆ᵐᵒᵈ(A, Fin d → A)) = 0 := by
  simp only [modularInner_def, CStarModule.inner_zero_left]

/-- Right negation compatibility of `modularInner`. -/
@[grind =]
theorem modularInner_neg_right (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner x (-y) = -modularInner x y := by
  simp only [modularInner_def, CStarModule.inner_neg_left]

/-- Right subtraction compatibility of `modularInner`. -/
@[grind =]
theorem modularInner_sub_right (x y z : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner x (y - z) = modularInner x y - modularInner x z := by
  simp only [modularInner_def, CStarModule.inner_sub_left]

/-- Additivity of `modularInner` over finite sums in its second argument. -/
theorem modularInner_sum_right {ι : Type*} (s : Finset ι)
    (x : C⋆ᵐᵒᵈ(A, Fin d → A)) (y : ι → C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner x (∑ i ∈ s, y i) = ∑ i ∈ s, modularInner x (y i) := by
  simp only [modularInner_def, CStarModule.inner_sum_left]

/-- Conjugate symmetry `star (modularInner x y) = modularInner y x`. -/
@[grind =]
theorem star_modularInner (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    star (modularInner x y) = modularInner y x := by
  simp only [modularInner_def, CStarModule.star_inner]

/-- Positivity `0 ≤ modularInner x x` in `A`. -/
theorem modularInner_self_nonneg (x : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    0 ≤ modularInner x x :=
  CStarModule.inner_self_nonneg

/-- Positive definiteness `modularInner x x = 0 ↔ x = 0`. -/
@[grind =]
theorem modularInner_self_eq_zero (x : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner x x = 0 ↔ x = 0 :=
  CStarModule.inner_self

/-- Hilbert $C^*$-module norm formula `‖x‖ = √‖∑ j, x j * star (x j)‖` on
`C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
theorem norm_eq_sqrt_norm_sum (x : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    ‖x‖ = √‖∑ j : Fin d, x j * star (x j)‖ := by
  rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := A) (x := x), ← modularInner_def,
    modularInner_eq_sum]

/-- Squared-norm identity `‖x‖ ^ 2 = ‖modularInner x x‖` on `C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
theorem norm_sq_eq_norm_modularInner_self (x : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    ‖x‖ ^ 2 = ‖modularInner x x‖ := by
  rw [modularInner_def, CStarModule.norm_sq_eq A]

/-- Cauchy–Schwarz norm inequality `‖modularInner x y‖ ≤ ‖x‖ * ‖y‖` on
`C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
theorem norm_modularInner_le (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    ‖modularInner x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [modularInner_def, mul_comm]
  exact CStarModule.norm_inner_le C⋆ᵐᵒᵈ(A, Fin d → A)

/-- Sesquilinear expansion of `modularInner` over finite left `A`-linear combinations. -/
theorem modularInner_sum_smul {ι : Type*} (σ : Finset ι) (a b : ι → A)
    (v w : ι → C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner (∑ j ∈ σ, a j • v j) (∑ k ∈ σ, b k • w k) =
      ∑ j ∈ σ, ∑ k ∈ σ, a j * modularInner (v j) (w k) * star (b k) := by
  simp only [modularInner_sum_left, modularInner_sum_right, modularInner_smul_left,
    modularInner_smul_right]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul, mul_assoc]

end ModularInner

/-! ### Canonical Orthonormal Basis `{e_j}_{j=1}^d` -/

section StdBasis

section Basic

/-- The `j`-th canonical orthonormal basis vector $e_j$ in `C⋆ᵐᵒᵈ(A, Fin d → A)`, equal to `1`
at coordinate `j` and `0` elsewhere. -/
noncomputable def stdBasis (A : Type*) [CStarAlgebra A] {d : ℕ}
    (j : Fin d) : C⋆ᵐᵒᵈ(A, Fin d → A) :=
  (WithCStarModule.equiv A (Fin d → A)).symm (Pi.single j 1)

variable {A : Type*} [CStarAlgebra A] {d : ℕ}

/-- Definitional identity for `stdBasis`. -/
theorem stdBasis_def (j : Fin d) :
    stdBasis A j = (WithCStarModule.equiv A (Fin d → A)).symm (Pi.single j 1) :=
  rfl

/-- Coordinate evaluation `(stdBasis A j) k = if k = j then 1 else 0`. -/
@[simp, grind =]
theorem stdBasis_apply (j k : Fin d) :
    stdBasis A j k = if k = j then (1 : A) else 0 := by
  rw [stdBasis_def, WithCStarModule.equiv_symm_pi_apply, Pi.single_apply]

/-- Basis expansion `x = ∑ j, x j • stdBasis A j` in `C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
theorem eq_sum_smul_stdBasis (x : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    x = ∑ j : Fin d, x j • stdBasis A j := by
  ext k
  simp only [stdMod_sum_apply, WithCStarModule.smul_apply, smul_eq_mul, stdBasis_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hjk.symm]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

end Basic

section InnerAndNorm

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {d : ℕ}

/-- Orthonormality on the diagonal: `modularInner (stdBasis A j) (stdBasis A j) = 1`. -/
@[simp high, grind =]
theorem modularInner_stdBasis_self (j : Fin d) :
    modularInner (stdBasis A j) (stdBasis A j) = 1 := by
  simp [modularInner_eq_sum]

/-- Orthogonality off the diagonal: `modularInner (stdBasis A j) (stdBasis A k) = 0` when
`j ≠ k`. -/
theorem modularInner_stdBasis_of_ne {j k : Fin d} (h : j ≠ k) :
    modularInner (stdBasis A j) (stdBasis A k) = 0 := by
  simp only [modularInner_eq_sum, stdBasis_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp [h]
  · simp [hij]

/-- Kronecker-delta inner product formula for `stdBasis`. -/
theorem modularInner_stdBasis (j k : Fin d) :
    modularInner (stdBasis A j) (stdBasis A k) = if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr fun hj ↦ absurd hj h]
    exact modularInner_stdBasis_of_ne h

/-- Unit-norm property `‖stdBasis A j‖ = 1` over a nontrivial unital $C^*$-algebra `A`. -/
@[simp]
theorem norm_stdBasis [Nontrivial A] (j : Fin d) : ‖stdBasis A j‖ = 1 := by
  rw [stdBasis_def, WithCStarModule.norm_single, norm_one]

/-- Extracting the `j`-th coordinate via `modularInner` against `stdBasis A j`. -/
theorem modularInner_stdBasis_right (x : C⋆ᵐᵒᵈ(A, Fin d → A)) (j : Fin d) :
    modularInner x (stdBasis A j) = x j := by
  rw [modularInner_eq_sum, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [stdBasis_apply, hkj]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Extracting the star of the `j`-th coordinate via `modularInner` on the left with
`stdBasis A j`. -/
theorem modularInner_stdBasis_left (j : Fin d) (y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modularInner (stdBasis A j) y = star (y j) := by
  rw [← star_modularInner, modularInner_stdBasis_right]

end InnerAndNorm

end StdBasis

end Papers.arxiv_2208_05223
