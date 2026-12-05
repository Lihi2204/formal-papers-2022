module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Interval Lebesgue Spaces and Euclidean Operator Bridge

This module formalizes the finite-dimensional Euclidean operator algebra and interval Lebesgue
function spaces underlying Partial Integral Equations (PIEs) and one-dimensional linear PDEs with
spatial integral terms on a bounded spatial interval $[a, b]$.

Specifically, we define the vector-valued Hilbert space $L_2^m[a, b]$, the essentially bounded
operator-valued Banach space $L_\infty^{p \times q}[a, b]$ (whose fiber norm on continuous linear
maps between `EuclideanSpace`s is the operator norm, i.e. largest singular value), the
square-integrable operator-valued space $L_2^{p \times q}[a, b]$, and the two-variable
essentially bounded kernel space $L_\infty^{p \times q}([a, b]^2)$ over Lebesgue measure
restricted to $(a, b)$. We construct the linear equivalence between real $p \times q$ matrices and
continuous linear maps on `EuclideanSpace`, interval integrability and inner-product formulas,
constructors from continuous and constant functions, and the bounded pointwise multiplier action of
$L_\infty^{p \times q}[a, b]$ on $L_2^q[a, b]$ together with its Hilbert-space adjoint.

## Main declarations

- **Interval Lebesgue spaces**:
  - `IntervalL2`: the Hilbert space $L_2^m[a, b]$ of `EuclideanSpace ℝ (Fin m)`-valued
    square-integrable functions on $(a, b)$.
  - `IntervalLinfty`: the Banach space $L_\infty^{p \times q}[a, b]$ of essentially bounded
    measurable operator-valued functions on $(a, b)$ equipped with the essential-supremum
    operator norm.
  - `IntervalL2Matrix`: the space $L_2^{p \times q}[a, b]$ of square-integrable
    operator-valued functions on $(a, b)$.
  - `IntervalLinfty2`: the Banach space $L_\infty^{p \times q}([a, b]^2)$ of essentially bounded
    measurable two-variable operator-valued kernels on $(a, b) \times (a, b)$.
- **Matrix and Euclidean operator bridge**:
  - `matrixToEuclideanCLM`, `matrixToEuclideanCLM_apply`, `matrixToEuclideanCLM_zero`,
    `matrixToEuclideanCLM_one`, `matrixToEuclideanCLM_mul`, `matrixToEuclideanCLM_transpose`.
  - `isUnit_euclideanCLM_iff_bijective`, `isUnit_matrixToEuclideanCLM_iff`,
    `isUnit_matrixToEuclideanCLM_iff_det`.
- **Integrability, inner products, constructors, and pointwise multipliers**:
  - `IntervalL2.integrableOn_Ioo`, `IntervalL2.intervalIntegrable`,
    `IntervalL2.inner_eq_intervalIntegral`, `IntervalL2.norm_sq_eq_intervalIntegral`.
  - `IntervalL2.ofContinuousOn`, `IntervalLinfty.const`, `IntervalLinfty.ofContinuousOn`,
    `IntervalL2Matrix.ofContinuousOn`, `IntervalLinfty.toL2Matrix`.
  - `IntervalLinfty.mulCLM`, `IntervalLinfty.norm_mulCLM_le`, `IntervalLinfty.adjoint`,
    `IntervalLinfty.adjoint_mulCLM`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`),
  Section II: vector-valued Lebesgue space $L_2^n[a, b]$ and essentially
  bounded matrix-valued space $L_\infty[a, b]^{m, n}$ with essential-supremum singular-value norm.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal Matrix
open MeasureTheory

namespace Papers.arxiv_2212_08119

/-! ### Vector-valued and operator-valued interval Lebesgue spaces -/

/-- The Hilbert space $L_2^m[a, b]$ of `EuclideanSpace ℝ (Fin m)`-valued Lebesgue
square-integrable functions on $(a, b)$. -/
abbrev IntervalL2 (a b : ℝ) (m : ℕ) : Type :=
  Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Set.Ioo a b))

/-- The Banach space $L_\infty^{p \times q}[a, b]$ of essentially bounded measurable operator-valued
functions on $(a, b)$, where the fiber norm on continuous linear maps between Euclidean spaces is
the induced $L_2$ operator norm (largest singular value). -/
abbrev IntervalLinfty (a b : ℝ) (p q : ℕ) : Type :=
  Lp (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) ∞ (volume.restrict (Set.Ioo a b))

/-- The space $L_2^{p \times q}[a, b]$ of Lebesgue square-integrable operator-valued functions on
$(a, b)$. -/
abbrev IntervalL2Matrix (a b : ℝ) (p q : ℕ) : Type :=
  Lp (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) 2 (volume.restrict (Set.Ioo a b))

/-- The Banach space $L_\infty^{p \times q}([a, b]^2)$ of essentially bounded measurable
two-variable operator-valued kernels on $(a, b) \times (a, b)$. -/
abbrev IntervalLinfty2 (a b : ℝ) (p q : ℕ) : Type :=
  Lp (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) ∞
    ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b)))

/-! ### Matrix and continuous linear operator bridge on `EuclideanSpace` -/

/-- The real linear equivalence identifying $p \times q$ matrices with continuous linear maps from
`EuclideanSpace ℝ (Fin q)` to `EuclideanSpace ℝ (Fin p)`. -/
def matrixToEuclideanCLM {p q : ℕ} :
    Matrix (Fin p) (Fin q) ℝ ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
  Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap

/-- Explicit definition of `matrixToEuclideanCLM` in terms of `Matrix.toEuclideanLin` and
`LinearMap.toContinuousLinearMap`. -/
theorem matrixToEuclideanCLM_def {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    matrixToEuclideanCLM M = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) := by
  rfl

@[simp]
theorem matrixToEuclideanCLM_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) (i : Fin p) :
    (matrixToEuclideanCLM M v).ofLp i = (M *ᵥ v.ofLp) i := by
  rfl

/-- The zero matrix maps to the zero continuous linear operator. -/
theorem matrixToEuclideanCLM_zero {p q : ℕ} :
    matrixToEuclideanCLM (0 : Matrix (Fin p) (Fin q) ℝ) = 0 :=
  map_zero matrixToEuclideanCLM

@[simp]
theorem matrixToEuclideanCLM_one {m : ℕ} :
    matrixToEuclideanCLM (1 : Matrix (Fin m) (Fin m) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
  ext v i
  simp

@[simp]
theorem matrixToEuclideanCLM_mul {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin k) ℝ) :
    matrixToEuclideanCLM (M * N) =
      (matrixToEuclideanCLM M).comp (matrixToEuclideanCLM N) := by
  ext v i
  change ((M * N) *ᵥ v.ofLp) i = (M *ᵥ (N *ᵥ v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

@[simp]
theorem matrixToEuclideanCLM_transpose {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    matrixToEuclideanCLM Mᵀ = (matrixToEuclideanCLM M).adjoint := by
  rw [matrixToEuclideanCLM_def, matrixToEuclideanCLM_def,
    ← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- A continuous linear endomorphism on `EuclideanSpace ℝ (Fin m)` is a unit in the algebra of
bounded operators if and only if it is bijective. -/
theorem isUnit_euclideanCLM_iff_bijective {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsUnit A ↔ Function.Bijective A := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨u.inv y, ?_⟩⟩
    · have h1 : u.inv (u.val x) = u.inv (u.val y) := congrArg u.inv hxy
      have h2 : (u.inv * u.val) x = x := by
        rw [u.inv_val]
        rfl
      have h3 : (u.inv * u.val) y = y := by
        rw [u.inv_val]
        rfl
      exact h2.symm.trans (h1.trans h3)
    · change (u.val * u.inv) y = y
      rw [u.val_inv]
      rfl
  · intro hbij
    let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
      ContinuousLinearEquiv.ofBijective A
        (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    refine ⟨⟨(e : _ →L[ℝ] _), (e.symm : _ →L[ℝ] _), ?_, ?_⟩, rfl⟩
    · apply ContinuousLinearMap.ext
      exact e.apply_symm_apply
    · apply ContinuousLinearMap.ext
      exact e.symm_apply_apply

/-- The operator `matrixToEuclideanCLM M` is invertible if and only if `M` is an invertible
matrix. -/
theorem isUnit_matrixToEuclideanCLM_iff {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    IsUnit (matrixToEuclideanCLM M) ↔ IsUnit M := by
  constructor
  · rintro ⟨u, hu⟩
    let N : Matrix (Fin m) (Fin m) ℝ := matrixToEuclideanCLM.symm u.inv
    have hMN : M * N = 1 := by
      apply matrixToEuclideanCLM.injective
      rw [matrixToEuclideanCLM_mul, matrixToEuclideanCLM_one, ← hu]
      simp [N, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.one_def]
    have hNM : N * M = 1 := by
      apply matrixToEuclideanCLM.injective
      rw [matrixToEuclideanCLM_mul, matrixToEuclideanCLM_one, ← hu]
      simp [N, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.one_def]
    exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨⟨matrixToEuclideanCLM u.val, matrixToEuclideanCLM u.inv, ?_, ?_⟩, rfl⟩
    · rw [ContinuousLinearMap.mul_def, ← matrixToEuclideanCLM_mul, u.val_inv,
        matrixToEuclideanCLM_one, ContinuousLinearMap.one_def]
    · rw [ContinuousLinearMap.mul_def, ← matrixToEuclideanCLM_mul, u.inv_val,
        matrixToEuclideanCLM_one, ContinuousLinearMap.one_def]

/-- The operator `matrixToEuclideanCLM M` is invertible if and only if `M.det ≠ 0`. -/
theorem isUnit_matrixToEuclideanCLM_iff_det {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    IsUnit (matrixToEuclideanCLM M) ↔ M.det ≠ 0 := by
  rw [isUnit_matrixToEuclideanCLM_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-! ### Integrability, inner products, constructors, and pointwise multiplication -/

private lemma memLp_top_Ioo_of_continuousOn {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc a b)) :
    MemLp f ∞ (volume.restrict (Set.Ioo a b)) := by
  rcases isCompact_Icc.exists_bound_of_continuousOn hf with ⟨C, hC⟩
  refine memLp_top_of_bound
    ((hf.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact hC s (Set.Ioo_subset_Icc_self hs)

/-- Every element of `IntervalL2 a b m` is Bochner integrable on `Set.Ioo a b`. -/
theorem IntervalL2.integrableOn_Ioo {a b : ℝ} {m : ℕ} (u : IntervalL2 a b m) :
    IntegrableOn u (Set.Ioo a b) volume :=
  memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent one_le_two)

/-- For `a ≤ b`, every element of `IntervalL2 a b m` is interval integrable on `a..b`. -/
theorem IntervalL2.intervalIntegrable {a b : ℝ} {m : ℕ} (hab : a ≤ b) (u : IntervalL2 a b m) :
    IntervalIntegrable u volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (IntervalL2.integrableOn_Ioo u)

/-- For `a ≤ b`, the $L_2$ inner product on `IntervalL2 a b m` equals the interval integral of the
pointwise Euclidean inner product over `a..b`. -/
theorem IntervalL2.inner_eq_intervalIntegral {a b : ℝ} {m : ℕ} (hab : a ≤ b)
    (u v : IntervalL2 a b m) :
    inner ℝ u v = ∫ s in a..b, inner ℝ (u s) (v s) := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- For `a ≤ b`, the squared $L_2$ norm on `IntervalL2 a b m` equals the interval integral of the
pointwise squared Euclidean norm over `a..b`. -/
theorem IntervalL2.norm_sq_eq_intervalIntegral {a b : ℝ} {m : ℕ} (hab : a ≤ b)
    (u : IntervalL2 a b m) :
    ‖u‖ ^ 2 = ∫ s in a..b, ‖u s‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, IntervalL2.inner_eq_intervalIntegral hab]
  simp_rw [real_inner_self_eq_norm_sq]

/-- Constructs an element of `IntervalL2 a b m` from a function continuous on `Set.Icc a b`. -/
def IntervalL2.ofContinuousOn {a b : ℝ} {m : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin m))
    (hf : ContinuousOn f (Set.Icc a b)) : IntervalL2 a b m :=
  ((memLp_top_Ioo_of_continuousOn hf).mono_exponent le_top).toLp f

/-- Almost-everywhere evaluation of `IntervalL2.ofContinuousOn` on `(a, b)`. -/
theorem IntervalL2.coeFn_ofContinuousOn {a b : ℝ} {m : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin m))
    (hf : ContinuousOn f (Set.Icc a b)) :
    (IntervalL2.ofContinuousOn f hf : ℝ → EuclideanSpace ℝ (Fin m)) =ᵐ[
      volume.restrict (Set.Ioo a b)] f :=
  MemLp.coeFn_toLp _

/-- Embeds a constant operator into `IntervalLinfty a b p q`. -/
def IntervalLinfty.const {p q : ℕ} (a b : ℝ)
    (A : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) : IntervalLinfty a b p q :=
  Lp.const ∞ (volume.restrict (Set.Ioo a b)) A

/-- Almost-everywhere evaluation of `IntervalLinfty.const` on `(a, b)`. -/
theorem IntervalLinfty.coeFn_const {p q : ℕ} (a b : ℝ)
    (A : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    (IntervalLinfty.const a b A : ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) =ᵐ[
      volume.restrict (Set.Ioo a b)] Function.const ℝ A :=
  Lp.coeFn_const ∞ (volume.restrict (Set.Ioo a b)) A

/-- Constructs an element of `IntervalLinfty a b p q` from an operator-valued function continuous
on `Set.Icc a b`. -/
def IntervalLinfty.ofContinuousOn {a b : ℝ} {p q : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hF : ContinuousOn F (Set.Icc a b)) : IntervalLinfty a b p q :=
  (memLp_top_Ioo_of_continuousOn hF).toLp F

/-- Almost-everywhere evaluation of `IntervalLinfty.ofContinuousOn` on `(a, b)`. -/
theorem IntervalLinfty.coeFn_ofContinuousOn {a b : ℝ} {p q : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hF : ContinuousOn F (Set.Icc a b)) :
    (IntervalLinfty.ofContinuousOn F hF :
      ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) =ᵐ[
      volume.restrict (Set.Ioo a b)] F :=
  MemLp.coeFn_toLp _

/-- Constructs an element of `IntervalL2Matrix a b p q` from an operator-valued function continuous
on `Set.Icc a b`. -/
def IntervalL2Matrix.ofContinuousOn {a b : ℝ} {p q : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hF : ContinuousOn F (Set.Icc a b)) : IntervalL2Matrix a b p q :=
  ((memLp_top_Ioo_of_continuousOn hF).mono_exponent le_top).toLp F

/-- Almost-everywhere evaluation of `IntervalL2Matrix.ofContinuousOn` on `(a, b)`. -/
theorem IntervalL2Matrix.coeFn_ofContinuousOn {a b : ℝ} {p q : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hF : ContinuousOn F (Set.Icc a b)) :
    (IntervalL2Matrix.ofContinuousOn F hF :
      ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) =ᵐ[
      volume.restrict (Set.Ioo a b)] F :=
  MemLp.coeFn_toLp _

/-- Embeds an essentially bounded operator-valued function on $(a, b)$ into the space of
square-integrable operator-valued functions on $(a, b)$. -/
def IntervalLinfty.toL2Matrix {p q : ℕ} (a b : ℝ) (F : IntervalLinfty a b p q) :
    IntervalL2Matrix a b p q :=
  ((Lp.memLp F).mono_exponent le_top).toLp F

/-- Almost-everywhere evaluation of `IntervalLinfty.toL2Matrix` on `(a, b)`. -/
theorem IntervalLinfty.coeFn_toL2Matrix {p q : ℕ} (a b : ℝ) (F : IntervalLinfty a b p q) :
    (IntervalLinfty.toL2Matrix a b F :
      ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) =ᵐ[
      volume.restrict (Set.Ioo a b)] F :=
  MemLp.coeFn_toLp _

/-- The bounded linear multiplier operator $L_2^q[a, b] \to L_2^p[a, b]$ induced by pointwise
application of $R_0 \in L_\infty^{p \times q}[a, b]$. -/
def IntervalLinfty.mulCLM {a b : ℝ} {p q : ℕ} (R0 : IntervalLinfty a b p q) :
    IntervalL2 a b q →L[ℝ] IntervalL2 a b p :=
  (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p))).holderL
    (volume.restrict (Set.Ioo a b)) ∞ 2 2 R0

/-- Almost-everywhere evaluation of `IntervalLinfty.mulCLM` on `(a, b)`. -/
theorem IntervalLinfty.coeFn_mulCLM {a b : ℝ} {p q : ℕ} (R0 : IntervalLinfty a b p q)
    (v : IntervalL2 a b q) :
    (IntervalLinfty.mulCLM R0 v : ℝ → EuclideanSpace ℝ (Fin p)) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun s ↦ R0 s (v s) := by
  rw [IntervalLinfty.mulCLM, ContinuousLinearMap.holderL_apply_apply]
  exact ContinuousLinearMap.coeFn_holder _ R0 v

/-- The operator norm of `IntervalLinfty.mulCLM R0` is at most the $L_\infty$ norm of `R0`. -/
theorem IntervalLinfty.norm_mulCLM_le {a b : ℝ} {p q : ℕ} (R0 : IntervalLinfty a b p q) :
    ‖IntervalLinfty.mulCLM R0‖ ≤ ‖R0‖ := by
  let B := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p))
  calc
    ‖IntervalLinfty.mulCLM R0‖ = ‖B.holderL (volume.restrict (Set.Ioo a b)) ∞ 2 2 R0‖ := rfl
    _ ≤ ‖B.holderL (volume.restrict (Set.Ioo a b)) ∞ 2 2‖ * ‖R0‖ :=
      ContinuousLinearMap.le_opNorm _ R0
    _ ≤ ‖B‖ * ‖R0‖ := by
      gcongr
      exact B.norm_holderL_le
    _ ≤ 1 * ‖R0‖ := by
      gcongr
      exact ContinuousLinearMap.norm_id_le
    _ = ‖R0‖ := one_mul ‖R0‖

@[simp]
theorem IntervalLinfty.mulCLM_zero {a b : ℝ} {p q : ℕ} :
    IntervalLinfty.mulCLM (0 : IntervalLinfty a b p q) = 0 :=
  map_zero _

@[simp]
theorem IntervalLinfty.mulCLM_add {a b : ℝ} {p q : ℕ} (R0 S0 : IntervalLinfty a b p q) :
    IntervalLinfty.mulCLM (R0 + S0) = IntervalLinfty.mulCLM R0 + IntervalLinfty.mulCLM S0 :=
  map_add _ R0 S0

@[simp]
theorem IntervalLinfty.mulCLM_smul {a b : ℝ} {p q : ℕ} (c : ℝ) (R0 : IntervalLinfty a b p q) :
    IntervalLinfty.mulCLM (c • R0) = c • IntervalLinfty.mulCLM R0 :=
  map_smul _ c R0

@[simp]
theorem IntervalLinfty.mulCLM_const {a b : ℝ} {p q : ℕ}
    (A : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    IntervalLinfty.mulCLM (IntervalLinfty.const a b A) =
      A.compLpL 2 (volume.restrict (Set.Ioo a b)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext_iff.mpr
  filter_upwards [IntervalLinfty.coeFn_mulCLM (IntervalLinfty.const a b A) v,
    IntervalLinfty.coeFn_const a b A, A.coeFn_compLpL v] with s hmul hconst hcomp
  rw [hmul, hconst, hcomp, Function.const_apply]

/-- Pointwise Hilbert-space adjoint of an operator-valued function in `IntervalLinfty a b p q`,
yielding an element of `IntervalLinfty a b q p`. -/
def IntervalLinfty.adjoint {a b : ℝ} {p q : ℕ} (R0 : IntervalLinfty a b p q) :
    IntervalLinfty a b q p :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin q))
    (F := EuclideanSpace ℝ (Fin p))).toLinearIsometry.toContinuousLinearMap.compLp R0

/-- Almost-everywhere evaluation of `IntervalLinfty.adjoint` on `(a, b)`. -/
theorem IntervalLinfty.coeFn_adjoint {a b : ℝ} {p q : ℕ} (R0 : IntervalLinfty a b p q) :
    (IntervalLinfty.adjoint R0 :
      ℝ → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q)) =ᵐ[
      volume.restrict (Set.Ioo a b)] fun s ↦ (R0 s).adjoint := by
  rw [IntervalLinfty.adjoint]
  exact ContinuousLinearMap.coeFn_compLp'
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin q))
      (F := EuclideanSpace ℝ (Fin p))).toLinearIsometry.toContinuousLinearMap R0

@[simp]
theorem IntervalLinfty.adjoint_adjoint {a b : ℝ} {p q : ℕ} (R0 : IntervalLinfty a b p q) :
    IntervalLinfty.adjoint (IntervalLinfty.adjoint R0) = R0 := by
  apply Lp.ext_iff.mpr
  filter_upwards [IntervalLinfty.coeFn_adjoint (IntervalLinfty.adjoint R0),
    IntervalLinfty.coeFn_adjoint R0] with s h1 h2
  rw [h1, h2, ContinuousLinearMap.adjoint_adjoint]

/-- The Hilbert-space adjoint of the pointwise multiplier `IntervalLinfty.mulCLM R0` is the
pointwise multiplier associated with `IntervalLinfty.adjoint R0`. -/
@[simp]
theorem IntervalLinfty.adjoint_mulCLM {a b : ℝ} {p q : ℕ} (R0 : IntervalLinfty a b p q) :
    (IntervalLinfty.mulCLM R0).adjoint = IntervalLinfty.mulCLM (IntervalLinfty.adjoint R0) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [IntervalLinfty.coeFn_mulCLM R0 u,
    IntervalLinfty.coeFn_mulCLM (IntervalLinfty.adjoint R0) v,
    IntervalLinfty.coeFn_adjoint R0] with s hu hv hadj
  rw [hu, hv, hadj, ContinuousLinearMap.adjoint_inner_right]

end Papers.arxiv_2212_08119
