module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Fullwood, Arthur J. Parzygnat, "On
   quantum states over time", arXiv:2202.03607 (v3), https://arxiv.org/abs/2202.03607, DOI:
   https://doi.org/10.1098/rspa.2022.0104. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2202_03607.FiniteDimCStar
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Positivity and Structural Linear Maps on Finite-Dimensional $C^*$-Algebras

This module develops positivity in finite-dimensional unital $C^*$-algebras (proved equivalent to
blockwise `Matrix.PosSemidef`), establishes positive-cone properties (additivity, nonnegative
scaling, antisymmetry, trace nonnegativity, and trace dominance), and defines the canonical
structural linear maps and map predicates used throughout Fullwood and Parzygnat,
*On quantum states over time* (`arXiv:2202.03607v3`).

## Main declarations

* `Papers.arxiv_2202_03607.IsPositive` and `Papers.arxiv_2202_03607.IsPositiveMap`:
  algebraic positivity $a = b^\dagger b$ and positive linear maps.
* `Papers.arxiv_2202_03607.isPositive_iff_forall_posSemidef`,
  `Papers.arxiv_2202_03607.IsPositive.add`, `Papers.arxiv_2202_03607.IsPositive.antisymm`,
  `Papers.arxiv_2202_03607.IsPositive.sub_le_algTrace_smul_one`: blockwise PSD characterization
  and cone bounds in any `FiniteDimCStarAlg`.
* `Papers.arxiv_2202_03607.mulMap`, `Papers.arxiv_2202_03607.shriekMap`,
  `Papers.arxiv_2202_03607.includeLeftMap`, `Papers.arxiv_2202_03607.includeRightMap`,
  `Papers.arxiv_2202_03607.swapMap`, `Papers.arxiv_2202_03607.shriekTensorMap`: structural
  linear maps on algebras and tensor products.
* `Papers.arxiv_2202_03607.IsSelfAdjointMap`, `Papers.arxiv_2202_03607.IsUnitalMap`,
  `Papers.arxiv_2202_03607.IsTracePreservingMap`, `Papers.arxiv_2202_03607.IsState`, and
  `Papers.arxiv_2202_03607.IsPositiveMap.isSelfAdjointMap`.

## Source correspondence

* Section 2 preliminaries (`mainv3.tex`, lines 590–700).
-/

public section

noncomputable section

open scoped Matrix TensorProduct ComplexOrder

namespace Papers.arxiv_2202_03607

/-! ### Positivity in finite-dimensional $C^*$-algebras -/

/-- An element $a$ of a $^*$-ring is positive if $a = b^\dagger b$ for some $b$. -/
@[expose]
def IsPositive {A : Type*} [Ring A] [StarRing A] (a : A) : Prop :=
  ∃ b : A, a = star b * b

/-- Characterization of `IsPositive`. -/
theorem isPositive_iff {A : Type*} [Ring A] [StarRing A] (a : A) :
    IsPositive a ↔ ∃ b : A, a = star b * b := Iff.rfl

/-- Every element of the form $b^\dagger b$ is positive. -/
theorem isPositive_star_mul_self {A : Type*} [Ring A] [StarRing A] (b : A) :
    IsPositive (star b * b) := ⟨b, rfl⟩

/-- Zero is positive. -/
theorem isPositive_zero {A : Type*} [Ring A] [StarRing A] : IsPositive (0 : A) :=
  ⟨0, by simp⟩

/-- The identity element $1$ is positive. -/
theorem isPositive_one {A : Type*} [Ring A] [StarRing A] : IsPositive (1 : A) :=
  ⟨1, by simp⟩

/-- Every positive element is self-adjoint. -/
theorem IsPositive.isSelfAdjoint {A : Type*} [Ring A] [StarRing A] {a : A} (ha : IsPositive a) :
    IsSelfAdjoint a := by
  rcases ha with ⟨b, rfl⟩
  rw [IsSelfAdjoint, star_mul, star_star]

/-- Conjugation by any element $c$ preserves positivity: $a \ge 0 \implies c^\dagger a c \ge 0$. -/
theorem IsPositive.conj_star_mul_mul {A : Type*} [Ring A] [StarRing A] {a : A}
    (ha : IsPositive a) (c : A) : IsPositive (star c * a * c) := by
  rcases ha with ⟨b, rfl⟩
  exact ⟨b * c, by simp only [star_mul, mul_assoc]⟩

/-- A matrix $M \in \mathbb{M}_m(\mathbb{C})$ is positive in the sense of `IsPositive` if and only
if it is positive semidefinite. -/
theorem isPositive_matrix_iff {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) :
    IsPositive M ↔ M.PosSemidef :=
  Matrix.posSemidef_iff_eq_conjTranspose_mul_self.symm

/-- A complex number $z \in \mathbb{C}$ is positive in the sense of `IsPositive` if and only if it
is a nonnegative real number. -/
theorem isPositive_complex_iff (z : ℂ) : IsPositive z ↔ 0 ≤ z.re ∧ z.im = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    exact ⟨by rw [Complex.ofReal_re]; positivity, by rw [Complex.ofReal_im]⟩
  · rintro ⟨hre, him⟩
    refine ⟨(Real.sqrt z.re : ℂ), ?_⟩
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hre]
    exact Complex.ext rfl (by simp [him])

/-- A linear map $F : \mathcal{B} \to \mathcal{A}$ between $^*$-rings is positive if it maps
positive elements to positive elements. -/
@[expose]
def IsPositiveMap {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] (F : B →ₗ[ℂ] A) : Prop :=
  ∀ b : B, IsPositive b → IsPositive (F b)

/-- Characterization of `IsPositiveMap`. -/
theorem isPositiveMap_iff {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] (F : B →ₗ[ℂ] A) :
    IsPositiveMap F ↔ ∀ b : B, IsPositive b → IsPositive (F b) := Iff.rfl

private theorem posSemidef_trace_re_nonneg {m : Type*} [Fintype m]
    {M : Matrix m m ℂ} (hM : M.PosSemidef) : 0 ≤ M.trace.re := by
  classical
  rw [hM.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hM.eigenvalues_nonneg i

private theorem posSemidef_trace_re_smul_one_sub {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosSemidef) :
    ((M.trace.re : ℂ) • (1 : Matrix m m ℂ) - M).PosSemidef := by
  let hH := hM.isHermitian
  let U : Matrix.unitaryGroup m ℂ := hH.eigenvectorUnitary
  have hspec : M = (U : Matrix m m ℂ) * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
      (U : Matrix m m ℂ)ᴴ := by
    have h := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
      at h
    exact h
  have hUU : (U : Matrix m m ℂ) * (U : Matrix m m ℂ)ᴴ = 1 := by
    change (U : Matrix m m ℂ) * star (U : Matrix m m ℂ) = 1
    exact Matrix.mem_unitaryGroup_iff.mp U.prop
  have hdiag : (M.trace.re : ℂ) • (1 : Matrix m m ℂ) - M =
      (U : Matrix m m ℂ) *
        Matrix.diagonal (fun i ↦ ((M.trace.re - hH.eigenvalues i : ℝ) : ℂ)) *
      (U : Matrix m m ℂ)ᴴ := by
    calc (M.trace.re : ℂ) • (1 : Matrix m m ℂ) - M
      _ = (U : Matrix m m ℂ) * Matrix.diagonal (fun _ ↦ (M.trace.re : ℂ)) * (U : Matrix m m ℂ)ᴴ -
          (U : Matrix m m ℂ) * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
            (U : Matrix m m ℂ)ᴴ := by
          conv_rhs => rw [← hspec]
          have hconst : Matrix.diagonal (fun _ : m ↦ (M.trace.re : ℂ)) =
              (M.trace.re : ℂ) • (1 : Matrix m m ℂ) := by
            ext i j
            simp [Matrix.diagonal_apply, Matrix.one_apply]
          rw [hconst, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
      _ = (U : Matrix m m ℂ) *
            Matrix.diagonal (fun i ↦ ((M.trace.re - hH.eigenvalues i : ℝ) : ℂ)) *
          (U : Matrix m m ℂ)ᴴ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
          congr 2; ext i; simp
  rw [hdiag]
  have hd : (Matrix.diagonal (fun i ↦ ((M.trace.re - hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.zero_le_real]
    have htr : M.trace.re = ∑ j : m, hH.eigenvalues j := by
      rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum]
      simp
    rw [htr]
    have hle : hH.eigenvalues i ≤ ∑ j : m, hH.eigenvalues j :=
      Finset.single_le_sum (fun j _ ↦ hM.eigenvalues_nonneg j) (Finset.mem_univ i)
    linarith
  exact hd.mul_mul_conjTranspose_same (U : Matrix m m ℂ)

section PositivityFiniteDim

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]

/-- An element of a `FiniteDimCStarAlg` is positive if and only if each matrix block under
`equivMultiMatrix` is positive semidefinite. -/
theorem isPositive_iff_forall_posSemidef (a : A) :
    IsPositive a ↔ ∀ x, (FiniteDimCStarAlg.equivMultiMatrix a x).PosSemidef := by
  constructor
  · rintro ⟨b, rfl⟩ x
    rw [map_mul, map_star]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · intro h
    have hblock : ∀ x, ∃ B : Matrix (Fin (FiniteDimCStarAlg.blockDim (A := A) x))
        (Fin (FiniteDimCStarAlg.blockDim (A := A) x)) ℂ,
        FiniteDimCStarAlg.equivMultiMatrix a x = Bᴴ * B :=
      fun x ↦ Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (h x)
    choose B hB using hblock
    refine ⟨FiniteDimCStarAlg.equivMultiMatrix.symm B, ?_⟩
    apply EquivLike.injective (FiniteDimCStarAlg.equivMultiMatrix (A := A))
    rw [map_mul, map_star, StarAlgEquiv.apply_symm_apply]
    funext x
    exact hB x

/-- The sum of two positive elements in a `FiniteDimCStarAlg` is positive. -/
theorem IsPositive.add {a b : A} (ha : IsPositive a) (hb : IsPositive b) :
    IsPositive (a + b) := by
  rw [isPositive_iff_forall_posSemidef] at ha hb ⊢
  intro x
  rw [map_add]
  exact (ha x).add (hb x)

/-- Nonnegative real scalar multiples of positive elements in a `FiniteDimCStarAlg` are positive. -/
theorem IsPositive.smul_of_nonneg {a : A} (ha : IsPositive a) {r : ℝ} (hr : 0 ≤ r) :
    IsPositive ((r : ℂ) • a) := by
  rw [isPositive_iff_forall_posSemidef] at ha ⊢
  intro x
  rw [map_smul]
  exact (ha x).smul (Complex.zero_le_real.mpr hr)

/-- Antisymmetry of the positive cone in a `FiniteDimCStarAlg`:
if both $a$ and $-a$ are positive, then $a = 0$. -/
theorem IsPositive.antisymm {a : A} (ha : IsPositive a) (hneg : IsPositive (-a)) : a = 0 := by
  rw [isPositive_iff_forall_posSemidef] at ha hneg
  apply EquivLike.injective (FiniteDimCStarAlg.equivMultiMatrix (A := A))
  rw [map_zero]
  funext x
  have h1 := ha x
  have h2 := hneg x
  rw [map_neg, Pi.neg_apply] at h2
  have htr : (FiniteDimCStarAlg.equivMultiMatrix a x).trace = 0 := by
    have hr1 : 0 ≤ (FiniteDimCStarAlg.equivMultiMatrix a x).trace.re :=
      posSemidef_trace_re_nonneg h1
    have hr2 : 0 ≤ (-(FiniteDimCStarAlg.equivMultiMatrix a x)).trace.re :=
      posSemidef_trace_re_nonneg h2
    rw [Matrix.trace_neg, Complex.neg_re] at hr2
    have hre : (FiniteDimCStarAlg.equivMultiMatrix a x).trace.re = 0 :=
      le_antisymm (by linarith) hr1
    have him : (FiniteDimCStarAlg.equivMultiMatrix a x).trace.im = 0 := by
      rw [h1.isHermitian.trace_eq_sum_eigenvalues]
      simp
    exact Complex.ext hre him
  exact h1.trace_eq_zero_iff.mp htr

/-- The canonical trace of a positive element is a nonnegative real number. -/
theorem IsPositive.algTrace_nonneg {a : A} (ha : IsPositive a) :
    0 ≤ (algTrace a).re ∧ (algTrace a).im = 0 := by
  rw [isPositive_iff_forall_posSemidef] at ha
  rw [algTrace_def, multiMatrixTrace_apply]
  constructor
  · rw [Complex.re_sum]
    exact Finset.sum_nonneg fun x _ ↦ posSemidef_trace_re_nonneg (ha x)
  · rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [(ha x).isHermitian.trace_eq_sum_eigenvalues]
    simp

/-- Every positive element $a$ of a `FiniteDimCStarAlg` is bounded above by $\mathrm{tr}(a) \cdot 1$
in the positive cone: $\mathrm{tr}(a) \cdot 1 - a$ is positive. -/
theorem IsPositive.sub_le_algTrace_smul_one {a : A} (ha : IsPositive a) :
    IsPositive (((algTrace a).re : ℂ) • (1 : A) - a) := by
  rw [isPositive_iff_forall_posSemidef] at ha ⊢
  intro x
  let n := Fin (FiniteDimCStarAlg.blockDim (A := A) x)
  rw [map_sub, map_smul, map_one, Pi.sub_apply, Pi.smul_apply, Pi.one_apply]
  have hle : (FiniteDimCStarAlg.equivMultiMatrix a x).trace.re ≤ (algTrace a).re := by
    rw [algTrace_def, multiMatrixTrace_apply, Complex.re_sum]
    exact Finset.single_le_sum (fun y _ ↦ posSemidef_trace_re_nonneg (ha y)) (Finset.mem_univ x)
  have h1 := posSemidef_trace_re_smul_one_sub (ha x)
  have h2 : ((((algTrace a).re - (FiniteDimCStarAlg.equivMultiMatrix a x).trace.re : ℝ) : ℂ) •
      (1 : Matrix n n ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hle))
  have hsplit : ((algTrace a).re : ℂ) • (1 : Matrix n n ℂ) -
      FiniteDimCStarAlg.equivMultiMatrix a x =
      (((algTrace a).re - (FiniteDimCStarAlg.equivMultiMatrix a x).trace.re : ℝ) : ℂ) •
        (1 : Matrix n n ℂ) +
      (((FiniteDimCStarAlg.equivMultiMatrix a x).trace.re : ℂ) • (1 : Matrix n n ℂ) -
        FiniteDimCStarAlg.equivMultiMatrix a x) := by
    rw [Complex.ofReal_sub, sub_smul]
    abel
  rw [hsplit]
  exact h2.add h1

end PositivityFiniteDim

/-! ### Canonical structural maps and linear-map predicates -/

/-- The linear multiplication map $\mu_{\mathcal{A}} : \mathcal{A} \otimes \mathcal{A} \to
\mathcal{A}$ uniquely determined by $a_1 \otimes a_2 \mapsto a_1 a_2$. -/
@[expose]
def mulMap (A : Type*) [Ring A] [Algebra ℂ A] : A ⊗[ℂ] A →ₗ[ℂ] A := LinearMap.mul' ℂ A

/-- Applying `mulMap A` to a pure tensor $a_1 \otimes a_2$ produces the product $a_1 a_2$. -/
@[simp, grind =]
theorem mulMap_tmul {A : Type*} [Ring A] [Algebra ℂ A] (a₁ a₂ : A) :
    mulMap A (a₁ ⊗ₜ[ℂ] a₂) = a₁ * a₂ := rfl

/-- The unique unital linear map $\mathrm{!}_{\mathcal{A}} : \mathbb{C} \to \mathcal{A}$
sending $z \mapsto z \cdot 1_{\mathcal{A}}$. -/
@[expose]
def shriekMap (A : Type*) [Ring A] [Algebra ℂ A] : ℂ →ₗ[ℂ] A := Algebra.linearMap ℂ A

/-- Applying `shriekMap A` to $z \in \mathbb{C}$ yields $z \cdot 1_{\mathcal{A}}$. -/
@[simp, grind =]
theorem shriekMap_apply {A : Type*} [Ring A] [Algebra ℂ A] (z : ℂ) :
    shriekMap A z = z • (1 : A) := by
  change algebraMap ℂ A z = z • (1 : A)
  rw [Algebra.algebraMap_eq_smul_one]

/-- `shriekMap A` maps $1 \in \mathbb{C}$ to $1_{\mathcal{A}}$. -/
theorem shriekMap_one (A : Type*) [Ring A] [Algebra ℂ A] : shriekMap A 1 = 1 := by simp

/-- The left tensor factor inclusion $i_{\mathcal{A}} : \mathcal{A} \to \mathcal{A} \otimes
\mathcal{B}$ sending $a \mapsto a \otimes 1_{\mathcal{B}}$. -/
@[expose]
def includeLeftMap (A B : Type*) [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] :
    A →ₗ[ℂ] A ⊗[ℂ] B :=
  (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] B).toLinearMap

/-- Applying `includeLeftMap A B` to $a$ produces $a \otimes 1_{\mathcal{B}}$. -/
theorem includeLeftMap_apply {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (a : A) : includeLeftMap A B a = a ⊗ₜ[ℂ] 1 := rfl

/-- The right tensor factor inclusion $i_{\mathcal{B}} : \mathcal{B} \to \mathcal{A} \otimes
\mathcal{B}$ sending $b \mapsto 1_{\mathcal{A}} \otimes b$. -/
@[expose]
def includeRightMap (A B : Type*) [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] :
    B →ₗ[ℂ] A ⊗[ℂ] B :=
  (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] A ⊗[ℂ] B).toLinearMap

/-- Applying `includeRightMap A B` to $b$ produces $1_{\mathcal{A}} \otimes b$. -/
theorem includeRightMap_apply {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (b : B) : includeRightMap A B b = 1 ⊗ₜ[ℂ] b := rfl

/-- The tensor factor swap linear isomorphism
$\gamma : \mathcal{A} \otimes \mathcal{B} \simeq_{\mathbb{C}} \mathcal{B} \otimes \mathcal{A}$. -/
@[expose]
def swapMap (A B : Type*) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] :
    A ⊗[ℂ] B ≃ₗ[ℂ] B ⊗[ℂ] A := TensorProduct.comm ℂ A B

/-- Applying `swapMap A B` to a pure tensor $a \otimes b$ returns $b \otimes a$. -/
@[simp, grind =]
theorem swapMap_tmul {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (a : A) (b : B) : swapMap A B (a ⊗ₜ[ℂ] b) = b ⊗ₜ[ℂ] a := rfl

/-- Applying `(swapMap A B).symm` to a pure tensor $b \otimes a$ returns $a \otimes b$. -/
@[simp, grind =]
theorem swapMap_symm_tmul {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] (b : B) (a : A) : (swapMap A B).symm (b ⊗ₜ[ℂ] a) = a ⊗ₜ[ℂ] b := rfl

/-- `swapMap` commutes with the star involution on tensor products. -/
@[simp]
theorem swapMap_star {A B : Type*}
    [AddCommGroup A] [StarAddMonoid A] [Module ℂ A] [StarModule ℂ A]
    [AddCommGroup B] [StarAddMonoid B] [Module ℂ B] [StarModule ℂ B]
    (x : A ⊗[ℂ] B) : swapMap A B (star x) = star (swapMap A B x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]

/-- Multiplication $\mu_{\mathcal{A}}$ reverses the star involution up to the tensor swap $\gamma$:
$\mu_{\mathcal{A}}(x^\dagger) = (\mu_{\mathcal{A}}(\gamma(x)))^\dagger$. -/
theorem mulMap_star {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (x : A ⊗[ℂ] A) : mulMap A (star x) = star (mulMap A (swapMap A A x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a₁ a₂ => simp
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]

/-- The map $\mathrm{!}_{\mathcal{A}} \otimes G : \mathcal{C} \cong \mathbb{C} \otimes
\mathcal{C} \to \mathcal{A} \otimes \mathcal{B}$ sending $c \mapsto 1_{\mathcal{A}} \otimes G(c)$.
-/
@[expose]
def shriekTensorMap (A : Type*) {B C : Type*} [Ring A] [Algebra ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] (G : C →ₗ[ℂ] B) :
    C →ₗ[ℂ] A ⊗[ℂ] B :=
  TensorProduct.map (shriekMap A) G ∘ₗ (TensorProduct.lid ℂ C).symm.toLinearMap

/-- Applying `shriekTensorMap A G` to $c \in \mathcal{C}$ produces
$1_{\mathcal{A}} \otimes G(c)$. -/
@[simp, grind =]
theorem shriekTensorMap_apply (A : Type*) {B C : Type*} [Ring A] [Algebra ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] (G : C →ₗ[ℂ] B) (c : C) :
    shriekTensorMap A G c = (1 : A) ⊗ₜ[ℂ] G c := by simp [shriekTensorMap]

/-- A linear map $F : \mathcal{B} \to \mathcal{A}$ is $\dagger$-preserving (self-adjoint),
written $F \in \mathrm{Hom}_{\mathrm{sa}}(\mathcal{B}, \mathcal{A})$, if
$F(b^\dagger) = F(b)^\dagger$ for all $b \in \mathcal{B}$. -/
@[expose]
def IsSelfAdjointMap {A B : Type*} [AddCommGroup A] [StarAddMonoid A] [Module ℂ A]
    [AddCommGroup B] [StarAddMonoid B] [Module ℂ B] (F : B →ₗ[ℂ] A) : Prop :=
  ∀ b : B, F (star b) = star (F b)

/-- Characterization of `IsSelfAdjointMap`. -/
theorem isSelfAdjointMap_iff {A B : Type*} [AddCommGroup A] [StarAddMonoid A] [Module ℂ A]
    [AddCommGroup B] [StarAddMonoid B] [Module ℂ B] (F : B →ₗ[ℂ] A) :
    IsSelfAdjointMap F ↔ ∀ b : B, F (star b) = star (F b) := Iff.rfl

/-- Every positive linear map between unital complex $^*$-algebras is $\dagger$-preserving. -/
theorem IsPositiveMap.isSelfAdjointMap {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {F : B →ₗ[ℂ] A} (hF : IsPositiveMap F) : IsSelfAdjointMap F := by
  have hsa : ∀ h : B, IsSelfAdjoint h → IsSelfAdjoint (F h) := fun h hh ↦ by
    have hdecomp : h = (4 : ℂ)⁻¹ • (star (h + 1) * (h + 1) - star (h - 1) * (h - 1)) := by
      have hh' : star h = h := hh
      rw [star_add, star_sub, star_one, hh']
      have hdiff : (h + 1) * (h + 1) - (h - 1) * (h - 1) = (4 : ℂ) • h := by
        have h4 : (4 : ℂ) • h = h + h + h + h := by
          rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]
          simp only [add_smul, one_smul]
        rw [h4]
        simp only [add_mul, mul_add, sub_mul, mul_sub, mul_one, one_mul]
        abel
      rw [hdiff, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    rw [hdecomp, map_smul, map_sub]
    have h1 : IsSelfAdjoint (F (star (h + 1) * (h + 1))) :=
      (hF _ (isPositive_star_mul_self (h + 1))).isSelfAdjoint
    have h2 : IsSelfAdjoint (F (star (h - 1) * (h - 1))) :=
      (hF _ (isPositive_star_mul_self (h - 1))).isSelfAdjoint
    rw [IsSelfAdjoint, star_smul, star_sub, h1, h2]
    congr 1
    simp
  intro b
  obtain ⟨h₁, hh₁, h₂, hh₂, hb⟩ :
      ∃ h₁ : B, IsSelfAdjoint h₁ ∧ ∃ h₂ : B, IsSelfAdjoint h₂ ∧ b = h₁ + Complex.I • h₂ := by
    refine ⟨(2 : ℂ)⁻¹ • (b + star b), ?_, (2 * Complex.I)⁻¹ • (b - star b), ?_, ?_⟩
    · simp only [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
      congr 1; simp
    · simp only [IsSelfAdjoint, star_smul, star_sub, star_star]
      have hc : star ((2 * Complex.I)⁻¹ : ℂ) = -(2 * Complex.I)⁻¹ := by
        rw [star_inv₀, star_mul', Complex.star_def, Complex.conj_I, map_ofNat]
        field_simp
      rw [hc, neg_smul, ← smul_neg, neg_sub]
    · simp only [smul_smul]
      have hI : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
        field_simp [Complex.I_ne_zero]
      rw [hI, ← smul_add]
      have hsum : b + star b + (b - star b) = (2 : ℂ) • b := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
        abel
      rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have hsb : star b = h₁ - Complex.I • h₂ := by
    rw [hb, star_add, star_smul, hh₁, hh₂, Complex.star_def, Complex.conj_I, neg_smul,
      sub_eq_add_neg]
  rw [hsb, map_sub, map_smul, hb, map_add, map_smul, star_add, star_smul,
    hsa h₁ hh₁, hsa h₂ hh₂, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]

/-- A linear map $F : \mathcal{B} \to \mathcal{A}$ between unital algebras is unital if
$F(1_{\mathcal{B}}) = 1_{\mathcal{A}}$. -/
@[expose]
def IsUnitalMap {A B : Type*} [Semiring A] [Module ℂ A] [Semiring B] [Module ℂ B]
    (F : B →ₗ[ℂ] A) : Prop := F 1 = 1

/-- Characterization of `IsUnitalMap`. -/
@[simp, grind =]
theorem isUnitalMap_iff {A B : Type*} [Semiring A] [Module ℂ A] [Semiring B] [Module ℂ B]
    (F : B →ₗ[ℂ] A) : IsUnitalMap F ↔ F 1 = 1 := Iff.rfl

/-- A linear map $F : \mathcal{A} \to \mathcal{B}$ between finite-dimensional $C^*$-algebras is
trace-preserving if $\mathrm{tr}(F(a)) = \mathrm{tr}(a)$ for all $a \in \mathcal{A}$. -/
@[expose]
def IsTracePreservingMap {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
    (F : A →ₗ[ℂ] B) : Prop := ∀ a : A, algTrace (F a) = algTrace a

/-- Characterization of `IsTracePreservingMap`. -/
theorem isTracePreservingMap_iff {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
    (F : A →ₗ[ℂ] B) : IsTracePreservingMap F ↔ ∀ a : A, algTrace (F a) = algTrace a := Iff.rfl

/-- A linear functional $\omega : \mathcal{A} \to \mathbb{C}$ is a state if it is positive and
unital. -/
@[expose]
def IsState {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (ω : A →ₗ[ℂ] ℂ) : Prop :=
  IsPositiveMap ω ∧ IsUnitalMap ω

/-- Characterization of `IsState`. -/
theorem isState_iff {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (ω : A →ₗ[ℂ] ℂ) :
    IsState ω ↔ IsPositiveMap ω ∧ IsUnitalMap ω := Iff.rfl

end Papers.arxiv_2202_03607
