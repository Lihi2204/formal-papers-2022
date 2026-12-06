module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Baker, Hedi Xia, Yiwei Wang, Elena
   Cherkaev, Akil Narayan, Long Chen, Jack Xin, Andrea L. Bertozzi, Stanley J. Osher, Bao Wang,
   "Proximal Implicit ODE Solvers for Accelerating Learning Neural ODEs", arXiv:2204.08621v1,
   https://arxiv.org/abs/2204.08621. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2204_08621.EnergyStability
public import Papers.arxiv_2204_08621.LinearStability
public import Papers.arxiv_2204_08621.ProximalFormulations

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Section 4 Benchmarks and Intended-Domain Non-Vacuity Witnesses

Formalization under standard Lean axioms of the Section 4 numerical benchmarks and intended-domain
joint non-vacuity witnesses on the 128-node periodic grid and 2D non-convex double-well potential
in Baker et al., *Proximal Implicit ODE Solvers for Accelerating Learning Neural ODEs*
(`arXiv:2204.08621v1`).

## Main declarations

- **1D periodic finite-difference diffusion (`Section 4.1`, `Eq. 15`)**: `discreteLaplacian1D`
  (realized directly via canonical `Matrix.periodicLaplacian`), `discreteDirichletEnergy`,
  `discreteLaplacian1D_mulVec`, `discreteLaplacian1D_isSymm`, `discreteLaplacian1D_isHermitian`,
  `discreteLaplacian1D_dotProduct`, `discreteLaplacian1D_posSemidef`,
  `discreteLaplacian1D_const_mem_ker`, `discreteLaplacian1D_stiffnessRatio_zero`,
  `dft_discreteLaplacian1D_mulVec`, `discreteDirichletEnergy_nonneg`,
  `convexOn_discreteDirichletEnergy`, `hasGradientAt_discreteDirichletEnergy`,
  `diffusion128_intended_domain_witness`, `doubleWell2D`, and
  `doubleWell2D_intended_domain_witness`.
- **Continuous Normalizing Flows / FFJORD (`Section 4.2`)**: `softplus` (reusing canonical
  `Real.softplus`), `softplus_def`, `contDiff_softplus`, `hasDerivAt_softplus`,
  `deriv_softplus_mem_Ioo`, and `ffjord_logDet_hasDerivAt`.
- **GRAND row-stochastic attention spectrum (`Section 4.3`, `Eq. 16`)**:
  `grandAttention_eigenvalue_re_nonpos`, `grandAttention_spectrum_re_nonpos`, and
  `grandAttention_zero_mem_spectrum`, proving via `Matrix.rowStochastic` and Gershgorin's circle
  theorem (`Matrix.exists_mem_gershgorinRowDisk_of_hasEigenvalue`) that every eigenvalue of
  `(A - I)` has non-positive real part and `0` lies in its spectrum.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2204.08621v1`):
  - Section 4.1 (`Eq. (15)`, Sec. 1.1 line 275 and lines 1182–1210):
    `discreteLaplacian1D`, `discreteDirichletEnergy`, `discreteLaplacian1D_mulVec`,
    `discreteLaplacian1D_isSymm`, `discreteLaplacian1D_dotProduct`,
    `discreteLaplacian1D_posSemidef`, `discreteLaplacian1D_const_mem_ker`,
    `discreteLaplacian1D_stiffnessRatio_zero`, `dft_discreteLaplacian1D_mulVec`,
    `discreteDirichletEnergy_nonneg`, `convexOn_discreteDirichletEnergy`,
    `hasGradientAt_discreteDirichletEnergy`, `diffusion128_intended_domain_witness`.
  - Section 4.2 (line 1406): `softplus`, `contDiff_softplus`, `hasDerivAt_softplus`,
    `deriv_softplus_mem_Ioo`, `ffjord_logDet_hasDerivAt`.
  - Section 4.3 (`Eq. (16)`, Sec. 1.1 line 275 and lines 1451–1455):
    `grandAttention_eigenvalue_re_nonpos`, `grandAttention_spectrum_re_nonpos`,
    `grandAttention_zero_mem_spectrum`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08621

open Filter Set Topology InnerProductSpace
open scoped RealInnerProductSpace Matrix

/-! ### Section 4.1: Discrete 1D Periodic Finite-Difference Diffusion (`Eq. 15`) -/

section Diffusion1DBenchmark

/-- Discrete 1D periodic central finite-difference Laplacian matrix on `N` grid nodes with mesh
spacing `dx`, realized directly from the canonical `Matrix.periodicLaplacian N` via
`ZMod.finEquiv N`. -/
@[nolint defsWithUnderscore]
def discreteLaplacian1D (N : ℕ) [NeZero N] (dx : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / dx ^ 2) •
    (Matrix.periodicLaplacian N).reindex
      (ZMod.finEquiv N).toEquiv.symm (ZMod.finEquiv N).toEquiv.symm

/-- Definitional unfolding of `discreteLaplacian1D`. -/
lemma discreteLaplacian1D_def (N : ℕ) [NeZero N] (dx : ℝ) :
    discreteLaplacian1D N dx =
      (1 / dx ^ 2) •
        (Matrix.periodicLaplacian N).reindex
          (ZMod.finEquiv N).toEquiv.symm (ZMod.finEquiv N).toEquiv.symm := by rfl

/-- Entry evaluation of `discreteLaplacian1D`. -/
@[simp, grind =]
lemma discreteLaplacian1D_apply (N : ℕ) [NeZero N] (dx : ℝ) (i j : Fin N) :
    discreteLaplacian1D N dx i j =
      (if i = j then 2 / dx ^ 2 else 0) -
        (if j = i + 1 then 1 / dx ^ 2 else 0) -
        (if j = i - 1 then 1 / dx ^ 2 else 0) := by
  rw [discreteLaplacian1D_def, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm]
  change (1 / dx ^ 2) * Matrix.periodicLaplacian N (ZMod.finEquiv N i) (ZMod.finEquiv N j) = _
  rw [Matrix.periodicLaplacian_apply]
  have h0 : (ZMod.finEquiv N j = ZMod.finEquiv N i) ↔ i = j := by
    rw [(ZMod.finEquiv N).injective.eq_iff, eq_comm]
  have h1 : (ZMod.finEquiv N j = ZMod.finEquiv N i + 1) ↔ j = i + 1 := by
    rw [← map_one (ZMod.finEquiv N), ← map_add, (ZMod.finEquiv N).injective.eq_iff]
  have h2 : (ZMod.finEquiv N j = ZMod.finEquiv N i - 1) ↔ j = i - 1 := by
    rw [← map_one (ZMod.finEquiv N), ← map_sub, (ZMod.finEquiv N).injective.eq_iff]
  simp only [h0, h1, h2]
  split_ifs <;> ring

private lemma discreteLaplacian1D_mulVec_eq_periodicLaplacian (N : ℕ) [NeZero N] (dx : ℝ)
    (v : Fin N → ℝ) (i : Fin N) :
    (discreteLaplacian1D N dx *ᵥ v) i =
      (1 / dx ^ 2) *
        (Matrix.periodicLaplacian N *ᵥ (v ∘ (ZMod.finEquiv N).symm)) (ZMod.finEquiv N i) := by
  rw [discreteLaplacian1D_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm]
  refine Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun j ↦ ?_
  simp

/-- Discrete Dirichlet energy `(1 / (2 * dx^2)) * ∑ i, (h (i + 1) - h i)^2` associated with
1D periodic diffusion on `EuclideanSpace ℝ (Fin N)`. -/
@[nolint defsWithUnderscore]
def discreteDirichletEnergy (N : ℕ) [NeZero N] (dx : ℝ) (h : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / (2 * dx ^ 2)) * ∑ i : Fin N, (h (i + 1) - h i) ^ 2

/-- Definitional unfolding of `discreteDirichletEnergy`. -/
lemma discreteDirichletEnergy_def (N : ℕ) [NeZero N] (dx : ℝ) (h : EuclideanSpace ℝ (Fin N)) :
    discreteDirichletEnergy N dx h =
      (1 / (2 * dx ^ 2)) * ∑ i : Fin N, (h (i + 1) - h i) ^ 2 := by rfl

/-- Action of `discreteLaplacian1D N dx` on a grid vector `v : Fin N → ℝ`. -/
theorem discreteLaplacian1D_mulVec (N : ℕ) [NeZero N] (dx : ℝ) (v : Fin N → ℝ) (i : Fin N) :
    (discreteLaplacian1D N dx *ᵥ v) i = (2 * v i - v (i + 1) - v (i - 1)) / dx ^ 2 := by
  rw [discreteLaplacian1D_mulVec_eq_periodicLaplacian, Matrix.periodicLaplacian_mulVec]
  have h1 : (ZMod.finEquiv N).symm (ZMod.finEquiv N i + 1) = i + 1 := by
    rw [← map_one (ZMod.finEquiv N), ← map_add, RingEquiv.symm_apply_apply]
  have h2 : (ZMod.finEquiv N).symm (ZMod.finEquiv N i - 1) = i - 1 := by
    rw [← map_one (ZMod.finEquiv N), ← map_sub, RingEquiv.symm_apply_apply]
  simp only [Function.comp_apply, RingEquiv.symm_apply_apply, h1, h2]
  ring

/-- The 1D periodic finite-difference Laplacian matrix is symmetric. -/
theorem discreteLaplacian1D_isSymm (N : ℕ) [NeZero N] (dx : ℝ) :
    (discreteLaplacian1D N dx).IsSymm := by
  rw [Matrix.IsSymm, discreteLaplacian1D_def, Matrix.transpose_smul, Matrix.transpose_reindex,
    (Matrix.isSymm_periodicLaplacian N).eq]

/-- The 1D periodic finite-difference Laplacian matrix is Hermitian. -/
theorem discreteLaplacian1D_isHermitian (N : ℕ) [NeZero N] (dx : ℝ) :
    (discreteLaplacian1D N dx).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, conj_trivial]
  exact ((discreteLaplacian1D_isSymm N dx).apply j i).symm

/-- Quadratic form identity for `discreteLaplacian1D`:
`v ⬝ᵥ (discreteLaplacian1D N dx *ᵥ v) = (1 / dx^2) * ∑ i, (v (i + 1) - v i)^2`. -/
theorem discreteLaplacian1D_dotProduct (N : ℕ) [NeZero N] (dx : ℝ) (v : Fin N → ℝ) :
    v ⬝ᵥ (discreteLaplacian1D N dx *ᵥ v) =
      (1 / dx ^ 2) * ∑ i : Fin N, (v (i + 1) - v i) ^ 2 := by
  have hquad :
      v ⬝ᵥ (discreteLaplacian1D N dx *ᵥ v) =
        (1 / dx ^ 2) *
          ((v ∘ (ZMod.finEquiv N).symm) ⬝ᵥ
            (Matrix.periodicLaplacian N *ᵥ (v ∘ (ZMod.finEquiv N).symm))) := by
    simp only [dotProduct, discreteLaplacian1D_mulVec_eq_periodicLaplacian]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun i ↦ ?_
    change v i * ((1 / dx ^ 2) *
        (Matrix.periodicLaplacian N *ᵥ (v ∘ (ZMod.finEquiv N).symm)) (ZMod.finEquiv N i)) =
      (1 / dx ^ 2) * (v ((ZMod.finEquiv N).symm (ZMod.finEquiv N i)) *
        (Matrix.periodicLaplacian N *ᵥ (v ∘ (ZMod.finEquiv N).symm)) (ZMod.finEquiv N i))
    rw [RingEquiv.symm_apply_apply]
    ring
  rw [hquad, Matrix.dotProduct_periodicLaplacian_mulVec]
  congr 1
  refine (Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun i ↦ ?_).symm
  have h1 : (ZMod.finEquiv N).symm (ZMod.finEquiv N i + 1) = i + 1 := by
    rw [← map_one (ZMod.finEquiv N), ← map_add, RingEquiv.symm_apply_apply]
  simp [h1]

/-- The 1D periodic finite-difference Laplacian matrix is positive semidefinite. -/
theorem discreteLaplacian1D_posSemidef (N : ℕ) [NeZero N] (dx : ℝ) :
    (discreteLaplacian1D N dx).PosSemidef := by
  rw [discreteLaplacian1D_def, Matrix.reindex_apply]
  exact ((Matrix.posSemidef_periodicLaplacian N).submatrix _).smul (by positivity)

/-- Constant grid vectors lie in the kernel of `discreteLaplacian1D`, and `0` lies in the complex
spectrum of `discreteLaplacian1D`. -/
theorem discreteLaplacian1D_const_mem_ker (N : ℕ) [NeZero N] (dx : ℝ) :
    discreteLaplacian1D N dx *ᵥ (fun _ ↦ 1) = 0 ∧
      (0 : ℂ) ∈ spectrum ℂ ((discreteLaplacian1D N dx).map Complex.ofReal) := by
  have hker : discreteLaplacian1D N dx *ᵥ (fun _ ↦ 1) = 0 := by
    ext i
    rw [discreteLaplacian1D_mulVec_eq_periodicLaplacian]
    change (1 / dx ^ 2) * (Matrix.periodicLaplacian N *ᵥ (fun _ ↦ 1)) (ZMod.finEquiv N i) = 0
    rw [Matrix.periodicLaplacian_mulVec_const, Pi.zero_apply, mul_zero]
  refine ⟨hker, ?_⟩
  rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun _ ↦ (1 : ℂ), fun h1 ↦ ?_, ?_⟩
  · have := congr_fun h1 0
    simp at this
  · ext i
    have hi := congr_fun hker i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi ⊢
    exact_mod_cast hi

/-- Because `0` lies in the spectrum of `discreteLaplacian1D N dx` (mathematically infinite
stiffness ratio), the real-valued totalization `stiffnessRatio (discreteLaplacian1D N dx)`
evaluates to `0`. -/
theorem discreteLaplacian1D_stiffnessRatio_zero (N : ℕ) [NeZero N] (dx : ℝ) :
    stiffnessRatio (discreteLaplacian1D N dx) = 0 :=
  stiffnessRatio_eq_zero_of_zero_mem_spectrum _ (discreteLaplacian1D_const_mem_ker N dx).2

/-- Exact Discrete Fourier Transform diagonalization of `discreteLaplacian1D N dx` via
`Matrix.dft_periodicLaplacian_mulVec`. -/
theorem dft_discreteLaplacian1D_mulVec (N : ℕ) [NeZero N] (dx : ℝ) (v : Fin N → ℝ)
    (k : ZMod N) :
    ZMod.dft (fun i : ZMod N ↦
        (((discreteLaplacian1D N dx *ᵥ v) ((ZMod.finEquiv N).symm i)) : ℂ)) k =
      ((Matrix.periodicLaplacianEig N k / dx ^ 2 : ℝ) : ℂ) *
        ZMod.dft (fun i : ZMod N ↦ (v ((ZMod.finEquiv N).symm i) : ℂ)) k := by
  have hfn :
      (fun i : ZMod N ↦ (((discreteLaplacian1D N dx *ᵥ v) ((ZMod.finEquiv N).symm i)) : ℂ)) =
        ((1 / dx ^ 2 : ℝ) : ℂ) •
          fun i : ZMod N ↦
            ((Matrix.periodicLaplacian N *ᵥ (v ∘ (ZMod.finEquiv N).symm)) i : ℂ) := by
    ext i
    rw [discreteLaplacian1D_mulVec_eq_periodicLaplacian, RingEquiv.apply_symm_apply]
    simp [Complex.ofReal_mul]
  rw [hfn, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.dft_periodicLaplacian_mulVec]
  dsimp only [Function.comp_apply]
  push_cast
  ring

/-- Nonnegativity of the discrete Dirichlet energy. -/
theorem discreteDirichletEnergy_nonneg (N : ℕ) [NeZero N] (dx : ℝ)
    (h : EuclideanSpace ℝ (Fin N)) : 0 ≤ discreteDirichletEnergy N dx h := by
  unfold discreteDirichletEnergy
  positivity

/-- Convexity of the discrete Dirichlet energy on `EuclideanSpace ℝ (Fin N)`. -/
theorem convexOn_discreteDirichletEnergy (N : ℕ) [NeZero N] (dx : ℝ) :
    ConvexOn ℝ Set.univ (discreteDirichletEnergy N dx) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [discreteDirichletEnergy, smul_eq_mul]
  have hsum : ∑ i : Fin N, ((a • x + b • y) (i + 1) - (a • x + b • y) i) ^ 2 ≤
      a * ∑ i : Fin N, (x (i + 1) - x i) ^ 2 + b * ∑ i : Fin N, (y (i + 1) - y i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    set u : ℝ := x (i + 1) - x i
    set v : ℝ := y (i + 1) - y i
    have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      have ha2 : a ^ 2 = a - a * b := by nlinarith
      have hb2 : b ^ 2 = b - a * b := by nlinarith
      calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
          = (a - a ^ 2) * u ^ 2 + (b - b ^ 2) * v ^ 2 - 2 * a * b * u * v := by ring
        _ = a * b * u ^ 2 + a * b * v ^ 2 - 2 * a * b * u * v := by rw [ha2, hb2]; ring
        _ = a * b * (u - v) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hlin : (a * (x (i + 1) - x i) + b * (y (i + 1) - y i)) ^ 2 = (a * u + b * v) ^ 2 := rfl
    linarith
  have hc : 0 ≤ 1 / (2 * dx ^ 2) := by positivity
  calc (1 / (2 * dx ^ 2)) * ∑ i : Fin N, ((a • x + b • y) (i + 1) - (a • x + b • y) i) ^ 2
      ≤ (1 / (2 * dx ^ 2)) *
          (a * ∑ i : Fin N, (x (i + 1) - x i) ^ 2 + b * ∑ i : Fin N, (y (i + 1) - y i) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum hc
    _ = a * ((1 / (2 * dx ^ 2)) * ∑ i : Fin N, (x (i + 1) - x i) ^ 2) +
          b * ((1 / (2 * dx ^ 2)) * ∑ i : Fin N, (y (i + 1) - y i) ^ 2) := by ring

private def coordDiffCLM (N : ℕ) [NeZero N] (i : Fin N) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ where
  toFun h := h (i + 1) - h i
  map_add' x y := by simp only [PiLp.add_apply]; ring
  map_smul' c x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  cont := (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) (i + 1)).sub
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i)

private lemma contDiff_discreteDirichletEnergy (N : ℕ) [NeZero N] (dx : ℝ) :
    ContDiff ℝ 2 (discreteDirichletEnergy N dx) := by
  have htop : ContDiff ℝ ⊤ (discreteDirichletEnergy N dx) := by
    unfold discreteDirichletEnergy
    refine ContDiff.mul contDiff_const (ContDiff.sum fun i _ ↦ ?_)
    exact (coordDiffCLM N i).contDiff.pow 2
  exact htop.of_le (by decide)

/-- The gradient of `discreteDirichletEnergy N dx` at `h` is the discrete Laplacian
`discreteLaplacian1D N dx *ᵥ h`, identifying `dh/dt = -L h` with the gradient flow
`dh/dt = -∇ F_N(h)`. -/
theorem hasGradientAt_discreteDirichletEnergy (N : ℕ) [NeZero N] (dx : ℝ)
    (h : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (discreteDirichletEnergy N dx)
      (WithLp.toLp 2 (discreteLaplacian1D N dx *ᵥ h.ofLp)) h := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i : Fin N,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ (coordDiffCLM N i x) ^ 2)
        ((2 • coordDiffCLM N i h ^ (2 - 1)) • coordDiffCLM N i) h :=
    fun i ↦ (coordDiffCLM N i).hasFDerivAt.pow 2
  have hsum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, (x (i + 1) - x i) ^ 2)
      (∑ i : Fin N, (2 • coordDiffCLM N i h ^ (2 - 1)) • coordDiffCLM N i) h :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hfd := hsum.const_mul (1 / (2 * dx ^ 2))
  have hclm : toDual ℝ (EuclideanSpace ℝ (Fin N))
        (WithLp.toLp 2 (discreteLaplacian1D N dx *ᵥ h.ofLp)) =
      (1 / (2 * dx ^ 2)) •
        ∑ i : Fin N, (2 • coordDiffCLM N i h ^ (2 - 1)) • coordDiffCLM N i := by
    ext δ
    simp only [toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      smul_apply, sum_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    dsimp [coordDiffCLM]
    simp_rw [discreteLaplacian1D_mulVec]
    have hshift1 : ∑ i : Fin N, h (i + 1) * δ (i + 1) = ∑ i : Fin N, h i * δ i :=
      Fintype.sum_equiv (Equiv.addRight (1 : Fin N)) _ _ fun _ ↦ rfl
    have hshift2 : ∑ i : Fin N, h (i - 1) * δ i = ∑ i : Fin N, h i * δ (i + 1) :=
      Fintype.sum_equiv (Equiv.subRight (1 : Fin N)) _ _ fun i ↦ by
        simp only [Equiv.subRight_apply, sub_add_cancel]
    have hterm1 : ∀ i : Fin N, δ i * ((2 * h i - h (i + 1) - h (i - 1)) / dx ^ 2) =
        (1 / dx ^ 2) * (2 * (h i * δ i) - h (i + 1) * δ i - h (i - 1) * δ i) := fun i ↦ by ring
    have hL : ∑ i : Fin N, δ i * ((2 * h i - h (i + 1) - h (i - 1)) / dx ^ 2) =
        (1 / dx ^ 2) *
          (2 * ∑ i : Fin N, h i * δ i - ∑ i : Fin N, h (i + 1) * δ i -
            ∑ i : Fin N, h (i - 1) * δ i) := by
      simp_rw [hterm1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hterm2 : ∀ i : Fin N,
        (1 / (2 * dx ^ 2)) * (2 * (h (i + 1) - h i) ^ 1 * (δ (i + 1) - δ i)) =
        (1 / dx ^ 2) *
          (h (i + 1) * δ (i + 1) - h (i + 1) * δ i - h i * δ (i + 1) + h i * δ i) :=
      fun i ↦ by ring
    have hR : (1 / (2 * dx ^ 2)) *
          ∑ i : Fin N, 2 * (h (i + 1) - h i) ^ 1 * (δ (i + 1) - δ i) =
        (1 / dx ^ 2) *
          (∑ i : Fin N, h (i + 1) * δ (i + 1) - ∑ i : Fin N, h (i + 1) * δ i -
            ∑ i : Fin N, h i * δ (i + 1) + ∑ i : Fin N, h i * δ i) := by
      rw [Finset.mul_sum]
      simp_rw [hterm2, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hL, hR, hshift1, hshift2]
    ring
  rw [hclm]
  exact hfd

private lemma exists_unique_laplacian_linear_solve (N : ℕ) [NeZero N] (dx a b : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (rhs : EuclideanSpace ℝ (Fin N)) :
    ∃! z : EuclideanSpace ℝ (Fin N),
      a • z + b • WithLp.toLp 2 (discreteLaplacian1D N dx *ᵥ z.ofLp) = rhs := by
  let M : Matrix (Fin N) (Fin N) ℝ := a • 1 + b • discreteLaplacian1D N dx
  have hdot_pos : ∀ v : Fin N → ℝ, M *ᵥ v = 0 → v = 0 := by
    intro v hv
    have h0 : v ⬝ᵥ (M *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    have hquad : v ⬝ᵥ (M *ᵥ v) =
        a * (v ⬝ᵥ v) + b * (v ⬝ᵥ (discreteLaplacian1D N dx *ᵥ v)) := by
      simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hL_nonneg : 0 ≤ v ⬝ᵥ (discreteLaplacian1D N dx *ᵥ v) := by
      rw [discreteLaplacian1D_dotProduct]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hvv_nonneg : 0 ≤ v ⬝ᵥ v := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    have hvv_zero : v ⬝ᵥ v = 0 := by nlinarith
    exact dotProduct_self_eq_zero.mp hvv_zero
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    exact hdot_pos
  have hsurj : Function.Surjective M.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨v, hv⟩ := hsurj rhs.ofLp
  have hzv : a • WithLp.toLp 2 v + b • WithLp.toLp 2 (discreteLaplacian1D N dx *ᵥ v) = rhs := by
    ext i
    have hi := congr_fun hv i
    simpa [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hi
  refine ⟨WithLp.toLp 2 v, hzv, fun z hz ↦ ?_⟩
  have hdiff : M *ᵥ (z.ofLp - v) = 0 := by
    ext i
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin N) ↦ w i) hz
    have h2 := congr_arg (fun w : EuclideanSpace ℝ (Fin N) ↦ w i) hzv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2
    simp only [M, Matrix.mulVec_sub, Pi.sub_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hzi : z.ofLp i = z i := rfl
    rw [hzi]
    linarith
  have hzv_eq : z.ofLp - v = 0 := hdot_pos (z.ofLp - v) hdiff
  ext i
  exact sub_eq_zero.mp (congr_fun hzv_eq i)

private lemma discreteDirichletEnergy_taylor (N : ℕ) [NeZero N] (dx : ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    discreteDirichletEnergy N dx y - discreteDirichletEnergy N dx x =
      inner ℝ (y - x) (WithLp.toLp 2 (discreteLaplacian1D N dx *ᵥ x.ofLp)) +
        discreteDirichletEnergy N dx (y - x) := by
  have h1 : discreteDirichletEnergy N dx x =
      (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (discreteLaplacian1D N dx *ᵥ x.ofLp)) := by
    rw [discreteLaplacian1D_dotProduct, discreteDirichletEnergy_def]
    ring
  have h2 : discreteDirichletEnergy N dx y =
      (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (discreteLaplacian1D N dx *ᵥ y.ofLp)) := by
    rw [discreteLaplacian1D_dotProduct, discreteDirichletEnergy_def]
    ring
  have h3 : discreteDirichletEnergy N dx (y - x) =
      (1 / 2 : ℝ) * ((y.ofLp - x.ofLp) ⬝ᵥ (discreteLaplacian1D N dx *ᵥ (y.ofLp - x.ofLp))) := by
    rw [discreteLaplacian1D_dotProduct, discreteDirichletEnergy_def]
    simp only [PiLp.sub_apply, Pi.sub_apply]
    ring
  have hsymm : x.ofLp ⬝ᵥ (discreteLaplacian1D N dx *ᵥ y.ofLp) =
      y.ofLp ⬝ᵥ (discreteLaplacian1D N dx *ᵥ x.ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (discreteLaplacian1D_isSymm N dx).eq,
      dotProduct_comm]
  have hinn : inner ℝ (y - x) (WithLp.toLp 2 (discreteLaplacian1D N dx *ᵥ x.ofLp)) =
      (y.ofLp - x.ofLp) ⬝ᵥ (discreteLaplacian1D N dx *ᵥ x.ofLp) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, PiLp.sub_apply,
      Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h1, h2, h3, hinn]
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  linarith

private lemma discreteDirichletEnergy_sub_symm (N : ℕ) [NeZero N] (dx : ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    discreteDirichletEnergy N dx (x - y) = discreteDirichletEnergy N dx (y - x) := by
  simp only [discreteDirichletEnergy_def, PiLp.sub_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Intended-domain joint non-vacuity witness on the 128-node periodic spatial grid
(`N = 128`, `dx = 1 / 127`): the discrete Dirichlet energy `F` is `C^2`, convex, bounded below,
and for any `s > 0` and prior states `h_prev, h_k`, admits unique proximal Backward Euler,
Crank–Nicolson, and `BDF2` updates satisfying both the implicit ODE equations and their discrete
energy-dissipation inequalities. -/
theorem diffusion128_intended_domain_witness : (
    let F : EuclideanSpace ℝ (Fin 128) → ℝ := discreteDirichletEnergy 128 (1 / 127)
    let f : EuclideanSpace ℝ (Fin 128) → EuclideanSpace ℝ (Fin 128) :=
      fun h ↦ -WithLp.toLp 2 (discreteLaplacian1D 128 (1 / 127) *ᵥ h.ofLp)
    ContDiff ℝ 2 F ∧
      ConvexOn ℝ Set.univ F ∧
      BddBelow (Set.range F) ∧
      ∀ (s : ℝ), 0 < s → ∀ (h_prev h_k : EuclideanSpace ℝ (Fin 128)),
        (∃! h_be, IsProxBackwardEulerStep F s h_k h_be ∧
          IsBackwardEulerStep f s h_k h_be ∧
          F h_be + (1 / (2 * s)) * ‖h_be - h_k‖ ^ 2 ≤ F h_k) ∧
        (∃! h_cn, IsProxCrankNicolsonStep F s h_k h_cn ∧
          IsCrankNicolsonStep f s h_k h_cn ∧
          F h_cn + inner ℝ (h_cn - h_k) (gradient F h_k) ≤ F h_k ∧
          F h_cn ≤ F h_k) ∧
        (∃! h_bdf2, IsProxBdf2Step F s h_k h_prev h_bdf2 ∧
          IsBdf2Step f s h_k h_prev h_bdf2 ∧
          F h_bdf2 + (1 / (4 * s)) * ‖h_bdf2 - h_k‖ ^ 2 ≤
            F h_k + (1 / (4 * s)) * ‖h_k - h_prev‖ ^ 2)) := by
  intro F f
  have hc2 : ContDiff ℝ 2 F := contDiff_discreteDirichletEnergy 128 (1 / 127)
  have hconv : ConvexOn ℝ Set.univ F := convexOn_discreteDirichletEnergy 128 (1 / 127)
  have hbdd : BddBelow (Set.range F) :=
    ⟨0, by rintro _ ⟨h, rfl⟩; exact discreteDirichletEnergy_nonneg _ _ h⟩
  have hgrad : ∀ h, HasGradientAt F (-f h) h := by
    intro h
    change HasGradientAt (discreteDirichletEnergy 128 (1 / 127))
      (- -WithLp.toLp 2 (discreteLaplacian1D 128 (1 / 127) *ᵥ h.ofLp)) h
    rw [neg_neg]
    exact hasGradientAt_discreteDirichletEnergy 128 (1 / 127) h
  refine ⟨hc2, hconv, hbdd, fun s hs h_prev h_k ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h_be, hh_be, huniq⟩ :=
      exists_unique_laplacian_linear_solve 128 (1 / 127) 1 s zero_lt_one hs.le h_k
    have hh_be' : (1 : ℝ) • h_be + s • (-f h_be) = h_k := by simpa [f] using hh_be
    have hbe_step : IsBackwardEulerStep f s h_k h_be := by
      rw [isBackwardEulerStep_iff]
      calc h_be
          = ((1 : ℝ) • h_be + s • (-f h_be)) + s • f h_be := by module
        _ = h_k + s • f h_be := by rw [hh_be']
    have hbe_prox : IsProxBackwardEulerStep F s h_k h_be :=
      (isProxBackwardEulerStep_iff_isBackwardEulerStep_of_convexOn hs
        (convexOn_proxBackwardEulerObj_of_convexOn hs h_k hconv) hgrad).mpr hbe_step
    have hbe_diss : F h_be + (1 / (2 * s)) * ‖h_be - h_k‖ ^ 2 ≤ F h_k := by
      have hmin : proxBackwardEulerObj F s h_k h_be ≤ proxBackwardEulerObj F s h_k h_k :=
        (isProxBackwardEulerStep_iff F s h_k h_be).mp hbe_prox (Set.mem_univ h_k)
      rw [proxBackwardEulerObj_def, proxBackwardEulerObj_def] at hmin
      simp only [sub_self, norm_zero] at hmin
      linarith
    refine ⟨h_be, ⟨hbe_prox, hbe_step, hbe_diss⟩, fun z ⟨_, hz_step, _⟩ ↦ huniq z ?_⟩
    rw [isBackwardEulerStep_iff] at hz_step
    have hz1 : z - s • f z = h_k := by
      calc z - s • f z = z - (h_k + s • f z) + h_k := by module
        _ = z - z + h_k := by rw [← hz_step]
        _ = h_k := by module
    simpa [f, sub_eq_add_neg] using hz1
  · let rhs_cn : EuclideanSpace ℝ (Fin 128) :=
      h_k - (s / 2) • WithLp.toLp 2 (discreteLaplacian1D 128 (1 / 127) *ᵥ h_k.ofLp)
    obtain ⟨h_cn, hh_cn, huniq⟩ :=
      exists_unique_laplacian_linear_solve 128 (1 / 127) 1 (s / 2)
        zero_lt_one (half_pos hs).le rhs_cn
    have hh_cn' : (1 : ℝ) • h_cn + (s / 2) • (-f h_cn) = rhs_cn := by simpa [f] using hh_cn
    have hcn_step : IsCrankNicolsonStep f s h_k h_cn := by
      rw [isCrankNicolsonStep_iff]
      calc h_cn
          = ((1 : ℝ) • h_cn + (s / 2) • (-f h_cn)) + (s / 2) • f h_cn := by module
        _ = rhs_cn + (s / 2) • f h_cn := by rw [hh_cn']
        _ = h_k + (s / 2) • (f h_cn + f h_k) := by simp only [rhs_cn, f]; module
    have hcn_prox : IsProxCrankNicolsonStep F s h_k h_cn :=
      (isProxCrankNicolsonStep_iff_isCrankNicolsonStep_of_convexOn hs
        (convexOn_proxCrankNicolsonObj_of_convexOn hs h_k hconv) hgrad).mpr hcn_step
    have hcn_diss1 : F h_cn + inner ℝ (h_cn - h_k) (gradient F h_k) ≤ F h_k := by
      have hmin : proxCrankNicolsonObj F s h_k h_cn ≤ proxCrankNicolsonObj F s h_k h_k :=
        (isProxCrankNicolsonStep_iff F s h_k h_cn).mp hcn_prox (Set.mem_univ h_k)
      rw [proxCrankNicolsonObj_def, proxCrankNicolsonObj_def] at hmin
      simp only [sub_self, norm_zero, inner_zero_left] at hmin
      have hpos : 0 ≤ (1 / s) * ‖h_cn - h_k‖ ^ 2 := by positivity
      linarith
    have hcn_diss2 : F h_cn ≤ F h_k := by
      have ht1 : F h_cn - F h_k = inner ℝ (h_cn - h_k) (-f h_k) + F (h_cn - h_k) := by
        simpa [F, f] using discreteDirichletEnergy_taylor 128 (1 / 127) h_k h_cn
      have ht2 : F h_k - F h_cn = inner ℝ (h_k - h_cn) (-f h_cn) + F (h_k - h_cn) := by
        simpa [F, f] using discreteDirichletEnergy_taylor 128 (1 / 127) h_cn h_k
      have hsymm_F : F (h_k - h_cn) = F (h_cn - h_k) :=
        discreteDirichletEnergy_sub_symm 128 (1 / 127) h_k h_cn
      have hinn_sum : 2 * (F h_cn - F h_k) = -inner ℝ (h_cn - h_k) (f h_cn + f h_k) := by
        have h1 : inner ℝ (h_cn - h_k) (-f h_k) = -inner ℝ (h_cn - h_k) (f h_k) :=
          inner_neg_right _ _
        have h2 : inner ℝ (h_k - h_cn) (-f h_cn) = inner ℝ (h_cn - h_k) (f h_cn) := by
          rw [inner_neg_right, ← neg_sub h_cn h_k, inner_neg_left, neg_neg]
        have h3 : inner ℝ (h_cn - h_k) (f h_cn + f h_k) =
            inner ℝ (h_cn - h_k) (f h_cn) + inner ℝ (h_cn - h_k) (f h_k) :=
          inner_add_right _ _ _
        linarith
      have hstep_eq : h_cn - h_k = (s / 2) • (f h_cn + f h_k) := by
        rw [isCrankNicolsonStep_iff] at hcn_step
        calc h_cn - h_k = (h_k + (s / 2) • (f h_cn + f h_k)) - h_k := by rw [← hcn_step]
          _ = (s / 2) • (f h_cn + f h_k) := by module
      have hdot_neg : 0 ≤ inner ℝ (h_cn - h_k) (f h_cn + f h_k) := by
        have hmul_pos : 0 ≤ (s / 2) * inner ℝ (h_cn - h_k) (f h_cn + f h_k) := by
          calc (s / 2) * inner ℝ (h_cn - h_k) (f h_cn + f h_k)
              = inner ℝ (h_cn - h_k) ((s / 2) • (f h_cn + f h_k)) := (inner_smul_right _ _ _).symm
            _ = inner ℝ (h_cn - h_k) (h_cn - h_k) := by rw [← hstep_eq]
            _ = ‖h_cn - h_k‖ ^ 2 := real_inner_self_eq_norm_sq _
            _ ≥ 0 := sq_nonneg _
        exact nonneg_of_mul_nonneg_right hmul_pos (half_pos hs)
      linarith
    refine ⟨h_cn, ⟨hcn_prox, hcn_step, hcn_diss1, hcn_diss2⟩, fun z ⟨_, hz_step, _⟩ ↦ huniq z ?_⟩
    rw [isCrankNicolsonStep_iff] at hz_step
    have hz1 : z + (s / 2) • (-f z) = rhs_cn := by
      calc z + (s / 2) • (-f z)
          = (z - (h_k + (s / 2) • (f z + f h_k))) + h_k + (s / 2) • f h_k := by module
        _ = (z - z) + h_k + (s / 2) • f h_k := by rw [← hz_step]
        _ = rhs_cn := by simp [rhs_cn, f]; module
    simpa [f] using hz1
  · let rhs_bdf2 : EuclideanSpace ℝ (Fin 128) := (2 : ℝ) • h_k - (1 / 2 : ℝ) • h_prev
    obtain ⟨h_bdf2, hh_bdf2, huniq⟩ :=
      exists_unique_laplacian_linear_solve 128 (1 / 127) (3 / 2) s (by norm_num) hs.le rhs_bdf2
    have hh_bdf2' : (3 / 2 : ℝ) • h_bdf2 + s • (-f h_bdf2) = rhs_bdf2 := by simpa [f] using hh_bdf2
    have hbdf2_step : IsBdf2Step f s h_k h_prev h_bdf2 := by
      rw [isBdf2Step_iff]
      calc (3 / 2 : ℝ) • h_bdf2 - ((2 : ℝ) • h_k - (1 / 2 : ℝ) • h_prev)
          = ((3 / 2 : ℝ) • h_bdf2 + s • (-f h_bdf2)) - rhs_bdf2 + s • f h_bdf2 := by
            simp only [rhs_bdf2]; module
        _ = rhs_bdf2 - rhs_bdf2 + s • f h_bdf2 := by rw [hh_bdf2']
        _ = s • f h_bdf2 := by module
    have hbdf2_prox : IsProxBdf2Step F s h_k h_prev h_bdf2 :=
      (isProxBdf2Step_iff_isBdf2Step_of_convexOn hs
        (convexOn_proxBdf2Obj_of_convexOn hs h_k h_prev hconv) hgrad).mpr hbdf2_step
    have hbdf2_diss : F h_bdf2 + (1 / (4 * s)) * ‖h_bdf2 - h_k‖ ^ 2 ≤
        F h_k + (1 / (4 * s)) * ‖h_k - h_prev‖ ^ 2 := by
      have ht := discreteDirichletEnergy_taylor 128 (1 / 127) h_bdf2 h_k
      have hsub : F h_bdf2 - F h_k ≤ -inner ℝ (h_bdf2 - h_k) (f h_bdf2) := by
        have hnonneg : 0 ≤ F (h_k - h_bdf2) := discreteDirichletEnergy_nonneg _ _ _
        have hinn_eq :
            inner ℝ (h_k - h_bdf2)
              (WithLp.toLp 2 (discreteLaplacian1D 128 (1 / 127) *ᵥ h_bdf2.ofLp)) =
            inner ℝ (h_bdf2 - h_k) (f h_bdf2) := by
          have hfl : WithLp.toLp 2 (discreteLaplacian1D 128 (1 / 127) *ᵥ h_bdf2.ofLp) =
              -f h_bdf2 := by
            simp [f]
          rw [hfl, inner_neg_right, ← neg_sub h_bdf2 h_k, inner_neg_left, neg_neg]
        linarith
      have hstep_diff : s • f h_bdf2 =
          (3 / 2 : ℝ) • (h_bdf2 - h_k) - (1 / 2 : ℝ) • (h_k - h_prev) := by
        rw [isBdf2Step_iff] at hbdf2_step
        rw [← hbdf2_step]
        module
      have hdot : s * inner ℝ (h_bdf2 - h_k) (f h_bdf2) =
          (3 / 2 : ℝ) * ‖h_bdf2 - h_k‖ ^ 2 -
            (1 / 2 : ℝ) * inner ℝ (h_bdf2 - h_k) (h_k - h_prev) := by
        calc s * inner ℝ (h_bdf2 - h_k) (f h_bdf2)
            = inner ℝ (h_bdf2 - h_k) (s • f h_bdf2) := (inner_smul_right _ _ _).symm
          _ = inner ℝ (h_bdf2 - h_k)
                ((3 / 2 : ℝ) • (h_bdf2 - h_k) - (1 / 2 : ℝ) • (h_k - h_prev)) := by
              rw [hstep_diff]
          _ = (3 / 2 : ℝ) * ‖h_bdf2 - h_k‖ ^ 2 -
                (1 / 2 : ℝ) * inner ℝ (h_bdf2 - h_k) (h_k - h_prev) := by
              rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hyoung : 0 ≤ ‖(h_bdf2 - h_k) - (h_k - h_prev)‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at hyoung
      have hs_ineq : s * (F h_bdf2 - F h_k) ≤
          (1 / 4 : ℝ) * ‖h_k - h_prev‖ ^ 2 - (1 / 4 : ℝ) * ‖h_bdf2 - h_k‖ ^ 2 := by
        have hmul : s * (F h_bdf2 - F h_k) ≤ s * (-inner ℝ (h_bdf2 - h_k) (f h_bdf2)) :=
          mul_le_mul_of_nonneg_left hsub hs.le
        have hnorm1 : 0 ≤ ‖h_bdf2 - h_k‖ ^ 2 := sq_nonneg _
        linarith
      rw [← sub_le_iff_le_add']
      have hdiv : F h_bdf2 - F h_k ≤
          ((1 / 4 : ℝ) * ‖h_k - h_prev‖ ^ 2 - (1 / 4 : ℝ) * ‖h_bdf2 - h_k‖ ^ 2) / s :=
        (le_div_iff₀ hs).mpr (by linarith)
      have halg : ((1 / 4 : ℝ) * ‖h_k - h_prev‖ ^ 2 - (1 / 4 : ℝ) * ‖h_bdf2 - h_k‖ ^ 2) / s =
          (1 / (4 * s)) * ‖h_k - h_prev‖ ^ 2 - (1 / (4 * s)) * ‖h_bdf2 - h_k‖ ^ 2 := by
        ring
      linarith
    refine ⟨h_bdf2, ⟨hbdf2_prox, hbdf2_step, hbdf2_diss⟩, fun z ⟨_, hz_step, _⟩ ↦ huniq z ?_⟩
    rw [isBdf2Step_iff] at hz_step
    calc (3 / 2 : ℝ) • z + s • WithLp.toLp 2 (discreteLaplacian1D 128 (1 / 127) *ᵥ z.ofLp)
        = (3 / 2 : ℝ) • z - s • f z := by simp only [f]; module
      _ = ((3 / 2 : ℝ) • z - ((2 : ℝ) • h_k - (1 / 2 : ℝ) • h_prev) - s • f z) + rhs_bdf2 := by
          simp only [rhs_bdf2]; module
      _ = (s • f z - s • f z) + rhs_bdf2 := by rw [hz_step]
      _ = rhs_bdf2 := by module

/-- Non-convex smooth coercive double-well potential `F(x) = (1 / 4) * (‖x‖ ^ 2 - 1) ^ 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
def doubleWell2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * (‖x‖ ^ 2 - 1) ^ 2

/-- Definitional unfolding of `doubleWell2D`. -/
lemma doubleWell2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    doubleWell2D x = (1 / 4 : ℝ) * (‖x‖ ^ 2 - 1) ^ 2 := by rfl

/-- Intended-domain joint non-vacuity witness on a genuinely non-convex, coercive `C^2` potential
`doubleWell2D` on `EuclideanSpace ℝ (Fin 2)` with uniform Hessian lower bound `λ₁ = -1 < 0` and
strict step size `s = 1 / 2 < -1 / λ₁`, directly inhabiting
`proxBackwardEuler_unique_of_lt_neg_inv_eigenvalue`. -/
theorem doubleWell2D_intended_domain_witness (h_k : EuclideanSpace ℝ (Fin 2)) :
    ¬ ConvexOn ℝ Set.univ doubleWell2D ∧
      HasHessianLowerBound doubleWell2D (-1) ∧
      Filter.Tendsto doubleWell2D (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atTop ∧
      BddBelow (Set.range doubleWell2D) ∧
      ∃! h_next : EuclideanSpace ℝ (Fin 2),
        IsBackwardEulerStep (fun z ↦ -gradient doubleWell2D z) (1 / 2) h_k h_next ∧
        IsProxBackwardEulerStep doubleWell2D (1 / 2) h_k h_next ∧
        doubleWell2D h_next ≤ doubleWell2D h_k := by
  have hnot_conv : ¬ ConvexOn ℝ Set.univ doubleWell2D := by
    intro hconv
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have h0_val : doubleWell2D 0 = 1 / 4 := by norm_num [doubleWell2D]
    have he₀_val : doubleWell2D e₀ = 0 := by simp [doubleWell2D, he₀_norm]
    have hneg_val : doubleWell2D (-e₀) = 0 := by simp [doubleWell2D, he₀_norm]
    have hineq := hconv.2 (Set.mem_univ e₀) (Set.mem_univ (-e₀))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • (-e₀) = 0 := by module
    rw [hmid, h0_val, he₀_val, hneg_val] at hineq
    norm_num at hineq
  have hc2 : ContDiff ℝ 2 doubleWell2D := by
    have hsq : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) :=
      contDiff_norm_sq ℝ
    exact ((hsq.sub contDiff_const).pow 2).const_smul (1 / 4 : ℝ)
  have hgrad_at : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasGradientAt doubleWell2D ((‖z‖ ^ 2 - 1) • z) z := by
    intro z
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 - 1)
        ((2 : ℝ) • innerSL ℝ z) z := by
      refine ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const 1).congr_fderiv ?_
      ext v
      simp [two_smul]
    have hcomp : HasFDerivAt doubleWell2D
        ((1 / 4 : ℝ) • ((‖z‖ ^ 2 - 1) • ((2 : ℝ) • innerSL ℝ z) +
          (‖z‖ ^ 2 - 1) • ((2 : ℝ) • innerSL ℝ z))) z := by
      have hfn : doubleWell2D = fun x : EuclideanSpace ℝ (Fin 2) ↦
          (1 / 4 : ℝ) * ((‖x‖ ^ 2 - 1) * (‖x‖ ^ 2 - 1)) := by
        ext x
        dsimp [doubleWell2D]
        ring
      rw [hfn]
      exact (h1.mul h1).const_mul (1 / 4 : ℝ)
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    ext v
    change ((1 / 4 : ℝ) • ((‖z‖ ^ 2 - 1) • ((2 : ℝ) • innerSL ℝ z) +
        (‖z‖ ^ 2 - 1) • ((2 : ℝ) • innerSL ℝ z))) v =
      (toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((‖z‖ ^ 2 - 1) • z)) v
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      toDual_apply_apply, inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  have hgrad_eq : gradient doubleWell2D = fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ ^ 2 - 1) • z :=
    funext fun z ↦ (hgrad_at z).gradient
  have hhess : HasHessianLowerBound doubleWell2D (-1) := by
    rw [hasHessianLowerBound_iff]
    refine ⟨hc2, fun z v ↦ ?_⟩
    rw [hgrad_eq]
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 - 1)
        ((2 : ℝ) • innerSL ℝ z) z := by
      refine ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const 1).congr_fderiv ?_
      ext w
      simp [two_smul]
    have hsmul : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ ^ 2 - 1) • x)
        (((2 : ℝ) • innerSL ℝ z).smulRight z +
          (‖z‖ ^ 2 - 1) • ContinuousLinearMap.id ℝ _) z :=
      (h1.smul (hasFDerivAt_id z)).congr_fderiv (add_comm _ _)
    rw [hsmul.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
      ContinuousLinearMap.id_apply, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
      inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
    have hsq1 : 0 ≤ 2 * (inner ℝ z v) ^ 2 := by positivity
    have hsq2 : 0 ≤ ‖z‖ ^ 2 * ‖v‖ ^ 2 := by positivity
    nlinarith
  have hcoercive :
      Filter.Tendsto doubleWell2D (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atTop := by
    have hnorm : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖)
        (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atTop :=
      tendsto_norm_cocompact_atTop
    have hu : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 - 1)
        (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp hnorm).atTop_add tendsto_const_nhds
    exact ((tendsto_pow_atTop two_ne_zero).comp hu).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
  have hbdd : BddBelow (Set.range doubleWell2D) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp [doubleWell2D]
    positivity
  obtain ⟨h_next, hprox, hbe, hdec, _, huniq_be⟩ :=
    proxBackwardEuler_unique_of_lt_neg_inv_eigenvalue
      (lam₁ := -1) (s := 1 / 2) hhess (by norm_num) (by norm_num) (by norm_num) h_k hcoercive hbdd
  exact ⟨hnot_conv, hhess, hcoercive, hbdd, h_next, ⟨hbe, hprox, hdec⟩,
    fun z ⟨hz_be, _⟩ ↦ huniq_be z hz_be⟩

end Diffusion1DBenchmark

/-! ### Section 4.2: Continuous Normalizing Flows (FFJORD) -/

section ContinuousNormalizingFlows

/-- Softplus activation function $\mathrm{softplus}(x) = \log(1 + e^x)$ used in the FFJORD
continuous normalizing flow vector field (Section 4.2), reusing canonical `Real.softplus`. -/
@[nolint defsWithUnderscore]
abbrev softplus : ℝ → ℝ := Real.softplus

/-- Definitional unfolding of `softplus`. -/
lemma softplus_def (x : ℝ) : softplus x = Real.log (1 + Real.exp x) := Real.softplus_def x

/-- `softplus` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_softplus : ContDiff ℝ ⊤ softplus := by
  rw [show softplus = fun x : ℝ ↦ Real.log (1 + Real.exp x) from funext Real.softplus_def]
  exact (contDiff_const.add Real.contDiff_exp).log fun x ↦ by positivity

/-- Derivative of `softplus`: `softplus'(x) = e^x / (1 + e^x)`. -/
theorem hasDerivAt_softplus (x : ℝ) :
    HasDerivAt softplus (Real.exp x / (1 + Real.exp x)) x :=
  Real.hasDerivAt_softplus x

/-- The derivative of `softplus` takes values strictly inside `(0, 1)`. -/
theorem deriv_softplus_mem_Ioo (x : ℝ) : deriv softplus x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [Real.deriv_softplus]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

open scoped Matrix.Norms.Operator in
/-- FFJORD instantaneous change-of-variables log-determinant trace ODE (Section 4.2):
for any differentiable matrix trajectory `Φ : ℝ → Matrix (Fin d) (Fin d) ℝ` solving the Jacobian
ODE `Φ'(t) = J(t) * Φ(t)` with `(Φ t).det ≠ 0`,
`d/dt log |det (Φ t)| = tr (J t)`. -/
theorem ffjord_logDet_hasDerivAt {d : ℕ} {Φ J : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hΦ : HasDerivAt Φ (J t * Φ t) t) (hdet : (Φ t).det ≠ 0) :
    HasDerivAt (fun τ ↦ Real.log |(Φ τ).det|) (Matrix.trace (J t)) t := by
  have hdet_deriv : HasDerivAt (fun τ ↦ (Φ τ).det) ((J t).trace * (Φ t).det) t :=
    Matrix.hasDerivAt_det_of_mul_left hΦ
  have hlog := (Real.hasDerivAt_log hdet).comp t hdet_deriv
  have hfn : (fun τ ↦ Real.log |(Φ τ).det|) = Real.log ∘ fun τ ↦ (Φ τ).det :=
    funext fun τ ↦ Real.log_abs _
  rw [hfn]
  refine hlog.congr_deriv ?_
  rw [mul_left_comm, inv_mul_cancel₀ hdet, mul_one]

end ContinuousNormalizingFlows

/-! ### Section 4.3: GRAND Row-Stochastic Attention Eigenvalues (`Eq. 16`) -/

section GrandAttentionEigenvalues

/-- Every eigenvalue `μ` of `(A - I)` for a row-stochastic matrix
`A ∈ Matrix.rowStochastic ℝ (Fin N)` has non-positive real part `μ.re ≤ 0`, by Gershgorin's circle
theorem (`Matrix.exists_mem_gershgorinRowDisk_of_hasEigenvalue`). -/
theorem grandAttention_eigenvalue_re_nonpos (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin N))
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' ((A - 1).map Complex.ofReal)) μ) :
    μ.re ≤ 0 := by
  obtain ⟨k, hk⟩ := Matrix.exists_mem_gershgorinRowDisk_of_hasEigenvalue hμ
  rw [Matrix.mem_gershgorinRowDisk_iff, Matrix.offDiagRowSum_def] at hk
  have hA_nonneg : ∀ i j, 0 ≤ A i j := fun i j ↦ Matrix.nonneg_of_mem_rowStochastic hA
  have hA_row : ∀ i, ∑ j : Fin N, A i j = 1 := fun i ↦ by
    have h1 := congr_fun (Matrix.mem_rowStochastic.mp hA).2 i
    simpa [Matrix.mulVec, dotProduct] using h1
  have hdiag : ((A - 1).map Complex.ofReal) k k = ((A k k - 1 : ℝ) : ℂ) := by
    simp
  have hoff : ∑ j ∈ Finset.univ.erase k, ‖((A - 1).map Complex.ofReal) k j‖ = 1 - A k k := by
    have hterm : ∑ j ∈ Finset.univ.erase k, ‖((A - 1).map Complex.ofReal) k j‖ =
        ∑ j ∈ Finset.univ.erase k, A k j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ k := (Finset.mem_erase.mp hj).1
      simp [hne.symm, Complex.norm_real, abs_of_nonneg (hA_nonneg k j)]
    have hsplit : (∑ j ∈ Finset.univ.erase k, A k j) + A k k = 1 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ k), hA_row k]
    linarith
  have hre : μ.re - (A k k - 1) ≤ ‖μ - ((A - 1).map Complex.ofReal) k k‖ := by
    rw [hdiag]
    simpa [Complex.sub_re, Complex.ofReal_re] using
      Complex.re_le_norm (μ - ((A k k - 1 : ℝ) : ℂ))
  linarith

/-- Spectrum version of `grandAttention_eigenvalue_re_nonpos`: every `μ ∈ spectrum ℂ ((A - I))`
for a row-stochastic matrix `A ∈ Matrix.rowStochastic ℝ (Fin N)` satisfies `μ.re ≤ 0`. -/
theorem grandAttention_spectrum_re_nonpos (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin N))
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((A - 1).map Complex.ofReal)) :
    μ.re ≤ 0 := by
  refine grandAttention_eigenvalue_re_nonpos N A hA ?_
  let M : Matrix (Fin N) (Fin N) ℂ := (A - 1).map Complex.ofReal
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← neg_sub M (μ • 1), IsUnit.neg_iff,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  have hv_eig : Module.End.HasEigenvector (Matrix.toLin' M) μ v := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
    ext i
    have hi := congr_fun hv_zero i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact sub_eq_zero.mp hi
  exact Module.End.hasEigenvalue_of_hasEigenvector hv_eig

/-- Constant vectors lie in the kernel of `A - I` for every row-stochastic matrix
`A ∈ Matrix.rowStochastic ℝ (Fin N)` (`N ≥ 1`), so `0` lies in the spectrum of `A - I` and the
real-valued totalization `stiffnessRatio (A - 1)` evaluates to `0`. -/
theorem grandAttention_zero_mem_spectrum (N : ℕ) [NeZero N] (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin N)) :
    (A - 1) *ᵥ (fun _ ↦ 1) = 0 ∧
      (0 : ℂ) ∈ spectrum ℂ ((A - 1).map Complex.ofReal) ∧
      stiffnessRatio (A - 1) = 0 := by
  have hker : (A - 1) *ᵥ (fun _ ↦ 1) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have h1 : A *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) := (Matrix.mem_rowStochastic.mp hA).2
    rw [h1, sub_self]
  have hspec : (0 : ℂ) ∈ spectrum ℂ ((A - 1).map Complex.ofReal) := by
    rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ ↦ (1 : ℂ), fun h1 ↦ ?_, ?_⟩
    · have := congr_fun h1 0
      simp at this
    · ext i
      have hi := congr_fun hker i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi ⊢
      exact_mod_cast hi
  exact ⟨hker, hspec, stiffnessRatio_eq_zero_of_zero_mem_spectrum (A - 1) hspec⟩

end GrandAttentionEigenvalues

end Papers.arxiv_2204_08621
