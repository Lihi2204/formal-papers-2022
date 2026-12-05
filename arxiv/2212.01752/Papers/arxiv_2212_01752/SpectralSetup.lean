module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Tarek Ahmed Ali,
   "Sampled-Data Observer Design for Linear Kuramoto-Sivashinsky Systems with Non-Local Output",
   arXiv:2212.01752, https://arxiv.org/abs/2212.01752. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_01752.SpatialDomain
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Fourier.CosineSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Spectral Setup, Cosine Eigenbasis, Modal Projections, and Observability

This module formalizes in Lean with standard axioms the Neumann cosine orthonormal basis of
$L^2((0, 1))$, Sturm–Liouville and Kuramoto–Sivashinsky eigenvalues, $H^4$ eigenmode lifts and
Fourier series constructor in the state domain $X$ (from `SpatialDomain`), finite-dimensional modal
projections $G_N$ and coordinate maps $Q_N$, truncated system matrices $(A_N, C_N)$, and
Vandermonde observability/detectability under Assumptions (A) and (B) for `arXiv:2212.01752v1`.

## Main declarations

* `Papers.«arxiv-2212.01752».cosineModeFun`, `Papers.«arxiv-2212.01752».cosineBasis`,
  `Papers.«arxiv-2212.01752».slEigenvalue`, `Papers.«arxiv-2212.01752».ksEigenvalue`,
  `Papers.«arxiv-2212.01752».cosineModeH4`, `Papers.«arxiv-2212.01752».ksSeriesH4`,
  `Papers.«arxiv-2212.01752».dense_ksDomainL2`: orthonormal cosine Hilbert basis of $L^2((0, 1))$,
  Sturm–Liouville and Kuramoto–Sivashinsky eigenvalues, $H^4$ eigenmode lifts in $X$, and the
  Fourier cosine series constructor in $X$.
* `Papers.«arxiv-2212.01752».outputCoeff`, `Papers.«arxiv-2212.01752».modalProj`,
  `Papers.«arxiv-2212.01752».modalCoord`, `Papers.«arxiv-2212.01752».ksModeMatrix`,
  `Papers.«arxiv-2212.01752».ksOutputMatrix`, `Papers.«arxiv-2212.01752».l2_opNorm_col_fin_one`,
  `Papers.«arxiv-2212.01752».l2_opNorm_row_fin_one`,
  `Papers.«arxiv-2212.01752».SatisfiesAssumptionA`,
  `Papers.«arxiv-2212.01752».AssumptionA`, `Papers.«arxiv-2212.01752».SatisfiesAssumptionB`,
  `Papers.«arxiv-2212.01752».AssumptionB`: finite-mode projection $G$, coordinate map $Q$,
  truncated system matrices $(A_N, C_N)$, row/column Euclidean operator norms, and Vandermonde
  observability/detectability under Assumptions (A) and (B).

## Source correspondence

In `arxiv_version.tex` (`arXiv:2212.01752v1`):
* Section 2, equations (1)–(5) and Assumptions (A)–(B) (lines 130–206): `cosineModeFun`,
  `cosineBasis`, `slEigenvalue`, `ksEigenvalue`, `outputCoeff`, `ksModeMatrix`, `ksOutputMatrix`,
  `SatisfiesAssumptionA`, `AssumptionA`, `assumptionA_iff_exists_isContinuousDetectable`,
  `SatisfiesAssumptionB`, `AssumptionB`, `det_ksObservabilitySquareMatrix`,
  `SatisfiesAssumptionB.isObservable`, `AssumptionB.assumptionA`.
* Section 3, equation (6) (lines 220–225): `modalProj`.
* Section 5, Proof of Proposition 1 (lines 515–556): `ksSeriesH4`, `summable_cosineModeH4_smul`,
  `ksSeriesH4_mem_ksDomainSubmodule`, `valL2_ksSeriesH4`, `deriv2L2_ksSeriesH4`,
  `deriv4L2_ksSeriesH4`.
* Section 5, Proof of Theorem 1, equations (34)–(35) and high/low-mode estimates (lines 630–671,
  790–796): `modalCoord`, `norm_modalProj_eq_norm_modalCoord`, `norm_sub_modalProj_sq_eq_tsum`,
  `norm_modalProj_deriv2L2_le`, `norm_modalProj_deriv4L2_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01752

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Matrix Real Topology

/-! ### 1. Cosine Orthonormal Basis, Sturm–Liouville Eigenmodes, and Series Constructor in `X` -/

/-- The `n`-th Neumann cosine eigenfunction `φ_n(x)` on `(0, 1)`, equal to `1` for `n = 0` and
`√2 cos(n π x)` for `n ≥ 1`. -/
def cosineModeFun (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 1 else Real.sqrt 2 * Real.cos ((n : ℝ) * Real.pi * x)

/-- Definitional unfolding of `cosineModeFun`. -/
theorem cosineModeFun_def (n : ℕ) (x : ℝ) :
    cosineModeFun n x =
      if n = 0 then 1 else Real.sqrt 2 * Real.cos ((n : ℝ) * Real.pi * x) := by rfl

/-- Evaluation of the zeroth cosine mode `φ_0(x) = 1`. -/
@[simp, grind =]
theorem cosineModeFun_zero (x : ℝ) : cosineModeFun 0 x = 1 := by rfl

/-- Evaluation of positive-frequency cosine modes `φ_{n + 1}(x) = √2 cos((n + 1) π x)`. -/
@[simp, grind =]
theorem cosineModeFun_succ (n : ℕ) (x : ℝ) :
    cosineModeFun (n + 1) x = Real.sqrt 2 * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) := by rfl

private def cosineModeScale (n : ℕ) : ℝ := if n = 0 then 1 else Real.sqrt 2

private lemma cosineModeScale_ne_zero (n : ℕ) : cosineModeScale n ≠ 0 := by
  dsimp [cosineModeScale]; split_ifs
  · exact one_ne_zero
  · exact Real.sqrt_ne_zero'.mpr zero_lt_two

private lemma cosineModeFun_eq_scale_mul_cos (n : ℕ) (x : ℝ) :
    cosineModeFun n x =
      cosineModeScale n * Real.cos ((n : ℝ) * Real.pi * (x - 0) / (1 - 0)) := by
  dsimp [cosineModeFun, cosineModeScale]; split_ifs with hn
  · subst hn; simp
  · simp

private lemma continuous_cosineModeFun (n : ℕ) : Continuous (cosineModeFun n) := by
  unfold cosineModeFun; split_ifs
  · exact continuous_const
  · fun_prop

private lemma memLp_of_continuous_unitOpen {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (unitOpen : Set ℝ)) :=
  (hf.continuousOn : ContinuousOn f (Icc 0 1)).memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private def cosineModeLp (n : ℕ) : L2Unit :=
  (memLp_of_continuous_unitOpen (continuous_cosineModeFun n)).toLp (cosineModeFun n)

private lemma coeFn_cosineModeLp (n : ℕ) :
    (cosineModeLp n : ℝ → ℝ) =ᵐ[volume.restrict (unitOpen : Set ℝ)] cosineModeFun n :=
  (memLp_of_continuous_unitOpen (continuous_cosineModeFun n)).coeFn_toLp

private lemma inner_cosineModeLp_left (n : ℕ) (u : L2Unit) :
    ⟪cosineModeLp n, u⟫_ℝ = ∫ x in (0 : ℝ)..1, cosineModeFun n x * u x := by
  rw [inner_l2Unit_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae ((coeFn_cosineModeLp n).mono fun x hx ↦ congrArg (· * u x) hx)

private lemma orthonormal_cosineModeLp : Orthonormal ℝ cosineModeLp := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_cosineModeLp_left]
  have hInt : ∫ x in (0 : ℝ)..1, cosineModeFun m x * cosineModeLp n x =
      ∫ x in (0 : ℝ)..1, cosineModeFun m x * cosineModeFun n x := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae ((coeFn_cosineModeLp n).mono fun x hx ↦
      congrArg (cosineModeFun m x * ·) hx)
  rw [hInt]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    have hcongr : (fun x : ℝ ↦ cosineModeFun m x * cosineModeFun m x) =
        fun x ↦ cosineModeScale m ^ 2 *
          Real.cos ((m : ℝ) * Real.pi * (x - 0) / (1 - 0)) ^ 2 := by
      ext x; rw [cosineModeFun_eq_scale_mul_cos]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, TauCeti.integral_cos_sq m]
    dsimp [cosineModeScale]; split_ifs <;> norm_num [Real.sq_sqrt zero_le_two]
  · simp only [hmn, ↓reduceIte]
    have hcongr : (fun x : ℝ ↦ cosineModeFun m x * cosineModeFun n x) =
        fun x ↦ (cosineModeScale m * cosineModeScale n) *
          (Real.cos ((m : ℝ) * Real.pi * (x - 0) / (1 - 0)) *
            Real.cos ((n : ℝ) * Real.pi * (x - 0) / (1 - 0))) := by
      ext x; rw [cosineModeFun_eq_scale_mul_cos m x, cosineModeFun_eq_scale_mul_cos n x]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, TauCeti.integral_cos_mul_cos_eq_zero hmn,
      mul_zero]

private lemma orthogonal_span_cosineModeLp_eq_bot :
    (Submodule.span ℝ (Set.range cosineModeLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have horth : ∀ k : ℕ, ⟪cosineModeLp k, g⟫_ℝ = 0 := fun k ↦
    (Submodule.mem_orthogonal _ g).mp hg (cosineModeLp k) (Submodule.subset_span ⟨k, rfl⟩)
  have hint : ∀ k : ℕ,
      ∫ x in (0 : ℝ)..1, g x * Real.cos ((k : ℝ) * Real.pi * (x - 0) / (1 - 0)) = 0 := by
    intro k
    have hk := horth k
    rw [inner_cosineModeLp_left] at hk
    have hcongr : (fun x : ℝ ↦ cosineModeFun k x * g x) =
        fun x ↦ cosineModeScale k *
          (g x * Real.cos ((k : ℝ) * Real.pi * (x - 0) / (1 - 0))) := by
      ext x; rw [cosineModeFun_eq_scale_mul_cos]; ring
    rw [hcongr, intervalIntegral.integral_const_mul] at hk
    exact (mul_eq_zero.mp hk).resolve_left (cosineModeScale_ne_zero k)
  have hg_mem : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp g
  have hae_Ioo : (g : ℝ → ℝ) =ᵐ[volume.restrict (unitOpen : Set ℝ)] 0 := by
    change (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero hg_mem hint
  exact Lp.ext (hae_Ioo.trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- The orthonormal Neumann cosine Hilbert basis `(φ_n)_{n : ℕ}` of `L²((0, 1))`. -/
def cosineBasis : HilbertBasis ℕ ℝ L2Unit :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_cosineModeLp orthogonal_span_cosineModeLp_eq_bot

private lemma cosineBasis_eq_cosineModeLp (n : ℕ) : cosineBasis n = cosineModeLp n := by
  change (HilbertBasis.mkOfOrthogonalEqBot orthonormal_cosineModeLp
    orthogonal_span_cosineModeLp_eq_bot : ℕ → L2Unit) n = cosineModeLp n
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Almost-everywhere evaluation of `cosineBasis n` on `(0, 1)` equals `cosineModeFun n`. -/
theorem coeFn_cosineBasis (n : ℕ) :
    (cosineBasis n : ℝ → ℝ) =ᵐ[volume.restrict (unitOpen : Set ℝ)] cosineModeFun n := by
  rw [cosineBasis_eq_cosineModeLp]; exact coeFn_cosineModeLp n

/-- Coordinates in `cosineBasis.repr` equal `L²((0, 1))` inner products against `cosineBasis n`. -/
@[simp, grind =]
theorem cosineBasis_repr_eq_inner (u : L2Unit) (n : ℕ) :
    cosineBasis.repr u n = ⟪cosineBasis n, u⟫_ℝ := cosineBasis.repr_apply_apply u n

/-- Interval-integral formula for the `L²((0, 1))` inner product `⟪cosineBasis n, u⟫_ℝ`. -/
theorem inner_cosineBasis_eq_intervalIntegral (n : ℕ) (u : L2Unit) :
    ⟪cosineBasis n, u⟫_ℝ = ∫ x in (0 : ℝ)..1, cosineModeFun n x * u x := by
  rw [cosineBasis_eq_cosineModeLp]; exact inner_cosineModeLp_left n u

/-- Sturm–Liouville Neumann eigenvalues `λ_n = n² π²` on `(0, 1)`. -/
def slEigenvalue (n : ℕ) : ℝ := (n : ℝ) ^ 2 * Real.pi ^ 2

/-- Definitional unfolding of `slEigenvalue`. -/
theorem slEigenvalue_def (n : ℕ) : slEigenvalue n = (n : ℝ) ^ 2 * Real.pi ^ 2 := by rfl

/-- The zeroth Sturm–Liouville eigenvalue vanishes: `λ_0 = 0`. -/
@[simp, grind =]
theorem slEigenvalue_zero : slEigenvalue 0 = 0 := by simp [slEigenvalue]

/-- Every Sturm–Liouville eigenvalue `λ_n` is nonnegative. -/
theorem slEigenvalue_nonneg (n : ℕ) : 0 ≤ slEigenvalue n := by rw [slEigenvalue_def]; positivity

/-- Monotonicity of `slEigenvalue`. -/
theorem slEigenvalue_mono : Monotone slEigenvalue := fun m n hmn ↦ by
  rw [slEigenvalue_def, slEigenvalue_def]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) 2) (sq_nonneg Real.pi)

/-- Spatial eigenvalues `μ_n = -λ_n (λ_n - q) = -n⁴ π⁴ + q n² π²` of the linear
Kuramoto–Sivashinsky operator `-∂_x⁴ - q ∂_x²` under homogeneous Neumann-third boundary conditions.
-/
def ksEigenvalue (q : ℝ) (n : ℕ) : ℝ := -slEigenvalue n * (slEigenvalue n - q)

/-- Definitional unfolding of `ksEigenvalue`. -/
theorem ksEigenvalue_def (q : ℝ) (n : ℕ) :
    ksEigenvalue q n = -slEigenvalue n * (slEigenvalue n - q) := by rfl

/-- At `n = 0`, the Kuramoto–Sivashinsky eigenvalue vanishes: `μ_0 = 0`. -/
@[simp, grind =]
theorem ksEigenvalue_zero (q : ℝ) : ksEigenvalue q 0 = 0 := by simp [ksEigenvalue]

/-- Expanded polynomial form `μ_n = -n⁴ π⁴ + q n² π²` of `ksEigenvalue`. -/
theorem ksEigenvalue_eq (q : ℝ) (n : ℕ) :
    ksEigenvalue q n = -((n : ℝ) ^ 4 * Real.pi ^ 4) + q * ((n : ℝ) ^ 2 * Real.pi ^ 2) := by
  rw [ksEigenvalue_def, slEigenvalue_def]; ring

/-- If `q < (N + 1)² π²`, then `μ_{N + 1} < 0` and `μ_n ≤ μ_{N + 1}` for all `n ≥ N + 1`. -/
theorem ksEigenvalue_le_of_gt_q {q : ℝ} {N n : ℕ}
    (hq : q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2) (hn : N + 1 ≤ n) :
    ksEigenvalue q n ≤ ksEigenvalue q (N + 1) ∧ ksEigenvalue q (N + 1) < 0 := by
  set x := slEigenvalue (N + 1)
  set y := slEigenvalue n
  have hx_eq : x = ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by
    simp [x, slEigenvalue, Nat.cast_add, Nat.cast_one]
  have hx_pos : 0 < x := by rw [hx_eq]; positivity
  have hxy : x ≤ y := slEigenvalue_mono hn
  have hqx : q < x := hx_eq ▸ hq
  refine ⟨?_, ?_⟩
  · change -y * (y - q) ≤ -x * (x - q)
    have hdiff : (-x * (x - q)) - (-y * (y - q)) = (y - x) * (y + (x - q)) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y + (x - q) by linarith)]
  · change -x * (x - q) < 0; nlinarith

private lemma orthonormal_unit1D : Orthonormal ℝ (fun _ : Unit ↦ (1 : ℝ)) := by
  rw [orthonormal_iff_ite]; intro i j; cases i; cases j; simp

private def unitBasis1D : OrthonormalBasis Unit ℝ ℝ :=
  OrthonormalBasis.mk orthonormal_unit1D (fun x _ ↦ by
    rw [show x = x • (1 : ℝ) by simp]
    exact Submodule.smul_mem _ x (Submodule.subset_span ⟨(), rfl⟩))

private def mkHkSucc (k : ℕ) (u : L2Unit) (d : HkUnit k)
    (hd : TauCeti.HasWeakLineDerivOn volume unitOpen u (TauCeti.Wkp.value k d) 1) :
    HkUnit (k + 1) :=
  (TauCeti.Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn unitBasis1D u k fun _ ↦
    ⟨d, by simpa [unitBasis1D] using hd⟩).choose

private lemma value_mkHkSucc (k : ℕ) (u : L2Unit) (d : HkUnit k)
    (hd : TauCeti.HasWeakLineDerivOn volume unitOpen u (TauCeti.Wkp.value k d) 1) :
    TauCeti.Wkp.value (k + 1) (mkHkSucc k u d hd) = u :=
  (TauCeti.Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn unitBasis1D u k fun _ ↦
    ⟨d, by simpa [unitBasis1D] using hd⟩).choose_spec

private lemma intervalDerivL_mkHkSucc (k : ℕ) (u : L2Unit) (d : HkUnit k)
    (hd : TauCeti.HasWeakLineDerivOn volume unitOpen u (TauCeti.Wkp.value k d) 1) :
    intervalDerivL k (mkHkSucc k u d hd) = d :=
  intervalDerivL_eq_of_hasWeakLineDerivOn k _ d (by rwa [value_mkHkSucc])

private def sineModeFun (n : ℕ) (x : ℝ) : ℝ :=
  -(n : ℝ) * Real.pi * Real.sqrt 2 * Real.sin ((n : ℝ) * Real.pi * x)

private lemma continuous_sineModeFun (n : ℕ) : Continuous (sineModeFun n) := by
  unfold sineModeFun; fun_prop

private def sineModeLp (n : ℕ) : L2Unit :=
  (memLp_of_continuous_unitOpen (continuous_sineModeFun n)).toLp (sineModeFun n)

private lemma coeFn_sineModeLp (n : ℕ) :
    (sineModeLp n : ℝ → ℝ) =ᵐ[volume.restrict (unitOpen : Set ℝ)] sineModeFun n :=
  (memLp_of_continuous_unitOpen (continuous_sineModeFun n)).coeFn_toLp

private lemma hasDerivAt_cosineModeFun (n : ℕ) (x : ℝ) :
    HasDerivAt (cosineModeFun n) (sineModeFun n x) x := by
  by_cases hn : n = 0
  · subst hn
    have hfun : cosineModeFun 0 = fun _ ↦ (1 : ℝ) := rfl
    rw [hfun]
    simpa [sineModeFun] using hasDerivAt_const x (1 : ℝ)
  · have hfun : cosineModeFun n =
        fun y ↦ Real.sqrt 2 * Real.cos ((n : ℝ) * Real.pi * y) := by
      ext y; simp [cosineModeFun, hn]
    rw [hfun]
    refine ((((hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)).cos).const_mul
      (Real.sqrt 2)).congr_deriv ?_
    simp only [sineModeFun, id_eq]; ring

private lemma hasDerivAt_sineModeFun (n : ℕ) (x : ℝ) :
    HasDerivAt (sineModeFun n) (-slEigenvalue n * cosineModeFun n x) x := by
  by_cases hn : n = 0
  · subst hn
    have hfun : sineModeFun 0 = fun _ ↦ (0 : ℝ) := by ext y; simp [sineModeFun]
    rw [hfun]; simpa [slEigenvalue] using hasDerivAt_const x (0 : ℝ)
  · refine ((((hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)).sin).const_mul
      (-(n : ℝ) * Real.pi * Real.sqrt 2)).congr_deriv ?_
    simp only [slEigenvalue, cosineModeFun, hn, ↓reduceIte, id_eq]; ring

private lemma hasWeakLineDerivOn_of_hasDerivAt_all {f g : ℝ → ℝ} {F G : L2Unit}
    (hf : Continuous f) (hg : Continuous g) (hF : (F : ℝ → ℝ) =ᵐ[volume.restrict unitOpen] f)
    (hG : (G : ℝ → ℝ) =ᵐ[volume.restrict unitOpen] g) (hd : ∀ x, HasDerivAt f (g x) x) :
    TauCeti.HasWeakLineDerivOn volume unitOpen F G 1 := by
  have hw : TauCeti.HasWeakLineDerivOn volume unitOpen f g 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hf.continuousOn.locallyIntegrableOn unitOpen.isOpen.measurableSet)
      (hg.continuousOn.locallyIntegrableOn unitOpen.isOpen.measurableSet) fun x _ ↦ ?_
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hd x).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  exact (hw.congr_ae hF.symm).congr_ae_deriv hG.symm

private lemma hasWeakLineDerivOn_cosineBasis (n : ℕ) :
    TauCeti.HasWeakLineDerivOn volume unitOpen (cosineBasis n) (sineModeLp n) 1 :=
  hasWeakLineDerivOn_of_hasDerivAt_all (continuous_cosineModeFun n) (continuous_sineModeFun n)
    (coeFn_cosineBasis n) (coeFn_sineModeLp n) (hasDerivAt_cosineModeFun n)

private lemma hasWeakLineDerivOn_sineModeLp (n : ℕ) :
    TauCeti.HasWeakLineDerivOn volume unitOpen (sineModeLp n)
      (⇑((-slEigenvalue n) • cosineBasis n)) 1 := by
  refine hasWeakLineDerivOn_of_hasDerivAt_all (F := sineModeLp n)
    (G := (-slEigenvalue n) • cosineBasis n) (continuous_sineModeFun n)
    (continuous_const.mul (continuous_cosineModeFun n)) (coeFn_sineModeLp n) ?_
    (hasDerivAt_sineModeFun n)
  filter_upwards [Lp.coeFn_smul (-slEigenvalue n) (cosineBasis n), coeFn_cosineBasis n]
    with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
  rfl

private lemma hasWeakLineDerivOn_csModeStep {k n : ℕ}
    (prev : { p : HkUnit k × HkUnit k //
      TauCeti.Wkp.value k p.1 = cosineBasis n ∧ TauCeti.Wkp.value k p.2 = sineModeLp n }) :
    TauCeti.HasWeakLineDerivOn volume unitOpen (cosineBasis n) (TauCeti.Wkp.value k prev.1.2) 1 ∧
      TauCeti.HasWeakLineDerivOn volume unitOpen (sineModeLp n)
        (TauCeti.Wkp.value k ((-slEigenvalue n) • prev.1.1)) 1 := by
  refine ⟨?_, ?_⟩
  · rw [prev.2.2]; exact hasWeakLineDerivOn_cosineBasis n
  · rw [TauCeti.Wkp.value_smul, prev.2.1]; exact hasWeakLineDerivOn_sineModeLp n

private def csModeHk :
    (k : ℕ) → (n : ℕ) →
      { p : HkUnit k × HkUnit k //
        TauCeti.Wkp.value k p.1 = cosineBasis n ∧
        TauCeti.Wkp.value k p.2 = sineModeLp n }
  | 0, n => ⟨(cosineBasis n, sineModeLp n),
      ⟨TauCeti.Wkp.value_zero (cosineBasis n), TauCeti.Wkp.value_zero (sineModeLp n)⟩⟩
  | k + 1, n =>
    let prev := csModeHk k n
    let hstep := hasWeakLineDerivOn_csModeStep prev
    ⟨(mkHkSucc k (cosineBasis n) prev.1.2 hstep.1,
      mkHkSucc k (sineModeLp n) ((-slEigenvalue n) • prev.1.1) hstep.2),
      ⟨value_mkHkSucc k (cosineBasis n) prev.1.2 hstep.1,
       value_mkHkSucc k (sineModeLp n) ((-slEigenvalue n) • prev.1.1) hstep.2⟩⟩

private lemma intervalDerivL_csModeHk_fst (k n : ℕ) :
    intervalDerivL k (csModeHk (k + 1) n).1.1 = (csModeHk k n).1.2 := by
  dsimp only [csModeHk]
  exact intervalDerivL_mkHkSucc k (cosineBasis n) (csModeHk k n).1.2
    (hasWeakLineDerivOn_csModeStep (csModeHk k n)).1

private lemma intervalDerivL_csModeHk_snd (k n : ℕ) :
    intervalDerivL k (csModeHk (k + 1) n).1.2 = (-slEigenvalue n) • (csModeHk k n).1.1 := by
  dsimp only [csModeHk]
  exact intervalDerivL_mkHkSucc k (sineModeLp n) ((-slEigenvalue n) • (csModeHk k n).1.1)
    (hasWeakLineDerivOn_csModeStep (csModeHk k n)).2

/-- The `n`-th Neumann cosine eigenmode lifted to `H⁴((0, 1))`. -/
def cosineModeH4 (n : ℕ) : H4Unit := (csModeHk 4 n).1.1

/-- The `L²((0, 1))` value of `cosineModeH4 n` is `cosineBasis n`. -/
@[grind =]
theorem valL2_cosineModeH4 (n : ℕ) : valL2 (cosineModeH4 n) = cosineBasis n := by
  rw [valL2_apply, cosineModeH4]; exact (csModeHk 4 n).2.1

/-- Second weak spatial derivative of `cosineModeH4 n` in `L²((0, 1))`:
`∂_x² φ_n = -λ_n φ_n`. -/
@[grind =]
theorem deriv2L2_cosineModeH4 (n : ℕ) :
    deriv2L2 (cosineModeH4 n) = (-slEigenvalue n) • cosineBasis n := by
  rw [deriv2L2_def, cosineModeH4, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    TauCeti.Wkp.valueL_apply, intervalDerivL_csModeHk_fst 3 n, intervalDerivL_csModeHk_snd 2 n,
    TauCeti.Wkp.value_smul, (csModeHk 2 n).2.1]

/-- Fourth weak spatial derivative of `cosineModeH4 n` in `L²((0, 1))`:
`∂_x⁴ φ_n = λ_n² φ_n`. -/
@[grind =]
theorem deriv4L2_cosineModeH4 (n : ℕ) :
    deriv4L2 (cosineModeH4 n) = (slEigenvalue n ^ 2) • cosineBasis n := by
  rw [deriv4L2_def, cosineModeH4, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, TauCeti.Wkp.valueL_apply,
    intervalDerivL_csModeHk_fst 3 n, intervalDerivL_csModeHk_snd 2 n, map_smul,
    intervalDerivL_csModeHk_fst 1 n, map_smul, intervalDerivL_csModeHk_snd 0 n,
    TauCeti.Wkp.value_zero, smul_smul]
  congr 1; ring

private lemma rep_eq_of_value_ae {w : TauCeti.W1p volume unitOpen 2} {f : ℝ → ℝ}
    (hf : Continuous f) (hw : TauCeti.W1p.value w = (memLp_of_continuous_unitOpen hf).toLp f) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one w =
      ⟨fun t ↦ f t.1, hf.comp continuous_subtype_val⟩ := by
  refine (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one w _).2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    (hw ▸ (memLp_of_continuous_unitOpen hf).coeFn_toLp :
      (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f)] with x hx hxw
  change (TauCeti.W1p.value w : ℝ → ℝ) x = f (projIcc 0 1 zero_le_one x)
  rw [hxw, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)]

/-- Every lifted cosine mode `cosineModeH4 n` belongs to the state domain `ksDomainSubmodule`. -/
theorem cosineModeH4_mem_ksDomainSubmodule (n : ℕ) :
    cosineModeH4 n ∈ ksDomainSubmodule := by
  rw [mem_ksDomainSubmodule_iff]
  have hd1_val : TauCeti.W1p.value (deriv1W1p (cosineModeH4 n)) =
      (memLp_of_continuous_unitOpen (continuous_sineModeFun n)).toLp (sineModeFun n) := by
    rw [value_deriv1W1p, deriv1L2_def, cosineModeH4, ContinuousLinearMap.comp_apply,
      TauCeti.Wkp.valueL_apply, intervalDerivL_csModeHk_fst 3 n, (csModeHk 3 n).2.2]
    rfl
  let f3 : ℝ → ℝ := fun x ↦ -slEigenvalue n * sineModeFun n x
  have hf3 : Continuous f3 := continuous_const.mul (continuous_sineModeFun n)
  have hd3_val : TauCeti.W1p.value (deriv3W1p (cosineModeH4 n)) =
      (memLp_of_continuous_unitOpen hf3).toLp f3 := by
    rw [value_deriv3W1p, deriv3L2_def, cosineModeH4, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, TauCeti.Wkp.valueL_apply,
      intervalDerivL_csModeHk_fst 3 n, intervalDerivL_csModeHk_snd 2 n, map_smul,
      intervalDerivL_csModeHk_fst 1 n, TauCeti.Wkp.value_smul, (csModeHk 1 n).2.2]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (-slEigenvalue n) (sineModeLp n), coeFn_sineModeLp n,
      (memLp_of_continuous_unitOpen hf3).coeFn_toLp] with x hx1 hx2 hx3
    change ((-slEigenvalue n • sineModeLp n : L2Unit) : ℝ → ℝ) x = _
    rw [hx1, Pi.smul_apply, hx2, smul_eq_mul, hx3]
  have hrep1 : rep1L (cosineModeH4 n) =
      ⟨fun t ↦ sineModeFun n t.1, (continuous_sineModeFun n).comp continuous_subtype_val⟩ := by
    rw [rep1L_apply]; exact rep_eq_of_value_ae (continuous_sineModeFun n) hd1_val
  have hrep3 : rep3L (cosineModeH4 n) =
      ⟨fun t ↦ f3 t.1, hf3.comp continuous_subtype_val⟩ := by
    rw [rep3L_apply]; exact rep_eq_of_value_ae hf3 hd3_val
  refine ⟨?_, ?_⟩
  · rw [trace1L_apply, hrep1]
    ext <;> simp [sineModeFun, Real.sin_nat_mul_pi]
  · rw [trace3L_apply, hrep3]
    ext <;> simp [f3, sineModeFun, Real.sin_nat_mul_pi]

/-- Spectral pairing of `deriv2L2 u` against `cosineBasis n` for `u ∈ ksDomainSubmodule`:
`⟪φ_n, u''⟫ = -λ_n ⟪φ_n, u⟫`. -/
theorem inner_cosineBasis_deriv2L2 {u : H4Unit} (hu : u ∈ ksDomainSubmodule) (n : ℕ) :
    ⟪cosineBasis n, deriv2L2 u⟫_ℝ = -slEigenvalue n * ⟪cosineBasis n, valL2 u⟫_ℝ := by
  conv_lhs => rw [← valL2_cosineModeH4 n]
  rw [← inner_deriv2L2_symm (cosineModeH4_mem_ksDomainSubmodule n) hu,
    deriv2L2_cosineModeH4, real_inner_smul_left]

/-- Spectral pairing of `deriv4L2 u` against `cosineBasis n` for `u ∈ ksDomainSubmodule`:
`⟪φ_n, u''''⟫ = λ_n² ⟪φ_n, u⟫`. -/
theorem inner_cosineBasis_deriv4L2 {u : H4Unit} (hu : u ∈ ksDomainSubmodule) (n : ℕ) :
    ⟪cosineBasis n, deriv4L2 u⟫_ℝ = slEigenvalue n ^ 2 * ⟪cosineBasis n, valL2 u⟫_ℝ := by
  conv_lhs => rw [← valL2_cosineModeH4 n]
  rw [← inner_deriv4L2_symm (cosineModeH4_mem_ksDomainSubmodule n) hu,
    deriv4L2_cosineModeH4, real_inner_smul_left]

private lemma norm_sum_cosineBasis_sq (s : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ n ∈ s, c n • cosineBasis n‖ ^ 2 = ∑ n ∈ s, c n ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, norm_add_sq_real]
      have horth : ⟪c a • cosineBasis a, ∑ n ∈ s, c n • cosineBasis n⟫_ℝ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have han : a ≠ n := fun h ↦ ha (h ▸ hn)
        rw [real_inner_smul_left, real_inner_smul_right,
          orthonormal_iff_ite.mp cosineBasis.orthonormal a n, ite_eq_right_iff.mpr fun h ↦
            absurd h han, mul_zero, mul_zero]
      rw [horth, mul_zero, add_zero, ih, norm_smul, Real.norm_eq_abs,
        cosineBasis.orthonormal.1 a, mul_one, sq_abs]

private lemma norm_sq_sum_cosineModeH4_le (s : Finset ℕ) (a : ℕ → ℝ) :
    ‖∑ n ∈ s, a n • cosineModeH4 n‖ ^ 2 ≤
      3 * ∑ n ∈ s, (1 + (n : ℝ) ^ 8 * Real.pi ^ 8) * a n ^ 2 := by
  set w : H4Unit := ∑ n ∈ s, a n • cosineModeH4 n
  have hw_mem : w ∈ ksDomainSubmodule :=
    ksDomainSubmodule.sum_mem fun n _ ↦
      ksDomainSubmodule.smul_mem (a n) (cosineModeH4_mem_ksDomainSubmodule n)
  have h1le : 1 / Real.pi ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) Real.pi_pos.le
  have hd1 : ‖deriv1L2 w‖ ^ 2 ≤ ‖deriv2L2 w‖ ^ 2 := by
    have h := (norm_deriv1L2_le_inv_pi_mul_norm_deriv2L2 hw_mem).trans
      (mul_le_mul_of_nonneg_right h1le (norm_nonneg _))
    nlinarith [norm_nonneg (deriv1L2 w), norm_nonneg (deriv2L2 w)]
  have hd3 : ‖deriv3L2 w‖ ^ 2 ≤ ‖deriv4L2 w‖ ^ 2 := by
    have h := (norm_deriv3L2_le_inv_pi_mul_norm_deriv4L2 hw_mem).trans
      (mul_le_mul_of_nonneg_right h1le (norm_nonneg _))
    nlinarith [norm_nonneg (deriv3L2 w), norm_nonneg (deriv4L2 w)]
  have hv : ‖valL2 w‖ ^ 2 = ∑ n ∈ s, a n ^ 2 := by
    rw [show valL2 w = ∑ n ∈ s, a n • cosineBasis n by
      rw [map_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, valL2_cosineModeH4],
      norm_sum_cosineBasis_sq]
  have hv2 : ‖deriv2L2 w‖ ^ 2 = ∑ n ∈ s, (-slEigenvalue n * a n) ^ 2 := by
    rw [show deriv2L2 w = ∑ n ∈ s, (-slEigenvalue n * a n) • cosineBasis n by
      rw [map_sum]; exact Finset.sum_congr rfl fun n _ ↦ by
        rw [map_smul, deriv2L2_cosineModeH4, smul_smul, mul_comm],
      norm_sum_cosineBasis_sq]
  have hv4 : ‖deriv4L2 w‖ ^ 2 = ∑ n ∈ s, (slEigenvalue n ^ 2 * a n) ^ 2 := by
    rw [show deriv4L2 w = ∑ n ∈ s, (slEigenvalue n ^ 2 * a n) • cosineBasis n by
      rw [map_sum]; exact Finset.sum_congr rfl fun n _ ↦ by
        rw [map_smul, deriv4L2_cosineModeH4, smul_smul, mul_comm],
      norm_sum_cosineBasis_sq]
  have htot : ‖w‖ ^ 2 ≤ ‖valL2 w‖ ^ 2 + 2 * ‖deriv2L2 w‖ ^ 2 + 2 * ‖deriv4L2 w‖ ^ 2 := by
    linarith [norm_sq_h4Unit_eq w]
  rw [hv, hv2, hv4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib] at htot
  refine htot.trans (by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [← show slEigenvalue n ^ 4 = (n : ℝ) ^ 8 * Real.pi ^ 8 by rw [slEigenvalue_def]; ring]
    nlinarith [sq_nonneg ((1 - slEigenvalue n ^ 2) * a n), sq_nonneg (a n),
      sq_nonneg (slEigenvalue n ^ 2 * a n)])

/-- Equivalence between weighted `H⁴` cosine-coefficient summability and separate `L²` / fourth-
derivative Parseval summability. -/
theorem summable_one_add_pow_eight_mul_sq_iff {a : ℕ → ℝ} :
    Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 8 * Real.pi ^ 8) * a n ^ 2) ↔
      Summable (fun n : ℕ ↦ a n ^ 2) ∧
        Summable (fun n : ℕ ↦ (n : ℝ) ^ 8 * Real.pi ^ 8 * a n ^ 2) := by
  rw [show (fun n : ℕ ↦ (1 + (n : ℝ) ^ 8 * Real.pi ^ 8) * a n ^ 2) =
      fun n : ℕ ↦ a n ^ 2 + (n : ℝ) ^ 8 * Real.pi ^ 8 * a n ^ 2 by ext n; ring]
  exact ⟨fun h ↦ ⟨h.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun n ↦ le_add_of_nonneg_right (by positivity)),
    h.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ le_add_of_nonneg_left (sq_nonneg _))⟩,
    fun ⟨h1, h2⟩ ↦ h1.add h2⟩

/-- Cosine series summability in `H⁴((0, 1))`: if `∑_n (1 + n⁸ π⁸) a_n² < ∞`, then
`∑_n a_n • cosineModeH4 n` is summable in `H⁴((0, 1))`. -/
theorem summable_cosineModeH4_smul {a : ℕ → ℝ}
    (ha : Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 8 * Real.pi ^ 8) * a n ^ 2)) :
    Summable (fun n : ℕ ↦ a n • cosineModeH4 n) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨F, hF⟩ := (summable_iff_vanishing_norm.mp ha) (ε ^ 2 / 4) (by positivity)
  refine ⟨F, fun s hs ↦ ?_⟩
  have hFs := hF s hs
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ ↦ by positivity)] at hFs
  have hsq : ‖∑ n ∈ s, a n • cosineModeH4 n‖ ^ 2 < ε ^ 2 := by
    calc ‖∑ n ∈ s, a n • cosineModeH4 n‖ ^ 2
        ≤ 3 * ∑ n ∈ s, (1 + (n : ℝ) ^ 8 * Real.pi ^ 8) * a n ^ 2 := norm_sq_sum_cosineModeH4_le s a
      _ < 3 * (ε ^ 2 / 4) := by linarith
      _ < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]
  nlinarith [norm_nonneg (∑ n ∈ s, a n • cosineModeH4 n)]

/-- The `H⁴((0, 1))` cosine series `∑' n : ℕ, a n • cosineModeH4 n` associated to a real sequence
`a : ℕ → ℝ`. -/
def ksSeriesH4 (a : ℕ → ℝ) : H4Unit := ∑' n : ℕ, a n • cosineModeH4 n

/-- Definitional unfolding of `ksSeriesH4`. -/
theorem ksSeriesH4_def (a : ℕ → ℝ) : ksSeriesH4 a = ∑' n : ℕ, a n • cosineModeH4 n := by rfl

/-- Under `∑_n (1 + n⁸ π⁸) a_n² < ∞`, the cosine series `ksSeriesH4 a` belongs to the closed state
domain `ksDomainSubmodule`. -/
theorem ksSeriesH4_mem_ksDomainSubmodule {a : ℕ → ℝ}
    (ha : Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 8 * Real.pi ^ 8) * a n ^ 2)) :
    ksSeriesH4 a ∈ ksDomainSubmodule :=
  isClosed_ksDomainSubmodule.mem_of_tendsto (summable_cosineModeH4_smul ha).hasSum
    (Eventually.of_forall fun _ ↦ ksDomainSubmodule.sum_mem fun n _ ↦
      ksDomainSubmodule.smul_mem (a n) (cosineModeH4_mem_ksDomainSubmodule n))

/-- Term-by-term `L²((0, 1))` value expansion of `ksSeriesH4 a`. -/
theorem valL2_ksSeriesH4 {a : ℕ → ℝ}
    (ha : Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 8 * Real.pi ^ 8) * a n ^ 2)) :
    valL2 (ksSeriesH4 a) = ∑' n : ℕ, a n • cosineBasis n := by
  rw [ksSeriesH4_def, valL2.map_tsum (summable_cosineModeH4_smul ha)]
  exact tsum_congr fun n ↦ by rw [map_smul, valL2_cosineModeH4]

/-- Term-by-term second weak derivative expansion of `ksSeriesH4 a` in `L²((0, 1))`. -/
theorem deriv2L2_ksSeriesH4 {a : ℕ → ℝ}
    (ha : Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 8 * Real.pi ^ 8) * a n ^ 2)) :
    deriv2L2 (ksSeriesH4 a) = ∑' n : ℕ, (-slEigenvalue n * a n) • cosineBasis n := by
  rw [ksSeriesH4_def, deriv2L2.map_tsum (summable_cosineModeH4_smul ha)]
  exact tsum_congr fun n ↦ by rw [map_smul, deriv2L2_cosineModeH4, smul_smul, mul_comm]

/-- Term-by-term fourth weak derivative expansion of `ksSeriesH4 a` in `L²((0, 1))`. -/
theorem deriv4L2_ksSeriesH4 {a : ℕ → ℝ}
    (ha : Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 8 * Real.pi ^ 8) * a n ^ 2)) :
    deriv4L2 (ksSeriesH4 a) = ∑' n : ℕ, (slEigenvalue n ^ 2 * a n) • cosineBasis n := by
  rw [ksSeriesH4_def, deriv4L2.map_tsum (summable_cosineModeH4_smul ha)]
  exact tsum_congr fun n ↦ by rw [map_smul, deriv4L2_cosineModeH4, smul_smul, mul_comm]

/-- Exact Fourier-coefficient recovery `⟪φ_n, ksSeriesH4 a⟫ = a_n`. -/
theorem inner_cosineBasis_valL2_ksSeriesH4 {a : ℕ → ℝ}
    (ha : Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 8 * Real.pi ^ 8) * a n ^ 2)) (n : ℕ) :
    ⟪cosineBasis n, valL2 (ksSeriesH4 a)⟫_ℝ = a n := by
  have hsum : Summable (fun m : ℕ ↦ a m • cosineBasis m) :=
    ((summable_cosineModeH4_smul ha).mapL valL2).congr fun m ↦ by rw [map_smul, valL2_cosineModeH4]
  rw [valL2_ksSeriesH4 ha, ← innerSL_apply_apply ℝ (cosineBasis n),
    (innerSL ℝ (cosineBasis n)).map_tsum hsum]
  have hterm : (fun m : ℕ ↦ innerSL ℝ (cosineBasis n) (a m • cosineBasis m)) =
      fun m : ℕ ↦ if m = n then a m else 0 := by
    ext m
    rw [innerSL_apply_apply, real_inner_smul_right,
      orthonormal_iff_ite.mp cosineBasis.orthonormal n m]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn, Ne.symm hmn]
  rw [hterm, tsum_ite_eq]

/-- The state domain `ksDomainL2` is dense in `L²((0, 1))`. -/
theorem dense_ksDomainL2 : Dense (ksDomainL2 : Set L2Unit) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff, ← cosineBasis.dense_span]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨n, rfl⟩
  exact mem_ksDomainL2_iff.mpr
    ⟨cosineModeH4 n, cosineModeH4_mem_ksDomainSubmodule n, valL2_cosineModeH4 n⟩

/-! ### 2. Modal Projection `G`, Coordinate Map `Q`, Matrices `(A_N, C_N)`, and Assumptions -/

/-- Modal output coefficient `c_n = ⟪c, φ_n⟫` of an output kernel `c ∈ L²((0, 1))`. -/
def outputCoeff (c : L2Unit) (n : ℕ) : ℝ := ⟪c, cosineBasis n⟫_ℝ

/-- Definitional unfolding of `outputCoeff`. -/
theorem outputCoeff_def (c : L2Unit) (n : ℕ) : outputCoeff c n = ⟪c, cosineBasis n⟫_ℝ := by rfl

/-- Symmetry rewrite `outputCoeff c n = ⟪φ_n, c⟫`. -/
@[simp, grind =]
theorem outputCoeff_eq_inner_left (c : L2Unit) (n : ℕ) :
    outputCoeff c n = ⟪cosineBasis n, c⟫_ℝ := real_inner_comm (cosineBasis n) c

/-- Unconditional Hilbert-space expansion `c = ∑_{n = 0}^∞ c_n φ_n` in `L²((0, 1))`. -/
theorem hasSum_outputCoeff (c : L2Unit) :
    HasSum (fun n : ℕ ↦ outputCoeff c n • cosineBasis n) c := by
  simpa only [outputCoeff_eq_inner_left, ← cosineBasis_repr_eq_inner] using
    cosineBasis.hasSum_repr c

/-- Finite-dimensional modal orthogonal projection
`G_N u = ∑_{n = 0}^N ⟪u, φ_n⟫ φ_n` on `L²((0, 1))`. -/
def modalProj (N : ℕ) : L2Unit →L[ℝ] L2Unit :=
  ∑ n ∈ Finset.range (N + 1), (innerSL ℝ (cosineBasis n)).smulRight (cosineBasis n)

/-- Definitional unfolding of `modalProj`. -/
theorem modalProj_def (N : ℕ) :
    modalProj N =
      ∑ n ∈ Finset.range (N + 1), (innerSL ℝ (cosineBasis n)).smulRight (cosineBasis n) := by rfl

/-- Evaluation of `modalProj N u` as the finite modal sum `∑_{n = 0}^N ⟪u, φ_n⟫ φ_n`. -/
@[simp, grind =]
theorem modalProj_apply (N : ℕ) (u : L2Unit) :
    modalProj N u = ∑ n ∈ Finset.range (N + 1), ⟪u, cosineBasis n⟫_ℝ • cosineBasis n := by
  rw [modalProj_def, sum_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm]

/-- Evaluation of `modalProj N u` with `cosineBasis n` in the left inner-product slot. -/
theorem modalProj_apply_inner_left (N : ℕ) (u : L2Unit) :
    modalProj N u = ∑ n ∈ Finset.range (N + 1), ⟪cosineBasis n, u⟫_ℝ • cosineBasis n := by
  simp_rw [modalProj_apply, real_inner_comm (cosineBasis _)]

/-- Fourier cosine coefficients of `modalProj N v`. -/
theorem inner_cosineBasis_modalProj (N n : ℕ) (v : L2Unit) :
    ⟪cosineBasis n, modalProj N v⟫_ℝ = if n < N + 1 then ⟪cosineBasis n, v⟫_ℝ else 0 := by
  rw [modalProj_apply_inner_left, inner_sum]
  have hterm : ∀ m ∈ Finset.range (N + 1),
      ⟪cosineBasis n, ⟪cosineBasis m, v⟫_ℝ • cosineBasis m⟫_ℝ =
        if m = n then ⟪cosineBasis m, v⟫_ℝ else 0 := fun m _ ↦ by
    rw [real_inner_smul_right, orthonormal_iff_ite.mp cosineBasis.orthonormal n m]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn, Ne.symm hmn]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hn
  · simp [Finset.mem_range.mpr hn]
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmn : m ≠ n := fun h ↦ hn (h ▸ Finset.mem_range.mp hm)
    simp [hmn]

/-- Idempotence of the modal projection `G_N`: `G_N (G_N v) = G_N v`. -/
@[grind =]
theorem modalProj_idem (N : ℕ) (v : L2Unit) : modalProj N (modalProj N v) = modalProj N v := by
  have hL := modalProj_apply_inner_left N (modalProj N v)
  have hR := modalProj_apply_inner_left N v
  rw [hL]
  conv_rhs => rw [hR]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [inner_cosineBasis_modalProj, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hn) h]

/-- Self-adjointness of `modalProj N` on `L²((0, 1))`: `⟪G_N u, v⟫ = ⟪u, G_N v⟫`. -/
theorem inner_modalProj_left (N : ℕ) (u v : L2Unit) :
    ⟪modalProj N u, v⟫_ℝ = ⟪u, modalProj N v⟫_ℝ := by
  rw [modalProj_apply_inner_left N u, modalProj_apply_inner_left N v, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (cosineBasis n) u, mul_comm]

/-- Complementary orthogonal projection pairing identity:
`⟪(I - G_N) c, v⟫ = ⟪(I - G_N) c, (I - G_N) v⟫`. -/
theorem inner_sub_modalProj_self (N : ℕ) (c v : L2Unit) :
    ⟪(1 - modalProj N) c, v⟫_ℝ = ⟪(1 - modalProj N) c, (1 - modalProj N) v⟫_ℝ := by
  have hmc : ⟪modalProj N c, modalProj N v⟫_ℝ = ⟪c, modalProj N v⟫_ℝ := by
    rw [inner_modalProj_left N c (modalProj N v), modalProj_idem N v]
  have horth : ⟪(1 - modalProj N) c, modalProj N v⟫_ℝ = 0 := by
    change ⟪c - modalProj N c, modalProj N v⟫_ℝ = 0
    rw [inner_sub_left, hmc, sub_self]
  change ⟪(1 - modalProj N) c, v⟫_ℝ = ⟪(1 - modalProj N) c, v - modalProj N v⟫_ℝ
  rw [inner_sub_right, horth, sub_zero]

/-- Squared norm of `modalProj N v` as the finite sum of squared low-mode coefficients. -/
theorem norm_modalProj_sq_eq_sum (N : ℕ) (v : L2Unit) :
    ‖modalProj N v‖ ^ 2 = ∑ n ∈ Finset.range (N + 1), ⟪cosineBasis n, v⟫_ℝ ^ 2 := by
  rw [modalProj_apply_inner_left, norm_sum_cosineBasis_sq]

/-- Orthogonal Pythagorean norm decomposition `‖v‖² = ‖G_N v‖² + ‖(I - G_N) v‖²`. -/
theorem norm_sq_eq_norm_modalProj_sq_add_norm_sub_modalProj_sq (N : ℕ) (v : L2Unit) :
    ‖v‖ ^ 2 = ‖modalProj N v‖ ^ 2 + ‖(1 - modalProj N) v‖ ^ 2 := by
  have hsplit : v = modalProj N v + (1 - modalProj N) v := by
    change v = modalProj N v + (v - modalProj N v); abel
  have horth : ⟪modalProj N v, (1 - modalProj N) v⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_sub_modalProj_self]
    change ⟪(1 - modalProj N) v, modalProj N v - modalProj N (modalProj N v)⟫_ℝ = 0
    rw [modalProj_idem, sub_self, inner_zero_right]
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

/-- Tail Parseval identity `‖(I - G_N) v‖² = ∑'_{k : ℕ} ⟪φ_{N + 1 + k}, v⟫²`. -/
theorem norm_sub_modalProj_sq_eq_tsum (N : ℕ) (v : L2Unit) :
    ‖(1 - modalProj N) v‖ ^ 2 = ∑' k : ℕ, ⟪cosineBasis (N + 1 + k), v⟫_ℝ ^ 2 := by
  have hpars := cosineBasis.hasSum_inner_mul_inner v v
  have hfn : (fun n : ℕ ↦ ⟪v, cosineBasis n⟫_ℝ * ⟪cosineBasis n, v⟫_ℝ) =
      fun n : ℕ ↦ ⟪cosineBasis n, v⟫_ℝ ^ 2 := by ext n; rw [real_inner_comm (cosineBasis n) v, sq]
  rw [hfn, real_inner_self_eq_norm_sq] at hpars
  have htail := hpars.summable.sum_add_tsum_nat_add (N + 1)
  rw [hpars.tsum_eq, ← norm_modalProj_sq_eq_sum N v,
    norm_sq_eq_norm_modalProj_sq_add_norm_sub_modalProj_sq N v] at htail
  have hshift : (∑' k : ℕ, ⟪cosineBasis (k + (N + 1)), v⟫_ℝ ^ 2) =
      ∑' k : ℕ, ⟪cosineBasis (N + 1 + k), v⟫_ℝ ^ 2 :=
    tsum_congr fun k ↦ by rw [Nat.add_comm k (N + 1)]
  linarith

/-- Finite-mode inverse inequality `‖G_N u''‖ ≤ N² π² ‖G_N u‖` for `u ∈ ksDomainSubmodule`. -/
theorem norm_modalProj_deriv2L2_le {u : H4Unit} (hu : u ∈ ksDomainSubmodule) (N : ℕ) :
    ‖modalProj N (deriv2L2 u)‖ ≤ (N : ℝ) ^ 2 * Real.pi ^ 2 * ‖modalProj N (valL2 u)‖ := by
  have hsq : ‖modalProj N (deriv2L2 u)‖ ^ 2 ≤
      ((N : ℝ) ^ 2 * Real.pi ^ 2 * ‖modalProj N (valL2 u)‖) ^ 2 := by
    rw [norm_modalProj_sq_eq_sum, mul_pow, norm_modalProj_sq_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [inner_cosineBasis_deriv2L2 hu n, mul_pow, neg_sq]
    have hle : slEigenvalue n ≤ (N : ℝ) ^ 2 * Real.pi ^ 2 := by
      rw [← slEigenvalue_def]; exact slEigenvalue_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (slEigenvalue_nonneg n) hle 2) (sq_nonneg _)
  have hnn : 0 ≤ (N : ℝ) ^ 2 * Real.pi ^ 2 * ‖modalProj N (valL2 u)‖ := by positivity
  nlinarith [norm_nonneg (modalProj N (deriv2L2 u))]

/-- Finite-mode inverse inequality `‖G_N u''''‖ ≤ N⁴ π⁴ ‖G_N u‖` for `u ∈ ksDomainSubmodule`. -/
theorem norm_modalProj_deriv4L2_le {u : H4Unit} (hu : u ∈ ksDomainSubmodule) (N : ℕ) :
    ‖modalProj N (deriv4L2 u)‖ ≤ (N : ℝ) ^ 4 * Real.pi ^ 4 * ‖modalProj N (valL2 u)‖ := by
  have hsq : ‖modalProj N (deriv4L2 u)‖ ^ 2 ≤
      ((N : ℝ) ^ 4 * Real.pi ^ 4 * ‖modalProj N (valL2 u)‖) ^ 2 := by
    rw [norm_modalProj_sq_eq_sum, mul_pow, norm_modalProj_sq_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [inner_cosineBasis_deriv4L2 hu n, mul_pow]
    have hle : slEigenvalue n ^ 2 ≤ (N : ℝ) ^ 4 * Real.pi ^ 4 := by
      have h2 := pow_le_pow_left₀ (slEigenvalue_nonneg n)
        (slEigenvalue_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))) 2
      simpa [slEigenvalue_def, mul_pow, ← pow_mul] using h2
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg (slEigenvalue n)) hle 2) (sq_nonneg _)
  have hnn : 0 ≤ (N : ℝ) ^ 4 * Real.pi ^ 4 * ‖modalProj N (valL2 u)‖ := by positivity
  nlinarith [norm_nonneg (modalProj N (deriv4L2 u))]

/-- Modal coordinate operator `Q_N : L²((0, 1)) →L[ℝ] ℝ^{N + 1}` mapping `v` to the Euclidean
vector `(⟪φ_0, v⟫, …, ⟪φ_N, v⟫)`. -/
def modalCoord (N : ℕ) : L2Unit →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
  (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin (N + 1) ↦ innerSL ℝ (cosineBasis i))

/-- Definitional unfolding of `modalCoord`. -/
theorem modalCoord_def (N : ℕ) :
    modalCoord N =
      (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin (N + 1) ↦ innerSL ℝ (cosineBasis i)) := by rfl

/-- Coordinatewise evaluation of `modalCoord N v`. -/
@[simp, grind =]
theorem modalCoord_apply (N : ℕ) (v : L2Unit) (i : Fin (N + 1)) :
    (modalCoord N v).ofLp i = ⟪cosineBasis i, v⟫_ℝ := by rfl

/-- Norm isometry between the modal projection `G_N v` in `L²((0, 1))` and the Euclidean coordinate
vector `Q_N v` in `ℝ^{N + 1}`: `‖G_N v‖ = ‖Q_N v‖`. -/
theorem norm_modalProj_eq_norm_modalCoord (N : ℕ) (v : L2Unit) :
    ‖modalProj N v‖ = ‖modalCoord N v‖ := by
  have hsq : ‖modalProj N v‖ ^ 2 = ‖modalCoord N v‖ ^ 2 := by
    rw [norm_modalProj_sq_eq_sum, EuclideanSpace.norm_sq_eq,
      ← Fin.sum_univ_eq_sum_range (fun n ↦ ⟪cosineBasis n, v⟫_ℝ ^ 2) (N + 1)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [modalCoord_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (modalProj N v), norm_nonneg (modalCoord N v)]

/-- Diagonal truncated Kuramoto–Sivashinsky mode matrix `A_N = diag(μ_0, …, μ_N)`. -/
def ksModeMatrix (q : ℝ) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun i : Fin (N + 1) ↦ ksEigenvalue q i

/-- Definitional unfolding of `ksModeMatrix`. -/
theorem ksModeMatrix_def (q : ℝ) (N : ℕ) :
    ksModeMatrix q N = Matrix.diagonal fun i : Fin (N + 1) ↦ ksEigenvalue q i := by rfl

/-- Entrywise evaluation of `ksModeMatrix`. -/
@[simp, grind =]
theorem ksModeMatrix_apply (q : ℝ) (N : ℕ) (i j : Fin (N + 1)) :
    ksModeMatrix q N i j = if i = j then ksEigenvalue q i else 0 := Matrix.diagonal_apply ..

/-- Truncated non-local output row matrix `C_N = [c_0, …, c_N]`. -/
def ksOutputMatrix (c : L2Unit) (N : ℕ) : Matrix (Fin 1) (Fin (N + 1)) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin (N + 1)) ↦ outputCoeff c j

/-- Definitional unfolding of `ksOutputMatrix`. -/
theorem ksOutputMatrix_def (c : L2Unit) (N : ℕ) :
    ksOutputMatrix c N = Matrix.of fun (_ : Fin 1) (j : Fin (N + 1)) ↦ outputCoeff c j := by rfl

/-- Entrywise evaluation of `ksOutputMatrix`. -/
@[simp, grind =]
theorem ksOutputMatrix_apply (c : L2Unit) (N : ℕ) (r : Fin 1) (j : Fin (N + 1)) :
    ksOutputMatrix c N r j = outputCoeff c j := by rfl

section L2MatrixNorms

open scoped Matrix.Norms.L2Operator

/-- The Euclidean operator norm of a column matrix `L ∈ ℝ^{(N + 1) × 1}` equals its Euclidean
vector norm `√(∑_i L_{i, 0}²)`. -/
theorem l2_opNorm_col_fin_one {N : ℕ} (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) :
    ‖L‖ = Real.sqrt (∑ i : Fin (N + 1), (L i 0) ^ 2) := by
  have hLL : Lᴴ * L = Matrix.diagonal (fun _ : Fin 1 ↦ ∑ i : Fin (N + 1), (L i 0) ^ 2) := by
    ext r s
    rw [Fin.eq_zero r, Fin.eq_zero s, Matrix.diagonal_apply_eq, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.conjTranspose_apply, sq]
  have hsq : ‖L‖ * ‖L‖ = ∑ i : Fin (N + 1), (L i 0) ^ 2 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self L, hLL, Matrix.l2_opNorm_diagonal]
    rw [pi_norm_const, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [← sq] at hsq; rw [← hsq, Real.sqrt_sq (norm_nonneg L)]

/-- The Euclidean operator norm of a row matrix `M ∈ ℝ^{1 × (N + 1)}` equals its Euclidean row
norm `√(∑_j M_{0, j}²)`. -/
theorem l2_opNorm_row_fin_one {N : ℕ} (M : Matrix (Fin 1) (Fin (N + 1)) ℝ) :
    ‖M‖ = Real.sqrt (∑ j : Fin (N + 1), (M 0 j) ^ 2) := by
  rw [← Matrix.l2_opNorm_conjTranspose M, l2_opNorm_col_fin_one Mᴴ]; rfl

end L2MatrixNorms

/-- Quantitative Hurwitz observer-gain condition at truncation order `N > 0`:
`(N + 1)² π² > q` and `A_N + L C_N` is Hurwitz stable. -/
def SatisfiesAssumptionA (q : ℝ) (c : L2Unit) (N : ℕ)
    (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) : Prop :=
  0 < N ∧ q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2 ∧
    (ksModeMatrix q N + L * ksOutputMatrix c N).IsHurwitzStable

/-- Definitional unfolding of `SatisfiesAssumptionA`. -/
theorem satisfiesAssumptionA_def (q : ℝ) (c : L2Unit) (N : ℕ)
    (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) :
    SatisfiesAssumptionA q c N L =
      (0 < N ∧ q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2 ∧
        (ksModeMatrix q N + L * ksOutputMatrix c N).IsHurwitzStable) := by rfl

/-- Characterization of `SatisfiesAssumptionA`. -/
@[simp, grind =]
theorem satisfiesAssumptionA_iff {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} :
    SatisfiesAssumptionA q c N L ↔
      0 < N ∧ q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2 ∧
        (ksModeMatrix q N + L * ksOutputMatrix c N).IsHurwitzStable := by rfl

/-- Existential finite-mode Hurwitz stabilizability hypothesis on `(q, c)`. -/
def AssumptionA (q : ℝ) (c : L2Unit) : Prop :=
  ∃ N : ℕ, ∃ L : Matrix (Fin (N + 1)) (Fin 1) ℝ, SatisfiesAssumptionA q c N L

/-- Definitional unfolding of `AssumptionA`. -/
theorem assumptionA_def (q : ℝ) (c : L2Unit) :
    AssumptionA q c =
      ∃ N : ℕ, ∃ L : Matrix (Fin (N + 1)) (Fin 1) ℝ, SatisfiesAssumptionA q c N L := by rfl

/-- Characterization of `AssumptionA`. -/
@[simp, grind =]
theorem assumptionA_iff {q : ℝ} {c : L2Unit} :
    AssumptionA q c ↔
      ∃ N : ℕ, ∃ L : Matrix (Fin (N + 1)) (Fin 1) ℝ, SatisfiesAssumptionA q c N L := by rfl

/-- `AssumptionA q c` holds if and only if there exists `N > 0` with `q < (N + 1)² π²` such that
`(ksModeMatrix q N, ksOutputMatrix c N)` is continuously detectable. -/
theorem assumptionA_iff_exists_isContinuousDetectable (q : ℝ) (c : L2Unit) :
    AssumptionA q c ↔
      ∃ N : ℕ, 0 < N ∧ q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2 ∧
        (ksModeMatrix q N).IsContinuousDetectable (ksOutputMatrix c N) := by
  simp only [assumptionA_iff, satisfiesAssumptionA_iff, Matrix.isContinuousDetectable_iff]
  exact exists_congr fun N ↦ ⟨fun ⟨L, hN, hq, hL⟩ ↦ ⟨hN, hq, L, hL⟩,
    fun ⟨hN, hq, L, hL⟩ ↦ ⟨L, hN, hq, hL⟩⟩

/-- Spectral non-resonance and non-zero modal sensing condition at truncation order `N > 0`:
`q < (N + 1)² π²`, `q ≠ (n² + m²) π²` for distinct `n, m ∈ {0, …, N}`, and `c_n ≠ 0` for all
`n ∈ {0, …, N}`. -/
def SatisfiesAssumptionB (q : ℝ) (c : L2Unit) (N : ℕ) : Prop :=
  0 < N ∧ q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2 ∧
    (∀ n m : Fin (N + 1), n ≠ m → q ≠ ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) * Real.pi ^ 2) ∧
    ∀ n : Fin (N + 1), outputCoeff c n ≠ 0

/-- Definitional unfolding of `SatisfiesAssumptionB`. -/
theorem satisfiesAssumptionB_def (q : ℝ) (c : L2Unit) (N : ℕ) :
    SatisfiesAssumptionB q c N =
      (0 < N ∧ q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2 ∧
        (∀ n m : Fin (N + 1), n ≠ m → q ≠ ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) * Real.pi ^ 2) ∧
        ∀ n : Fin (N + 1), outputCoeff c n ≠ 0) := by rfl

/-- Characterization of `SatisfiesAssumptionB`. -/
@[simp, grind =]
theorem satisfiesAssumptionB_iff {q : ℝ} {c : L2Unit} {N : ℕ} :
    SatisfiesAssumptionB q c N ↔
      0 < N ∧ q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2 ∧
        (∀ n m : Fin (N + 1), n ≠ m → q ≠ ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) * Real.pi ^ 2) ∧
        ∀ n : Fin (N + 1), outputCoeff c n ≠ 0 := by rfl

/-- Existential spectral observability hypothesis on `(q, c)`. -/
def AssumptionB (q : ℝ) (c : L2Unit) : Prop := ∃ N : ℕ, SatisfiesAssumptionB q c N

/-- Definitional unfolding of `AssumptionB`. -/
theorem assumptionB_def (q : ℝ) (c : L2Unit) :
    AssumptionB q c = ∃ N : ℕ, SatisfiesAssumptionB q c N := by rfl

/-- Characterization of `AssumptionB`. -/
@[simp, grind =]
theorem assumptionB_iff {q : ℝ} {c : L2Unit} :
    AssumptionB q c ↔ ∃ N : ℕ, SatisfiesAssumptionB q c N := by rfl

/-- Square `(N + 1) × (N + 1)` single-output observability matrix stacking the rows
`C_N, C_N A_N, …, C_N A_N^N`. -/
def ksObservabilitySquareMatrix (q : ℝ) (c : L2Unit) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun (i j : Fin (N + 1)) ↦ (ksOutputMatrix c N * ksModeMatrix q N ^ (i : ℕ)) 0 j

/-- Definitional unfolding of `ksObservabilitySquareMatrix`. -/
theorem ksObservabilitySquareMatrix_def (q : ℝ) (c : L2Unit) (N : ℕ) :
    ksObservabilitySquareMatrix q c N =
      Matrix.of fun (i j : Fin (N + 1)) ↦
        (ksOutputMatrix c N * ksModeMatrix q N ^ (i : ℕ)) 0 j := by rfl

/-- Entrywise evaluation of `ksObservabilitySquareMatrix`. -/
@[simp, grind =]
theorem ksObservabilitySquareMatrix_apply (q : ℝ) (c : L2Unit) (N : ℕ) (i j : Fin (N + 1)) :
    ksObservabilitySquareMatrix q c N i j = outputCoeff c j * ksEigenvalue q j ^ (i : ℕ) := by
  rw [ksObservabilitySquareMatrix_def, Matrix.of_apply, ksModeMatrix_def, Matrix.diagonal_pow,
    Matrix.mul_diagonal, ksOutputMatrix_apply, Pi.pow_apply]

/-- Identification of `ksObservabilitySquareMatrix` with the column-scaled Vandermonde matrix
`Matrix.scaledVandermonde`. -/
theorem ksObservabilitySquareMatrix_eq_scaledVandermonde (q : ℝ) (c : L2Unit) (N : ℕ) :
    ksObservabilitySquareMatrix q c N =
      Matrix.scaledVandermonde (fun j : Fin (N + 1) ↦ outputCoeff c j)
        (fun j : Fin (N + 1) ↦ ksEigenvalue q j) := by ext i j; simp

/-- Vandermonde factorization of the determinant of `ksObservabilitySquareMatrix`:
`det [C_N; C_N A_N; …; C_N A_N^N] = det (vandermonde(μ)ᵀ) * ∏_{j = 0}^N c_j`. -/
theorem det_ksObservabilitySquareMatrix_eq_vandermonde_mul_prod (q : ℝ) (c : L2Unit) (N : ℕ) :
    (ksObservabilitySquareMatrix q c N).det =
      (Matrix.vandermonde fun j : Fin (N + 1) ↦ ksEigenvalue q j)ᵀ.det *
        ∏ j : Fin (N + 1), outputCoeff c j := by
  rw [ksObservabilitySquareMatrix_eq_scaledVandermonde,
    Matrix.scaledVandermonde_eq_transpose_vandermonde_mul_diagonal, Matrix.det_mul,
    Matrix.det_diagonal]

/-- Explicit product formula for the determinant of `ksObservabilitySquareMatrix` via
`Matrix.det_scaledVandermonde`. -/
theorem det_ksObservabilitySquareMatrix (q : ℝ) (c : L2Unit) (N : ℕ) :
    (ksObservabilitySquareMatrix q c N).det =
      (∏ j : Fin (N + 1), outputCoeff c j) *
        ∏ j : Fin (N + 1), ∏ i ∈ Finset.Ioi j, (ksEigenvalue q i - ksEigenvalue q j) := by
  rw [ksObservabilitySquareMatrix_eq_scaledVandermonde, Matrix.det_scaledVandermonde]

/-- Distinct modes `n ≠ m` in `Fin (N + 1)` have distinct Kuramoto–Sivashinsky eigenvalues
`μ_n ≠ μ_m` whenever `q ≠ (n² + m²) π²`. -/
theorem ksEigenvalue_ne_of_ne {q : ℝ} {N : ℕ} {n m : Fin (N + 1)} (hnm : n ≠ m)
    (hq : q ≠ ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) * Real.pi ^ 2) :
    ksEigenvalue q n ≠ ksEigenvalue q m := by
  intro heq
  have hfac : ((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ)) * Real.pi ^ 2 *
      ((((n : ℝ) ^ 2 + (m : ℝ) ^ 2) * Real.pi ^ 2) - q) = 0 := by
    have h := sub_eq_zero.mpr heq
    rw [ksEigenvalue_eq, ksEigenvalue_eq] at h
    linarith [show ((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ)) * Real.pi ^ 2 *
        ((((n : ℝ) ^ 2 + (m : ℝ) ^ 2) * Real.pi ^ 2) - q) =
        (-((m : ℝ) ^ 4 * Real.pi ^ 4) + q * ((m : ℝ) ^ 2 * Real.pi ^ 2)) -
          (-((n : ℝ) ^ 4 * Real.pi ^ 4) + q * ((n : ℝ) ^ 2 * Real.pi ^ 2)) by ring]
  have hval_ne : (n : ℕ) ≠ (m : ℕ) := Fin.val_ne_of_ne hnm
  have hsub_ne : (n : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hval_ne)
  have hadd_pos : 0 < (n : ℝ) + (m : ℝ) := by
    rcases Nat.eq_zero_or_pos (n : ℕ) with hn0 | hnpos
    · have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr
        (Nat.pos_of_ne_zero fun hm0 ↦ hval_ne (hn0.trans hm0.symm))
      positivity
    · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
      positivity
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero hsub_ne hadd_pos.ne') (sq_pos_of_pos Real.pi_pos).ne')
    (sub_ne_zero.mpr hq.symm) hfac

/-- Under `SatisfiesAssumptionB q c N`, the observability determinant is nonzero. -/
theorem SatisfiesAssumptionB.det_ksObservabilitySquareMatrix_ne_zero
    {q : ℝ} {c : L2Unit} {N : ℕ} (hB : SatisfiesAssumptionB q c N) :
    (ksObservabilitySquareMatrix q c N).det ≠ 0 := by
  rw [ksObservabilitySquareMatrix_eq_scaledVandermonde]
  refine Matrix.det_scaledVandermonde_ne_zero (fun n m h ↦ ?_) hB.2.2.2
  by_contra hnm; exact ksEigenvalue_ne_of_ne hnm (hB.2.2.1 n m hnm) h

/-- Under `SatisfiesAssumptionB q c N`, the truncated pair `(A_N, C_N)` is Kalman observable. -/
theorem SatisfiesAssumptionB.isObservable {q : ℝ} {c : L2Unit} {N : ℕ}
    (hB : SatisfiesAssumptionB q c N) :
    (ksModeMatrix q N).IsObservable (ksOutputMatrix c N) := by
  rw [Matrix.isObservable_iff_forall_fin]
  intro v hv
  refine Matrix.eq_zero_of_mulVec_eq_zero hB.det_ksObservabilitySquareMatrix_ne_zero ?_
  ext i
  have hk := congrFun (hv ⟨i.1, by simp [i.2]⟩) 0
  rw [ksObservabilitySquareMatrix_def]
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] using hk

/-- Under `SatisfiesAssumptionB q c N`, there exists an observer gain column `L` satisfying
`SatisfiesAssumptionA q c N L`. -/
theorem SatisfiesAssumptionB.exists_satisfiesAssumptionA {q : ℝ} {c : L2Unit} {N : ℕ}
    (hB : SatisfiesAssumptionB q c N) :
    ∃ L : Matrix (Fin (N + 1)) (Fin 1) ℝ, SatisfiesAssumptionA q c N L := by
  obtain ⟨L, hL⟩ := Matrix.isContinuousDetectable_iff.mp hB.isObservable.isContinuousDetectable
  exact ⟨L, hB.1, hB.2.1, hL⟩

/-- `AssumptionB` implies `AssumptionA`. -/
theorem AssumptionB.assumptionA {q : ℝ} {c : L2Unit} (hB : AssumptionB q c) :
    AssumptionA q c := by obtain ⟨N, hN⟩ := hB; exact ⟨N, hN.exists_satisfiesAssumptionA⟩

/-- Concrete non-vacuity witness: for `q = 0` and `c = φ_0 + φ_1 ∈ L²((0, 1))`, both
`SatisfiesAssumptionB 0 c 1` and `AssumptionA 0 c` hold. -/
theorem satisfiesAssumptionB_zero_add_first_mode :
    SatisfiesAssumptionB 0 (cosineBasis 0 + cosineBasis 1) 1 ∧
      AssumptionA 0 (cosineBasis 0 + cosineBasis 1) := by
  have hB : SatisfiesAssumptionB 0 (cosineBasis 0 + cosineBasis 1) 1 := by
    refine ⟨Nat.zero_lt_one, by positivity, ?_, ?_⟩
    · intro n m hnm hq
      have hnm_val : (n : ℕ) ≠ (m : ℕ) := Fin.val_ne_of_ne hnm
      have hsum_pos : 0 < (n : ℝ) ^ 2 + (m : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos (n : ℕ) with hn0 | hnpos
        · have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr
            (Nat.pos_of_ne_zero fun hm0 ↦ hnm_val (hn0.trans hm0.symm))
          positivity
        · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
          positivity
      linarith [mul_pos hsum_pos (sq_pos_of_pos Real.pi_pos)]
    · intro n
      rw [outputCoeff_eq_inner_left, inner_add_right]
      fin_cases n
      · rw [orthonormal_iff_ite.mp cosineBasis.orthonormal 0 0,
          orthonormal_iff_ite.mp cosineBasis.orthonormal 0 1]; norm_num
      · rw [orthonormal_iff_ite.mp cosineBasis.orthonormal 1 0,
          orthonormal_iff_ite.mp cosineBasis.orthonormal 1 1]; norm_num
  exact ⟨hB, AssumptionB.assumptionA ⟨1, hB⟩⟩

end Papers.arxiv_2212_01752

end
