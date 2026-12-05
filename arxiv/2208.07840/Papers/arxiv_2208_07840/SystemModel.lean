module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhangjie Peng, Xue Liu, Cunhua Pan, Li Li, and Jiangzhou Wang, "Multi-Pair D2D Communications Aided
by An Active RIS over Spatially Correlated Channels with Phase Noise", arXiv:2208.07840 (v1),
https://arxiv.org/abs/2208.07840, DOI: 10.1109/LWC.2022.3193868. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.VonMises.Angle
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import PaperLib.Analysis.Fourier.SlepianConcentration.Kernels

/-!
# System Model for Multi-Pair D2D Communications Aided by an Active RIS

This module formalizes the system model, UPA geometry, normalized-sinc isotropic spatial
correlation matrix (and its positive semidefiniteness via the 3D sphere-surface Helmholtz kernel),
LoS steering vectors, diagonal active RIS operators, canonical von Mises phase-noise statistics
(`TauCeti.Probability.vonMisesAngleMeasure` and `Real.besselI`), Rician channels, power
consumption, instantaneous SINR, ergodic sum rate, closed-form second-order approximation
coefficients, and the genetic-algorithm chromosome type for arXiv:2208.07840v1. All results in
this module use only standard Lean axioms.

## Source correspondence

* Section II, Eqs. (1)–(2): `reflectingChannelVec`.
* Section II, Eq. (3): `spatialCorrelationEntry`, `spatialCorrelationMatrix`,
  `posSemidef_spatialCorrelationMatrix_complex`, `posSemidef_spatialCorrelationMatrix`.
* Section II, Eqs. (4)–(5): `losVecA`, `losVecB`.
* Section II, Eq. (7): `activeTotalPower`.
* Section II, Eq. (8): `receivedSignal`, `receivedSignal_eq_decomp`.
* Section II, Eq. (9): `instSINR`.
* Section II, Eq. (10): `ergodicRate`, `ergodicSumRate`.
* Section III, Lemma 1, Eq. (11): `uniformAmpFactor`.
* Section III, Theorem 1, Eq. (12): `approxErgodicRate`,
  `approxErgodicSumRate`.
* Section III, Remark 1, Eqs. (13)–(14):
  `approxErgodicRatePassive`, `approxErgodicRateNoRis`.
* Section IV, Algorithm 1: `Chromosome`.
* Appendix A, Eqs. (20), (23), (25), (27), (28), (30): `analyticalRateApprox`,
  `gammaTerm`, `lAngleTerm`, `lZeroTerm`, `omegaTermExpanded`, `upsilonTerm`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_07840

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators Matrix ComplexOrder

/-! ### 1. UPA Grid Coordinates and Normalized-Sinc Spatial Correlation Matrix -/

/-- Horizontal grid coordinate $h(p) = p \bmod N_H$ of a $0$-indexed UPA element $p$. -/
def upaHorizIdx (N_H p : ℕ) : ℕ := p % N_H

/-- Vertical grid coordinate $v(p) = \lfloor p / N_H \rfloor$ of a $0$-indexed UPA element $p$. -/
def upaVertIdx (N_H p : ℕ) : ℕ := p / N_H

/-- Horizontal grid coordinate $h(p) = (p - 1) \bmod N_H$ of a $1$-indexed UPA element $p$. -/
def upaHorizIdx1 (N_H p : ℕ) : ℕ := (p - 1) % N_H

/-- Vertical grid coordinate $v(p) = \lfloor (p - 1) / N_H \rfloor$ of a $1$-indexed UPA element. -/
def upaVertIdx1 (N_H p : ℕ) : ℕ := (p - 1) / N_H

lemma upaHorizIdx_def (N_H p : ℕ) : upaHorizIdx N_H p = p % N_H := by rfl
lemma upaVertIdx_def (N_H p : ℕ) : upaVertIdx N_H p = p / N_H := by rfl
lemma upaHorizIdx1_def (N_H p : ℕ) : upaHorizIdx1 N_H p = (p - 1) % N_H := by rfl
lemma upaVertIdx1_def (N_H p : ℕ) : upaVertIdx1 N_H p = (p - 1) / N_H := by rfl

@[simp] lemma upaHorizIdx1_succ (N_H p : ℕ) : upaHorizIdx1 N_H (p + 1) = upaHorizIdx N_H p := by rfl
@[simp] lemma upaVertIdx1_succ (N_H p : ℕ) : upaVertIdx1 N_H (p + 1) = upaVertIdx N_H p := by rfl
@[simp] lemma upaHorizIdx_zero (N_H : ℕ) : upaHorizIdx N_H 0 = 0 := by
  rw [upaHorizIdx_def]; exact Nat.zero_mod N_H
@[simp] lemma upaVertIdx_zero (N_H : ℕ) : upaVertIdx N_H 0 = 0 := by
  rw [upaVertIdx_def]; exact Nat.zero_div N_H
lemma upaHorizIdx1_one (N_H : ℕ) : upaHorizIdx1 N_H 1 = 0 := by
  rw [upaHorizIdx1_def]; exact Nat.zero_mod N_H
lemma upaVertIdx1_one (N_H : ℕ) : upaVertIdx1 N_H 1 = 0 := by
  rw [upaVertIdx1_def]; exact Nat.zero_div N_H

/-- Euclidean division reconstruction $v(p) N_H + h(p) = p$ for UPA grid coordinates. -/
@[simp]
lemma upaVertIdx_mul_add_upaHorizIdx (N_H p : ℕ) :
    upaVertIdx N_H p * N_H + upaHorizIdx N_H p = p := by
  rw [upaVertIdx_def, upaHorizIdx_def, mul_comm, Nat.div_add_mod]

/-- Commuted Euclidean division reconstruction $N_H v(p) + h(p) = p$ for UPA grid coordinates. -/
@[simp]
lemma mul_upaVertIdx_add_upaHorizIdx (N_H p : ℕ) :
    N_H * upaVertIdx N_H p + upaHorizIdx N_H p = p := by
  rw [upaVertIdx_def, upaHorizIdx_def]; exact Nat.div_add_mod p N_H

/-- The horizontal UPA coordinate of the last element $N_H N_V - 1$ equals $N_H - 1$. -/
lemma upaHorizIdx_last {N_H N_V : ℕ} (hH : 0 < N_H) (hV : 0 < N_V) :
    upaHorizIdx N_H (N_H * N_V - 1) = N_H - 1 := by
  have hdecomp : N_H * N_V - 1 = (N_H - 1) + (N_V - 1) * N_H := by
    have hmul : (N_V - 1) * N_H + N_H = N_H * N_V := by
      calc (N_V - 1) * N_H + N_H = (N_V - 1 + 1) * N_H := by ring
        _ = N_V * N_H := by rw [Nat.sub_add_cancel hV]
        _ = N_H * N_V := mul_comm N_V N_H
    omega
  rw [upaHorizIdx_def, hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- The vertical UPA coordinate of the last element $N_H N_V - 1$ equals $N_V - 1$. -/
lemma upaVertIdx_last {N_H N_V : ℕ} (hH : 0 < N_H) (hV : 0 < N_V) :
    upaVertIdx N_H (N_H * N_V - 1) = N_V - 1 := by
  have hdecomp : N_H * N_V - 1 = (N_H - 1) + (N_V - 1) * N_H := by
    have hmul : (N_V - 1) * N_H + N_H = N_H * N_V := by
      calc (N_V - 1) * N_H + N_H = (N_V - 1 + 1) * N_H := by ring
        _ = N_V * N_H := by rw [Nat.sub_add_cancel hV]
        _ = N_H * N_V := mul_comm N_V N_H
    omega
  rw [upaVertIdx_def, hdecomp, Nat.add_mul_div_right _ _ hH, Nat.div_eq_of_lt (by omega), zero_add]

/-- The $1$-indexed horizontal UPA coordinate of $N = N_H N_V$ equals $N_H - 1$. -/
lemma upaHorizIdx1_last {N_H N_V : ℕ} (hH : 0 < N_H) (hV : 0 < N_V) :
    upaHorizIdx1 N_H (N_H * N_V) = N_H - 1 := by
  rw [upaHorizIdx1_def, ← upaHorizIdx_def]; exact upaHorizIdx_last hH hV

/-- The $1$-indexed vertical UPA coordinate of $N = N_H N_V$ equals $N_V - 1$. -/
lemma upaVertIdx1_last {N_H N_V : ℕ} (hH : 0 < N_H) (hV : 0 < N_V) :
    upaVertIdx1 N_H (N_H * N_V) = N_V - 1 := by
  rw [upaVertIdx1_def, ← upaVertIdx_def]; exact upaVertIdx_last hH hV

/-- The $(p, q)$-th entry $r_{p,q}$ of the isotropic-scattering spatial correlation matrix
$\mathbf{R}$ using the normalized sinc convention $\mathrm{sinc}_{\mathrm{norm}}(x) =
\sin(\pi x)/(\pi x) = \mathrm{Real.sinc}(\pi x)$. -/
noncomputable def spatialCorrelationEntry (N_H : ℕ) (d_H d_V lam : ℝ) (p q : ℕ) : ℝ :=
  Real.sinc (2 * Real.pi * Real.sqrt
    (((upaHorizIdx N_H p : ℝ) - (upaHorizIdx N_H q : ℝ)) ^ 2 * d_H ^ 2 +
      ((upaVertIdx N_H p : ℝ) - (upaVertIdx N_H q : ℝ)) ^ 2 * d_V ^ 2) / lam)

lemma spatialCorrelationEntry_def (N_H : ℕ) (d_H d_V lam : ℝ) (p q : ℕ) :
    spatialCorrelationEntry N_H d_H d_V lam p q =
      Real.sinc (2 * Real.pi * Real.sqrt
        (((upaHorizIdx N_H p : ℝ) - (upaHorizIdx N_H q : ℝ)) ^ 2 * d_H ^ 2 +
          ((upaVertIdx N_H p : ℝ) - (upaVertIdx N_H q : ℝ)) ^ 2 * d_V ^ 2) / lam) := by rfl

/-- Each diagonal spatial correlation entry equals $1$: $r_{p,p} = 1$. -/
@[simp]
lemma spatialCorrelationEntry_self (N_H : ℕ) (d_H d_V lam : ℝ) (p : ℕ) :
    spatialCorrelationEntry N_H d_H d_V lam p p = 1 := by
  simp [spatialCorrelationEntry_def]

/-- Symmetry of the spatial correlation entries: $r_{p,q} = r_{q,p}$. -/
lemma spatialCorrelationEntry_comm (N_H : ℕ) (d_H d_V lam : ℝ) (p q : ℕ) :
    spatialCorrelationEntry N_H d_H d_V lam p q =
      spatialCorrelationEntry N_H d_H d_V lam q p := by
  rw [spatialCorrelationEntry_def, spatialCorrelationEntry_def]
  have h1 : ((upaHorizIdx N_H p : ℝ) - (upaHorizIdx N_H q : ℝ)) ^ 2 =
      ((upaHorizIdx N_H q : ℝ) - (upaHorizIdx N_H p : ℝ)) ^ 2 := by ring
  have h2 : ((upaVertIdx N_H p : ℝ) - (upaVertIdx N_H q : ℝ)) ^ 2 =
      ((upaVertIdx N_H q : ℝ) - (upaVertIdx N_H p : ℝ)) ^ 2 := by ring
  rw [h1, h2]

/-- Every spatial correlation entry satisfies $|r_{p,q}| \le 1$. -/
lemma abs_spatialCorrelationEntry_le_one (N_H : ℕ) (d_H d_V lam : ℝ) (p q : ℕ) :
    |spatialCorrelationEntry N_H d_H d_V lam p q| ≤ 1 := by
  rw [spatialCorrelationEntry_def]; exact Real.abs_sinc_le_one _

/-- Every spatial correlation entry is bounded above by $1$. -/
lemma spatialCorrelationEntry_le_one (N_H : ℕ) (d_H d_V lam : ℝ) (p q : ℕ) :
    spatialCorrelationEntry N_H d_H d_V lam p q ≤ 1 := by
  rw [spatialCorrelationEntry_def]; exact Real.sinc_le_one _

/-- Every spatial correlation entry is bounded below by $-1$. -/
lemma neg_one_le_spatialCorrelationEntry (N_H : ℕ) (d_H d_V lam : ℝ) (p q : ℕ) :
    -1 ≤ spatialCorrelationEntry N_H d_H d_V lam p q := by
  rw [spatialCorrelationEntry_def]; exact Real.neg_one_le_sinc _

/-- Under quarter-wavelength spacing $d_H = d_V = \lambda / 4$ with $\lambda > 0$, $r_{p,q}$
reduces to $\mathrm{Real.sinc}\!\left(\frac{\pi}{2}\sqrt{(h(p) - h(q))^2 +
(v(p) - v(q))^2}\right)$, independent of $\lambda$. -/
lemma spatialCorrelationEntry_quarterWavelength (N_H : ℕ) {lam : ℝ} (hlam : 0 < lam) (p q : ℕ) :
    spatialCorrelationEntry N_H (lam / 4) (lam / 4) lam p q =
      Real.sinc (Real.pi * Real.sqrt
        (((upaHorizIdx N_H p : ℝ) - (upaHorizIdx N_H q : ℝ)) ^ 2 +
          ((upaVertIdx N_H p : ℝ) - (upaVertIdx N_H q : ℝ)) ^ 2) / 2) := by
  rw [spatialCorrelationEntry_def]
  congr 1
  have hrad :
      (((upaHorizIdx N_H p : ℝ) - (upaHorizIdx N_H q : ℝ)) ^ 2 * (lam / 4) ^ 2 +
        ((upaVertIdx N_H p : ℝ) - (upaVertIdx N_H q : ℝ)) ^ 2 * (lam / 4) ^ 2) =
      ((((upaHorizIdx N_H p : ℝ) - (upaHorizIdx N_H q : ℝ)) ^ 2 +
        ((upaVertIdx N_H p : ℝ) - (upaVertIdx N_H q : ℝ)) ^ 2) * (lam / 4) ^ 2) := by ring
  have hsum_nonneg :
      0 ≤ ((upaHorizIdx N_H p : ℝ) - (upaHorizIdx N_H q : ℝ)) ^ 2 +
        ((upaVertIdx N_H p : ℝ) - (upaVertIdx N_H q : ℝ)) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [hrad, Real.sqrt_mul hsum_nonneg, Real.sqrt_sq (by linarith)]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp; ring

/-- Under half-wavelength horizontal spacing $d_H = \lambda / 2$ with $N_H \ge 2$ and $\lambda > 0$,
adjacent horizontal elements $p = 0$ and $q = 1$ have zero spatial correlation ($r_{0,1} = 0$). -/
lemma spatialCorrelationEntry_halfWavelength_adjacent {N_H : ℕ} (hH : 2 ≤ N_H)
    (d_V : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    spatialCorrelationEntry N_H (lam / 2) d_V lam 0 1 = 0 := by
  rw [spatialCorrelationEntry_def]
  have h1 : upaHorizIdx N_H 1 = 1 := by rw [upaHorizIdx_def]; exact Nat.mod_eq_of_lt (by omega)
  have hv1 : upaVertIdx N_H 1 = 0 := by rw [upaVertIdx_def]; exact Nat.div_eq_of_lt (by omega)
  rw [upaHorizIdx_zero, upaVertIdx_zero, h1, hv1]
  have harg :
      2 * Real.pi * Real.sqrt (((0 : ℕ) - (1 : ℕ) : ℝ) ^ 2 * (lam / 2) ^ 2 +
        ((0 : ℕ) - (0 : ℕ) : ℝ) ^ 2 * d_V ^ 2) / lam = Real.pi := by
    simp only [Nat.cast_zero, Nat.cast_one, zero_sub, sub_self, neg_sq, one_pow, one_mul,
      zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero]
    rw [Real.sqrt_sq (by linarith)]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp
  rw [harg, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]

/-- The $N \times N$ isotropic-scattering spatial correlation matrix $\mathbf{R}$, with entries
$[\mathbf{R}]_{p,q} = r_{p,q}$. -/
noncomputable def spatialCorrelationMatrix (N N_H : ℕ) (d_H d_V lam : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (fun p q : Fin N ↦ spatialCorrelationEntry N_H d_H d_V lam p.val q.val)

@[simp]
lemma spatialCorrelationMatrix_apply (N N_H : ℕ) (d_H d_V lam : ℝ) (p q : Fin N) :
    spatialCorrelationMatrix N N_H d_H d_V lam p q =
      spatialCorrelationEntry N_H d_H d_V lam p.val q.val := by rfl

lemma spatialCorrelationMatrix_diag (N N_H : ℕ) (d_H d_V lam : ℝ) (p : Fin N) :
    spatialCorrelationMatrix N N_H d_H d_V lam p p = 1 := by simp

/-- The spatial correlation matrix $\mathbf{R}$ is symmetric: $\mathbf{R}^T = \mathbf{R}$. -/
@[simp]
lemma spatialCorrelationMatrix_transpose (N N_H : ℕ) (d_H d_V lam : ℝ) :
    (spatialCorrelationMatrix N N_H d_H d_V lam)ᵀ =
      spatialCorrelationMatrix N N_H d_H d_V lam := by
  ext p q; simp [spatialCorrelationEntry_comm]

/-- The trace of the $N \times N$ spatial correlation matrix $\mathbf{R}$ equals $N$. -/
@[simp]
lemma trace_spatialCorrelationMatrix (N N_H : ℕ) (d_H d_V lam : ℝ) :
    Matrix.trace (spatialCorrelationMatrix N N_H d_H d_V lam) = (N : ℝ) := by
  simp [Matrix.trace]

private noncomputable def upaPos3D (N_H : ℕ) (d_H d_V : ℝ) (p : ℕ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![((upaHorizIdx N_H p : ℝ) * d_H), ((upaVertIdx N_H p : ℝ) * d_V), 0]

private lemma norm_upaPos3D_sub (N_H : ℕ) (d_H d_V : ℝ) (p q : ℕ) :
    ‖upaPos3D N_H d_H d_V p - upaPos3D N_H d_H d_V q‖ =
      Real.sqrt (((upaHorizIdx N_H p : ℝ) - (upaHorizIdx N_H q : ℝ)) ^ 2 * d_H ^ 2 +
        ((upaVertIdx N_H p : ℝ) - (upaVertIdx N_H q : ℝ)) ^ 2 * d_V ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  congr 1
  simp only [upaPos3D, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.norm_eq_abs, sq_abs]
  ring

private lemma spatialCorrelationEntry_eq_sphere_integral (N_H : ℕ) (d_H d_V : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (p q : ℕ) :
    (spatialCorrelationEntry N_H d_H d_V lam p q : ℂ) =
      (((4 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          Complex.exp (Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) *
            (inner ℝ (u : EuclideanSpace ℝ (Fin 3))
              (upaPos3D N_H d_H d_V p - upaPos3D N_H d_H d_V q) : ℂ))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  set k₀ : ℝ := 2 * Real.pi / lam
  have hk₀_pos : 0 < k₀ := by positivity
  have hk₀_ne : (k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₀_pos.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkern_sinc := MeasureTheory.slepianSphereSurfaceKernel_eq_sinc k₀
    (upaPos3D N_H d_H d_V p) (upaPos3D N_H d_H d_V q)
  have hkern_def := MeasureTheory.slepianSphereSurfaceKernel_def k₀
    (upaPos3D N_H d_H d_V p) (upaPos3D N_H d_H d_V q)
  have heq := hkern_sinc.symm.trans hkern_def
  rw [integral_const_mul] at heq
  have harg : k₀ * ‖upaPos3D N_H d_H d_V p - upaPos3D N_H d_H d_V q‖ =
      2 * Real.pi * Real.sqrt
        (((upaHorizIdx N_H p : ℝ) - (upaHorizIdx N_H q : ℝ)) ^ 2 * d_H ^ 2 +
          ((upaVertIdx N_H p : ℝ) - (upaVertIdx N_H q : ℝ)) ^ 2 * d_V ^ 2) / lam := by
    rw [norm_upaPos3D_sub]; simp only [k₀]; ring
  rw [spatialCorrelationEntry_def, ← harg]
  have hmul : ((2 * Real.pi ^ 2 / k₀ ^ 2 : ℝ) : ℂ) *
      ((k₀ ^ 2 / (2 * Real.pi ^ 2) * Real.sinc (k₀ * ‖upaPos3D N_H d_H d_V p -
        upaPos3D N_H d_H d_V q‖) : ℝ) : ℂ) =
      (Real.sinc (k₀ * ‖upaPos3D N_H d_H d_V p - upaPos3D N_H d_H d_V q‖) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    have h1 : k₀ ≠ 0 := hk₀_pos.ne'
    have h2 : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [← hmul, heq, zpow_neg, zpow_ofNat]
  push_cast
  field_simp [hk₀_ne, hpi_ne]
  ring

/-- The complexified spatial correlation matrix $\mathbf{R} \in \mathbb{C}^{N \times N}$ is
Hermitian positive semidefinite for every wavelength $\lambda > 0$. -/
theorem posSemidef_spatialCorrelationMatrix_complex (N N_H : ℕ) (d_H d_V : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ((spatialCorrelationMatrix N N_H d_H d_V lam).map Complex.ofReal).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext p q
    simp [Matrix.conjTranspose_apply, spatialCorrelationEntry_comm]
  · intro c
    set E3 := EuclideanSpace ℝ (Fin 3)
    set μ : Measure (Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
    set k₀ : ℝ := 2 * Real.pi / lam
    have hint : ∀ p q : Fin N,
        Integrable (fun u : Metric.sphere (0 : E3) 1 ↦
          star (c p) * c q * Complex.exp (Complex.I * (k₀ : ℂ) *
            (inner ℝ (u : E3) (upaPos3D N_H d_H d_V p - upaPos3D N_H d_H d_V q) : ℂ))) μ :=
      fun p q ↦ (by fun_prop : Continuous _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hquad :
        star c ⬝ᵥ (((spatialCorrelationMatrix N N_H d_H d_V lam).map Complex.ofReal) *ᵥ c) =
          (((4 * Real.pi)⁻¹ *
            ∫ u : Metric.sphere (0 : E3) 1,
              ‖∑ p : Fin N, c p * Complex.exp (-Complex.I * (k₀ : ℂ) *
                (inner ℝ (u : E3) (upaPos3D N_H d_H d_V p) : ℂ))‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, spatialCorrelationMatrix_apply,
        Pi.star_apply, Finset.mul_sum]
      have hterm : ∀ p q : Fin N,
          star (c p) * ((spatialCorrelationEntry N_H d_H d_V lam p.val q.val : ℂ) * c q) =
            (((4 * Real.pi)⁻¹ : ℝ) : ℂ) *
              ∫ u : Metric.sphere (0 : E3) 1,
                star (c p) * c q * Complex.exp (Complex.I * (k₀ : ℂ) *
                  (inner ℝ (u : E3) (upaPos3D N_H d_H d_V p - upaPos3D N_H d_H d_V q) : ℂ)) ∂μ := by
        intro p q
        rw [spatialCorrelationEntry_eq_sphere_integral N_H d_H d_V hlam p.val q.val]
        have hpull :
            star (c p) * ((((4 * Real.pi)⁻¹ : ℝ) : ℂ) *
              (∫ u : Metric.sphere (0 : E3) 1,
                Complex.exp (Complex.I * (k₀ : ℂ) *
                  (inner ℝ (u : E3) (upaPos3D N_H d_H d_V p - upaPos3D N_H d_H d_V q) : ℂ)) ∂μ) *
              c q) =
            (((4 * Real.pi)⁻¹ : ℝ) : ℂ) *
              ((star (c p) * c q) *
                ∫ u : Metric.sphere (0 : E3) 1,
                  Complex.exp (Complex.I * (k₀ : ℂ) *
                    (inner ℝ (u : E3)
                      (upaPos3D N_H d_H d_V p - upaPos3D N_H d_H d_V q) : ℂ)) ∂μ) := by ring
        rw [hpull, ← integral_const_mul]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Complex.ofReal_mul]
      congr 1
      have hsum_int :
          ∑ p : Fin N, ∑ q : Fin N,
            ∫ u : Metric.sphere (0 : E3) 1,
              star (c p) * c q * Complex.exp (Complex.I * (k₀ : ℂ) *
                (inner ℝ (u : E3) (upaPos3D N_H d_H d_V p - upaPos3D N_H d_H d_V q) : ℂ)) ∂μ =
          ∫ u : Metric.sphere (0 : E3) 1,
            ∑ p : Fin N, ∑ q : Fin N,
              star (c p) * c q * Complex.exp (Complex.I * (k₀ : ℂ) *
                (inner ℝ (u : E3) (upaPos3D N_H d_H d_V p - upaPos3D N_H d_H d_V q) : ℂ)) ∂μ := by
        have hinner : ∀ p : Fin N,
            ∑ q : Fin N,
              ∫ u : Metric.sphere (0 : E3) 1,
                star (c p) * c q * Complex.exp (Complex.I * (k₀ : ℂ) *
                  (inner ℝ (u : E3) (upaPos3D N_H d_H d_V p - upaPos3D N_H d_H d_V q) : ℂ)) ∂μ =
            ∫ u : Metric.sphere (0 : E3) 1,
              ∑ q : Fin N,
                star (c p) * c q * Complex.exp (Complex.I * (k₀ : ℂ) *
                  (inner ℝ (u : E3) (upaPos3D N_H d_H d_V p - upaPos3D N_H d_H d_V q) : ℂ)) ∂μ :=
          fun p ↦ (integral_finsetSum _ (fun q _ ↦ hint p q)).symm
        simp_rw [hinner]
        exact (integral_finsetSum _ (fun p _ ↦
          (by fun_prop : Continuous _).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))).symm
      rw [hsum_int]
      refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ))
      congr 1; funext u
      have hpoint :
          ∑ p : Fin N, ∑ q : Fin N,
            star (c p) * c q * Complex.exp (Complex.I * (k₀ : ℂ) *
              (inner ℝ (u : E3) (upaPos3D N_H d_H d_V p - upaPos3D N_H d_H d_V q) : ℂ)) =
          star (∑ p : Fin N, c p * Complex.exp (-Complex.I * (k₀ : ℂ) *
              (inner ℝ (u : E3) (upaPos3D N_H d_H d_V p) : ℂ))) *
            (∑ q : Fin N, c q * Complex.exp (-Complex.I * (k₀ : ℂ) *
              (inner ℝ (u : E3) (upaPos3D N_H d_H d_V q) : ℂ))) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [inner_sub_right, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
          ← Complex.exp_neg, star_mul, Complex.star_def, ← Complex.exp_conj]
        simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal,
          ← Complex.star_def, neg_mul]
        ring
      rw [hpoint, Complex.star_def, Complex.conj_mul']
      simp
    rw [hquad]
    exact Complex.zero_le_real.mpr
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- The real spatial correlation matrix $\mathbf{R} \in \mathbb{R}^{N \times N}$ is symmetric
positive semidefinite for every wavelength $\lambda > 0$. -/
theorem posSemidef_spatialCorrelationMatrix (N N_H : ℕ) (d_H d_V : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (spatialCorrelationMatrix N N_H d_H d_V lam).PosSemidef := by
  have hC := posSemidef_spatialCorrelationMatrix_complex N N_H d_H d_V hlam
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hC ⊢
  refine ⟨?_, ?_⟩
  · ext p q; simp [Matrix.conjTranspose_apply, spatialCorrelationEntry_comm]
  · intro x
    have hnonneg := hC.2 (fun p ↦ (x p : ℂ))
    have hcast :
        ((star x ⬝ᵥ (spatialCorrelationMatrix N N_H d_H d_V lam *ᵥ x) : ℝ) : ℂ) =
          star (fun p ↦ (x p : ℂ)) ⬝ᵥ
            (((spatialCorrelationMatrix N N_H d_H d_V lam).map Complex.ofReal) *ᵥ
              (fun p ↦ (x p : ℂ))) := by
      simp [dotProduct, Matrix.mulVec]
    exact Complex.zero_le_real.mp (hcast ▸ hnonneg)

/-! ### 2. LoS Steering Vectors under the UPA Model -/

/-- Phase argument
$(2\pi/\lambda)(h(n)\,d_H \sin(\mathrm{az})\cos(\mathrm{el}) + v(n)\,d_V \sin(\mathrm{el}))$
of the $n$-th element of a UPA LoS steering vector. -/
noncomputable def upaSteeringPhase (N_H : ℕ) (d_H d_V lam : ℝ) (az el : ℝ) (n : ℕ) : ℝ :=
  (2 * Real.pi / lam) * ((upaHorizIdx N_H n : ℝ) * d_H * Real.sin az * Real.cos el +
    (upaVertIdx N_H n : ℝ) * d_V * Real.sin el)

lemma upaSteeringPhase_def (N_H : ℕ) (d_H d_V lam : ℝ) (az el : ℝ) (n : ℕ) :
    upaSteeringPhase N_H d_H d_V lam az el n =
      (2 * Real.pi / lam) * ((upaHorizIdx N_H n : ℝ) * d_H * Real.sin az * Real.cos el +
        (upaVertIdx N_H n : ℝ) * d_V * Real.sin el) := by rfl

@[simp]
lemma upaSteeringPhase_zero (N_H : ℕ) (d_H d_V lam az el : ℝ) :
    upaSteeringPhase N_H d_H d_V lam az el 0 = 0 := by
  simp [upaSteeringPhase_def]

/-- The UPA steering phase of the last element $n = N_H N_V - 1$. -/
lemma upaSteeringPhase_last {N_H N_V : ℕ} (hH : 0 < N_H) (hV : 0 < N_V)
    (d_H d_V lam az el : ℝ) :
    upaSteeringPhase N_H d_H d_V lam az el (N_H * N_V - 1) =
      (2 * Real.pi / lam) * (((N_H - 1 : ℕ) : ℝ) * d_H * Real.sin az * Real.cos el +
        ((N_V - 1 : ℕ) : ℝ) * d_V * Real.sin el) := by
  rw [upaSteeringPhase_def, upaHorizIdx_last hH hV, upaVertIdx_last hH hV]

/-- Uniform planar array LoS steering vector $\bar{\mathbf{g}} \in \mathbb{C}^N$ with $n$-th entry
$\exp(j\,\mathrm{upaSteeringPhase}(n))$. -/
noncomputable def upaSteeringVec (N N_H : ℕ) (d_H d_V lam : ℝ) (az el : ℝ) : Fin N → ℂ :=
  fun n ↦ Complex.exp (Complex.I * (upaSteeringPhase N_H d_H d_V lam az el n.val : ℂ))

lemma upaSteeringVec_apply (N N_H : ℕ) (d_H d_V lam : ℝ) (az el : ℝ) (n : Fin N) :
    upaSteeringVec N N_H d_H d_V lam az el n =
      Complex.exp (Complex.I * (upaSteeringPhase N_H d_H d_V lam az el n.val : ℂ)) := by rfl

@[simp]
lemma upaSteeringVec_zero {N : ℕ} [NeZero N] (N_H : ℕ) (d_H d_V lam az el : ℝ) :
    upaSteeringVec N N_H d_H d_V lam az el 0 = 1 := by
  simp [upaSteeringVec_apply]

@[simp]
lemma norm_upaSteeringVec_apply (N N_H : ℕ) (d_H d_V lam az el : ℝ) (n : Fin N) :
    ‖upaSteeringVec N N_H d_H d_V lam az el n‖ = 1 := by
  rw [upaSteeringVec_apply, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma star_mul_upaSteeringVec_apply (N N_H : ℕ) (d_H d_V lam az el : ℝ) (n : Fin N) :
    star (upaSteeringVec N N_H d_H d_V lam az el n) *
      upaSteeringVec N N_H d_H d_V lam az el n = 1 := by
  rw [Complex.star_def, Complex.conj_mul', norm_upaSteeringVec_apply, Complex.ofReal_one, one_pow]

lemma upaSteeringVec_mul_star_apply (N N_H : ℕ) (d_H d_V lam az el : ℝ) (n : Fin N) :
    upaSteeringVec N N_H d_H d_V lam az el n *
      star (upaSteeringVec N N_H d_H d_V lam az el n) = 1 := by
  rw [mul_comm, star_mul_upaSteeringVec_apply]

/-- The squared Euclidean norm $\sum_{n=1}^N |[\bar{\mathbf{g}}]_n|^2$ equals $N$. -/
lemma sum_norm_sq_upaSteeringVec (N N_H : ℕ) (d_H d_V lam az el : ℝ) :
    (∑ n : Fin N, ‖upaSteeringVec N N_H d_H d_V lam az el n‖ ^ 2) = (N : ℝ) := by simp

/-- The Hermitian inner product $\bar{\mathbf{g}}^H \bar{\mathbf{g}}$ equals $N$. -/
@[simp]
lemma dotProduct_star_upaSteeringVec (N N_H : ℕ) (d_H d_V lam az el : ℝ) :
    star (upaSteeringVec N N_H d_H d_V lam az el) ⬝ᵥ
      upaSteeringVec N N_H d_H d_V lam az el = (N : ℂ) := by
  simp only [dotProduct, Pi.star_apply, star_mul_upaSteeringVec_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- LoS steering vector $\bar{\mathbf{g}}_{A,i} \in \mathbb{C}^N$ for the $\mathrm{U}_{A,i} \to
\mathrm{RIS}$ link. -/
noncomputable def losVecA {K : ℕ} (N N_H : ℕ) (d_H d_V lam : ℝ)
    (φ_a φ_e : Fin K → ℝ) (i : Fin K) : Fin N → ℂ :=
  upaSteeringVec N N_H d_H d_V lam (φ_a i) (φ_e i)

/-- LoS steering vector $\bar{\mathbf{g}}_{B,i} \in \mathbb{C}^N$ for the $\mathrm{RIS} \to
\mathrm{U}_{B,i}$ link. -/
noncomputable def losVecB {K : ℕ} (N N_H : ℕ) (d_H d_V lam : ℝ)
    (ζ_a ζ_e : Fin K → ℝ) (i : Fin K) : Fin N → ℂ :=
  upaSteeringVec N N_H d_H d_V lam (ζ_a i) (ζ_e i)

lemma losVecA_def {K : ℕ} (N N_H : ℕ) (d_H d_V lam : ℝ) (φ_a φ_e : Fin K → ℝ) (i : Fin K) :
    losVecA N N_H d_H d_V lam φ_a φ_e i =
      upaSteeringVec N N_H d_H d_V lam (φ_a i) (φ_e i) := by rfl

lemma losVecB_def {K : ℕ} (N N_H : ℕ) (d_H d_V lam : ℝ) (ζ_a ζ_e : Fin K → ℝ) (i : Fin K) :
    losVecB N N_H d_H d_V lam ζ_a ζ_e i =
      upaSteeringVec N N_H d_H d_V lam (ζ_a i) (ζ_e i) := by rfl

@[simp]
lemma norm_losVecA_apply {K : ℕ} (N N_H : ℕ) (d_H d_V lam : ℝ)
    (φ_a φ_e : Fin K → ℝ) (i : Fin K) (n : Fin N) :
    ‖losVecA N N_H d_H d_V lam φ_a φ_e i n‖ = 1 := by
  rw [losVecA_def]; exact norm_upaSteeringVec_apply N N_H d_H d_V lam (φ_a i) (φ_e i) n

@[simp]
lemma norm_losVecB_apply {K : ℕ} (N N_H : ℕ) (d_H d_V lam : ℝ)
    (ζ_a ζ_e : Fin K → ℝ) (i : Fin K) (n : Fin N) :
    ‖losVecB N N_H d_H d_V lam ζ_a ζ_e i n‖ = 1 := by
  rw [losVecB_def]; exact norm_upaSteeringVec_apply N N_H d_H d_V lam (ζ_a i) (ζ_e i) n

lemma sum_norm_sq_losVecA {K : ℕ} (N N_H : ℕ) (d_H d_V lam : ℝ)
    (φ_a φ_e : Fin K → ℝ) (i : Fin K) :
    (∑ n : Fin N, ‖losVecA N N_H d_H d_V lam φ_a φ_e i n‖ ^ 2) = (N : ℝ) := by simp

lemma sum_norm_sq_losVecB {K : ℕ} (N N_H : ℕ) (d_H d_V lam : ℝ)
    (ζ_a ζ_e : Fin K → ℝ) (i : Fin K) :
    (∑ n : Fin N, ‖losVecB N N_H d_H d_V lam ζ_a ζ_e i n‖ ^ 2) = (N : ℝ) := by simp

/-! ### 3. Active RIS Matrices and Canonical Von Mises Phase-Noise Statistics -/

/-- Diagonal phase-shift matrix $\bm{\Theta} = \mathrm{diag}(e^{j\theta_1}, \dots,
e^{j\theta_N})$ of the RIS. -/
noncomputable def phaseShiftMatrix {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * (θ n : ℂ)))

/-- Diagonal phase-noise matrix $\bm{\Phi} = \mathrm{diag}(e^{j\tilde{\theta}_1}, \dots,
e^{j\tilde{\theta}_N})$ of the RIS. -/
noncomputable def phaseNoiseMatrix {N : ℕ} (θ_tilde : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * (θ_tilde n : ℂ)))

/-- Diagonal amplification factor matrix $\bm{\Lambda} = \mathrm{diag}(\eta_1, \dots, \eta_N)$
of the active RIS. -/
noncomputable def ampFactorMatrix {N : ℕ} (η_vec : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ (η_vec n : ℂ))

/-- Uniform diagonal amplification factor matrix $\bm{\Lambda} = \eta \mathbf{I}_N$. -/
noncomputable def uniformAmpMatrix (N : ℕ) (η : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun _ ↦ (η : ℂ))

/-- Composite active RIS reflection operator $\bm{\Lambda\Theta\Phi}$ under uniform amplification
factor $\eta$. -/
noncomputable def risOperator {N : ℕ} (η : ℝ) (θ θ_tilde : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  uniformAmpMatrix N η * phaseShiftMatrix θ * phaseNoiseMatrix θ_tilde

lemma phaseShiftMatrix_def {N : ℕ} (θ : Fin N → ℝ) :
    phaseShiftMatrix θ = Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * (θ n : ℂ))) := by rfl

lemma phaseNoiseMatrix_def {N : ℕ} (θ_tilde : Fin N → ℝ) :
    phaseNoiseMatrix θ_tilde =
      Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * (θ_tilde n : ℂ))) := by rfl

lemma ampFactorMatrix_def {N : ℕ} (η_vec : Fin N → ℝ) :
    ampFactorMatrix η_vec = Matrix.diagonal (fun n ↦ (η_vec n : ℂ)) := by rfl

lemma uniformAmpMatrix_def (N : ℕ) (η : ℝ) :
    uniformAmpMatrix N η = Matrix.diagonal (fun _ ↦ (η : ℂ)) := by rfl

lemma risOperator_def {N : ℕ} (η : ℝ) (θ θ_tilde : Fin N → ℝ) :
    risOperator η θ θ_tilde =
      uniformAmpMatrix N η * phaseShiftMatrix θ * phaseNoiseMatrix θ_tilde := by rfl

/-- The composite active RIS operator equals
$\mathrm{diag}(\eta e^{j(\theta_n + \tilde{\theta}_n)})$. -/
lemma risOperator_eq_diagonal {N : ℕ} (η : ℝ) (θ θ_tilde : Fin N → ℝ) :
    risOperator η θ θ_tilde =
      Matrix.diagonal (fun n ↦ (η : ℂ) *
        Complex.exp (Complex.I * ((θ n + θ_tilde n : ℝ) : ℂ))) := by
  rw [risOperator_def, uniformAmpMatrix_def, phaseShiftMatrix_def, phaseNoiseMatrix_def,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext n
  rw [mul_assoc, ← Complex.exp_add, ← mul_add, Complex.ofReal_add]

@[simp]
lemma risOperator_apply_self {N : ℕ} (η : ℝ) (θ θ_tilde : Fin N → ℝ) (n : Fin N) :
    risOperator η θ θ_tilde n n =
      (η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde n : ℝ) : ℂ)) := by
  rw [risOperator_eq_diagonal, Matrix.diagonal_apply_eq]

/-- Action of the transposed composite active RIS operator $(\bm{\Lambda\Theta\Phi})^T$ on a
vector $\mathbf{v} \in \mathbb{C}^N$, matching $\mathbf{g}_{B,j}^T \bm{\Lambda\Theta\Phi}$ in
Eqs. (8)–(9). -/
lemma risOperator_transpose_mulVec_apply {N : ℕ} (η : ℝ) (θ θ_tilde : Fin N → ℝ)
    (v : Fin N → ℂ) (n : Fin N) :
    ((risOperator η θ θ_tilde)ᵀ *ᵥ v) n =
      v n * ((η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde n : ℝ) : ℂ))) := by
  rw [risOperator_eq_diagonal, Matrix.diagonal_transpose, Matrix.mulVec_diagonal, mul_comm]

private lemma star_mul_risDiagEntry (η φ : ℝ) :
    star ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
      ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) = (η : ℂ) ^ 2 := by
  have hnorm : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
  have hexp :
      star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hnorm, Complex.ofReal_one, one_pow]
  calc star ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
      = (η : ℂ) * (η : ℂ) *
          (star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) := by
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; ring
    _ = (η : ℂ) ^ 2 := by rw [hexp, mul_one, sq]

/-- Hermitian product identity $(\bm{\Lambda\Theta\Phi})^H (\bm{\Lambda\Theta\Phi}) =
\eta^2 \mathbf{I}_N$. -/
@[simp]
lemma risOperator_conjTranspose_mul_self {N : ℕ} (η : ℝ) (θ θ_tilde : Fin N → ℝ) :
    (risOperator η θ θ_tilde)ᴴ * risOperator η θ θ_tilde =
      ((η : ℂ) ^ 2) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [risOperator_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    exact star_mul_risDiagEntry η (θ i + θ_tilde i)
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Companion Hermitian product identity $(\bm{\Lambda\Theta\Phi})(\bm{\Lambda\Theta\Phi})^H =
\eta^2 \mathbf{I}_N$. -/
@[simp]
lemma risOperator_mul_conjTranspose_self {N : ℕ} (η : ℝ) (θ θ_tilde : Fin N → ℝ) :
    risOperator η θ θ_tilde * (risOperator η θ θ_tilde)ᴴ =
      ((η : ℂ) ^ 2) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [risOperator_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    rw [mul_comm, star_mul_risDiagEntry]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Von Mises circular-normal characteristic ratio
$\kappa = I_1(\kappa_{\tilde{\theta}}) / I_0(\kappa_{\tilde{\theta}})$ expressed via the
canonical modified Bessel function `Real.besselI`. -/
noncomputable def vonMisesKappa (κ_theta : ℝ) : ℝ :=
  Real.besselI 1 κ_theta / Real.besselI 0 κ_theta

lemma vonMisesKappa_def (κ_theta : ℝ) :
    vonMisesKappa κ_theta = Real.besselI 1 κ_theta / Real.besselI 0 κ_theta := by rfl

@[simp]
lemma vonMisesKappa_zero : vonMisesKappa 0 = 0 := by
  simp [vonMisesKappa_def, Real.besselI_zero]

/-- For every nonnegative concentration parameter $\kappa_{\tilde{\theta}} \ge 0$, the von Mises
characteristic ratio satisfies $\kappa \ge 0$. -/
lemma vonMisesKappa_nonneg {κ_theta : ℝ} (hκ : 0 ≤ κ_theta) : 0 ≤ vonMisesKappa κ_theta := by
  rcases hκ.eq_or_lt with rfl | hpos
  · simp
  · rw [vonMisesKappa_def]
    exact div_nonneg (Real.besselI_pos (by norm_num) hpos).le
      (Real.besselI_zero_left_pos κ_theta).le

/-- The von Mises characteristic ratio satisfies $|\kappa| \le 1$ for all
$\kappa_{\tilde{\theta}} \in \mathbb{R}$. -/
lemma abs_vonMisesKappa_le_one (κ_theta : ℝ) : |vonMisesKappa κ_theta| ≤ 1 := by
  have h0_pos : 0 < Real.besselI 0 κ_theta := Real.besselI_zero_left_pos κ_theta
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hI1 := Real.integral_exp_mul_cos_mul_cos κ_theta 1
  have hI0 := Real.integral_exp_mul_cos_mul_cos κ_theta 0
  simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, Real.cos_zero, mul_one] at hI1 hI0
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have habs : |2 * Real.pi * Real.besselI 1 κ_theta| ≤ 2 * Real.pi * Real.besselI 0 κ_theta := by
    rw [← hI1, ← hI0]
    calc |∫ θ in (-Real.pi)..Real.pi, Real.exp (κ_theta * Real.cos θ) * Real.cos θ|
        = ‖∫ θ in (-Real.pi)..Real.pi,
            Real.exp (κ_theta * Real.cos θ) * Real.cos θ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ θ in (-Real.pi)..Real.pi,
            ‖Real.exp (κ_theta * Real.cos θ) * Real.cos θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ θ in (-Real.pi)..Real.pi, Real.exp (κ_theta * Real.cos θ) := by
          apply intervalIntegral.integral_mono_on hle
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          intro θ _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hI1_le : |Real.besselI 1 κ_theta| ≤ Real.besselI 0 κ_theta := by
    rw [abs_mul, abs_of_pos h2pi_pos] at habs
    exact le_of_mul_le_mul_left habs h2pi_pos
  rw [vonMisesKappa_def, abs_div, abs_of_pos h0_pos]
  exact (div_le_one h0_pos).mpr hI1_le

private lemma integral_cexp_int_mul_vonMisesAngleMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hX : HasLaw X (vonMisesAngleMeasure 0 κ_theta) P) (n : ℤ) :
    ∫ ω, Complex.exp ((n : ℂ) * Complex.I * (X ω : ℂ)) ∂P =
      ((Real.besselI n.natAbs κ_theta / Real.besselI 0 κ_theta : ℝ) : ℂ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hf_meas : Measurable (fun t : ℝ ↦ Complex.exp ((n : ℂ) * Complex.I * (t : ℂ))) := by
    fun_prop
  have h1 :
      ∫ ω, Complex.exp ((n : ℂ) * Complex.I * (X ω : ℂ)) ∂P =
        ∫ t, Complex.exp ((n : ℂ) * Complex.I * (t : ℂ)) ∂vonMisesAngleMeasure 0 κ_theta := by
    rw [← hX.map_eq, integral_map hX.aemeasurable hf_meas.aestronglyMeasurable]
  rw [h1, vonMisesAngleMeasure_def]
  have hm : Measurable (fun θ : AddCircle (2 * Real.pi) ↦
      (AddCircle.equivIco (2 * Real.pi) (-Real.pi) θ : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) (-Real.pi)).measurable
  rw [integral_map hm.aemeasurable hf_meas.aestronglyMeasurable]
  have hfourier :
      (fun θ : AddCircle (2 * Real.pi) ↦
        Complex.exp ((n : ℂ) * Complex.I *
          ((AddCircle.equivIco (2 * Real.pi) (-Real.pi) θ : ℝ) : ℂ))) =
      fun θ : AddCircle (2 * Real.pi) ↦ fourier n θ := by
    funext θ
    set t : ℝ := (AddCircle.equivIco (2 * Real.pi) (-Real.pi) θ : ℝ)
    have hcoe : (t : AddCircle (2 * Real.pi)) = θ := by
      simp [t]
    rw [← hcoe, fourier_coe_apply]
    congr 1
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    push_cast
    field_simp [h2pi]
  rw [hfourier, TauCeti.Probability.integral_fourier_vonMisesMeasure 0 hκ n]
  simp

/-- First-harmonic characteristic expectation $\mathbb{E}[e^{j\tilde{\theta}}] = \kappa$ for a
phase-noise angle with canonical von Mises law `vonMisesAngleMeasure 0 κ_theta`. -/
theorem integral_cexp_I_mul_vonMisesAngleMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hX : HasLaw X (vonMisesAngleMeasure 0 κ_theta) P) :
    ∫ ω, Complex.exp (Complex.I * (X ω : ℂ)) ∂P = (vonMisesKappa κ_theta : ℂ) := by
  have h := integral_cexp_int_mul_vonMisesAngleMeasure hκ hX 1
  simpa [vonMisesKappa_def] using h

/-- Conjugate first-harmonic characteristic expectation $\mathbb{E}[e^{-j\tilde{\theta}}] = \kappa$
for a phase-noise angle with canonical von Mises law `vonMisesAngleMeasure 0 κ_theta`. -/
theorem integral_cexp_neg_I_mul_vonMisesAngleMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hX : HasLaw X (vonMisesAngleMeasure 0 κ_theta) P) :
    ∫ ω, Complex.exp (-Complex.I * (X ω : ℂ)) ∂P = (vonMisesKappa κ_theta : ℂ) := by
  have h := integral_cexp_int_mul_vonMisesAngleMeasure hκ hX (-1)
  simpa [vonMisesKappa_def] using h

/-! ### 4. Channels, Power Consumption, Received Signal, SINR, and Ergodic Sum Rate -/

/-- Line-of-sight (LoS) component $\bar{h}_{i,j} = \sigma_{i,j}\sqrt{\gamma_{i,j} / (1 +
\gamma_{i,j})}$ of the direct Rician fading channel. -/
noncomputable def directLos (σ_ij γ_ij : ℝ) : ℝ :=
  σ_ij * Real.sqrt (γ_ij / (1 + γ_ij))

lemma directLos_def (σ_ij γ_ij : ℝ) :
    directLos σ_ij γ_ij = σ_ij * Real.sqrt (γ_ij / (1 + γ_ij)) := by rfl

/-- Total second moment identity $\bar{h}_{i,j}^2 + \sigma_{i,j}^2 / (1 + \gamma_{i,j}) =
\sigma_{i,j}^2$ when $\gamma_{i,j} \ge 0$. -/
lemma directLos_sq_add_nlos_var (σ_ij : ℝ) {γ_ij : ℝ} (hγ : 0 ≤ γ_ij) :
    (directLos σ_ij γ_ij) ^ 2 + σ_ij ^ 2 / (1 + γ_ij) = σ_ij ^ 2 := by
  have h1 : 0 < 1 + γ_ij := by linarith
  have hdiv : 0 ≤ γ_ij / (1 + γ_ij) := div_nonneg hγ h1.le
  rw [directLos_def, mul_pow, Real.sq_sqrt hdiv]
  have h1ne : 1 + γ_ij ≠ 0 := h1.ne'
  field_simp; ring

/-- Spatially correlated Rician fading reflecting channel vector
$\mathbf{g} = \sqrt{\alpha\gamma/(1 + \gamma)}\,\bar{\mathbf{g}} +
\sqrt{\alpha/(1 + \gamma)}\,\tilde{\mathbf{g}}$. -/
noncomputable def reflectingChannelVec {N : ℕ} (α γ : ℝ)
    (g_bar g_tilde : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ ((Real.sqrt (α * γ / (1 + γ)) : ℝ) : ℂ) * g_bar n +
    ((Real.sqrt (α / (1 + γ)) : ℝ) : ℂ) * g_tilde n

@[simp]
lemma reflectingChannelVec_apply {N : ℕ} (α γ : ℝ)
    (g_bar g_tilde : Fin N → ℂ) (n : Fin N) :
    reflectingChannelVec α γ g_bar g_tilde n =
      ((Real.sqrt (α * γ / (1 + γ)) : ℝ) : ℂ) * g_bar n +
        ((Real.sqrt (α / (1 + γ)) : ℝ) : ℂ) * g_tilde n := by rfl

/-- End-to-end composite channel coefficient
$g_{i,j} = \mathbf{g}_{B,j}^T \bm{\Lambda\Theta\Phi}\mathbf{g}_{A,i} + h_{i,j}$. -/
noncomputable def compositeChannel {N : ℕ} (η : ℝ) (θ θ_tilde : Fin N → ℝ)
    (g_B g_A : Fin N → ℂ) (h_ij : ℂ) : ℂ :=
  (∑ n : Fin N, g_B n * ((η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde n : ℝ) : ℂ))) *
    g_A n) + h_ij

lemma compositeChannel_def {N : ℕ} (η : ℝ) (θ θ_tilde : Fin N → ℝ)
    (g_B g_A : Fin N → ℂ) (h_ij : ℂ) :
    compositeChannel η θ θ_tilde g_B g_A h_ij =
      (∑ n : Fin N, g_B n * ((η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde n : ℝ) : ℂ))) *
        g_A n) + h_ij := by rfl

/-- Matrix-vector form $g_{i,j} = \mathbf{g}_{B,j}^T (\bm{\Lambda\Theta\Phi}\mathbf{g}_{A,i}) +
h_{i,j}$ of the end-to-end composite channel coefficient. -/
lemma compositeChannel_eq_dotProduct_mulVec {N : ℕ} (η : ℝ) (θ θ_tilde : Fin N → ℝ)
    (g_B g_A : Fin N → ℂ) (h_ij : ℂ) :
    compositeChannel η θ θ_tilde g_B g_A h_ij =
      g_B ⬝ᵥ (risOperator η θ θ_tilde *ᵥ g_A) + h_ij := by
  rw [compositeChannel_def, risOperator_eq_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal, mul_assoc]

/-- Desired signal term $\sqrt{P_j}\,g_{j,j}\,s_{A,j}$ at the $j$-th D2D receiver. -/
noncomputable def desiredSignal {K : ℕ} (P : Fin K → ℝ) (g : Fin K → Fin K → ℂ)
    (s_A : Fin K → ℂ) (j : Fin K) : ℂ :=
  ((Real.sqrt (P j) : ℝ) : ℂ) * g j j * s_A j

lemma desiredSignal_def {K : ℕ} (P : Fin K → ℝ) (g : Fin K → Fin K → ℂ)
    (s_A : Fin K → ℂ) (j : Fin K) :
    desiredSignal P g s_A j = ((Real.sqrt (P j) : ℝ) : ℂ) * g j j * s_A j := by rfl

/-- Inter-pair interference term $\sum_{i \ne j}^K \sqrt{P_i}\,g_{i,j}\,s_{A,i}$ at receiver $j$.
-/
noncomputable def interPairInterference {K : ℕ} (P : Fin K → ℝ) (g : Fin K → Fin K → ℂ)
    (s_A : Fin K → ℂ) (j : Fin K) : ℂ :=
  ∑ i ∈ Finset.univ.erase j, ((Real.sqrt (P i) : ℝ) : ℂ) * g i j * s_A i

lemma interPairInterference_def {K : ℕ} (P : Fin K → ℝ) (g : Fin K → Fin K → ℂ)
    (s_A : Fin K → ℂ) (j : Fin K) :
    interPairInterference P g s_A j =
      ∑ i ∈ Finset.univ.erase j, ((Real.sqrt (P i) : ℝ) : ℂ) * g i j * s_A i := by rfl

/-- Dynamic amplification noise term $\mathbf{g}_{B,j}^T \bm{\Lambda\Theta\Phi}\mathbf{n}_F$. -/
noncomputable def dynamicNoise {K N : ℕ} (g_B : Fin K → Fin N → ℂ) (η : ℝ)
    (θ θ_tilde : Fin N → ℝ) (n_F : Fin N → ℂ) (j : Fin K) : ℂ :=
  ∑ n : Fin N, g_B j n * ((η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde n : ℝ) : ℂ))) *
    n_F n

lemma dynamicNoise_def {K N : ℕ} (g_B : Fin K → Fin N → ℂ) (η : ℝ)
    (θ θ_tilde : Fin N → ℝ) (n_F : Fin N → ℂ) (j : Fin K) :
    dynamicNoise g_B η θ θ_tilde n_F j =
      ∑ n : Fin N, g_B j n * ((η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde n : ℝ) : ℂ))) *
        n_F n := by rfl

/-- Static additive white Gaussian noise term $n_j$ at the $j$-th D2D receiver. -/
def staticNoise {K : ℕ} (n_static : Fin K → ℂ) (j : Fin K) : ℂ := n_static j

lemma staticNoise_def {K : ℕ} (n_static : Fin K → ℂ) (j : Fin K) :
    staticNoise n_static j = n_static j := by rfl

/-- Total signal $y_j$ received at the $j$-th D2D receiver $\mathrm{U}_{B,j}$. -/
noncomputable def receivedSignal {K N : ℕ} (P : Fin K → ℝ) (g : Fin K → Fin K → ℂ)
    (s_A : Fin K → ℂ) (g_B : Fin K → Fin N → ℂ) (η : ℝ) (θ θ_tilde : Fin N → ℝ)
    (n_F : Fin N → ℂ) (n_static : Fin K → ℂ) (j : Fin K) : ℂ :=
  (∑ i : Fin K, ((Real.sqrt (P i) : ℝ) : ℂ) * g i j * s_A i) +
    dynamicNoise g_B η θ θ_tilde n_F j + staticNoise n_static j

lemma receivedSignal_def {K N : ℕ} (P : Fin K → ℝ) (g : Fin K → Fin K → ℂ)
    (s_A : Fin K → ℂ) (g_B : Fin K → Fin N → ℂ) (η : ℝ) (θ θ_tilde : Fin N → ℝ)
    (n_F : Fin N → ℂ) (n_static : Fin K → ℂ) (j : Fin K) :
    receivedSignal P g s_A g_B η θ θ_tilde n_F n_static j =
      (∑ i : Fin K, ((Real.sqrt (P i) : ℝ) : ℂ) * g i j * s_A i) +
        dynamicNoise g_B η θ θ_tilde n_F j + staticNoise n_static j := by rfl

/-- Decomposition of the received signal $y_j$ into desired signal, inter-pair interference,
dynamic active-RIS noise, and static receiver noise. -/
lemma receivedSignal_eq_decomp {K N : ℕ} (P : Fin K → ℝ) (g : Fin K → Fin K → ℂ)
    (s_A : Fin K → ℂ) (g_B : Fin K → Fin N → ℂ) (η : ℝ) (θ θ_tilde : Fin N → ℝ)
    (n_F : Fin N → ℂ) (n_static : Fin K → ℂ) (j : Fin K) :
    receivedSignal P g s_A g_B η θ θ_tilde n_F n_static j =
      desiredSignal P g s_A j + interPairInterference P g s_A j +
        dynamicNoise g_B η θ θ_tilde n_F j + staticNoise n_static j := by
  rw [receivedSignal_def, desiredSignal_def, interPairInterference_def,
    ← Finset.add_sum_erase Finset.univ
      (fun i : Fin K ↦ ((Real.sqrt (P i) : ℝ) : ℂ) * g i j * s_A i) (Finset.mem_univ j)]

/-- Total power consumption $P_T = \sum_{i=1}^K P_i + \varepsilon^{-1} P_R + N(P_{\mathrm{DC}} +
P_{\mathrm{SW}})$ of the active RIS aided system. -/
noncomputable def activeTotalPower {K : ℕ} (P : Fin K → ℝ) (ε P_R : ℝ)
    (N : ℕ) (P_DC P_SW : ℝ) : ℝ :=
  (∑ i : Fin K, P i) + ε⁻¹ * P_R + (N : ℝ) * (P_DC + P_SW)

/-- Total power consumption $P_T^{\mathrm{pas}} = \sum_{i=1}^K P_i' + N P_{\mathrm{SW}}$ of the
passive RIS aided system. -/
def passiveTotalPower {K : ℕ} (P_pas : Fin K → ℝ) (N : ℕ) (P_SW : ℝ) : ℝ :=
  (∑ i : Fin K, P_pas i) + (N : ℝ) * P_SW

/-- Total power consumption $P_T^{\mathrm{noRIS}} = \sum_{i=1}^K P_i''$ without RIS. -/
def noRisTotalPower {K : ℕ} (P_noRis : Fin K → ℝ) : ℝ := ∑ i : Fin K, P_noRis i

lemma activeTotalPower_def {K : ℕ} (P : Fin K → ℝ) (ε P_R : ℝ) (N : ℕ) (P_DC P_SW : ℝ) :
    activeTotalPower P ε P_R N P_DC P_SW =
      (∑ i : Fin K, P i) + ε⁻¹ * P_R + (N : ℝ) * (P_DC + P_SW) := by rfl

lemma passiveTotalPower_def {K : ℕ} (P_pas : Fin K → ℝ) (N : ℕ) (P_SW : ℝ) :
    passiveTotalPower P_pas N P_SW = (∑ i : Fin K, P_pas i) + (N : ℝ) * P_SW := by rfl

lemma noRisTotalPower_def {K : ℕ} (P_noRis : Fin K → ℝ) :
    noRisTotalPower P_noRis = ∑ i : Fin K, P_noRis i := by rfl

@[simp]
lemma activeTotalPower_zero_ris {K : ℕ} (P : Fin K → ℝ) (ε : ℝ) (N : ℕ) (P_SW : ℝ) :
    activeTotalPower P ε 0 N 0 P_SW = passiveTotalPower P N P_SW := by
  simp [activeTotalPower_def, passiveTotalPower_def]

@[simp]
lemma passiveTotalPower_zero_sw {K : ℕ} (P_pas : Fin K → ℝ) (N : ℕ) :
    passiveTotalPower P_pas N 0 = noRisTotalPower P_pas := by
  simp [passiveTotalPower_def, noRisTotalPower_def]

/-- Total power fairness $P_T^{\mathrm{pas}} = P_T$ (`WCL.tex:183`) expressed in terms of user
transmit power sums. -/
lemma passiveTotalPower_eq_activeTotalPower_iff {K : ℕ} (P P_pas : Fin K → ℝ)
    (ε P_R : ℝ) (N : ℕ) (P_DC P_SW : ℝ) :
    passiveTotalPower P_pas N P_SW = activeTotalPower P ε P_R N P_DC P_SW ↔
      (∑ i : Fin K, P_pas i) = (∑ i : Fin K, P i) + ε⁻¹ * P_R + (N : ℝ) * P_DC := by
  rw [passiveTotalPower_def, activeTotalPower_def, mul_add]
  constructor <;> intro h <;> linarith

/-- Total power fairness $P_T^{\mathrm{noRIS}} = P_T$ (`WCL.tex:183`) expressed in terms of
user transmit power sums. -/
lemma noRisTotalPower_eq_activeTotalPower_iff {K : ℕ} (P P_noRis : Fin K → ℝ)
    (ε P_R : ℝ) (N : ℕ) (P_DC P_SW : ℝ) :
    noRisTotalPower P_noRis = activeTotalPower P ε P_R N P_DC P_SW ↔
      (∑ i : Fin K, P_noRis i) =
        (∑ i : Fin K, P i) + ε⁻¹ * P_R + (N : ℝ) * (P_DC + P_SW) := by
  rw [noRisTotalPower_def, activeTotalPower_def]

/-- Instantaneous signal-to-interference-plus-noise ratio (SINR) $\gamma_j$ at D2D receiver
$\mathrm{U}_{B,j}$. -/
noncomputable def instSINR {K N : ℕ} (P : Fin K → ℝ) (g : Fin K → Fin K → ℂ)
    (g_B : Fin K → Fin N → ℂ) (η : ℝ) (θ θ_tilde : Fin N → ℝ)
    (σ_F : ℝ) (σ_static : Fin K → ℝ) (j : Fin K) : ℝ :=
  (P j * ‖g j j‖ ^ 2) /
    ((∑ i ∈ Finset.univ.erase j, P i * ‖g i j‖ ^ 2) +
      (∑ n : Fin N,
        ‖g_B j n * ((η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde n : ℝ) : ℂ)))‖ ^ 2) *
        σ_F ^ 2 +
      (σ_static j) ^ 2)

lemma instSINR_def {K N : ℕ} (P : Fin K → ℝ) (g : Fin K → Fin K → ℂ)
    (g_B : Fin K → Fin N → ℂ) (η : ℝ) (θ θ_tilde : Fin N → ℝ)
    (σ_F : ℝ) (σ_static : Fin K → ℝ) (j : Fin K) :
    instSINR P g g_B η θ θ_tilde σ_F σ_static j =
      (P j * ‖g j j‖ ^ 2) /
        ((∑ i ∈ Finset.univ.erase j, P i * ‖g i j‖ ^ 2) +
          (∑ n : Fin N,
            ‖g_B j n * ((η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde n : ℝ) : ℂ)))‖ ^ 2) *
            σ_F ^ 2 +
          (σ_static j) ^ 2) := by rfl

/-- The instantaneous SINR $\gamma_j$ is nonnegative whenever all transmit powers are
nonnegative. -/
lemma instSINR_nonneg {K N : ℕ} {P : Fin K → ℝ} (hP : ∀ i, 0 ≤ P i)
    (g : Fin K → Fin K → ℂ) (g_B : Fin K → Fin N → ℂ) (η : ℝ) (θ θ_tilde : Fin N → ℝ)
    (σ_F : ℝ) (σ_static : Fin K → ℝ) (j : Fin K) :
    0 ≤ instSINR P g g_B η θ θ_tilde σ_F σ_static j := by
  rw [instSINR_def]
  apply div_nonneg (mul_nonneg (hP j) (sq_nonneg _))
  refine add_nonneg (add_nonneg ?_ ?_) (sq_nonneg _)
  · exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hP i) (sq_nonneg _))
  · exact mul_nonneg (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)

/-- Expresses the dynamic-noise channel squared norm in `instSINR` directly via the transposed
RIS operator $(\bm{\Lambda\Theta\Phi})^T \mathbf{g}_{B,j}$. -/
lemma instSINR_eq_transpose_mulVec {K N : ℕ} (P : Fin K → ℝ) (g : Fin K → Fin K → ℂ)
    (g_B : Fin K → Fin N → ℂ) (η : ℝ) (θ θ_tilde : Fin N → ℝ)
    (σ_F : ℝ) (σ_static : Fin K → ℝ) (j : Fin K) :
    instSINR P g g_B η θ θ_tilde σ_F σ_static j =
      (P j * ‖g j j‖ ^ 2) /
        ((∑ i ∈ Finset.univ.erase j, P i * ‖g i j‖ ^ 2) +
          (∑ n : Fin N, ‖((risOperator η θ θ_tilde)ᵀ *ᵥ g_B j) n‖ ^ 2) * σ_F ^ 2 +
          (σ_static j) ^ 2) := by
  rw [instSINR_def]
  simp_rw [risOperator_transpose_mulVec_apply]

/-- Ergodic rate $R_j = \mathbb{E}[\log_2(1 + \gamma_j)]$ of the $j$-th D2D pair under `P`. -/
noncomputable def ergodicRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ_j : Ω → ℝ) : ℝ :=
  ∫ ω, Real.logb 2 (1 + γ_j ω) ∂P

/-- Ergodic sum rate $R = \sum_{j=1}^K R_j$ across all $K$ D2D user pairs under `P`. -/
noncomputable def ergodicSumRate {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (γ : Fin K → Ω → ℝ) : ℝ :=
  ∑ j : Fin K, ergodicRate P (γ j)

lemma ergodicRate_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ_j : Ω → ℝ) :
    ergodicRate P γ_j = ∫ ω, Real.logb 2 (1 + γ_j ω) ∂P := by rfl

lemma ergodicSumRate_def {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (γ : Fin K → Ω → ℝ) :
    ergodicSumRate P γ = ∑ j : Fin K, ergodicRate P (γ j) := by rfl

/-! ### 5. Closed-Form Approximation Coefficients and Genetic-Algorithm Chromosome -/

/-- Closed-form uniform amplification factor $\eta = \sqrt{P_R} / \sqrt{N(\sum_{i=1}^K P_i \alpha_i
+ \sigma_F^2)}$. -/
noncomputable def uniformAmpFactor {K : ℕ} (P_R : ℝ) (N : ℕ)
    (P α : Fin K → ℝ) (σ_F : ℝ) : ℝ :=
  Real.sqrt P_R / Real.sqrt ((N : ℝ) * ((∑ i : Fin K, P i * α i) + σ_F ^ 2))

lemma uniformAmpFactor_def {K : ℕ} (P_R : ℝ) (N : ℕ) (P α : Fin K → ℝ) (σ_F : ℝ) :
    uniformAmpFactor P_R N P α σ_F =
      Real.sqrt P_R / Real.sqrt ((N : ℝ) * ((∑ i : Fin K, P i * α i) + σ_F ^ 2)) := by rfl

/-- Cascaded Rician normalization coefficient $\tau_{i,j} = \alpha_i \beta_j /
((1 + \gamma_{A,i})(1 + \gamma_{B,j}))$. -/
noncomputable def tauCoeff (α_i β_j γ_Ai γ_Bj : ℝ) : ℝ :=
  (α_i * β_j) / ((1 + γ_Ai) * (1 + γ_Bj))

lemma tauCoeff_def (α_i β_j γ_Ai γ_Bj : ℝ) :
    tauCoeff α_i β_j γ_Ai γ_Bj = (α_i * β_j) / ((1 + γ_Ai) * (1 + γ_Bj)) := by rfl

/-- Horizontal LoS path-difference term $\bar{s}_{p,q}^{i,j}$. -/
noncomputable def horizDiff (N_H : ℕ) (d_H : ℝ) (φ_a φ_e ζ_a ζ_e : ℝ) (p q : ℕ) : ℝ :=
  ((upaHorizIdx N_H p : ℝ) - (upaHorizIdx N_H q : ℝ)) * d_H *
    (Real.sin φ_a * Real.cos φ_e + Real.sin ζ_a * Real.cos ζ_e)

/-- Vertical LoS path-difference term $\bar{t}_{p,q}^{i,j}$. -/
noncomputable def vertDiff (N_H : ℕ) (d_V : ℝ) (φ_e ζ_e : ℝ) (p q : ℕ) : ℝ :=
  ((upaVertIdx N_H p : ℝ) - (upaVertIdx N_H q : ℝ)) * d_V *
    (Real.sin φ_e + Real.sin ζ_e)

lemma horizDiff_def (N_H : ℕ) (d_H : ℝ) (φ_a φ_e ζ_a ζ_e : ℝ) (p q : ℕ) :
    horizDiff N_H d_H φ_a φ_e ζ_a ζ_e p q =
      ((upaHorizIdx N_H p : ℝ) - (upaHorizIdx N_H q : ℝ)) * d_H *
        (Real.sin φ_a * Real.cos φ_e + Real.sin ζ_a * Real.cos ζ_e) := by rfl

lemma vertDiff_def (N_H : ℕ) (d_V : ℝ) (φ_e ζ_e : ℝ) (p q : ℕ) :
    vertDiff N_H d_V φ_e ζ_e p q =
      ((upaVertIdx N_H p : ℝ) - (upaVertIdx N_H q : ℝ)) * d_V *
        (Real.sin φ_e + Real.sin ζ_e) := by rfl

@[simp]
lemma horizDiff_self (N_H : ℕ) (d_H : ℝ) (φ_a φ_e ζ_a ζ_e : ℝ) (p : ℕ) :
    horizDiff N_H d_H φ_a φ_e ζ_a ζ_e p p = 0 := by simp [horizDiff_def]

@[simp]
lemma vertDiff_self (N_H : ℕ) (d_V : ℝ) (φ_e ζ_e : ℝ) (p : ℕ) :
    vertDiff N_H d_V φ_e ζ_e p p = 0 := by simp [vertDiff_def]

/-- LoS-LoS cross-correlation sum $\Gamma_{i,j}$. -/
noncomputable def gammaTerm {N : ℕ} (N_H : ℕ) (d_H d_V lam κ : ℝ)
    (θ : Fin N → ℝ) (φ_a φ_e ζ_a ζ_e : ℝ) : ℝ :=
  2 * κ ^ 2 *
    ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
      Real.cos (θ p - θ q + (2 * Real.pi / lam) *
        (horizDiff N_H d_H φ_a φ_e ζ_a ζ_e p.val q.val +
          vertDiff N_H d_V φ_e ζ_e p.val q.val))

lemma gammaTerm_def {N : ℕ} (N_H : ℕ) (d_H d_V lam κ : ℝ)
    (θ : Fin N → ℝ) (φ_a φ_e ζ_a ζ_e : ℝ) :
    gammaTerm N_H d_H d_V lam κ θ φ_a φ_e ζ_a ζ_e =
      2 * κ ^ 2 *
        ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
          Real.cos (θ p - θ q + (2 * Real.pi / lam) *
            (horizDiff N_H d_H φ_a φ_e ζ_a ζ_e p.val q.val +
              vertDiff N_H d_V φ_e ζ_e p.val q.val)) := by rfl

/-- Single-link horizontal path-difference term $s_{p,q}^{x,y}$. -/
noncomputable def singleHorizDiff (N_H : ℕ) (d_H : ℝ) (x y : ℝ) (p q : ℕ) : ℝ :=
  ((upaHorizIdx N_H p : ℝ) - (upaHorizIdx N_H q : ℝ)) * d_H * Real.sin x * Real.cos y

/-- Single-link vertical path-difference term $t_{p,q}^{x,y}$. -/
noncomputable def singleVertDiff (N_H : ℕ) (d_V : ℝ) (y : ℝ) (p q : ℕ) : ℝ :=
  ((upaVertIdx N_H p : ℝ) - (upaVertIdx N_H q : ℝ)) * d_V * Real.sin y

lemma singleHorizDiff_def (N_H : ℕ) (d_H : ℝ) (x y : ℝ) (p q : ℕ) :
    singleHorizDiff N_H d_H x y p q =
      ((upaHorizIdx N_H p : ℝ) - (upaHorizIdx N_H q : ℝ)) * d_H * Real.sin x * Real.cos y := by
  rfl

lemma singleVertDiff_def (N_H : ℕ) (d_V : ℝ) (y : ℝ) (p q : ℕ) :
    singleVertDiff N_H d_V y p q =
      ((upaVertIdx N_H p : ℝ) - (upaVertIdx N_H q : ℝ)) * d_V * Real.sin y := by rfl

/-- Decomposition of the two-hop horizontal path difference into single-link terms. -/
lemma horizDiff_eq_add_singleHorizDiff (N_H : ℕ) (d_H φ_a φ_e ζ_a ζ_e : ℝ) (p q : ℕ) :
    horizDiff N_H d_H φ_a φ_e ζ_a ζ_e p q =
      singleHorizDiff N_H d_H φ_a φ_e p q + singleHorizDiff N_H d_H ζ_a ζ_e p q := by
  rw [horizDiff_def, singleHorizDiff_def, singleHorizDiff_def]; ring

/-- Decomposition of the two-hop vertical path difference into single-link terms. -/
lemma vertDiff_eq_add_singleVertDiff (N_H : ℕ) (d_V φ_e ζ_e : ℝ) (p q : ℕ) :
    vertDiff N_H d_V φ_e ζ_e p q =
      singleVertDiff N_H d_V φ_e p q + singleVertDiff N_H d_V ζ_e p q := by
  rw [vertDiff_def, singleVertDiff_def, singleVertDiff_def]; ring

/-- LoS-NLoS spatial correlation sum $L_{x,y}$. -/
noncomputable def lAngleTerm {N : ℕ} (N_H : ℕ) (d_H d_V lam κ : ℝ)
    (r : Fin N → Fin N → ℝ) (θ : Fin N → ℝ) (x y : ℝ) : ℝ :=
  2 * κ ^ 2 *
    ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
      r p q * Real.cos (θ p - θ q + (2 * Real.pi / lam) *
        (singleHorizDiff N_H d_H x y p.val q.val + singleVertDiff N_H d_V y p.val q.val))

lemma lAngleTerm_def {N : ℕ} (N_H : ℕ) (d_H d_V lam κ : ℝ)
    (r : Fin N → Fin N → ℝ) (θ : Fin N → ℝ) (x y : ℝ) :
    lAngleTerm N_H d_H d_V lam κ r θ x y =
      2 * κ ^ 2 *
        ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
          r p q * Real.cos (θ p - θ q + (2 * Real.pi / lam) *
            (singleHorizDiff N_H d_H x y p.val q.val + singleVertDiff N_H d_V y p.val q.val)) := by
  rfl

/-- NLoS-NLoS spatial correlation sum $L_0$. -/
noncomputable def lZeroTerm {N : ℕ} (κ : ℝ) (r : Fin N → Fin N → ℝ) (θ : Fin N → ℝ) : ℝ :=
  2 * κ ^ 2 *
    ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
      (r p q) ^ 2 * Real.cos (θ p - θ q)

lemma lZeroTerm_def {N : ℕ} (κ : ℝ) (r : Fin N → Fin N → ℝ) (θ : Fin N → ℝ) :
    lZeroTerm κ r θ =
      2 * κ ^ 2 *
        ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
          (r p q) ^ 2 * Real.cos (θ p - θ q) := by rfl

/-- Second-order cascaded reflecting channel power coefficient $\Omega_{i,j}$ in compact form. -/
noncomputable def omegaTerm (N : ℕ) (α_i β_j γ_Ai γ_Bj Γ_ij L_zeta L_phi L_0 : ℝ) : ℝ :=
  α_i * β_j * (N : ℝ) +
    tauCoeff α_i β_j γ_Ai γ_Bj *
      (γ_Ai * γ_Bj * Γ_ij + γ_Bj * L_zeta + γ_Ai * L_phi + L_0)

/-- Expanded form of the second-order cascaded reflecting channel power coefficient $\Omega_{i,j}$.
-/
noncomputable def omegaTermExpanded (N : ℕ) (α_i β_j γ_Ai γ_Bj Γ_ij L_zeta L_phi L_0 : ℝ) : ℝ :=
  tauCoeff α_i β_j γ_Ai γ_Bj *
    (γ_Ai * γ_Bj * ((N : ℝ) + Γ_ij) + γ_Ai * ((N : ℝ) + L_phi) +
      γ_Bj * ((N : ℝ) + L_zeta) + ((N : ℝ) + L_0))

lemma omegaTerm_def (N : ℕ) (α_i β_j γ_Ai γ_Bj Γ_ij L_zeta L_phi L_0 : ℝ) :
    omegaTerm N α_i β_j γ_Ai γ_Bj Γ_ij L_zeta L_phi L_0 =
      α_i * β_j * (N : ℝ) +
        tauCoeff α_i β_j γ_Ai γ_Bj *
          (γ_Ai * γ_Bj * Γ_ij + γ_Bj * L_zeta + γ_Ai * L_phi + L_0) := by rfl

lemma omegaTermExpanded_def (N : ℕ) (α_i β_j γ_Ai γ_Bj Γ_ij L_zeta L_phi L_0 : ℝ) :
    omegaTermExpanded N α_i β_j γ_Ai γ_Bj Γ_ij L_zeta L_phi L_0 =
      tauCoeff α_i β_j γ_Ai γ_Bj *
        (γ_Ai * γ_Bj * ((N : ℝ) + Γ_ij) + γ_Ai * ((N : ℝ) + L_phi) +
          γ_Bj * ((N : ℝ) + L_zeta) + ((N : ℝ) + L_0)) := by rfl

/-- Algebraic equivalence between `omegaTerm` and `omegaTermExpanded` whenever
$1 + \gamma_{A,i} \ne 0$ and $1 + \gamma_{B,j} \ne 0$. -/
lemma omegaTerm_eq_omegaTermExpanded (N : ℕ) (α_i β_j : ℝ) {γ_Ai γ_Bj : ℝ}
    (hAi : 1 + γ_Ai ≠ 0) (hBj : 1 + γ_Bj ≠ 0) (Γ_ij L_zeta L_phi L_0 : ℝ) :
    omegaTerm N α_i β_j γ_Ai γ_Bj Γ_ij L_zeta L_phi L_0 =
      omegaTermExpanded N α_i β_j γ_Ai γ_Bj Γ_ij L_zeta L_phi L_0 := by
  rw [omegaTerm_def, omegaTermExpanded_def, tauCoeff_def]
  field_simp; ring

/-- Cross-term scaling coefficient
$c_{i,j} = \kappa \sigma_{i,j}\sqrt{\tau_{i,j}\gamma_{A,i}\gamma_{B,j}\gamma_{i,j}} /
\sqrt{1 + \gamma_{i,j}}$. -/
noncomputable def crossCoeff (κ σ_ij α_i β_j γ_Ai γ_Bj γ_ij : ℝ) : ℝ :=
  κ * σ_ij * Real.sqrt (tauCoeff α_i β_j γ_Ai γ_Bj * γ_Ai * γ_Bj * γ_ij) /
    Real.sqrt (1 + γ_ij)

lemma crossCoeff_def (κ σ_ij α_i β_j γ_Ai γ_Bj γ_ij : ℝ) :
    crossCoeff κ σ_ij α_i β_j γ_Ai γ_Bj γ_ij =
      κ * σ_ij * Real.sqrt (tauCoeff α_i β_j γ_Ai γ_Bj * γ_Ai * γ_Bj * γ_ij) /
        Real.sqrt (1 + γ_ij) := by rfl

/-- Spatial path-length factor $l_{i,j}^n$ of the $n$-th UPA reflecting element. -/
noncomputable def pathDelay (N_H : ℕ) (d_H d_V : ℝ) (φ_a φ_e ζ_a ζ_e : ℝ) (n : ℕ) : ℝ :=
  (upaHorizIdx N_H n : ℝ) * d_H *
    (Real.sin φ_a * Real.cos φ_e + Real.sin ζ_a * Real.cos ζ_e) +
  (upaVertIdx N_H n : ℝ) * d_V *
    (Real.sin φ_e + Real.sin ζ_e)

lemma pathDelay_def (N_H : ℕ) (d_H d_V : ℝ) (φ_a φ_e ζ_a ζ_e : ℝ) (n : ℕ) :
    pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e n =
      (upaHorizIdx N_H n : ℝ) * d_H *
        (Real.sin φ_a * Real.cos φ_e + Real.sin ζ_a * Real.cos ζ_e) +
      (upaVertIdx N_H n : ℝ) * d_V *
        (Real.sin φ_e + Real.sin ζ_e) := by rfl

@[simp]
lemma pathDelay_zero (N_H : ℕ) (d_H d_V φ_a φ_e ζ_a ζ_e : ℝ) :
    pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e 0 = 0 := by simp [pathDelay_def]

/-- Difference of spatial path-length factors $l_{i,j}^p - l_{i,j}^q = \bar{s}_{p,q}^{i,j} +
\bar{t}_{p,q}^{i,j}$. -/
lemma pathDelay_sub_pathDelay (N_H : ℕ) (d_H d_V φ_a φ_e ζ_a ζ_e : ℝ) (p q : ℕ) :
    pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e p -
      pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e q =
    horizDiff N_H d_H φ_a φ_e ζ_a ζ_e p q + vertDiff N_H d_V φ_e ζ_e p q := by
  rw [pathDelay_def, pathDelay_def, horizDiff_def, vertDiff_def]; ring

/-- The sum of the incident and reflected UPA steering phases at element $n$ equals
$(2\pi / \lambda)\,l_{i,j}^n$. -/
lemma upaSteeringPhase_add_eq_pathDelay (N_H : ℕ) (d_H d_V lam φ_a φ_e ζ_a ζ_e : ℝ) (n : ℕ) :
    upaSteeringPhase N_H d_H d_V lam φ_a φ_e n +
      upaSteeringPhase N_H d_H d_V lam ζ_a ζ_e n =
    (2 * Real.pi / lam) * pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e n := by
  rw [upaSteeringPhase_def, upaSteeringPhase_def, pathDelay_def]; ring

/-- Reflected-direct LoS alignment sum $\Upsilon_{i,j} = \sum_{n=1}^N \cos(\theta_n +
2\pi l_{i,j}^n / \lambda)$. -/
noncomputable def upsilonTerm {N : ℕ} (N_H : ℕ) (d_H d_V lam : ℝ)
    (θ : Fin N → ℝ) (φ_a φ_e ζ_a ζ_e : ℝ) : ℝ :=
  ∑ n : Fin N, Real.cos (θ n + 2 * Real.pi * pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e n.val / lam)

lemma upsilonTerm_def {N : ℕ} (N_H : ℕ) (d_H d_V lam : ℝ)
    (θ : Fin N → ℝ) (φ_a φ_e ζ_a ζ_e : ℝ) :
    upsilonTerm N_H d_H d_V lam θ φ_a φ_e ζ_a ζ_e =
      ∑ n : Fin N,
        Real.cos (θ n + 2 * Real.pi * pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e n.val / lam) := by rfl

/-- Closed-form approximate ergodic rate $\tilde{R}_j$ of the $j$-th D2D receiver in the active
RIS aided system. -/
noncomputable def approxErgodicRate {K : ℕ} (N : ℕ) (P : Fin K → ℝ) (η : ℝ)
    (Ω c Υ σ_dir : Fin K → Fin K → ℝ) (β : Fin K → ℝ) (σ_F : ℝ)
    (σ_static : Fin K → ℝ) (j : Fin K) : ℝ :=
  Real.logb 2 (1 +
    (P j * (η ^ 2 * Ω j j + 2 * η * c j j * Υ j j + (σ_dir j j) ^ 2)) /
      ((∑ i ∈ Finset.univ.erase j,
          P i * (η ^ 2 * Ω i j + 2 * η * c i j * Υ i j + (σ_dir i j) ^ 2)) +
        η ^ 2 * (N : ℝ) * β j * σ_F ^ 2 + (σ_static j) ^ 2))

/-- Closed-form approximate ergodic sum rate $\tilde{R} = \sum_{j=1}^K \tilde{R}_j$. -/
noncomputable def approxErgodicSumRate {K : ℕ} (N : ℕ) (P : Fin K → ℝ) (η : ℝ)
    (Ω c Υ σ_dir : Fin K → Fin K → ℝ) (β : Fin K → ℝ) (σ_F : ℝ)
    (σ_static : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, approxErgodicRate N P η Ω c Υ σ_dir β σ_F σ_static j

/-- Closed-form approximate ergodic rate $\tilde{R}_j^{\mathrm{pas}}$ in the passive RIS case
($\eta = 1$, $\sigma_F^2 = 0$). -/
noncomputable def approxErgodicRatePassive {K : ℕ} (P_pas : Fin K → ℝ)
    (Ω c Υ σ_dir : Fin K → Fin K → ℝ) (σ_static : Fin K → ℝ) (j : Fin K) : ℝ :=
  Real.logb 2 (1 +
    (P_pas j * (Ω j j + 2 * c j j * Υ j j + (σ_dir j j) ^ 2)) /
      ((∑ i ∈ Finset.univ.erase j,
          P_pas i * (Ω i j + 2 * c i j * Υ i j + (σ_dir i j) ^ 2)) +
        (σ_static j) ^ 2))

/-- Closed-form approximate ergodic rate $\tilde{R}_j^{\mathrm{noRIS}}$ without RIS. -/
noncomputable def approxErgodicRateNoRis {K : ℕ} (P_noRis : Fin K → ℝ)
    (σ_dir : Fin K → Fin K → ℝ) (σ_static : Fin K → ℝ) (j : Fin K) : ℝ :=
  Real.logb 2 (1 +
    (P_noRis j * (σ_dir j j) ^ 2) /
      ((∑ i ∈ Finset.univ.erase j, P_noRis i * (σ_dir i j) ^ 2) +
        (σ_static j) ^ 2))

/-- Analytical ergodic rate approximation formula expressed in terms of the second-moment
expectations $\mathbb{E}[|g_{i,j}|^2]$ and
$\mathbb{E}[\|\mathbf{g}_{B,j}^T \bm{\Lambda\Theta\Phi}\|^2]$. -/
noncomputable def analyticalRateApprox {K : ℕ} (P : Fin K → ℝ)
    (E_g_sq : Fin K → Fin K → ℝ) (E_noise_norm_sq : Fin K → ℝ)
    (σ_F : ℝ) (σ_static : Fin K → ℝ) (j : Fin K) : ℝ :=
  Real.logb 2 (1 +
    (P j * E_g_sq j j) /
      ((∑ i ∈ Finset.univ.erase j, P i * E_g_sq i j) +
        E_noise_norm_sq j * σ_F ^ 2 + (σ_static j) ^ 2))

lemma approxErgodicRate_def {K : ℕ} (N : ℕ) (P : Fin K → ℝ) (η : ℝ)
    (Ω c Υ σ_dir : Fin K → Fin K → ℝ) (β : Fin K → ℝ) (σ_F : ℝ)
    (σ_static : Fin K → ℝ) (j : Fin K) :
    approxErgodicRate N P η Ω c Υ σ_dir β σ_F σ_static j =
      Real.logb 2 (1 +
        (P j * (η ^ 2 * Ω j j + 2 * η * c j j * Υ j j + (σ_dir j j) ^ 2)) /
          ((∑ i ∈ Finset.univ.erase j,
              P i * (η ^ 2 * Ω i j + 2 * η * c i j * Υ i j + (σ_dir i j) ^ 2)) +
            η ^ 2 * (N : ℝ) * β j * σ_F ^ 2 + (σ_static j) ^ 2)) := by rfl

lemma approxErgodicSumRate_def {K : ℕ} (N : ℕ) (P : Fin K → ℝ) (η : ℝ)
    (Ω c Υ σ_dir : Fin K → Fin K → ℝ) (β : Fin K → ℝ) (σ_F : ℝ)
    (σ_static : Fin K → ℝ) :
    approxErgodicSumRate N P η Ω c Υ σ_dir β σ_F σ_static =
      ∑ j : Fin K, approxErgodicRate N P η Ω c Υ σ_dir β σ_F σ_static j := by rfl

lemma approxErgodicRatePassive_def {K : ℕ} (P_pas : Fin K → ℝ)
    (Ω c Υ σ_dir : Fin K → Fin K → ℝ) (σ_static : Fin K → ℝ) (j : Fin K) :
    approxErgodicRatePassive P_pas Ω c Υ σ_dir σ_static j =
      Real.logb 2 (1 +
        (P_pas j * (Ω j j + 2 * c j j * Υ j j + (σ_dir j j) ^ 2)) /
          ((∑ i ∈ Finset.univ.erase j,
              P_pas i * (Ω i j + 2 * c i j * Υ i j + (σ_dir i j) ^ 2)) +
            (σ_static j) ^ 2)) := by rfl

lemma approxErgodicRateNoRis_def {K : ℕ} (P_noRis : Fin K → ℝ)
    (σ_dir : Fin K → Fin K → ℝ) (σ_static : Fin K → ℝ) (j : Fin K) :
    approxErgodicRateNoRis P_noRis σ_dir σ_static j =
      Real.logb 2 (1 +
        (P_noRis j * (σ_dir j j) ^ 2) /
          ((∑ i ∈ Finset.univ.erase j, P_noRis i * (σ_dir i j) ^ 2) +
            (σ_static j) ^ 2)) := by rfl

lemma analyticalRateApprox_def {K : ℕ} (P : Fin K → ℝ)
    (E_g_sq : Fin K → Fin K → ℝ) (E_noise_norm_sq : Fin K → ℝ)
    (σ_F : ℝ) (σ_static : Fin K → ℝ) (j : Fin K) :
    analyticalRateApprox P E_g_sq E_noise_norm_sq σ_F σ_static j =
      Real.logb 2 (1 +
        (P j * E_g_sq j j) /
          ((∑ i ∈ Finset.univ.erase j, P i * E_g_sq i j) +
            E_noise_norm_sq j * σ_F ^ 2 + (σ_static j) ^ 2)) := by rfl

/-- A chromosome $\mathbf{e}_s = [\mathbf{p}_s, \bm{\theta}_s]$ in the genetic algorithm,
consisting of a $K$-user transmit power vector $\mathbf{p}_s : \mathrm{Fin}\,K \to \mathbb{R}$ and
an $N$-element RIS phase-shift vector $\bm{\theta}_s : \mathrm{Fin}\,N \to \mathbb{R}$. -/
@[ext]
structure Chromosome (K N : ℕ) where
  /-- User transmit power vector $\mathbf{p}_s = [p_1, \dots, p_K]$. -/
  power : Fin K → ℝ
  /-- RIS phase-shift vector $\bm{\theta}_s = [\theta_1, \dots, \theta_N]$. -/
  phase : Fin N → ℝ

end Papers.arxiv_2208_07840

end
