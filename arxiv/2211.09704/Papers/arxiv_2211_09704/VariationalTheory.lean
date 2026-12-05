module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Regions exhibiting
   stationary values of average cross section", arXiv:2211.09704 (v1),
   https://arxiv.org/abs/2211.09704. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2211_09704.CrossSection
public import Papers.arxiv_2211_09704.SphereCoordinates
import PaperLib.MeasureTheory.Integral.BathtubPrinciple
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Variational Theory and Euler--Lagrange Derivation

Formalization of Section 4.1 of `arXiv:2211.09704v1` (*Regions exhibiting stationary values
of average cross section* by Kyeong Min Kim) on `EuclideanSpace ℝ (Fin n)` and
`C(sphere 0 1, ℝ)`:

* **Section 4.1 (Lagrange multiplier method, Eqs. 4.2--4.6)**: pointwise Lagrangian
  `starLagrangian`, Euler--Lagrange equivalence with `IsStationaryBoundaryPoint`, and
  infinite-dimensional calculus-of-variations derivation on `C(S^{n-1}, \mathbb{R})` via
  `IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt`.
  (Section 4.2 is formalized in `BallMaximality.lean` and Section 5 in `DeformationMethod.lean`.)

## Main declarations

* `Papers.«arxiv-2211.09704».starLagrangian`,
  `Papers.«arxiv-2211.09704».starLagrangian_sphericalUnitVec`,
  `Papers.«arxiv-2211.09704».hasDerivAt_starLagrangian`,
  `Papers.«arxiv-2211.09704».deriv_starLagrangian_eq_mul_stationary`,
  `Papers.«arxiv-2211.09704».deriv_starLagrangian_eq_zero_iff_isStationaryBoundaryPoint`,
  `Papers.«arxiv-2211.09704».isStationaryBoundaryPoint_smul_sphericalUnitVec_iff`,
  `Papers.«arxiv-2211.09704».erratum_eq46_sign_counterexample`,
  `Papers.«arxiv-2211.09704».sphereIntegralCLM`,
  `Papers.«arxiv-2211.09704».hasStrictFDerivAt_starThickness`,
  `Papers.«arxiv-2211.09704».hasDerivAt_starThickness_add_smul`,
  `Papers.«arxiv-2211.09704».isStationaryBoundaryPoint_of_isLocalExtrOn_starThickness`.

## Source correspondence

* `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex`, Section 4.1, Eqs.
  (4.2)--(4.6) (`arXiv:2211.09704v1`).

## Formalization notes

* Eq. (4.6) prints `-r^n(\mu_1 \cos\phi_1 - \mu_2 \sin\phi_1\cos\phi_2 - \cdots)` instead of
  adding coordinates $2, \dots, n$ inside the parentheses (compare Eqs. 4.5 and 5.8); see
  `erratum_eq46_sign_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_09704

open MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

local notation "EFin " n:arg => EuclideanSpace ℝ (Fin n)
local notation "SFin " n:arg => sphere (0 : EuclideanSpace ℝ (Fin n)) 1
local notation "σFin " n:arg => Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ### Section 4.1: Lagrange multiplier method and calculus of variations (Eqs. 4.2--4.6) -/

/-- Pointwise star-shaped variational Lagrangian integrand (Eq. 4.2) in radial direction
$u \in S^{n-1}$ with multipliers $(\lambda', \mu')$ and reference volume $V$. -/
def starLagrangian (m n : ℕ) (V lam' : ℝ) (mu' u : EFin n) (r : ℝ) : ℝ :=
  (EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)) * r ^ m -
    lam' * (r ^ n / (n : ℝ)) - (1 / V) * (r ^ (n + 1) / ((n : ℝ) + 1)) * ⟪mu', u⟫

theorem starLagrangian_def (m n : ℕ) (V lam' : ℝ) (mu' u : EFin n) :
    starLagrangian m n V lam' mu' u = fun r ↦
      (EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)) * r ^ m -
        lam' * (r ^ n / (n : ℝ)) - (1 / V) * (r ^ (n + 1) / ((n : ℝ) + 1)) * ⟪mu', u⟫ := by
  rfl

@[simp]
theorem starLagrangian_apply (m n : ℕ) (V lam' : ℝ) (mu' u : EFin n) (r : ℝ) :
    starLagrangian m n V lam' mu' u r =
      (EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)) * r ^ m -
        lam' * (r ^ n / (n : ℝ)) - (1 / V) * (r ^ (n + 1) / ((n : ℝ) + 1)) * ⟪mu', u⟫ := by
  rfl

/-- Spherical-coordinate expansion of `starLagrangian` matching Eq. (4.2). -/
theorem starLagrangian_sphericalUnitVec (m n : ℕ) (V lam' : ℝ) (mu' : EFin n)
    (φ : Fin (n - 1) → ℝ) (r : ℝ) :
    starLagrangian m n V lam' mu' (sphericalUnitVec n φ) r =
      (EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)) * r ^ m -
        lam' * (r ^ n / (n : ℝ)) -
        ∑ i : Fin n, mu' i * ((1 / V) * (r ^ (n + 1) / ((n : ℝ) + 1)) *
          ((∏ j : Fin (n - 1) with j.1 < i.1, Real.sin (φ j)) *
            if h : i.1 < n - 1 then Real.cos (φ ⟨i.1, h⟩) else 1)) := by
  rw [starLagrangian_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, mul_comm (sphericalUnitVec n φ _), Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sphericalUnitVec_apply]; ring

/-- Radial derivative of `starLagrangian` (Eqs. 4.3--4.5). -/
theorem hasDerivAt_starLagrangian {m n : ℕ} (hn : 1 ≤ n)
    (V lam' : ℝ) (mu' u : EFin n) (r : ℝ) :
    HasDerivAt (starLagrangian m n V lam' mu' u)
      ((m : ℝ) * (EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)) *
        r ^ (m - 1) - lam' * r ^ (n - 1) - (1 / V) * r ^ n * ⟪mu', u⟫) r := by
  have heq : starLagrangian m n V lam' mu' u = fun y ↦
      (EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)) * y ^ m -
        lam' * (y ^ n / (n : ℝ)) - (1 / V) * (y ^ (n + 1) / ((n : ℝ) + 1)) * ⟪mu', u⟫ :=
    starLagrangian_def m n V lam' mu' u
  have h1 := ((hasDerivAt_pow m r).const_mul
    (EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)))
  have h2 := ((hasDerivAt_pow n r).div_const (n : ℝ)).const_mul lam'
  have h3 := (((hasDerivAt_pow (n + 1) r).div_const ((n : ℝ) + 1)).const_mul (1 / V)).mul_const
    ⟪mu', u⟫
  rw [heq]
  convert (h1.sub h2).sub h3 using 1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp

/-- Rescaling identity relating `deriv (starLagrangian ...)` to `IsStationaryBoundaryPoint`. -/
theorem deriv_starLagrangian_eq_mul_stationary {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {V : ℝ} (hV : V ≠ 0) (lam' : ℝ) (mu' : EFin n) (u : SFin n) {r : ℝ} (hr : 0 ≤ r) :
    let c := (m : ℝ) * EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)
    let lam := c⁻¹ * lam'
    let mu := (c * V)⁻¹ • mu'
    deriv (starLagrangian m n V lam' mu' u.1) r =
      c * (‖r • u.1‖ ^ (m - 1) - lam * ‖r • u.1‖ ^ (n - 1) -
        ‖r • u.1‖ ^ (n - 1) * ⟪mu, r • u.1⟫) := by
  intro c lam mu
  rw [(hasDerivAt_starLagrangian hn V lam' mu' u.1 r).deriv]
  have hu : ‖(u : EFin n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hnorm : ‖r • (u : EFin n)‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr, hu, mul_one]
  have hc_pos : 0 < c := div_pos
    (mul_pos (Nat.cast_pos.mpr hm) (EuclideanSpace.unitBallVolume_pos m))
    (TauCeti.roundSphereVolume_pos (n - 1))
  have hc_ne : c ≠ 0 := hc_pos.ne'
  rw [hnorm, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
  have hrn : r ^ (n - 1) * r = r ^ n := by
    rw [mul_comm, ← pow_succ', Nat.sub_add_cancel hn]
  dsimp only [lam, mu]
  calc (m : ℝ) * (EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)) *
        r ^ (m - 1) - lam' * r ^ (n - 1) - 1 / V * r ^ n * ⟪mu', u.1⟫
      = c * r ^ (m - 1) - lam' * r ^ (n - 1) -
          (r ^ (n - 1) * r) * (1 / V) * ⟪mu', u.1⟫ := by
          rw [hrn]; dsimp only [c]; ring
    _ = c * (r ^ (m - 1) - c⁻¹ * lam' * r ^ (n - 1) -
          r ^ (n - 1) * (r * ((c * V)⁻¹ * ⟪mu', u.1⟫))) := by
          field_simp [hc_ne, hV]

/-- Equivalence between vanishing of the pointwise Lagrangian derivative and
`IsStationaryBoundaryPoint` (Eqs. 4.3--4.6) under multiplier rescaling. -/
theorem deriv_starLagrangian_eq_zero_iff_isStationaryBoundaryPoint {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) {V : ℝ} (hV : V ≠ 0) (lam' : ℝ) (mu' : EFin n) (u : SFin n) {r : ℝ}
    (hr : 0 ≤ r) :
    let c := (m : ℝ) * EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)
    deriv (starLagrangian m n V lam' mu' u.1) r = 0 ↔
      IsStationaryBoundaryPoint m n (c⁻¹ * lam') ((c * V)⁻¹ • mu') (r • u.1) := by
  intro c
  have hc_pos : 0 < c := div_pos
    (mul_pos (Nat.cast_pos.mpr hm) (EuclideanSpace.unitBallVolume_pos m))
    (TauCeti.roundSphereVolume_pos (n - 1))
  rw [deriv_starLagrangian_eq_mul_stationary hm hn hV lam' mu' u hr,
    mul_eq_zero, or_iff_right hc_pos.ne', isStationaryBoundaryPoint_iff]

/-- Spherical-coordinate form of `IsStationaryBoundaryPoint` (Eqs. 4.5, 5.8). -/
theorem isStationaryBoundaryPoint_smul_sphericalUnitVec_iff {m n : ℕ} (hn : 1 ≤ n) (lam : ℝ)
    (mu : EFin n) {r : ℝ} (hr : 0 ≤ r) (φ : Fin (n - 1) → ℝ) :
    IsStationaryBoundaryPoint m n lam mu (r • sphericalUnitVec n φ) ↔
      r ^ (m - 1) - lam * r ^ (n - 1) -
        r ^ n * ∑ i : Fin n, mu i * sphericalUnitVec n φ i = 0 := by
  have : NeZero n := ⟨by omega⟩
  have hnorm : ‖r • sphericalUnitVec n φ‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr, norm_sphericalUnitVec, mul_one]
  rw [isStationaryBoundaryPoint_iff, hnorm, inner_smul_right,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  have hdot : (∑ i : Fin n, sphericalUnitVec n φ i * mu i) =
      ∑ i : Fin n, mu i * sphericalUnitVec n φ i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hrn : r ^ (n - 1) * (r * ∑ i : Fin n, mu i * sphericalUnitVec n φ i) =
      r ^ n * ∑ i : Fin n, mu i * sphericalUnitVec n φ i := by
    rw [← mul_assoc, mul_comm (r ^ (n - 1)), ← pow_succ', Nat.sub_add_cancel hn]
  rw [hdot, hrn]

/-- Counterexample witnessing the parenthesized sign error in Eq. (4.6) (`- r^n(\mu_1 \cos\phi_1 -
\mu_2 \sin\phi_1\cos\phi_2 - \cdots)`) in contrast to Eqs. (4.5) and (5.8) (`n = 2, m = 1`,
`x = (0, 1)`, `\lambda = 0`, `\mu = (0, 1)`). -/
theorem erratum_eq46_sign_counterexample :
    let x : EFin 2 := (1 : ℝ) • sphericalUnitVec 2 (fun _ ↦ Real.pi / 2)
    let mu : EFin 2 := WithLp.toLp 2 ![0, 1]
    IsStationaryBoundaryPoint 1 2 0 mu x ∧
      (1 : ℝ) ^ (1 - 1 : ℕ) - 0 * (1 : ℝ) ^ (2 - 1 : ℕ) - (1 : ℝ) ^ 2 *
        (mu 0 * Real.cos (Real.pi / 2) - mu 1 * Real.sin (Real.pi / 2)) ≠ 0 := by
  intro x mu
  refine ⟨?_, ?_⟩
  · rw [isStationaryBoundaryPoint_smul_sphericalUnitVec_iff (by decide) 0 mu zero_le_one]
    simp [Fin.sum_univ_two, mu]
  · simp [mu]

/-- Weighted spherical integral linear functional $g \mapsto \int_{S^{n-1}} w(u) g(u) \,
d\sigma_{n-1}(u)$ on $C(S^{n-1}, \mathbb{R})$. -/
def sphereIntegralCLM {n : ℕ} (w : C(SFin n, ℝ)) : C(SFin n, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ u, w u * g u ∂σFin n
      map_add' := fun g₁ g₂ ↦ by
        simp only [ContinuousMap.coe_add, Pi.add_apply, mul_add]
        exact integral_add ((w * g₁).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
          ((w * g₂).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c g ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        ring }
    (∫ u, |w u| ∂σFin n)
    fun g ↦ by
      have hint : Integrable (fun u : SFin n ↦ |w u|) (σFin n) :=
        (w.continuous.abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc ‖∫ u, w u * g u ∂σFin n‖
          ≤ ∫ u, ‖w u * g u‖ ∂σFin n := norm_integral_le_integral_norm _
        _ ≤ ∫ u, |w u| * ‖g‖ ∂σFin n := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (hint.mul_const ‖g‖) (ae_of_all _ fun u ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm g u) (abs_nonneg _)
        _ = (∫ u, |w u| ∂σFin n) * ‖g‖ := integral_mul_const _ _

@[simp]
theorem sphereIntegralCLM_apply {n : ℕ} (w g : C(SFin n, ℝ)) :
    sphereIntegralCLM w g = ∫ u, w u * g u ∂σFin n := by
  rfl

private lemma hasStrictFDerivAt_sphereMomentIntegral {n : ℕ} (p : ℕ) (w : C(SFin n, ℝ))
    (f₀ : C(SFin n, ℝ)) :
    HasStrictFDerivAt (fun f : C(SFin n, ℝ) ↦ ∫ u, w u * (f u) ^ p ∂σFin n)
      (sphereIntegralCLM ((p : ℝ) • (w * f₀ ^ (p - 1)))) f₀ := by
  have hpow : HasStrictFDerivAt (fun f : C(SFin n, ℝ) ↦ f ^ p)
      ((p • f₀ ^ (p - 1)) • ContinuousLinearMap.id ℝ C(SFin n, ℝ)) f₀ :=
    (hasStrictFDerivAt_id f₀).pow p
  refine ((sphereIntegralCLM w).hasStrictFDerivAt.comp f₀ hpow).congr_fderiv ?_
  ext g
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, sphereIntegralCLM_apply,
    ContinuousMap.coe_smul, ContinuousMap.coe_mul, ContinuousMap.coe_pow]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  change w u * (p • (f₀ u ^ (p - 1)) * g u) = (p : ℝ) * (w u * f₀ u ^ (p - 1)) * g u
  rw [nsmul_eq_mul]; ring

/-- First-variation strict Fréchet derivative of `starThickness m n` on $C(S^{n-1}, \mathbb{R})$
(Section 4.1). -/
theorem hasStrictFDerivAt_starThickness (m n : ℕ) (f₀ : C(SFin n, ℝ)) :
    HasStrictFDerivAt (fun f : C(SFin n, ℝ) ↦ starThickness m n f)
      (((m : ℝ) * (EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1))) •
        sphereIntegralCLM (f₀ ^ (m - 1))) f₀ := by
  have heq : (fun f : C(SFin n, ℝ) ↦ starThickness m n f) = fun f ↦
      (EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)) *
        ∫ u, (1 : C(SFin n, ℝ)) u * (f u) ^ m ∂σFin n := by
    ext f; simp [starThickness_def]
  rw [heq]
  have h := (hasStrictFDerivAt_sphereMomentIntegral m (1 : C(SFin n, ℝ)) f₀).const_mul
    (EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1))
  refine h.congr_fderiv ?_
  ext g
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sphereIntegralCLM_apply,
    ContinuousMap.coe_smul, ContinuousMap.coe_pow]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [one_mul, ContinuousMap.coe_pow]
  ring

/-- Gateaux directional derivative of $t \mapsto \mathrm{starThickness}\;m\;n\;(f + t g)$ at
$t = 0$. -/
theorem hasDerivAt_starThickness_add_smul (m n : ℕ) (f g : C(SFin n, ℝ)) :
    HasDerivAt (fun t : ℝ ↦ starThickness m n ⇑(f + t • g))
      (((m : ℝ) * EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)) *
        ∫ u, f u ^ (m - 1) * g u ∂σFin n) 0 := by
  have heq : (fun t : ℝ ↦ starThickness m n ⇑(f + t • g)) =
      (fun h : C(SFin n, ℝ) ↦ starThickness m n ⇑h) ∘
        fun t : ℝ ↦ f + (t • g : C(SFin n, ℝ)) := by
    ext t; simp [ContinuousMap.coe_add, ContinuousMap.coe_smul]
  rw [heq]
  have hline : HasDerivAt (fun t : ℝ ↦ f + (t • g : C(SFin n, ℝ))) g 0 := by
    let L : ℝ →L[ℝ] C(SFin n, ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g
    have hL : HasDerivAt (fun t : ℝ ↦ f + L t) g 0 := by
      simpa [L] using L.hasDerivAt.const_add f
    convert hL using 1
    ext t u
    simp [L]
  have hf' : HasFDerivAt (fun h : C(SFin n, ℝ) ↦ starThickness m n ⇑h)
      (((m : ℝ) * (EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1))) •
        sphereIntegralCLM (f ^ (m - 1))) (f + ((0 : ℝ) • g : C(SFin n, ℝ))) := by
    convert (hasStrictFDerivAt_starThickness m n f).hasFDerivAt using 2
    ext u; simp
  convert hf'.comp_hasDerivAt 0 hline using 1
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sphereIntegralCLM_apply,
    ContinuousMap.coe_pow, Pi.pow_apply, mul_div_assoc]

private lemma toSphere_ball_pos {n : ℕ} (u₀ : SFin n) {ε : ℝ} (hε : 0 < ε) :
    0 < (σFin n).real (Metric.ball u₀ ε) := by
  have hle := Measure.toSphereBallBound_mul_measureReal_unitBall_le_toSphere_ball
    (volume : Measure (EFin n)) hε u₀
  have h1 : 0 < Measure.toSphereBallBound (Module.finrank ℝ (EFin n)) ε :=
    Measure.toSphereBallBound_pos _ _
  have h2 : 0 < (volume : Measure (EFin n)).real (ball 0 1) :=
    Metric.measureReal_ball_pos volume 0 zero_lt_one
  exact lt_of_lt_of_le (mul_pos (NNReal.coe_pos.mpr h1) h2) hle

private lemma eq_zero_of_integral_mul_eq_zero {n : ℕ} (H : C(SFin n, ℝ))
    (hH : ∀ g : C(SFin n, ℝ), ∫ u, H u * g u ∂σFin n = 0) : ∀ u, H u = 0 := by
  have hsq : ∫ u, H u ^ 2 ∂σFin n = 0 := by
    simpa only [sq] using hH H
  intro u₀
  by_contra hne
  have hpos : 0 < H u₀ ^ 2 := sq_pos_iff.mpr hne
  have hcont : ContinuousAt (fun u ↦ H u ^ 2) u₀ := (H.continuous.pow 2).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hcont (H u₀ ^ 2 / 2) (by linarith)
  have hle_ball : ∀ u ∈ Metric.ball u₀ ε, H u₀ ^ 2 / 2 ≤ H u ^ 2 := fun u hu ↦ by
    have hd := Real.dist_eq (H u ^ 2) (H u₀ ^ 2) ▸ hball hu
    linarith [(abs_lt.mp hd).1]
  have hint : Integrable (fun u : SFin n ↦ H u ^ 2) (σFin n) :=
    (H.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmeas_ne : (σFin n) (Metric.ball u₀ ε) ≠ ⊤ := measure_ne_top _ _
  have h1 : (H u₀ ^ 2 / 2) * (σFin n).real (Metric.ball u₀ ε) ≤
      ∫ u in Metric.ball u₀ ε, H u ^ 2 ∂σFin n :=
    mul_comm ((σFin n).real (Metric.ball u₀ ε)) (H u₀ ^ 2 / 2) ▸
      setIntegral_ge_of_const_le_real measurableSet_ball hmeas_ne hle_ball hint.integrableOn
  have h2 : ∫ u in Metric.ball u₀ ε, H u ^ 2 ∂σFin n ≤ ∫ u, H u ^ 2 ∂σFin n :=
    setIntegral_le_integral hint (ae_of_all _ fun u ↦ sq_nonneg _)
  have h3 := mul_pos (by linarith : 0 < H u₀ ^ 2 / 2) (toSphere_ball_pos u₀ hε)
  linarith

private lemma isOpen_setOf_pos_continuousMap {n : ℕ} [NeZero n] :
    IsOpen {f : C(SFin n, ℝ) | ∀ u, 0 < f u} := by
  rw [isOpen_iff_mem_nhds]
  intro f hf
  obtain ⟨u₀, _, hu₀_min⟩ := isCompact_univ.exists_isMinOn
    (⟨(⟨EuclideanSpace.single 0 1, by simp⟩ : SFin n), mem_univ _⟩) f.continuous.continuousOn
  have hm : 0 < f u₀ := hf u₀
  rw [Metric.mem_nhds_iff]
  refine ⟨f u₀, hm, fun g hg u ↦ ?_⟩
  have hdu : |g u - f u| < f u₀ :=
    Real.dist_eq (g u) (f u) ▸ (ContinuousMap.dist_apply_le_dist u).trans_lt (Metric.mem_ball.mp hg)
  have hmin : f u₀ ≤ f u := hu₀_min (mem_univ u)
  linarith [(abs_lt.mp hdu).1]

private lemma volume_real_starSetOfSphereFun_pos {n : ℕ} (hn : 1 ≤ n) {f : C(SFin n, ℝ)}
    (hf : ∀ u, 0 < f u) : 0 < volume.real (Convex.starSetOfSphereFun f) := by
  have : NeZero n := ⟨by omega⟩
  rw [volume_real_starSetOfSphereFun hn f.continuous (fun u ↦ (hf u).le)]
  have hpos_int : 0 < ∫ u, f u ^ n ∂σFin n := by
    let u₀ : SFin n := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hcont : ContinuousAt (fun u ↦ f u ^ n) u₀ := (f.continuous.pow n).continuousAt
    have hf0 : 0 < f u₀ ^ n := pow_pos (hf u₀) n
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hcont (f u₀ ^ n / 2) (by linarith)
    have hle_ball : ∀ u ∈ Metric.ball u₀ ε, f u₀ ^ n / 2 ≤ f u ^ n := fun u hu ↦ by
      have hd := Real.dist_eq (f u ^ n) (f u₀ ^ n) ▸ hball hu
      linarith [(abs_lt.mp hd).1]
    have hint : Integrable (fun u : SFin n ↦ f u ^ n) (σFin n) :=
      (f.continuous.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : (f u₀ ^ n / 2) * (σFin n).real (Metric.ball u₀ ε) ≤
        ∫ u in Metric.ball u₀ ε, f u ^ n ∂σFin n :=
      mul_comm ((σFin n).real (Metric.ball u₀ ε)) (f u₀ ^ n / 2) ▸
        setIntegral_ge_of_const_le_real measurableSet_ball (measure_ne_top _ _) hle_ball
          hint.integrableOn
    have h2 : ∫ u in Metric.ball u₀ ε, f u ^ n ∂σFin n ≤ ∫ u, f u ^ n ∂σFin n :=
      setIntegral_le_integral hint (ae_of_all _ fun u ↦ pow_nonneg (hf u).le n)
    linarith [mul_pos (by linarith : 0 < f u₀ ^ n / 2) (toSphere_ball_pos u₀ hε)]
  positivity

/-- Euler--Lagrange theorem via calculus of variations on $C(S^{n-1}, \mathbb{R})$: any positive
continuous profile $f_0$ giving a constrained local extremum of `avgCrossSection` under fixed
volume and fixed `Convex.centroid` satisfies `IsStationaryBoundaryPoint` everywhere on
$S^{n-1}$ (Section 4.1, Eqs. 4.2--4.6). -/
theorem isStationaryBoundaryPoint_of_isLocalExtrOn_starThickness {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) (f₀ : C(SFin n, ℝ)) (hf₀ : ∀ u, 0 < f₀ u)
    (hextr : IsLocalExtrOn (fun f : C(SFin n, ℝ) ↦
      avgCrossSection m n hmn (Convex.starSetOfSphereFun f))
      {f : C(SFin n, ℝ) | (∀ u, 0 < f u) ∧
        volume.real (Convex.starSetOfSphereFun f) =
          volume.real (Convex.starSetOfSphereFun f₀) ∧
        Convex.centroid (Convex.starSetOfSphereFun f) =
          Convex.centroid (Convex.starSetOfSphereFun f₀)}
      f₀) :
    ∃ (lam : ℝ) (mu : EFin n), ∀ u : SFin n,
      IsStationaryBoundaryPoint m n lam mu (f₀ u • (u : EFin n)) := by
  have hn : 1 ≤ n := hm.trans hmn
  have : NeZero n := ⟨by omega⟩
  let U : Set C(SFin n, ℝ) := {f | ∀ u, 0 < f u}
  let coordW : Fin n → C(SFin n, ℝ) := fun i ↦
    ⟨fun u : SFin n ↦ (u : EFin n) i,
      (EuclideanSpace.proj i).continuous.comp continuous_subtype_val⟩
  let Vfun : C(SFin n, ℝ) → ℝ := fun f ↦ ∫ u, (1 : C(SFin n, ℝ)) u * f u ^ n ∂σFin n
  let Mfun : Fin n → C(SFin n, ℝ) → ℝ := fun i f ↦ ∫ u, coordW i u * f u ^ (n + 1) ∂σFin n
  let Cfun : Option (Fin n) → C(SFin n, ℝ) → ℝ := Option.elim' Vfun Mfun
  have hsub : {f : C(SFin n, ℝ) | ∀ i, Cfun i f = Cfun i f₀} ∩ U ⊆
      {f : C(SFin n, ℝ) | (∀ u, 0 < f u) ∧
        volume.real (Convex.starSetOfSphereFun f) = volume.real (Convex.starSetOfSphereFun f₀) ∧
        Convex.centroid (Convex.starSetOfSphereFun f) =
          Convex.centroid (Convex.starSetOfSphereFun f₀)} := by
    rintro f ⟨hC, hfU⟩
    have hV_eq : volume.real (Convex.starSetOfSphereFun f) =
        volume.real (Convex.starSetOfSphereFun f₀) := by
      rw [volume_real_starSetOfSphereFun hn f.continuous (fun u ↦ (hfU u).le),
        volume_real_starSetOfSphereFun hn f₀.continuous (fun u ↦ (hf₀ u).le)]
      have h0 := hC none
      simp only [Cfun, Option.elim', Vfun, ContinuousMap.coe_one, Pi.one_apply, one_mul] at h0
      exact congrArg ((1 / (n : ℝ)) * ·) h0
    refine ⟨hfU, hV_eq, ?_⟩
    ext i
    rw [centroid_starSetOfSphereFun hn f.continuous (fun u ↦ (hfU u).le) i,
      centroid_starSetOfSphereFun hn f₀.continuous (fun u ↦ (hf₀ u).le) i, hV_eq]
    congr 1
    have hMi := hC (some i)
    have hMi' : ∫ u, (u : EFin n) i * f u ^ (n + 1) ∂σFin n =
        ∫ u, (u : EFin n) i * f₀ u ^ (n + 1) ∂σFin n := hMi
    have hdiv : ∀ g : C(SFin n, ℝ),
        (∫ u, (g u ^ (n + 1) / ((n : ℝ) + 1)) * (u : EFin n) i ∂σFin n) =
          ((n : ℝ) + 1)⁻¹ * ∫ u, (u : EFin n) i * g u ^ (n + 1) ∂σFin n := fun g ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      ring
    rw [hdiv f, hdiv f₀, hMi']
  have hextr_C : IsLocalExtrOn (fun f : C(SFin n, ℝ) ↦ starThickness m n f)
      {f : C(SFin n, ℝ) | ∀ i, Cfun i f = Cfun i f₀} f₀ := by
    have hU_nhds : U ∈ 𝓝 f₀ := isOpen_setOf_pos_continuousMap.mem_nhds hf₀
    have heq_on : EqOn (fun f : C(SFin n, ℝ) ↦
          avgCrossSection m n hmn (Convex.starSetOfSphereFun f))
        (fun f : C(SFin n, ℝ) ↦ starThickness m n f) U := fun f hfU ↦
      avgCrossSection_starSetOfSphereFun_eq_starThickness hm hmn f.continuous (fun u ↦ (hfU u).le)
    have hmono := hextr.mono hsub
    have hev : (fun f : C(SFin n, ℝ) ↦ starThickness m n f) =ᶠ[
          𝓝[{f : C(SFin n, ℝ) | ∀ i, Cfun i f = Cfun i f₀} ∩ U] f₀]
        (fun f : C(SFin n, ℝ) ↦
          avgCrossSection m n hmn (Convex.starSetOfSphereFun f)) :=
      eventuallyEq_nhdsWithin_of_eqOn (fun _ hx ↦ (heq_on hx.2).symm)
    have hextr_U := hmono.congr hev.symm ⟨fun _ ↦ rfl, hf₀⟩
    have hnhds : 𝓝[{f : C(SFin n, ℝ) | ∀ i, Cfun i f = Cfun i f₀} ∩ U] f₀ =
        𝓝[{f : C(SFin n, ℝ) | ∀ i, Cfun i f = Cfun i f₀}] f₀ :=
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hU_nhds)
    rcases hextr_U with hmin | hmax
    · exact Or.inl (hnhds ▸ hmin)
    · exact Or.inr (hnhds ▸ hmax)
  let f' : Option (Fin n) → StrongDual ℝ C(SFin n, ℝ) := Option.elim'
    (sphereIntegralCLM ((n : ℝ) • ((1 : C(SFin n, ℝ)) * f₀ ^ (n - 1))))
    (fun i ↦ sphereIntegralCLM (((n : ℝ) + 1) • (coordW i * f₀ ^ n)))
  have hf'_deriv : ∀ i, HasStrictFDerivAt (Cfun i) (f' i) f₀ := by
    rintro (_ | i)
    · exact hasStrictFDerivAt_sphereMomentIntegral n 1 f₀
    · simpa [Cfun, Mfun, f', Nat.cast_add, Nat.cast_one] using
        hasStrictFDerivAt_sphereMomentIntegral (n + 1) (coordW i) f₀
  obtain ⟨Λ, Λ₀, hΛ_ne, hsum⟩ := hextr_C.exists_multipliers_of_hasStrictFDerivAt
    hf'_deriv (hasStrictFDerivAt_starThickness m n f₀)
  let c : ℝ := (m : ℝ) * EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)
  let mu' : EFin n := WithLp.toLp 2 fun i ↦ Λ (some i)
  let H : C(SFin n, ℝ) :=
    ⟨fun u ↦ (Λ₀ * c) * f₀ u ^ (m - 1) + (Λ none * (n : ℝ)) * f₀ u ^ (n - 1) +
        ((n : ℝ) + 1) * f₀ u ^ n * ⟪mu', u.1⟫,
      by fun_prop⟩
  have hH_zero : ∀ u, H u = 0 := by
    refine eq_zero_of_integral_mul_eq_zero H fun g ↦ ?_
    have h0 := congrArg (fun φ : StrongDual ℝ C(SFin n, ℝ) ↦ φ g) hsum
    rw [add_apply, sum_apply, Fintype.sum_option] at h0
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, zero_apply, Option.elim', f',
      sphereIntegralCLM_apply, ContinuousMap.coe_smul, ContinuousMap.coe_mul,
      ContinuousMap.coe_pow, one_mul] at h0
    have h0' : Λ none * ∫ u, (n : ℝ) * f₀ u ^ (n - 1) * g u ∂σFin n +
        ∑ i : Fin n, Λ (some i) *
          ∫ u, ((n : ℝ) + 1) * ((u : EFin n) i * f₀ u ^ n) * g u ∂σFin n +
        Λ₀ * (c * ∫ u, f₀ u ^ (m - 1) * g u ∂σFin n) = 0 := by
      dsimp only [coordW] at h0
      simp only [Pi.mul_apply, Pi.pow_apply] at h0
      rw [← mul_div_assoc] at h0
      exact h0
    have hsum_int : (∑ i : Fin n, Λ (some i) *
          ∫ u, ((n : ℝ) + 1) * ((u : EFin n) i * f₀ u ^ n) * g u ∂σFin n) =
        ∫ u, (((n : ℝ) + 1) * f₀ u ^ n * ⟪mu', u.1⟫) * g u ∂σFin n := by
      simp_rw [← integral_const_mul]
      have hfi : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          Integrable (fun u : SFin n ↦
            Λ (some i) * (((n : ℝ) + 1) * ((u : EFin n) i * f₀ u ^ n) * g u)) (σFin n) := by
        intro i _
        have hcont : Continuous (fun u : SFin n ↦
            Λ (some i) * (((n : ℝ) + 1) * ((u : EFin n) i * f₀ u ^ n) * g u)) := by fun_prop
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_finsetSum _ fun i hi ↦ hfi i hi]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      conv_rhs => rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, mu', Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hterm1 : Λ none * ∫ u, (n : ℝ) * f₀ u ^ (n - 1) * g u ∂σFin n =
        ∫ u, (Λ none * (n : ℝ) * f₀ u ^ (n - 1)) * g u ∂σFin n := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); ring
    have hterm2 : Λ₀ * (c * ∫ u, f₀ u ^ (m - 1) * g u ∂σFin n) =
        ∫ u, (Λ₀ * c * f₀ u ^ (m - 1)) * g u ∂σFin n := by
      rw [← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); ring
    rw [hterm1, hsum_int, hterm2] at h0'
    have hi1 : Integrable (fun u : SFin n ↦ (Λ none * (n : ℝ) * f₀ u ^ (n - 1)) * g u)
        (σFin n) :=
      ((continuous_const.mul (f₀.continuous.pow (n - 1))).mul
        g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun u : SFin n ↦ (((n : ℝ) + 1) * f₀ u ^ n * ⟪mu', u.1⟫) * g u)
        (σFin n) :=
      ((((continuous_const.mul (f₀.continuous.pow n)).mul
        (continuous_const.inner continuous_subtype_val)).mul
        g.continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi3 : Integrable (fun u : SFin n ↦ (Λ₀ * c * f₀ u ^ (m - 1)) * g u) (σFin n) :=
      ((continuous_const.mul (f₀.continuous.pow (m - 1))).mul
        g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hadd12 : (∫ u, (Λ none * (n : ℝ) * f₀ u ^ (n - 1)) * g u ∂σFin n) +
          (∫ u, (((n : ℝ) + 1) * f₀ u ^ n * ⟪mu', u.1⟫) * g u ∂σFin n) =
        ∫ u, (Λ none * (n : ℝ) * f₀ u ^ (n - 1) +
          ((n : ℝ) + 1) * f₀ u ^ n * ⟪mu', u.1⟫) * g u ∂σFin n := by
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      ring
    have hi12 : Integrable (fun u : SFin n ↦ (Λ none * (n : ℝ) * f₀ u ^ (n - 1) +
        ((n : ℝ) + 1) * f₀ u ^ n * ⟪mu', u.1⟫) * g u) (σFin n) :=
      (((continuous_const.mul (f₀.continuous.pow (n - 1))).add
        ((continuous_const.mul (f₀.continuous.pow n)).mul
          (continuous_const.inner continuous_subtype_val))).mul
        g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcomb : (∫ u, (Λ none * (n : ℝ) * f₀ u ^ (n - 1)) * g u ∂σFin n) +
          (∫ u, (((n : ℝ) + 1) * f₀ u ^ n * ⟪mu', u.1⟫) * g u ∂σFin n) +
          (∫ u, (Λ₀ * c * f₀ u ^ (m - 1)) * g u ∂σFin n) =
        ∫ u, H u * g u ∂σFin n := by
      rw [hadd12, ← integral_add hi12 hi3]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [H, ContinuousMap.coe_mk]; ring
    exact hcomb.symm.trans h0'
  have hΛ₀_ne : Λ₀ ≠ 0 := by
    intro h0
    have hΛ_nonzero : Λ ≠ 0 := fun hΛ0 ↦ hΛ_ne (Prod.ext hΛ0 h0)
    have hlin : ∀ u : SFin n, Λ none * (n : ℝ) + ((n : ℝ) + 1) * f₀ u * ⟪mu', u.1⟫ = 0 := by
      intro u
      have hu := hH_zero u
      dsimp only [H, ContinuousMap.coe_mk] at hu
      rw [h0, zero_mul, zero_mul, zero_add] at hu
      have hfn : f₀ u ^ (n - 1) ≠ 0 := pow_ne_zero _ (hf₀ u).ne'
      have hu' : (Λ none * (n : ℝ) + ((n : ℝ) + 1) * f₀ u * ⟪mu', u.1⟫) * f₀ u ^ (n - 1) = 0 := by
        calc (Λ none * (n : ℝ) + ((n : ℝ) + 1) * f₀ u * ⟪mu', u.1⟫) * f₀ u ^ (n - 1)
            = Λ none * (n : ℝ) * f₀ u ^ (n - 1) +
                ((n : ℝ) + 1) * (f₀ u ^ (n - 1) * f₀ u) * ⟪mu', u.1⟫ := by ring
          _ = Λ none * (n : ℝ) * f₀ u ^ (n - 1) + ((n : ℝ) + 1) * f₀ u ^ n * ⟪mu', u.1⟫ := by
              rw [← pow_succ, Nat.sub_add_cancel hn]
          _ = 0 := hu
      exact (mul_eq_zero.mp hu').resolve_right hfn
    by_cases hmu' : mu' = 0
    · have hnone : Λ none = 0 := by
        let u₀ : SFin n := ⟨EuclideanSpace.single 0 1, by simp⟩
        have h1 := hlin u₀
        rw [hmu', inner_zero_left, mul_zero, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right (Nat.cast_ne_zero.mpr (by omega))
      apply hΛ_nonzero
      ext i
      rcases i with _ | i
      · exact hnone
      · simpa [mu'] using congrArg (fun v : EFin n ↦ v i) hmu'
    · let u₀ : SFin n := radialDir mu' hmu'
      have hpos_in : 0 < ⟪mu', u₀.1⟫ := by
        dsimp only [u₀]
        rw [coe_radialDir, inner_smul_right, real_inner_self_eq_norm_sq,
          inv_mul_eq_div, sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hmu')]
        exact norm_pos_iff.mpr hmu'
      have h1 := hlin u₀
      have h2 := hlin (-u₀)
      have hp1 : 0 < ((n : ℝ) + 1) * f₀ u₀ * ⟪mu', u₀.1⟫ :=
        mul_pos (mul_pos (by positivity) (hf₀ u₀)) hpos_in
      have hneg : ⟪mu', (-u₀ : SFin n).1⟫ = -⟪mu', u₀.1⟫ := by
        change ⟪mu', -u₀.1⟫ = -⟪mu', u₀.1⟫; exact inner_neg_right _ _
      have hp2 : 0 < ((n : ℝ) + 1) * f₀ (-u₀) * ⟪mu', u₀.1⟫ :=
        mul_pos (mul_pos (by positivity) (hf₀ (-u₀))) hpos_in
      rw [hneg] at h2
      linarith
  have hc_pos : 0 < c := div_pos
    (mul_pos (Nat.cast_pos.mpr hm) (EuclideanSpace.unitBallVolume_pos m))
    (TauCeti.roundSphereVolume_pos (n - 1))
  have hden : Λ₀ * c ≠ 0 := mul_ne_zero hΛ₀_ne hc_pos.ne'
  refine ⟨-(Λ none * (n : ℝ)) / (Λ₀ * c), (-(((n : ℝ) + 1) / (Λ₀ * c))) • mu', fun u ↦ ?_⟩
  have hu := hH_zero u
  dsimp only [H, ContinuousMap.coe_mk] at hu
  have hnorm : ‖f₀ u • (u : EFin n)‖ = f₀ u := by
    rw [norm_smul, Real.norm_of_nonneg (hf₀ u).le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
  rw [isStationaryBoundaryPoint_iff, hnorm, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
  have hrn : f₀ u ^ (n - 1) * (f₀ u * ⟪mu', u.1⟫) = f₀ u ^ n * ⟪mu', u.1⟫ := by
    rw [← mul_assoc, mul_comm (f₀ u ^ (n - 1)), ← pow_succ', Nat.sub_add_cancel hn]
  have hdiv := congrArg (· / (Λ₀ * c)) hu
  rw [zero_div] at hdiv
  calc f₀ u ^ (m - 1) - -(Λ none * (n : ℝ)) / (Λ₀ * c) * f₀ u ^ (n - 1) -
        f₀ u ^ (n - 1) * (f₀ u * (-(((n : ℝ) + 1) / (Λ₀ * c)) * ⟪mu', u.1⟫))
      = (Λ₀ * c * f₀ u ^ (m - 1) + Λ none * (n : ℝ) * f₀ u ^ (n - 1) +
          ((n : ℝ) + 1) * (f₀ u ^ (n - 1) * (f₀ u * ⟪mu', u.1⟫))) / (Λ₀ * c) := by
          field_simp [hden]; ring
    _ = (Λ₀ * c * f₀ u ^ (m - 1) + Λ none * (n : ℝ) * f₀ u ^ (n - 1) +
          ((n : ℝ) + 1) * f₀ u ^ n * ⟪mu', u.1⟫) / (Λ₀ * c) := by
          rw [hrn, ← mul_assoc ((n : ℝ) + 1)]
    _ = 0 := hdiv

end Papers.arxiv_2211_09704

end

end
