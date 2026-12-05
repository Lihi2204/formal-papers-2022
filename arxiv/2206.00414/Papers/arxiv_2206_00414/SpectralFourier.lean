module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PeriodicLadyzhenskaya
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Papers.arxiv_2206_00414.EnergyTimeAverages

import PaperLib.Analysis.Sobolev.TorusChannel
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.Smooth
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Total Kinetic Energy and Multivariate Torus Fourier Analysis

This module formalizes total kinetic energy and componentwise spatial Fourier analysis on the unit
periodic box `V_d = [0, 1]^d` for `arXiv:2206.00414v2` under standard Lean axioms:

1. Total kinetic energy `E_{tot}(u) = \frac{1}{2} H_0(u)` and its time derivative along smooth
   periodic dimensionless ITT solutions.
2. Wavenumber modulus `kMod`, complex wavevectors `waveVecℂ`, componentwise spatial Fourier
   coefficients `scalarMFourierCoeff` and `vecMFourierCoeff` via torus descent, reality conjugate
   symmetry, differentiation symbols (`\partial_j`, `\Delta`, `\nabla`), Parseval identities, and
   Leibniz differentiation in time.

## Main declarations

* `Papers.arxiv_2206_00414.totalKineticEnergy`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.hasDerivAt_totalKineticEnergy`.
* `Papers.arxiv_2206_00414.kModSq`, `Papers.arxiv_2206_00414.kMod`,
  `Papers.arxiv_2206_00414.waveVecℂ` (`waveVecℂ_def`).
* `Papers.arxiv_2206_00414.scalarMFourierCoeff`,
  `Papers.arxiv_2206_00414.scalarMFourierCoeff_eq_setIntegral`,
  `Papers.arxiv_2206_00414.vecMFourierCoeff`,
  `Papers.arxiv_2206_00414.vecMFourierCoeff_neg`,
  `Papers.arxiv_2206_00414.vecMFourierCoeff_coordPartial`,
  `Papers.arxiv_2206_00414.vecMFourierCoeff_laplacian`,
  `Papers.arxiv_2206_00414.vecMFourierCoeff_gradient`,
  `Papers.arxiv_2206_00414.hasSum_inner_vecMFourierCoeff`,
  `Papers.arxiv_2206_00414.hasSum_norm_sq_vecMFourierCoeff`,
  `Papers.arxiv_2206_00414.hasSum_norm_sq_kModSq_vecMFourierCoeff`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.hasDerivAt_vecMFourierCoeff`.

## Source correspondence

* `arxiv-2.tex` (`arXiv:2206.00414v2`):
  * `\label{subsec:seb}`, `\label{Edef}`.

## Formalization Notes

None in this module (see `Papers/arxiv_2206_00414/SpectralBudget.lean` and
`README.md#formalization-notes` for the
`\label{eq:enonlin}` (`arxiv-2.tex:454`) sign error).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ComplexConjugate ContDiff ENNReal Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 1. Total Kinetic Energy and Time Derivative -/

/-- Total kinetic energy `E_{tot}(u) = \frac{1}{2} H_0(u)` on the unit periodic box `[0, 1]^d`. -/
def totalKineticEnergy {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * sobolevH 0 u

theorem totalKineticEnergy_def {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    totalKineticEnergy u = (1 / 2 : ℝ) * sobolevH 0 u := by rfl

@[simp, grind =]
theorem totalKineticEnergy_apply {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    totalKineticEnergy u = (1 / 2 : ℝ) * sobolevH 0 u := by rfl

/-- Nonnegativity of `totalKineticEnergy u`. -/
theorem totalKineticEnergy_nonneg {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : 0 ≤ totalKineticEnergy u := by
  rw [totalKineticEnergy_apply]; exact mul_nonneg (by norm_num) (sobolevH_nonneg 0 u)

/-- Exact time derivative of total kinetic energy along a smooth periodic dimensionless ITT
solution on open `U`. -/
theorem IsPeriodicITTSolutionOn.hasDerivAt_totalKineticEnergy {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun τ ↦ totalKineticEnergy (u τ))
      (P.α₀ * sobolevH 0 (u t) - P.Re_ν⁻¹ * sobolevH 1 (u t) -
        P.Re_β * ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)) t := by
  have hd := (hsol.hasDerivAt_sobolevH_zero hU ht).const_mul (1 / 2 : ℝ)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
    (totalKineticEnergy_apply (u τ)).symm)).congr_deriv (by ring)

/-! ### 2. Wavenumbers, Spatial Fourier Transform, and Parseval Identities -/

/-- Squared Euclidean wavenumber modulus `|n|^2 = \sum_{i} n_i^2` for `n \in \mathbb{Z}^d`. -/
def kModSq {d : ℕ} (n : Fin d → ℤ) : ℝ := ∑ i : Fin d, (n i : ℝ) ^ 2

theorem kModSq_def {d : ℕ} (n : Fin d → ℤ) : kModSq n = ∑ i : Fin d, (n i : ℝ) ^ 2 := by rfl

@[simp, grind =]
theorem kModSq_apply {d : ℕ} (n : Fin d → ℤ) : kModSq n = ∑ i : Fin d, (n i : ℝ) ^ 2 := by rfl

theorem kModSq_nonneg {d : ℕ} (n : Fin d → ℤ) : 0 ≤ kModSq n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem kModSq_zero {d : ℕ} : kModSq (0 : Fin d → ℤ) = 0 := by simp [kModSq_apply]

theorem kModSq_neg {d : ℕ} (n : Fin d → ℤ) : kModSq (-n) = kModSq n := by simp [kModSq_apply]

theorem kModSq_eq_zero_iff {d : ℕ} {n : Fin d → ℤ} : kModSq n = 0 ↔ n = 0 := by
  rw [kModSq_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ funext fun i ↦ Int.cast_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))),
    fun h i _ ↦ by simp [h]⟩

/-- Euclidean wavenumber modulus `|n| = \sqrt{\sum_i n_i^2}` for `n \in \mathbb{Z}^d`. -/
def kMod {d : ℕ} (n : Fin d → ℤ) : ℝ := Real.sqrt (kModSq n)

theorem kMod_def {d : ℕ} (n : Fin d → ℤ) : kMod n = Real.sqrt (kModSq n) := by rfl

@[simp, grind =]
theorem kMod_apply {d : ℕ} (n : Fin d → ℤ) : kMod n = Real.sqrt (kModSq n) := by rfl

theorem kMod_nonneg {d : ℕ} (n : Fin d → ℤ) : 0 ≤ kMod n := Real.sqrt_nonneg _

theorem kMod_sq {d : ℕ} (n : Fin d → ℤ) : kMod n ^ 2 = kModSq n := Real.sq_sqrt (kModSq_nonneg n)

theorem kMod_zero {d : ℕ} : kMod (0 : Fin d → ℤ) = 0 := by simp [kMod_apply]

theorem kMod_neg {d : ℕ} (n : Fin d → ℤ) : kMod (-n) = kMod n := by simp [kMod_apply]

theorem kMod_eq_zero_iff {d : ℕ} {n : Fin d → ℤ} : kMod n = 0 ↔ n = 0 := by
  rw [kMod_apply, Real.sqrt_eq_zero (kModSq_nonneg n), kModSq_eq_zero_iff]

/-- Complex wavevector `n_\mathbb{C} \in \mathbb{C}^d` associated with `n \in \mathbb{Z}^d`. -/
def waveVecℂ {d : ℕ} (n : Fin d → ℤ) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (n i : ℂ)

theorem waveVecℂ_def {d : ℕ} (n : Fin d → ℤ) :
    waveVecℂ n = WithLp.toLp 2 fun i ↦ (n i : ℂ) := by rfl

@[simp, grind =]
theorem waveVecℂ_apply {d : ℕ} (n : Fin d → ℤ) (i : Fin d) : waveVecℂ n i = (n i : ℂ) := by rfl

@[simp]
theorem waveVecℂ_zero {d : ℕ} : waveVecℂ (0 : Fin d → ℤ) = 0 := by ext i; simp

@[simp]
theorem waveVecℂ_neg {d : ℕ} (n : Fin d → ℤ) : waveVecℂ (-n) = -waveVecℂ n := by ext i; simp

theorem inner_waveVecℂ_self {d : ℕ} (n : Fin d → ℤ) :
    ⟪waveVecℂ n, waveVecℂ n⟫_ℂ = (kModSq n : ℂ) := by
  rw [PiLp.inner_apply, kModSq_apply]; push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [waveVecℂ_apply, RCLike.inner_apply, map_intCast, sq]

/-- Scalar Fourier coefficient `\widetilde{f}(n)` of a real-valued function on `V_d = [0, 1]^d`,
computed via `descendTorus`. -/
def scalarMFourierCoeff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (n : Fin d → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun z ↦ (descendTorus f z : ℂ)) n

theorem scalarMFourierCoeff_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (n : Fin d → ℤ) :
    scalarMFourierCoeff f n =
      UnitAddTorus.mFourierCoeff (fun z ↦ (descendTorus f z : ℂ)) n := by rfl

@[simp, grind =]
theorem scalarMFourierCoeff_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (n : Fin d → ℤ) :
    scalarMFourierCoeff f n =
      UnitAddTorus.mFourierCoeff (fun z ↦ (descendTorus f z : ℂ)) n := by rfl

private lemma continuous_descendTorus_of_continuous {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_per : IsSpatiallyPeriodic 1 f)
    (hf_cont : Continuous f) : Continuous (descendTorus f) :=
  TauCeti.UnitAddTorus.continuous_of_continuous_torusLift
    (contDiff_torusLift_descendTorus hf_per (contDiff_zero.mpr hf_cont)).continuous

private lemma integrable_descendTorus_ofReal {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_per : IsSpatiallyPeriodic 1 f)
    (hf_cont : Continuous f) :
    Integrable (fun z : UnitAddTorus (Fin d) ↦ (descendTorus f z : ℂ)) :=
  (Complex.continuous_ofReal.comp
    (continuous_descendTorus_of_continuous hf_per hf_cont)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

private lemma continuous_mFourier_descend {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_per : IsSpatiallyPeriodic 1 f) (hf_cont : Continuous f) (n : Fin d → ℤ) :
    Continuous fun z : UnitAddTorus (Fin d) ↦
      UnitAddTorus.mFourier n z * (descendTorus f z : ℂ) :=
  (UnitAddTorus.mFourier n).continuous.mul
    (Complex.continuous_ofReal.comp (continuous_descendTorus_of_continuous hf_per hf_cont))

private lemma continuous_sum_finset {ι X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι)
    {g : ι → X → E} (hg : ∀ a ∈ s, Continuous (g a)) : Continuous fun x ↦ ∑ a ∈ s, g a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

theorem scalarMFourierCoeff_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_per : IsSpatiallyPeriodic 1 f) (hg_per : IsSpatiallyPeriodic 1 g)
    (hf_cont : Continuous f) (hg_cont : Continuous g) (n : Fin d → ℤ) :
    scalarMFourierCoeff (fun x ↦ f x + g x) n =
      scalarMFourierCoeff f n + scalarMFourierCoeff g n := by
  simp only [scalarMFourierCoeff_apply]
  have heq : (fun z : UnitAddTorus (Fin d) ↦ (descendTorus (fun x ↦ f x + g x) z : ℂ)) =
      (fun z ↦ (descendTorus f z : ℂ)) + fun z ↦ (descendTorus g z : ℂ) := by
    ext z; simp [descendTorus_apply]
  rw [heq]
  exact UnitAddTorus.mFourierCoeff_add (integrable_descendTorus_ofReal hf_per hf_cont)
    (integrable_descendTorus_ofReal hg_per hg_cont) n

theorem scalarMFourierCoeff_const_smul {d : ℕ} (c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (n : Fin d → ℤ) :
    scalarMFourierCoeff (fun x ↦ c * f x) n = (c : ℂ) * scalarMFourierCoeff f n := by
  simp only [scalarMFourierCoeff_apply]
  have heq : (fun z : UnitAddTorus (Fin d) ↦ (descendTorus (fun x ↦ c * f x) z : ℂ)) =
      (c : ℂ) • fun z ↦ (descendTorus f z : ℂ) := by ext z; simp [descendTorus_apply]
  rw [heq, UnitAddTorus.mFourierCoeff_smul, smul_eq_mul]

theorem scalarMFourierCoeff_neg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (n : Fin d → ℤ) :
    scalarMFourierCoeff f (-n) = star (scalarMFourierCoeff f n) := by
  simp only [scalarMFourierCoeff_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    neg_neg, smul_eq_mul]
  rw [RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only; rw [map_mul, ← UnitAddTorus.mFourier_neg, neg_neg, Complex.conj_ofReal]

theorem scalarMFourierCoeff_const {d : ℕ} (c : ℝ) (n : Fin d → ℤ) :
    scalarMFourierCoeff (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) n =
      if n = 0 then (c : ℂ) else 0 := by
  simp only [scalarMFourierCoeff_apply]
  have heq : (fun z : UnitAddTorus (Fin d) ↦
      (descendTorus (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) z : ℂ)) =
      (c : ℂ) • (UnitAddTorus.mFourier (0 : Fin d → ℤ) : UnitAddTorus (Fin d) → ℂ) := by
    ext z; simp [descendTorus_apply, UnitAddTorus.mFourier_zero]
  rw [heq, UnitAddTorus.mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
    smul_eq_mul, Pi.single_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

theorem scalarMFourierCoeff_coordPartial {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_per : IsSpatiallyPeriodic 1 f) (hf_cd : ContDiff ℝ 1 f)
    (j : Fin d) (n : Fin d → ℤ) :
    scalarMFourierCoeff (coordPartial j f) n =
      (2 * Real.pi * Complex.I * (n j : ℂ)) * scalarMFourierCoeff f n := by
  simp only [scalarMFourierCoeff_apply]
  have hc1 : Continuous fun z : UnitAddTorus (Fin d) ↦ (descendTorus f z : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_descendTorus_of_continuous hf_per hf_cd.continuous)
  have hc2 : Continuous fun z : UnitAddTorus (Fin d) ↦ (descendTorus (coordPartial j f) z : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_descendTorus_of_continuous (hf_per.coordPartial j)
      (hf_cd.coordPartial (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) j).continuous)
  have hderiv : ∀ z : UnitAddTorus (Fin d),
      HasDerivAt (fun t : ℝ ↦ (descendTorus f
          (z + fun i ↦ ((t * (Pi.single j (1 : ℝ) : Fin d → ℝ) i : ℝ) : UnitAddCircle)) : ℂ))
        (descendTorus (coordPartial j f) z : ℂ) 0 := by
    intro z
    obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    have harg : ∀ t : ℝ, ((fun i ↦ (y i : UnitAddCircle)) +
          fun i ↦ ((t * (Pi.single j (1 : ℝ) : Fin d → ℝ) i : ℝ) : UnitAddCircle)) =
        fun i ↦ ((y i + t * (Pi.single j (1 : ℝ) : Fin d → ℝ) i : ℝ) : UnitAddCircle) :=
      fun t ↦ funext fun i ↦ by simp
    have hlift : ∀ t : ℝ, descendTorus f
        (fun i ↦ ((y i + t * (Pi.single j (1 : ℝ) : Fin d → ℝ) i : ℝ) : UnitAddCircle)) =
        f (WithLp.toLp 2 y + t • EuclideanSpace.single j (1 : ℝ)) := fun t ↦ by
      have htor := torusLift_descendTorus hf_per
        (fun i ↦ y i + t * (Pi.single j (1 : ℝ) : Fin d → ℝ) i)
      rw [TauCeti.UnitAddTorus.torusLift_apply] at htor
      exact htor.trans rfl
    have hfd : HasFDerivAt f (fderiv ℝ f (WithLp.toLp 2 y))
        (WithLp.toLp 2 y + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
      simpa only [zero_smul, add_zero] using (hf_cd.differentiable one_ne_zero _).hasFDerivAt
    have ha : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 y + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
        (EuclideanSpace.single j (1 : ℝ))).const_add (WithLp.toLp 2 y)
    have hline : HasDerivAt (fun t : ℝ ↦ f (WithLp.toLp 2 y + t • EuclideanSpace.single j (1 : ℝ)))
        (coordPartial j f (WithLp.toLp 2 y)) 0 := by
      rw [coordPartial_apply]
      exact (hfd.comp_hasDerivAt 0 ha).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hr : HasDerivAt
        (fun t : ℝ ↦ (descendTorus f ((fun i ↦ (y i : UnitAddCircle)) +
          fun i ↦ ((t * (Pi.single j (1 : ℝ) : Fin d → ℝ) i : ℝ) : UnitAddCircle)) : ℂ))
        (Complex.ofReal (coordPartial j f (WithLp.toLp 2 y))) 0 := by
      refine hline.ofReal_comp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      change (descendTorus f _ : ℂ) = _
      rw [harg t, hlift t]
    have hcoe : (descendTorus (coordPartial j f) (fun i ↦ (y i : UnitAddCircle)) : ℂ) =
        Complex.ofReal (coordPartial j f (WithLp.toLp 2 y)) :=
      congrArg Complex.ofReal (descendTorus_coe (hf_per.coordPartial j) (WithLp.toLp 2 y))
    rwa [hcoe]
  have hm := TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt hc1 hc2 hderiv n
  rw [smul_eq_mul] at hm
  refine hm.trans ?_
  congr 2
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
  simp

private lemma scalarMFourierCoeff_eq_setIntegral_comp {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_per : IsSpatiallyPeriodic 1 f) (hf_cont : Continuous f)
    (n : Fin d → ℤ) (L : ℂ →L[ℝ] ℝ) :
    L (scalarMFourierCoeff f n) = L (∫ x in unitPeriodicBox d,
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (x i : ℂ)) *
          (f x : ℂ)) := by
  let h : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦
    Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (x i : ℂ)) * (f x : ℂ)
  let g : UnitAddTorus (Fin d) → ℂ := fun z ↦
    UnitAddTorus.mFourier (-n) z * (descendTorus f z : ℂ)
  have hm_coe : ∀ x : EuclideanSpace ℝ (Fin d),
      UnitAddTorus.mFourier (-n) (fun i ↦ (x i : UnitAddCircle)) =
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (x i : ℂ)) := fun x ↦ by
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
    congr 1; simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]; ring
  have hg_int : Integrable g volume :=
    (continuous_mFourier_descend hf_per hf_cont (-n)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hh_int : IntegrableOn h (unitPeriodicBox d) volume := by
    have hexp : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (x i : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (continuous_sum_finset Finset.univ fun i _ ↦
        continuous_const.mul
          (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)))
    exact (hexp.mul (Complex.continuous_ofReal.comp hf_cont)).continuousOn.integrableOn_compact
      (isCompact_unitPeriodicBox d)
  have hh_per : IsSpatiallyPeriodic 1 h := fun x j ↦ by
    dsimp only [h]
    have hcoe_eq : (fun i ↦ ((x + (1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) i : UnitAddCircle)) =
        fun i ↦ (x i : UnitAddCircle) := funext fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp [EuclideanSpace.single, AddCircle.coe_add_period (1 : ℝ) (x i)]
      · simp [EuclideanSpace.single, hij]
    rw [← hm_coe, ← hm_coe, hcoe_eq, hf_per x j]
  have hL_g : (fun z ↦ L (g z)) = descendTorus fun x ↦ L (h x) := by
    ext z
    let y : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun i ↦ (AddCircle.equivIoc (1 : ℝ) 0 (z i)).1
    have hy : (fun i ↦ (y i : UnitAddCircle)) = z := by ext i; simp [y]
    have hdesc : g z = h y := by dsimp only [g, h]; rw [← hm_coe y, hy, descendTorus_apply]
    rw [hdesc, descendTorus_apply]
  rw [scalarMFourierCoeff_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp_rw [smul_eq_mul]
  rw [← L.integral_comp_comm hg_int, ← L.integral_comp_comm hh_int, hL_g]
  exact integral_descendTorus fun x j ↦ by rw [hh_per x j]

/-- Integral representation of `scalarMFourierCoeff f n` over `unitPeriodicBox d`. -/
theorem scalarMFourierCoeff_eq_setIntegral {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_per : IsSpatiallyPeriodic 1 f) (hf_cont : Continuous f) (n : Fin d → ℤ) :
    scalarMFourierCoeff f n =
      ∫ x in unitPeriodicBox d,
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (x i : ℂ)) *
          (f x : ℂ) :=
  Complex.ext
    (scalarMFourierCoeff_eq_setIntegral_comp hf_per hf_cont n Complex.reCLM)
    (scalarMFourierCoeff_eq_setIntegral_comp hf_per hf_cont n Complex.imCLM)

/-- Componentwise spatial Fourier coefficient `\widetilde{u}(n) \in \mathbb{C}^d` of a real
vector field `u : \mathbb{R}^d \to \mathbb{R}^d` on the unit periodic box `V_d = [0, 1]^d`. -/
def vecMFourierCoeff {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    UnitAddTorus.mFourierCoeff (fun z ↦ (descendTorus (fun x ↦ u x i) z : ℂ)) n

theorem vecMFourierCoeff_def {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    vecMFourierCoeff u n = WithLp.toLp 2 fun i ↦
      UnitAddTorus.mFourierCoeff (fun z ↦ (descendTorus (fun x ↦ u x i) z : ℂ)) n := by rfl

@[simp, grind =]
theorem vecMFourierCoeff_apply {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) (i : Fin d) :
    vecMFourierCoeff u n i =
      UnitAddTorus.mFourierCoeff (fun z ↦ (descendTorus (fun x ↦ u x i) z : ℂ)) n := by rfl

@[simp]
theorem vecMFourierCoeff_zero {d : ℕ} (n : Fin d → ℤ) :
    vecMFourierCoeff (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) n = 0 := by
  ext i
  change scalarMFourierCoeff (fun _ ↦ 0) n = 0
  rw [scalarMFourierCoeff_const]
  split_ifs <;> rfl

theorem vecMFourierCoeff_const {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    vecMFourierCoeff (fun _ ↦ c) n =
      if n = 0 then WithLp.toLp 2 fun i ↦ (c i : ℂ) else 0 := by
  ext i
  change scalarMFourierCoeff (fun _ ↦ c i) n = _
  rw [scalarMFourierCoeff_const]
  split_ifs <;> simp

theorem vecMFourierCoeff_add {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hv_per : IsSpatiallyPeriodic 1 v)
    (hu_cont : Continuous u) (hv_cont : Continuous v) (n : Fin d → ℤ) :
    vecMFourierCoeff (fun x ↦ u x + v x) n = vecMFourierCoeff u n + vecMFourierCoeff v n := by
  ext i
  change scalarMFourierCoeff (fun x ↦ u x i + v x i) n =
    scalarMFourierCoeff (fun x ↦ u x i) n + scalarMFourierCoeff (fun x ↦ v x i) n
  exact scalarMFourierCoeff_add (hu_per.comp (EuclideanSpace.proj (𝕜 := ℝ) i))
    (hv_per.comp (EuclideanSpace.proj (𝕜 := ℝ) i))
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu_cont)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv_cont) n

theorem vecMFourierCoeff_smul {d : ℕ} (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    vecMFourierCoeff (fun x ↦ c • u x) n = c • vecMFourierCoeff u n := by
  ext i
  change scalarMFourierCoeff (fun x ↦ c * u x i) n =
    (c : ℂ) * scalarMFourierCoeff (fun x ↦ u x i) n
  exact scalarMFourierCoeff_const_smul c (fun x ↦ u x i) n

theorem vecMFourierCoeff_sub {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hv_per : IsSpatiallyPeriodic 1 v)
    (hu_cont : Continuous u) (hv_cont : Continuous v) (n : Fin d → ℤ) :
    vecMFourierCoeff (fun x ↦ u x - v x) n = vecMFourierCoeff u n - vecMFourierCoeff v n := by
  have heq : (fun x ↦ u x - v x) = fun x ↦ u x + (-1 : ℝ) • v x := funext fun x ↦ by
    simp [sub_eq_add_neg]
  rw [heq, vecMFourierCoeff_add hu_per (hv_per.const_smul (-1)) hu_cont
    (hv_cont.const_smul (-1)), vecMFourierCoeff_smul]
  simp [sub_eq_add_neg]

theorem vecMFourierCoeff_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_per : ∀ a ∈ s, IsSpatiallyPeriodic 1 (f a))
    (hf_cont : ∀ a ∈ s, Continuous (f a)) (n : Fin d → ℤ) :
    vecMFourierCoeff (fun x ↦ ∑ a ∈ s, f a x) n = ∑ a ∈ s, vecMFourierCoeff (f a) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact vecMFourierCoeff_zero n
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hs_per : IsSpatiallyPeriodic 1 (fun x ↦ ∑ b ∈ s, f b x) := fun x j ↦ by
      dsimp only; exact Finset.sum_congr rfl fun b hb ↦ hf_per b (Finset.mem_insert_of_mem hb) x j
    have hs_cont : Continuous (fun x ↦ ∑ b ∈ s, f b x) :=
      continuous_sum_finset s fun b hb ↦ hf_cont b (Finset.mem_insert_of_mem hb)
    rw [vecMFourierCoeff_add (hf_per a (Finset.mem_insert_self a s)) hs_per
      (hf_cont a (Finset.mem_insert_self a s)) hs_cont,
      ih (fun b hb ↦ hf_per b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hf_cont b (Finset.mem_insert_of_mem hb))]

/-- Reality conjugate symmetry `\widetilde{u}(-n)_i = \overline{\widetilde{u}(n)_i}` for any
real vector field `u`. -/
theorem vecMFourierCoeff_neg {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) (i : Fin d) :
    vecMFourierCoeff u (-n) i = star (vecMFourierCoeff u n i) :=
  scalarMFourierCoeff_neg (fun x ↦ u x i) n

/-- Fourier differentiation symbol for coordinate partial derivatives:
`\widetilde{\partial_j u}(n) = 2\pi i n_j \widetilde{u}(n)`. -/
theorem vecMFourierCoeff_coordPartial {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 1 u)
    (j : Fin d) (n : Fin d → ℤ) :
    vecMFourierCoeff (coordPartial j u) n =
      (2 * Real.pi * Complex.I * (n j : ℂ)) • vecMFourierCoeff u n := by
  ext i
  have hui_per : IsSpatiallyPeriodic 1 fun x ↦ u x i := hu_per.comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hui_cd : ContDiff ℝ 1 fun x ↦ u x i := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu_cd
  have hfun : (fun x ↦ coordPartial j u x i) = coordPartial j (fun x ↦ u x i) := funext fun x ↦
    coordPartial_euclidean_apply (hu_cd.differentiable one_ne_zero x) j i
  rw [vecMFourierCoeff_apply, ← scalarMFourierCoeff_apply (fun x ↦ coordPartial j u x i), hfun,
    scalarMFourierCoeff_coordPartial hui_per hui_cd j n, PiLp.smul_apply, smul_eq_mul,
    vecMFourierCoeff_apply, ← scalarMFourierCoeff_apply]

/-- Fourier symbol of the vector Laplacian:
`\widetilde{\Delta u}(n) = -(2\pi)^2 |n|^2 \widetilde{u}(n)`. -/
theorem vecMFourierCoeff_laplacian {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 2 u) (n : Fin d → ℤ) :
    vecMFourierCoeff (Δ u) n = (-(2 * Real.pi) ^ 2 * kModSq n) • vecMFourierCoeff u n := by
  have hfun : Δ u = fun x ↦ ∑ j : Fin d, coordPartial j (coordPartial j u) x :=
    funext fun x ↦ laplacian_eq_sum_coordPartial hu_cd x
  rw [hfun, vecMFourierCoeff_sum Finset.univ
    (fun j _ ↦ (hu_per.coordPartial j).coordPartial j)
    (fun j _ ↦ ((hu_cd.coordPartial (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2) j).coordPartial
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) j).continuous)]
  have hterm : ∀ j : Fin d,
      vecMFourierCoeff (coordPartial j (coordPartial j u)) n =
        (-(2 * Real.pi : ℂ) ^ 2 * (n j : ℂ) ^ 2) • vecMFourierCoeff u n := fun j ↦ by
    rw [vecMFourierCoeff_coordPartial (hu_per.coordPartial j)
        (hu_cd.coordPartial (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2) j),
      vecMFourierCoeff_coordPartial hu_per (hu_cd.of_le one_le_two), smul_smul]
    congr 1; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hterm, ← Finset.sum_smul]
  rw [show (-(2 * Real.pi) ^ 2 * kModSq n : ℝ) • vecMFourierCoeff u n =
      ((-(2 * Real.pi) ^ 2 * kModSq n : ℝ) : ℂ) • vecMFourierCoeff u n from
    (Complex.coe_smul _ _).symm]
  congr 1; rw [kModSq_apply]; push_cast; rw [← Finset.mul_sum]

/-- Coordinate component formula `(\nabla p)(x)_j = \partial_j p(x)` in `EuclideanSpace ℝ`. -/
theorem gradient_apply_eq_coordPartial {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : (∇ p x) j = coordPartial j p x := by
  rw [coordPartial_apply, ← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

/-- Fourier symbol of a scalar gradient:
`\widetilde{\nabla p}(n) = 2\pi i \widetilde{p}(n) n_\mathbb{C}`. -/
theorem vecMFourierCoeff_gradient {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_per : IsSpatiallyPeriodic 1 p) (hp_cd : ContDiff ℝ 1 p) (n : Fin d → ℤ) :
    vecMFourierCoeff (∇ p) n =
      (2 * Real.pi * Complex.I * scalarMFourierCoeff p n) • waveVecℂ n := by
  ext j
  have hfun : (fun x ↦ (∇ p x) j) = coordPartial j p :=
    funext fun x ↦ gradient_apply_eq_coordPartial p x j
  rw [vecMFourierCoeff_apply, ← scalarMFourierCoeff_apply (fun x ↦ (∇ p x) j), hfun,
    scalarMFourierCoeff_coordPartial hp_per hp_cd j n, PiLp.smul_apply, waveVecℂ_apply,
    smul_eq_mul]
  ring

/-- Divergence-free condition `\mathrm{div}\, u = 0` in Fourier space:
`\langle n_\mathbb{C}, \widetilde{u}(n)\rangle_\mathbb{C} = 0`. -/
theorem inner_waveVecℂ_vecMFourierCoeff_eq_zero {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 1 u)
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv u x = 0) (n : Fin d → ℤ) :
    ⟪waveVecℂ n, vecMFourierCoeff u n⟫_ℂ = 0 := by
  have hdiv_eq : (fun x ↦ ∑ j : Fin d, coordPartial j (fun y ↦ u y j) x) = 0 := funext fun x ↦ by
    rw [← pointwiseDiv_eq_sum_coordPartial (hu_cd.differentiable one_ne_zero x), hdiv x]; rfl
  have hcoeff : scalarMFourierCoeff (fun x ↦ ∑ j : Fin d, coordPartial j (fun y ↦ u y j) x) n =
      0 := by
    rw [hdiv_eq]
    change scalarMFourierCoeff (fun _ ↦ 0) n = 0
    rw [scalarMFourierCoeff_const]; split_ifs <;> rfl
  have hlin : ∀ s : Finset (Fin d),
      scalarMFourierCoeff (fun x ↦ ∑ j ∈ s, coordPartial j (fun y ↦ u y j) x) n =
        ∑ j ∈ s, scalarMFourierCoeff (coordPartial j (fun y ↦ u y j)) n := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change scalarMFourierCoeff (fun _ ↦ 0) n = 0
      rw [scalarMFourierCoeff_const]; split_ifs <;> rfl
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_per : IsSpatiallyPeriodic 1 (coordPartial a (fun y ↦ u y a)) :=
        (hu_per.comp (EuclideanSpace.proj (𝕜 := ℝ) a)).coordPartial a
      have ha_cont : Continuous (coordPartial a (fun y ↦ u y a)) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp hu_cd).coordPartial
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) a).continuous
      have hs_per : IsSpatiallyPeriodic 1
          (fun x ↦ ∑ j ∈ s, coordPartial j (fun y ↦ u y j) x) := fun x k ↦ by
        dsimp only
        exact Finset.sum_congr rfl fun j _ ↦
          ((hu_per.comp (EuclideanSpace.proj (𝕜 := ℝ) j)).coordPartial j) x k
      have hs_cont : Continuous (fun x ↦ ∑ j ∈ s, coordPartial j (fun y ↦ u y j) x) :=
        continuous_sum_finset s fun j _ ↦
          (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu_cd).coordPartial
            (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) j).continuous
      rw [scalarMFourierCoeff_add ha_per hs_per ha_cont hs_cont, ih]
  have hsum : scalarMFourierCoeff (fun x ↦ ∑ j : Fin d, coordPartial j (fun y ↦ u y j) x) n =
      (2 * Real.pi * Complex.I) * ⟪waveVecℂ n, vecMFourierCoeff u n⟫_ℂ := by
    rw [hlin Finset.univ, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_per : IsSpatiallyPeriodic 1 fun y ↦ u y j :=
      hu_per.comp (EuclideanSpace.proj (𝕜 := ℝ) j)
    have hj_cd : ContDiff ℝ 1 fun y ↦ u y j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu_cd
    rw [scalarMFourierCoeff_coordPartial hj_per hj_cd j n, waveVecℂ_apply,
      vecMFourierCoeff_apply, ← scalarMFourierCoeff_apply (fun y ↦ u y j),
      RCLike.inner_apply, map_intCast]
    ring
  rw [hsum, mul_eq_zero] at hcoeff
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact hcoeff.resolve_left h2piI

section ParsevalHaar

/-- Local Haar measure on `UnitAddCircle` for Parseval identities. -/
local instance instMeasureSpaceUnitAddCircleHaar : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance instIsProbabilityMeasureUnitAddCircleHaar :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private lemma hasSum_prod_mFourierCoeff_continuousMap {d : ℕ}
    (f g : C(UnitAddTorus (Fin d), ℂ)) :
    HasSum (fun n ↦ star (UnitAddTorus.mFourierCoeff f n) * UnitAddTorus.mFourierCoeff g n)
      (∫ z : UnitAddTorus (Fin d), star (f z) * g z
        ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle)) := by
  have hparse := UnitAddTorus.hasSum_prod_mFourierCoeff (f.toLp 2 volume ℂ) (g.toLp 2 volume ℂ)
  have hvol : (volume : Measure (UnitAddTorus (Fin d))) =
      Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle := by rw [volume_pi]; rfl
  have hrhs : ∫ z : UnitAddTorus (Fin d),
      conj ((f.toLp 2 volume ℂ) z) * (g.toLp 2 volume ℂ) z =
      ∫ z : UnitAddTorus (Fin d), star (f z) * g z
        ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) := by
    rw [← hvol]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume f,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume g] with z hfz hgz
    rw [hfz, hgz]; rfl
  rw [hrhs] at hparse
  refine hparse.congr_fun fun n ↦ ?_
  rw [UnitAddTorus.mFourierCoeff_toLp, UnitAddTorus.mFourierCoeff_toLp]; rfl

end ParsevalHaar

/-- Parseval identity for real `L^2(V_d)` inner products:
`\sum_{n \in \mathbb{Z}^d} \mathrm{Re}\,\langle \widetilde{u}(n), \widetilde{v}(n)\rangle`
`= \int_{V_d} \langle u(x), v(x)\rangle\,dx`. -/
theorem hasSum_inner_vecMFourierCoeff {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hv_per : IsSpatiallyPeriodic 1 v)
    (hu_cont : Continuous u) (hv_cont : Continuous v) :
    HasSum (fun n ↦ (⟪vecMFourierCoeff u n, vecMFourierCoeff v n⟫_ℂ).re)
      (∫ x in unitPeriodicBox d, ⟪u x, v x⟫_ℝ) := by
  have hcomp : ∀ i : Fin d,
      HasSum (fun n ↦ (star (vecMFourierCoeff u n i) * vecMFourierCoeff v n i).re)
        (∫ x in unitPeriodicBox d, u x i * v x i) := fun i ↦ by
    let f : C(UnitAddTorus (Fin d), ℂ) :=
      ⟨fun z ↦ (descendTorus (fun x ↦ u x i) z : ℂ), Complex.continuous_ofReal.comp
        (continuous_descendTorus_of_continuous (hu_per.comp (EuclideanSpace.proj (𝕜 := ℝ) i))
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu_cont))⟩
    let g : C(UnitAddTorus (Fin d), ℂ) :=
      ⟨fun z ↦ (descendTorus (fun x ↦ v x i) z : ℂ), Complex.continuous_ofReal.comp
        (continuous_descendTorus_of_continuous (hv_per.comp (EuclideanSpace.proj (𝕜 := ℝ) i))
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv_cont))⟩
    have hrhs :
        (∫ z : UnitAddTorus (Fin d), star (f z) * g z
          ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle)) =
        ((∫ x in unitPeriodicBox d, u x i * v x i : ℝ) : ℂ) := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle.symm]
      have heq : (fun z : UnitAddTorus (Fin d) ↦ star (f z) * g z) =
          fun z ↦ Complex.ofRealCLM (descendTorus (fun x ↦ u x i * v x i) z) := by
        ext z; simp [f, g, descendTorus_apply]
      have hint_d : Integrable (descendTorus fun x ↦ u x i * v x i)
          (volume : Measure (UnitAddTorus (Fin d))) :=
        (continuous_descendTorus_of_continuous
          ((hu_per.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).mul
            (hv_per.comp (EuclideanSpace.proj (𝕜 := ℝ) i)))
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu_cont).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv_cont))
          ).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [heq, Complex.ofRealCLM.integral_comp_comm hint_d, Complex.ofRealCLM_apply]
      congr 1
      exact integral_descendTorus ((hu_per.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).mul
        (hv_per.comp (EuclideanSpace.proj (𝕜 := ℝ) i)))
    have hre := Complex.reCLM.hasSum (hasSum_prod_mFourierCoeff_continuousMap f g)
    change HasSum _ (Complex.reCLM _) at hre
    rwa [hrhs, Complex.reCLM_apply, Complex.ofReal_re] at hre
  have hsum := hasSum_sum (s := Finset.univ) fun i _ ↦ hcomp i
  have hrhs_eq : ∑ i : Fin d, ∫ x in unitPeriodicBox d, u x i * v x i =
      ∫ x in unitPeriodicBox d, ⟪u x, v x⟫_ℝ := by
    have hadd := integral_finsetSum (μ := volume.restrict (unitPeriodicBox d)) Finset.univ
      (f := fun i x ↦ u x i * v x i) fun i _ ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu_cont).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv_cont)
          ).continuousOn.integrableOn_compact (isCompact_unitPeriodicBox d)
    rw [← hadd]
    refine setIntegral_congr_fun (measurableSet_unitPeriodicBox d) fun x _ ↦ ?_
    rw [PiLp.inner_apply]; simp [mul_comm]
  rw [hrhs_eq] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, RCLike.star_def, mul_comm]

/-- Parseval identity for kinetic `L^2(V_d)` norm squared:
`\sum_{n \in \mathbb{Z}^d} \|\widetilde{u}(n)\|^2 = H_0(u)`. -/
theorem hasSum_norm_sq_vecMFourierCoeff {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cont : Continuous u) :
    HasSum (fun n ↦ ‖vecMFourierCoeff u n‖ ^ 2) (sobolevH 0 u) := by
  have h := hasSum_inner_vecMFourierCoeff hu_per hu_per hu_cont hu_cont
  simp_rw [real_inner_self_eq_norm_sq, ← sobolevH_zero u] at h
  exact h.congr_fun fun n ↦ by
    simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (vecMFourierCoeff u n)).symm

/-- Parseval identity for `H_1(u)`:
`\sum_{n \in \mathbb{Z}^d} (2\pi)^2 |n|^2 \|\widetilde{u}(n)\|^2 = H_1(u)`. -/
theorem hasSum_norm_sq_kModSq_vecMFourierCoeff {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 1 u) :
    HasSum (fun n ↦ (2 * Real.pi) ^ 2 * kModSq n * ‖vecMFourierCoeff u n‖ ^ 2)
      (sobolevH 1 u) := by
  have hsum := hasSum_sum (s := Finset.univ) fun j _ ↦
    hasSum_norm_sq_vecMFourierCoeff (hu_per.coordPartial j)
      (hu_cd.coordPartial (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) j).continuous
  have h1 : ∑ j : Fin d, sobolevH 0 (coordPartial j u) = sobolevH 1 u := by
    simp_rw [sobolevH_apply]; exact (unitSobolevEnergy_succ_right 0 (by simpa using hu_cd)).symm
  rw [h1] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hterm : ∀ j : Fin d, ‖vecMFourierCoeff (coordPartial j u) n‖ ^ 2 =
      (2 * Real.pi) ^ 2 * (n j : ℝ) ^ 2 * ‖vecMFourierCoeff u n‖ ^ 2 := fun j ↦ by
    rw [vecMFourierCoeff_coordPartial hu_per hu_cd j n, norm_smul, mul_pow, norm_mul, norm_mul,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    simp only [mul_pow, sq_abs]
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, kModSq_apply]

/-- Leibniz time differentiation of `vecMFourierCoeff (u τ) n` along a smooth periodic ITT
solution. -/
theorem IsPeriodicITTSolutionOn.hasDerivAt_vecMFourierCoeff {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {t : ℝ} (ht : t ∈ U) (n : Fin d → ℤ) :
    HasDerivAt (fun τ ↦ vecMFourierCoeff (u τ) n)
      (vecMFourierCoeff (timeDerivVec u t) n) t := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU t ht
  let ε : ℝ := r / 2
  have hball_sub : Metric.closedBall t ε ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  obtain ⟨hdt_cont, hdt_has⟩ := hsol.u_time_diff 0 default
  obtain ⟨M, hM⟩ := ((ProperSpace.isCompact_closedBall t ε).prod
    (isCompact_unitPeriodicBox d)).exists_bound_of_continuousOn
    (hdt_cont.mono (prod_mono hball_sub (subset_univ _)))
  let M' : ℝ := max M 0
  have hdt_bd : ∀ τ ∈ Metric.closedBall t ε, ∀ x ∈ unitPeriodicBox d,
      ‖timeDerivVec u τ x‖ ≤ M' := fun τ hτ x hx ↦ by
    have hb := hM (τ, x) ⟨hτ, hx⟩
    rw [multiPartialDeriv_zero] at hb
    exact hb.trans (le_max_left _ _)
  have hdt_per : ∀ τ ∈ U, IsSpatiallyPeriodic 1 (timeDerivVec u τ) := fun τ hτ x j ↦ by
    have hev : (fun s ↦ u s (x + (1 : ℝ) • EuclideanSpace.single j 1)) =ᶠ[𝓝 τ]
        fun s ↦ u s x := by
      filter_upwards [hU.mem_nhds hτ] with s hs; exact hsol.u_periodic s hs x j
    rw [timeDerivVec_apply, timeDerivVec_apply, hev.deriv_eq]
  have hcomp : ∀ i : Fin d, HasDerivAt (fun τ ↦ vecMFourierCoeff (u τ) n i)
      (vecMFourierCoeff (timeDerivVec u t) n i) t := fun i ↦ by
    let xof : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦
      WithLp.toLp 2 fun j ↦ (AddCircle.equivIoc (1 : ℝ) 0 (z j)).1
    have hxof_mem : ∀ z : UnitAddTorus (Fin d), xof z ∈ unitPeriodicBox d := fun z j ↦ by
      simpa only [zero_add] using Set.Ioc_subset_Icc_self (AddCircle.equivIoc (1 : ℝ) 0 (z j)).2
    let F : ℝ → UnitAddTorus (Fin d) → ℂ := fun τ z ↦
      UnitAddTorus.mFourier (-n) z * (descendTorus (fun x ↦ u τ x i) z : ℂ)
    let F' : ℝ → UnitAddTorus (Fin d) → ℂ := fun τ z ↦
      UnitAddTorus.mFourier (-n) z * (descendTorus (fun x ↦ timeDerivVec u τ x i) z : ℂ)
    have hFc : ∀ τ ∈ U, Continuous (F τ) := fun τ hτ ↦
      continuous_mFourier_descend ((hsol.u_periodic τ hτ).comp (EuclideanSpace.proj (𝕜 := ℝ) i))
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (hsol.u_spatial_smooth τ hτ).continuous) (-n)
    have hdt_c : Continuous (timeDerivVec u t) :=
      (hdt_cont.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x ↦ ⟨ht, mem_univ x⟩)).congr fun x ↦ by simp [multiPartialDeriv_zero]
    have hF'c : Continuous (F' t) :=
      continuous_mFourier_descend ((hdt_per t ht).comp (EuclideanSpace.proj (𝕜 := ℝ) i))
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hdt_c) (-n)
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (s := Metric.ball t ε) (x₀ := t) (F := F) (F' := F') (bound := fun _ ↦ M')
      (Metric.ball_mem_nhds t (half_pos hr_pos))
      (by filter_upwards [Metric.ball_mem_nhds t (half_pos hr_pos)] with τ hτ
          exact (hFc τ (hball_sub (Metric.ball_subset_closedBall hτ))).aestronglyMeasurable)
      ((hFc t ht).integrable_of_hasCompactSupport (.of_compactSpace _)) hF'c.aestronglyMeasurable
      (Eventually.of_forall fun z τ hτ ↦ by
        dsimp only [F']
        rw [norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul, Complex.norm_real,
          Real.norm_eq_abs, descendTorus_apply]
        exact ((Real.norm_eq_abs _).symm.trans_le
          (PiLp.norm_apply_le (timeDerivVec u τ (xof z)) i)).trans
          (hdt_bd τ (Metric.ball_subset_closedBall hτ) (xof z) (hxof_mem z)))
      (integrable_const M')
      (Eventually.of_forall fun z τ hτ ↦ by
        have hd0 := hdt_has τ (hball_sub (Metric.ball_subset_closedBall hτ)) (xof z)
        simp only [multiPartialDeriv_zero] at hd0
        have hd1 : HasDerivAt (fun s ↦ (u s (xof z) i : ℂ))
            (timeDerivVec u τ (xof z) i : ℂ) τ :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt τ hd0).ofReal_comp
        simpa only [F, F', descendTorus_apply] using hd1.const_mul (UnitAddTorus.mFourier (-n) z))
    simpa only [F, F', vecMFourierCoeff_apply,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul] using hdom.2
  exact ((EuclideanSpace.equiv (Fin d) ℂ).symm.toContinuousLinearMap.restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hcomp)

end Papers.arxiv_2206_00414

end
