module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiu-Yen Kao, Braxton Osting, Jackson C.
   Turner, "Flat tori with large Laplacian eigenvalues in dimensions up to eight",
   arXiv:2202.08351 (v1), https://arxiv.org/abs/2202.08351, DOI:
   https://doi.org/10.1137/22m1478823. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08351.Basic
public import Papers.arxiv_2202_08351.LatticeVectors
public import Papers.arxiv_2202_08351.PerturbationStationarity
public import PaperLib.Geometry.SpherePacking.ContactNumber
public import PaperLib.Geometry.SpherePacking.DensestLattice
public import PaperLib.NumberTheory.GeometryOfNumbers.HermiteConstant
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Sphere-Packing Equivalence, Hermite's Constant, Table 1, and Voronoi's Remark

Formalizes under standard Lean axioms the equivalence between maximizing the principal
volume-normalized Laplacian eigenvalue $\Lambda_{1,d}(B)$ on $d$-dimensional flat tori and the
Euclidean lattice sphere-packing problem on the dual lattice $\Gamma_B^* = B^{-\top}\mathbb{Z}^d$,
the Hermite-constant identity over positive-definite quadratic forms, the exact Table 1 invariants
($\Lambda_{1,d}$, kissing number $\tau$, and canonical packing density $\mathcal{P}$) for the
optimal candidate lattices in dimensions $d = 1, \dots, 8$, and the implication from Voronoi's
perfection and eutaxy criteria to the first-order necessary optimality conditions.

## Main declarations

- **Dual lattice and sphere-packing setup**:
  `Papers.arxiv_2202_08351.dualLatticeSubmodule`, `dualLatticeSubmodule_def`,
  `dualLatticeSubmodule_eq_span`, `mem_dualLatticeSubmodule_iff`,
  `discreteTopology_dualLatticeSubmodule`, `isZLattice_dualLatticeSubmodule`,
  `covolume_dualLatticeSubmodule`, `exists_dualLatticeSubmodule_eq`,
  `minNorm_dualLatticeSubmodule`, `successiveMin_zero_dualLatticeSubmodule`,
  `isSpherePacking_dualLatticeSubmodule`.
- **Lemma 1.1**:
  `volumeNormEigenvalue_one_eq_packingDensity`, `kissingNumber_eq_multiplicity_one`,
  `isMax_volumeNormEigenvalue_one_iff_isDensestLattice`.
- **Hermite's constant identity**:
  `optVolumeNormEigenvalue_one_div_eq_hermiteConstant`, `hermiteConstant_eq_sSup_posDef`,
  `optVolumeNormEigenvalue_one_div_eq_sSup_posDef`.
- **Table 1**:
  `laplaceEigenvalue_candBasis_one`, `volumeNormEigenvalue_candBasis_one`,
  `volumeNormEigenvalue_candBasis_one_d1`..`volumeNormEigenvalue_candBasis_one_d8`,
  `kissingNumber_candBasis_one`, `kissingNumber_candBasis_one_d1`..`kissingNumber_candBasis_one_d8`,
  `canonicalPackingDensity_candBasis_one_d1`..`canonicalPackingDensity_candBasis_one_d8`.
- **Remark 3.5 (Voronoi perfection and eutaxy)**:
  `IsPerfectForm`, `isPerfectForm_def`, `isPerfectForm_iff`, `IsEutacticForm`,
  `isEutacticForm_def`, `isEutacticForm_iff`, `isEutacticForm_implies_isStationaryPoint`,
  `voronoi_implies_necessary_conditions`.

## Source correspondence

- `main.tex` (, ,
  , Remark 3.5): all declarations above, proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open EuclideanGeometry Matrix MeasureTheory Metric Module UnitAddTorus
open scoped Real

namespace Papers.arxiv_2202_08351

/-! ### Section 1: Dual Lattice Submodule and Sphere-Packing Setup -/

section DualLatticeSetup

private lemma nontrivial_euclideanSpace_of_le {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd⟩) h
    simp at h0⟩

private lemma inv_transpose_det_ne_zero {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    B⁻¹ᵀ.det ≠ 0 := by
  rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero hB

private lemma mulVec_inv_transpose_injective {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    Function.Injective (fun z : Fin d → ℤ ↦ WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun i ↦ (z i : ℝ))) := by
  intro z₁ z₂ h
  have hmv : B⁻¹ᵀ *ᵥ (fun i ↦ (z₁ i : ℝ)) = B⁻¹ᵀ *ᵥ (fun i ↦ (z₂ i : ℝ)) :=
    congrArg WithLp.ofLp h
  have hmul : Bᵀ *ᵥ (B⁻¹ᵀ *ᵥ (fun i ↦ (z₁ i : ℝ))) = Bᵀ *ᵥ (B⁻¹ᵀ *ᵥ (fun i ↦ (z₂ i : ℝ))) :=
    congrArg (Bᵀ *ᵥ ·) hmv
  have hBt : Bᵀ * B⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),
      Matrix.transpose_one]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBt, Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  ext i
  exact Int.cast_injective (congrFun hmul i)

private lemma volume_real_ball_eq_euclideanUnitBall (d : ℕ) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [ConvexBody.volume_real_euclideanUnitBall, measureReal_def]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ by
        rw [Metric.mem_ball, Subsingleton.elim x 0, dist_self]
        exact zero_lt_one
    have hvol : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      have hpre := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        (s := (Set.univ : Set (EuclideanSpace ℝ (Fin 0)))) MeasurableSet.univ.nullMeasurableSet
      rw [Set.preimage_univ] at hpre
      rw [← hpre, show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) by simp,
        MeasureTheory.volume_pi, Measure.pi_pi]
      simp
    simp [hball, hvol]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [EuclideanSpace.volume_ball (Fin d) (0 : EuclideanSpace ℝ (Fin d)) (1 : ℝ)]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
    have hpow : √Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg,
        one_div_mul_eq_div]
    rw [hpow, ENNReal.toReal_ofReal]
    exact div_nonneg (Real.rpow_nonneg Real.pi_nonneg _)
      (Real.Gamma_pos_of_pos (by positivity)).le

/-- The dual lattice $\Gamma_B^* = B^{-\top}\mathbb{Z}^d$ as a $\mathbb{Z}$-submodule of
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def dualLatticeSubmodule {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  B⁻¹ᵀ.euclideanColLattice

/-- Definitional unfolding of `dualLatticeSubmodule`. -/
theorem dualLatticeSubmodule_def {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    dualLatticeSubmodule B = B⁻¹ᵀ.euclideanColLattice := by rfl

/-- Span characterization of `dualLatticeSubmodule`. -/
theorem dualLatticeSubmodule_eq_span {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    dualLatticeSubmodule B =
      Submodule.span ℤ (Set.range fun i : Fin d ↦ WithLp.toLp 2 (B⁻¹ᵀ.col i)) := by
  rw [dualLatticeSubmodule_def, Matrix.euclideanColLattice_def]

/-- Membership characterization of `dualLatticeSubmodule`. -/
@[simp]
theorem mem_dualLatticeSubmodule_iff {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ dualLatticeSubmodule B ↔
      ∃ z : Fin d → ℤ, WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun i ↦ (z i : ℝ)) = x := by
  rw [dualLatticeSubmodule_def, Matrix.mem_euclideanColLattice_iff]

/-- For invertible `B`, `dualLatticeSubmodule B` has the discrete topology. -/
theorem discreteTopology_dualLatticeSubmodule {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) : DiscreteTopology (dualLatticeSubmodule B) :=
  Matrix.discreteTopology_euclideanColLattice (inv_transpose_det_ne_zero hB)

/-- For invertible `B`, `dualLatticeSubmodule B` is a full-rank `ℤ`-lattice in `ℝ^d`. -/
theorem isZLattice_dualLatticeSubmodule {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) [DiscreteTopology (dualLatticeSubmodule B)] :
    IsZLattice ℝ (dualLatticeSubmodule B) := by
  have : DiscreteTopology B⁻¹ᵀ.euclideanColLattice :=
    Matrix.discreteTopology_euclideanColLattice (inv_transpose_det_ne_zero hB)
  exact Matrix.isZLattice_euclideanColLattice (inv_transpose_det_ne_zero hB)

/-- The covolume of the dual lattice $\Gamma_B^*$ is $|\det B|^{-1}$. -/
theorem covolume_dualLatticeSubmodule {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    ZLattice.covolume (dualLatticeSubmodule B) volume = |B.det|⁻¹ := by
  rw [dualLatticeSubmodule_def, Matrix.covolume_euclideanColLattice (inv_transpose_det_ne_zero hB),
    Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv]

/-- Every discrete full-rank `ℤ`-lattice in `ℝ^d` is `dualLatticeSubmodule B` for some invertible
matrix `B`. -/
theorem exists_dualLatticeSubmodule_eq {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, B.det ≠ 0 ∧ dualLatticeSubmodule B = L := by
  let b' : Basis (Fin d) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L,
        finrank_euclideanSpace_fin, Fintype.card_fin]))
  let bR : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := b'.ofZLatticeBasis ℝ L
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ (bR j).ofLp i
  have hM_col : ∀ j : Fin d, WithLp.toLp 2 (M.col j) = bR j := fun j ↦ by
    ext i; simp [M, Matrix.col_apply]
  have hML : M.euclideanColLattice = L := by
    rw [Matrix.euclideanColLattice_def,
      show (fun j : Fin d ↦ WithLp.toLp 2 (M.col j)) = ⇑bR from funext hM_col,
      b'.ofZLatticeBasis_span ℝ L]
  have hM_det : M.det ≠ 0 := by
    let N : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun k j ↦ bR.repr (WithLp.toLp 2 (Pi.single j (1 : ℝ))) k
    have hMN : M * N = 1 := by
      ext i j
      have hrep := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i)
        (bR.sum_repr (WithLp.toLp 2 (Pi.single j (1 : ℝ))))
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hrep
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hsum : ∑ k : Fin d, M i k * N k j =
          ∑ k : Fin d, bR.repr (WithLp.toLp 2 (Pi.single j (1 : ℝ))) k * (bR k).ofLp i :=
        Finset.sum_congr rfl fun k _ ↦ by simp [M, N, mul_comm]
      rw [hsum, hrep]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    intro h0
    have h1 := congrArg Matrix.det hMN
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  refine ⟨M⁻¹ᵀ, inv_transpose_det_ne_zero hM_det, ?_⟩
  have hinv : (M⁻¹ᵀ)⁻¹ᵀ = M := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM_det)]
  rw [dualLatticeSubmodule_def, hinv, hML]

/-- For any discrete full-rank `ℤ`-lattice in `ℝ^d` (`1 ≤ d`), `ZLattice.minNorm` coincides with
the first Euclidean successive minimum. -/
theorem minNorm_eq_successiveMin_zero {d : ℕ} (hd : 1 ≤ d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.minNorm L =
      ZLattice.successiveMin L (ConvexBody.euclideanUnitBall d) ⟨0, by simp; omega⟩ := by
  have := nontrivial_euclideanSpace_of_le hd
  have hd_pos : 0 < d := hd
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hvL, hv0, hvn⟩ :=
      ZLattice.exists_norm_eq_successiveMin_zero_euclideanUnitBall L hd_pos
    exact hvn ▸ ZLattice.minNorm_le_norm hvL hv0
  · exact ZLattice.norm_minVector L ▸
      ZLattice.successiveMin_zero_euclideanUnitBall_le_norm L hd_pos
        (ZLattice.minVector_mem L) (ZLattice.minVector_ne_zero L)

/-- The minimal nonzero norm of `dualLatticeSubmodule B` is `√(λ₁(T_B) / (4π²))`. -/
theorem minNorm_dualLatticeSubmodule {d : ℕ} (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    ZLattice.minNorm (dualLatticeSubmodule B) =
      Real.sqrt (TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 /
        (4 * Real.pi ^ 2)) := by
  have := nontrivial_euclideanSpace_of_le hd
  have _ : DiscreteTopology (dualLatticeSubmodule B) := discreteTopology_dualLatticeSubmodule hB
  have _ : IsZLattice ℝ (dualLatticeSubmodule B) := isZLattice_dualLatticeSubmodule hB
  have hpi4 : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  refine le_antisymm ?_ ?_
  · obtain ⟨n, hn, hfreq⟩ := exists_ne_zero_latticeFreq_eq_laplaceEigenvalue_one hd hB
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun i ↦ (n i : ℝ))
    have hxL : x ∈ dualLatticeSubmodule B := (mem_dualLatticeSubmodule_iff B x).mpr ⟨n, rfl⟩
    have hx0 : x ≠ 0 := by
      intro h0
      have hpos := latticeFreq_pos hB hn
      rw [latticeFreq_def, show WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun i ↦ (n i : ℝ)) = 0 from h0] at hpos
      simp at hpos
    have hnorm : ‖x‖ = Real.sqrt
        (TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 /
          (4 * Real.pi ^ 2)) := by
      rw [← hfreq, latticeFreq_def, mul_div_cancel_left₀ _ hpi4.ne',
        Real.sqrt_sq (norm_nonneg x)]
    exact hnorm ▸ ZLattice.minNorm_le_norm hxL hx0
  · have _ : DiscreteTopology (dualLatticeSubmodule B) := discreteTopology_dualLatticeSubmodule hB
    have _ : IsZLattice ℝ (dualLatticeSubmodule B) := isZLattice_dualLatticeSubmodule hB
    refine (ZLattice.le_minNorm_iff (dualLatticeSubmodule B)).mpr fun x hxL hx0 ↦ ?_
    obtain ⟨n, rfl⟩ := (mem_dualLatticeSubmodule_iff B x).mp hxL
    have hn : n ≠ 0 := by
      intro h0; apply hx0; subst h0
      have hz : (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by ext i; simp
      rw [hz, mulVec_zero]; rfl
    have hle := laplaceEigenvalue_latticeTorus_one_le hB hn
    rw [latticeFreq_def] at hle
    have hdiv : TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 /
        (4 * Real.pi ^ 2) ≤ ‖WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun i ↦ (n i : ℝ))‖ ^ 2 :=
      (div_le_iff₀ hpi4).mpr (by linarith)
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- The first Euclidean successive minimum of `dualLatticeSubmodule B` is `√(λ₁(T_B) / (4π²))`. -/
theorem successiveMin_zero_dualLatticeSubmodule {d : ℕ} (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    ZLattice.successiveMin (dualLatticeSubmodule B) (ConvexBody.euclideanUnitBall d)
        ⟨0, by simp; omega⟩ =
      Real.sqrt (TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 /
        (4 * Real.pi ^ 2)) := by
  have _ : DiscreteTopology (dualLatticeSubmodule B) := discreteTopology_dualLatticeSubmodule hB
  have _ : IsZLattice ℝ (dualLatticeSubmodule B) := isZLattice_dualLatticeSubmodule hB
  rw [← minNorm_eq_successiveMin_zero hd (dualLatticeSubmodule B),
    minNorm_dualLatticeSubmodule hd hB]

private lemma packingRadius_eq_minNorm_div_two {d : ℕ} (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    Real.sqrt (TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 /
        (16 * Real.pi ^ 2)) =
      ZLattice.minNorm (dualLatticeSubmodule B) / 2 := by
  rw [minNorm_dualLatticeSubmodule hd hB]
  have hlam : 0 ≤ TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 :=
    (laplaceEigenvalue_latticeTorus_one_pos hd hB).le
  rw [show TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 /
      (16 * Real.pi ^ 2) =
    (TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 /
      (4 * Real.pi ^ 2)) / 4 by ring,
    Real.sqrt_div (div_nonneg hlam (by positivity)),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Balls of radius `ρ = √(λ₁(T_B) / (16π²))` centered on `dualLatticeSubmodule B` form a
Euclidean sphere packing. -/
theorem isSpherePacking_dualLatticeSubmodule {d : ℕ} (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    EuclideanGeometry.IsSpherePacking
      (Real.sqrt (TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 /
        (16 * Real.pi ^ 2)))
      (dualLatticeSubmodule B : Set (EuclideanSpace ℝ (Fin d))) := by
  have := nontrivial_euclideanSpace_of_le hd
  have _ : DiscreteTopology (dualLatticeSubmodule B) := discreteTopology_dualLatticeSubmodule hB
  have _ : IsZLattice ℝ (dualLatticeSubmodule B) := isZLattice_dualLatticeSubmodule hB
  rw [packingRadius_eq_minNorm_div_two hd hB]
  exact ZLattice.isSpherePacking_minNorm_div_two (dualLatticeSubmodule B)

end DualLatticeSetup

/-! ### Section 2: Lemma 1.1 (Sphere-Packing Equivalence) -/

section SpherePackingEquivalence

/-- **Lemma 1.1 (, first part)**:
$\Lambda_{1,d}(B) = 16\pi^2 \omega_d^{-2/d} \mathcal{P}(B^*)^{2/d}$. -/
theorem volumeNormEigenvalue_one_eq_packingDensity {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    volumeNormEigenvalue 1 B =
      16 * Real.pi ^ 2 *
        (MeasureTheory.volume.real
          (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d)))) ^ (-(2 : ℝ) / d) *
        (ZLattice.canonicalPackingDensity (dualLatticeSubmodule B)) ^ ((2 : ℝ) / d) := by
  have _ : DiscreteTopology (dualLatticeSubmodule B) := discreteTopology_dualLatticeSubmodule hB
  have _ : IsZLattice ℝ (dualLatticeSubmodule B) := isZLattice_dualLatticeSubmodule hB
  have hd_pos : 0 < d := hd
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hω_pos : 0 < volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) :=
    ConvexBody.volume_real_euclideanUnitBall_pos d
  have habs_pos : 0 < |B.det| := abs_pos.mpr hB
  have hlam_pos : 0 < TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 :=
    laplaceEigenvalue_latticeTorus_one_pos hd hB
  set ρ := Real.sqrt (TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 /
    (16 * Real.pi ^ 2))
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (div_pos hlam_pos (by positivity))
  have hρ_sq : ρ ^ 2 = TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 /
      (16 * Real.pi ^ 2) := Real.sq_sqrt (div_nonneg hlam_pos.le (by positivity))
  have hP : ZLattice.canonicalPackingDensity (dualLatticeSubmodule B) =
      ρ ^ d * volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) *
        |B.det| := by
    rw [ZLattice.canonicalPackingDensity_eq_mul_volume_unitBall hd_pos (dualLatticeSubmodule B),
      ← packingRadius_eq_minNorm_div_two hd hB, volume_real_ball_eq_euclideanUnitBall,
      covolume_dualLatticeSubmodule hB, div_inv_eq_mul]
  rw [hP, Real.mul_rpow (mul_nonneg (pow_nonneg hρ_pos.le d) hω_pos.le) habs_pos.le,
    Real.mul_rpow (pow_nonneg hρ_pos.le d) hω_pos.le,
    ← Real.rpow_natCast ρ d, ← Real.rpow_mul hρ_pos.le,
    show (d : ℝ) * ((2 : ℝ) / d) = 2 by field_simp [hd_ne],
    Real.rpow_two, hρ_sq, volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det 1 hB]
  have hω_cancel :
      (volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d)))) ^
          (-(2 : ℝ) / d) *
        (volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d)))) ^
          ((2 : ℝ) / d) = 1 := by
    rw [← Real.rpow_add hω_pos, show -(2 : ℝ) / d + (2 : ℝ) / d = 0 by ring, Real.rpow_zero]
  have hpi16 : (16 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  calc TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 *
        |B.det| ^ ((2 : ℝ) / d)
      = 16 * Real.pi ^ 2 * 1 *
          (TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 /
            (16 * Real.pi ^ 2)) * |B.det| ^ ((2 : ℝ) / d) := by field_simp [hpi16]
    _ = 16 * Real.pi ^ 2 *
          ((volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d)))) ^
            (-(2 : ℝ) / d) *
          (volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d)))) ^
            ((2 : ℝ) / d)) *
          (TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 /
            (16 * Real.pi ^ 2)) * |B.det| ^ ((2 : ℝ) / d) := by rw [hω_cancel]
    _ = _ := by ring

/-- **Lemma 1.1 (, second part)**: the kissing number $\tau(B^*)$ of the dual
lattice sphere packing equals the multiplicity of $\lambda_1(T_B)$. -/
theorem kissingNumber_eq_multiplicity_one {d : ℕ} (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    (EuclideanGeometry.contactNeighbors
        (Real.sqrt (TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 /
          (16 * Real.pi ^ 2)))
        (dualLatticeSubmodule B : Set (EuclideanSpace ℝ (Fin d))) 0).ncard =
      {k : ℕ | TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k =
        TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1}.ncard := by
  have := nontrivial_euclideanSpace_of_le hd
  have _ : DiscreteTopology (dualLatticeSubmodule B) := discreteTopology_dualLatticeSubmodule hB
  have _ : IsZLattice ℝ (dualLatticeSubmodule B) := isZLattice_dualLatticeSubmodule hB
  rw [packingRadius_eq_minNorm_div_two hd hB,
    ZLattice.contactNeighbors_minNorm_div_two_zero (dualLatticeSubmodule B),
    ncard_laplaceEigenvalue_eq_latticeFreq_eq hd hB]
  let f : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun i ↦ (z i : ℝ))
  have hf_inj : Function.Injective f := mulVec_inv_transpose_injective hB
  have hpi4 : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  have hlam_nn : 0 ≤ TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 :=
    (laplaceEigenvalue_latticeTorus_one_pos hd hB).le
  have hmin_sq : ZLattice.minNorm (dualLatticeSubmodule B) ^ 2 =
      TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 /
        (4 * Real.pi ^ 2) := by
    rw [minNorm_dualLatticeSubmodule hd hB, Real.sq_sqrt (div_nonneg hlam_nn hpi4.le)]
  have himg : f '' {n : Fin d → ℤ | latticeFreq B n =
      TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1} =
      ZLattice.shell (dualLatticeSubmodule B) (ZLattice.minNorm (dualLatticeSubmodule B) ^ 2) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, ZLattice.mem_shell, mem_dualLatticeSubmodule_iff,
      hmin_sq]
    constructor
    · rintro ⟨n, hfreq, rfl⟩
      refine ⟨⟨n, rfl⟩, ?_⟩
      rw [← hfreq, latticeFreq_def, mul_div_cancel_left₀ _ hpi4.ne']
    · rintro ⟨⟨n, rfl⟩, hnorm⟩
      refine ⟨n, ?_, rfl⟩
      rw [latticeFreq_def, hnorm, mul_div_cancel₀ _ hpi4.ne']
  rw [← himg, Set.ncard_image_of_injective _ hf_inj]

/-- **Consequence of Lemma 1.1 (`main.tex:184`)**: an invertible basis `B` maximizes
`volumeNormEigenvalue 1` if and only if its dual lattice `dualLatticeSubmodule B` is a densest
Euclidean lattice sphere packing. -/
theorem isMax_volumeNormEigenvalue_one_iff_isDensestLattice {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    volumeNormEigenvalue 1 B = optVolumeNormEigenvalue 1 d ↔
      ZLattice.IsDensestLattice (dualLatticeSubmodule B) := by
  have _ : DiscreteTopology (dualLatticeSubmodule B) := discreteTopology_dualLatticeSubmodule hB
  have _ : IsZLattice ℝ (dualLatticeSubmodule B) := isZLattice_dualLatticeSubmodule hB
  have hd_pos : 0 < d := hd
  have hω_pos : 0 < volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) :=
    ConvexBody.volume_real_euclideanUnitBall_pos d
  have hC_pos : 0 < 16 * Real.pi ^ 2 *
      (volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d)))) ^
        (-(2 : ℝ) / d) := by positivity
  have hle_iff : ∀ A : Matrix (Fin d) (Fin d) ℝ, ∀ hA : A.det ≠ 0,
      volumeNormEigenvalue 1 A ≤ volumeNormEigenvalue 1 B ↔
        ZLattice.canonicalPackingDensity (dualLatticeSubmodule A) ≤
          ZLattice.canonicalPackingDensity (dualLatticeSubmodule B) := by
    intro A hA
    have _ : DiscreteTopology (dualLatticeSubmodule A) := discreteTopology_dualLatticeSubmodule hA
    have _ : IsZLattice ℝ (dualLatticeSubmodule A) := isZLattice_dualLatticeSubmodule hA
    rw [volumeNormEigenvalue_one_eq_packingDensity hd hA,
      volumeNormEigenvalue_one_eq_packingDensity hd hB, mul_le_mul_iff_right₀ hC_pos]
    have hPA := ZLattice.canonicalPackingDensity_pos hd_pos (dualLatticeSubmodule A)
    have hPB := ZLattice.canonicalPackingDensity_pos hd_pos (dualLatticeSubmodule B)
    have hexp : (0 : ℝ) < (2 : ℝ) / d := by positivity
    exact Real.rpow_le_rpow_iff hPA.le hPB.le hexp
  rw [ZLattice.isDensestLattice_iff]
  constructor
  · intro hopt L hdisc hlat
    obtain ⟨A, hA, hAL⟩ := exists_dualLatticeSubmodule_eq L
    rw [← hAL, ← hle_iff A hA, hopt]
    exact volumeNormEigenvalue_le_opt 1 hd hA
  · intro hmax
    refine le_antisymm (volumeNormEigenvalue_le_opt 1 hd hB) ?_
    rw [optVolumeNormEigenvalue_def]
    refine csSup_le ⟨volumeNormEigenvalue 1 B, B, hB, rfl⟩ ?_
    rintro r ⟨A, hA, rfl⟩
    have _ : DiscreteTopology (dualLatticeSubmodule A) := discreteTopology_dualLatticeSubmodule hA
    have _ : IsZLattice ℝ (dualLatticeSubmodule A) := isZLattice_dualLatticeSubmodule hA
    exact (hle_iff A hA).mpr (hmax (dualLatticeSubmodule A))

end SpherePackingEquivalence

/-! ### Section 3: Hermite's Constant Identity -/

section HermiteConstantIdentity

private lemma volumeNormEigenvalue_one_div_eq_hermiteRatio {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    volumeNormEigenvalue 1 B / (4 * Real.pi ^ 2) =
      ZLattice.successiveMin (dualLatticeSubmodule B) (ConvexBody.euclideanUnitBall d)
          ⟨0, by simp; omega⟩ ^ 2 /
        ZLattice.covolume (dualLatticeSubmodule B) volume ^ ((2 : ℝ) / d) := by
  have hpi4 : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  have hlam : 0 ≤ TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 :=
    (laplaceEigenvalue_latticeTorus_one_pos hd hB).le
  rw [volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det 1 hB,
    successiveMin_zero_dualLatticeSubmodule hd hB, Real.sq_sqrt (div_nonneg hlam hpi4.le),
    covolume_dualLatticeSubmodule hB, Real.inv_rpow (abs_nonneg B.det), div_inv_eq_mul,
    mul_div_right_comm]

/-- **Hermite's constant equals `Λ⋆_{1,d} / (4π²)`** (`main.tex:189-194`). -/
theorem optVolumeNormEigenvalue_one_div_eq_hermiteConstant {d : ℕ} (hd : 1 ≤ d) :
    optVolumeNormEigenvalue 1 d / (4 * Real.pi ^ 2) = ZLattice.hermiteConstant d := by
  have hd_pos : 0 < d := hd
  have hpi4 : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  refine le_antisymm ?_ ?_
  · rw [div_le_iff₀ hpi4, optVolumeNormEigenvalue_def]
    refine csSup_le ⟨volumeNormEigenvalue 1 (1 : Matrix (Fin d) (Fin d) ℝ), 1, by simp, rfl⟩ ?_
    rintro r ⟨B, hB, rfl⟩
    have _ : DiscreteTopology (dualLatticeSubmodule B) := discreteTopology_dualLatticeSubmodule hB
    have _ : IsZLattice ℝ (dualLatticeSubmodule B) := isZLattice_dualLatticeSubmodule hB
    rw [← div_le_iff₀ hpi4, volumeNormEigenvalue_one_div_eq_hermiteRatio hd hB]
    have hC : 0 < ZLattice.covolume (dualLatticeSubmodule B) volume ^ ((2 : ℝ) / d) :=
      Real.rpow_pos_of_pos (ZLattice.covolume_pos (dualLatticeSubmodule B) volume) _
    rw [div_le_iff₀ hC]
    exact ZLattice.successiveMin_zero_sq_le_hermiteConstant_mul_covolume hd_pos
      (dualLatticeSubmodule B)
  · rw [ZLattice.hermiteConstant_def, dite_eq_left hd_pos]
    refine csSup_le ?_ ?_
    · have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).det ≠ 0 := by simp
      have hdisc1 : DiscreteTopology (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice :=
        Matrix.discreteTopology_euclideanColLattice h1
      have hlat1 : IsZLattice ℝ (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice :=
        Matrix.isZLattice_euclideanColLattice h1
      exact ⟨_, (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice, hdisc1, hlat1, rfl⟩
    · rintro r ⟨L, hdisc, hlat, rfl⟩
      obtain ⟨B, hB, hBL⟩ := exists_dualLatticeSubmodule_eq L
      rw [← hBL, ← volumeNormEigenvalue_one_div_eq_hermiteRatio hd hB]
      exact div_le_div_of_nonneg_right (volumeNormEigenvalue_le_opt 1 hd hB) hpi4.le

private lemma sInf_posDef_eq_volumeNormEigenvalue_div {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    sInf {((fun i ↦ (v i : ℝ)) ⬝ᵥ (dualGram B *ᵥ fun i ↦ (v i : ℝ))) /
        (dualGram B).det ^ ((1 : ℝ) / d) | (v : Fin d → ℤ) (_ : v ≠ 0)} =
      volumeNormEigenvalue 1 B / (4 * Real.pi ^ 2) := by
  have hpi4 : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  have habs : 0 < |B.det| := abs_pos.mpr hB
  have hdetG : (dualGram B).det ^ ((1 : ℝ) / d) = (|B.det| ^ ((2 : ℝ) / d))⁻¹ := by
    rw [det_dualGram hB, ← sq_abs B.det, Real.inv_rpow (sq_nonneg |B.det|),
      ← Real.rpow_natCast |B.det| 2, ← Real.rpow_mul habs.le]
    congr 2; ring
  have hG_pos : 0 < (dualGram B).det ^ ((1 : ℝ) / d) := by
    rw [hdetG]; positivity
  have hfreq_eq : ∀ v : Fin d → ℤ,
      ((fun i ↦ (v i : ℝ)) ⬝ᵥ (dualGram B *ᵥ fun i ↦ (v i : ℝ))) /
          (dualGram B).det ^ ((1 : ℝ) / d) =
        latticeFreq B v * |B.det| ^ ((2 : ℝ) / d) / (4 * Real.pi ^ 2) := fun v ↦ by
    rw [hdetG, div_inv_eq_mul, latticeFreq_eq_dotProduct]
    field_simp [hpi4.ne']
  rw [volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det 1 hB]
  obtain ⟨v₀, hv₀, hfreq₀⟩ := exists_ne_zero_latticeFreq_eq_laplaceEigenvalue_one hd hB
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨v₀, hv₀, ?_⟩
    · rintro _ ⟨v, -, rfl⟩
      rw [hfreq_eq]
      exact div_nonneg (mul_nonneg (latticeFreq_nonneg B v) (by positivity)) hpi4.le
    · rw [hfreq_eq, hfreq₀]
  · refine le_csInf ⟨_, v₀, hv₀, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [hfreq_eq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (laplaceEigenvalue_latticeTorus_one_le hB hv) (by positivity))
      hpi4.le

private lemma exists_dualGram_eq_of_posDef {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosDef) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, B.det ≠ 0 ∧ dualGram B = G := by
  let L := hG.posSemidef.choleskyLower
  have hL_det : L.det ≠ 0 := by
    have hLsq : L.det ^ 2 = G.det := by
      rw [sq]; nth_rw 1 [← Matrix.det_transpose L]
      rw [← Matrix.det_mul, hG.posSemidef.transpose_choleskyLower_mul_self]
    intro h0; rw [h0, zero_pow two_ne_zero] at hLsq; linarith [hG.det_pos]
  let B : Matrix (Fin d) (Fin d) ℝ := L⁻¹ᵀ
  have hB_det : B.det ≠ 0 := inv_transpose_det_ne_zero hL_det
  refine ⟨B, hB_det, ?_⟩
  have hLt_unit : IsUnit Lᵀ.det :=
    isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hL_det)
  have hBinv : B⁻¹ = Lᵀ := by
    dsimp only [B]
    rw [Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _ hLt_unit]
  rw [dualGram_def, hBinv, Matrix.transpose_transpose]
  exact hG.posSemidef.transpose_choleskyLower_mul_self

/-- **Quadratic-form formulation of Hermite's constant**: $\gamma_d$ is the supremum over
positive-definite matrices $G \in \mathcal{S}^d_{>0}$ of
$\inf_{v \in \mathbb{Z}^d \setminus \{0\}} v^\top G v / (\det G)^{1/d}$. -/
theorem hermiteConstant_eq_sSup_posDef {d : ℕ} (hd : 1 ≤ d) :
    ZLattice.hermiteConstant d =
      sSup {r : ℝ | ∃ G : Matrix (Fin d) (Fin d) ℝ, G.PosDef ∧
        r = sInf {((fun i ↦ (v i : ℝ)) ⬝ᵥ (G *ᵥ fun i ↦ (v i : ℝ))) /
          G.det ^ ((1 : ℝ) / d) | (v : Fin d → ℤ) (_ : v ≠ 0)}} := by
  rw [← optVolumeNormEigenvalue_one_div_eq_hermiteConstant hd]
  have hpi4 : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  refine le_antisymm ?_ ?_
  · rw [div_le_iff₀ hpi4, optVolumeNormEigenvalue_def]
    refine csSup_le ⟨volumeNormEigenvalue 1 (1 : Matrix (Fin d) (Fin d) ℝ), 1, by simp, rfl⟩ ?_
    rintro r ⟨B, hB, rfl⟩
    rw [← div_le_iff₀ hpi4]
    refine le_csSup ?_ ⟨dualGram B, posDef_dualGram hB,
      (sInf_posDef_eq_volumeNormEigenvalue_div hd hB).symm⟩
    refine ⟨optVolumeNormEigenvalue 1 d / (4 * Real.pi ^ 2), ?_⟩
    rintro s ⟨G, hG, rfl⟩
    obtain ⟨A, hA, rfl⟩ := exists_dualGram_eq_of_posDef hG
    rw [sInf_posDef_eq_volumeNormEigenvalue_div hd hA]
    exact div_le_div_of_nonneg_right (volumeNormEigenvalue_le_opt 1 hd hA) hpi4.le
  · refine csSup_le ?_ ?_
    · refine ⟨_, (1 : Matrix (Fin d) (Fin d) ℝ), ?_, rfl⟩
      have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = dualGram (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [dualGram_def, inv_one, Matrix.transpose_one, mul_one]
      rw [h1]
      exact posDef_dualGram (by simp)
    · rintro r ⟨G, hG, rfl⟩
      obtain ⟨B, hB, rfl⟩ := exists_dualGram_eq_of_posDef hG
      rw [sInf_posDef_eq_volumeNormEigenvalue_div hd hB]
      exact div_le_div_of_nonneg_right (volumeNormEigenvalue_le_opt 1 hd hB) hpi4.le

/-- **Equation `(Hermite)` (`main.tex:189-192`)**:
$\Lambda^\star_{1,d} / (4\pi^2) = \sup_{G \in \mathcal{S}^d_{>0}} \inf_{v \in \mathbb{Z}^d
\setminus \{0\}} v^\top G v / (\det G)^{1/d}$. -/
theorem optVolumeNormEigenvalue_one_div_eq_sSup_posDef {d : ℕ} (hd : 1 ≤ d) :
    optVolumeNormEigenvalue 1 d / (4 * Real.pi ^ 2) =
      sSup {r : ℝ | ∃ G : Matrix (Fin d) (Fin d) ℝ, G.PosDef ∧
        r = sInf {((fun i ↦ (v i : ℝ)) ⬝ᵥ (G *ᵥ fun i ↦ (v i : ℝ))) /
          G.det ^ ((1 : ℝ) / d) | (v : Fin d → ℤ) (_ : v ≠ 0)}} := by
  rw [optVolumeNormEigenvalue_one_div_eq_hermiteConstant hd, hermiteConstant_eq_sSup_posDef hd]

end HermiteConstantIdentity

/-! ### Section 4: Table 1 -/

section TableOne

private lemma candHalfMultK12_pos {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    0 < candHalfMultK12 d := by
  interval_cases d <;> simp [candHalfMultK12_def]

/-- For every $1 \le d \le 8$, the principal Laplacian eigenvalue of the candidate torus
$T^\circ_{1,d}$ is $\lambda_1(T^\circ_{1,d}) = 32\pi^2$. -/
theorem laplaceEigenvalue_candBasis_one {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    TauCeti.Manifold.laplaceEigenvalue (TorusModel d)
      (LatticeFlatTorus (candBasis_det_ne_zero (le_refl 1) hd1 hd8)) 1 = 32 * Real.pi ^ 2 := by
  have hB := candBasis_det_ne_zero (le_refl 1) hd1 hd8
  have hfreq : ∀ w : Fin d → ℤ,
      latticeFreq (candBasis 1 d) w =
        4 * Real.pi ^ 2 * ((w ⬝ᵥ (candGramInt 1 d *ᵥ w) : ℤ) : ℝ) := fun w ↦ by
    rw [latticeFreq_def, norm_sq_toLp_candBasis_inv_transpose_mulVec (le_refl 1) hd1 hd8 w]
  refine le_antisymm ?_ ?_
  · let w : Fin d → ℤ := lattVecsK12Dim d hd1 hd8 ⟨0, candHalfMultK12_pos hd1 hd8⟩
    have hquad : w ⬝ᵥ (candGramInt 1 d *ᵥ w) = 8 := by
      have h := (candGramInt_eq_two_K_iff_k12 (le_refl 1) (by decide) hd1 hd8 w).mpr
        ⟨⟨0, candHalfMultK12_pos hd1 hd8⟩, Or.inl rfl⟩
      rw [kappa_one] at h; norm_num at h; exact h
    have hw_ne : w ≠ 0 := by
      intro h0; rw [h0, mulVec_zero, dotProduct_zero] at hquad; omega
    calc TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1
        ≤ latticeFreq (candBasis 1 d) w := laplaceEigenvalue_latticeTorus_one_le hB hw_ne
      _ = 32 * Real.pi ^ 2 := by rw [hfreq, hquad]; push_cast; ring
  · refine (le_laplaceEigenvalue_latticeTorus_one_iff hd1 hB _).mp fun w hw ↦ ?_
    have h8 : (8 : ℝ) ≤ ((w ⬝ᵥ (candGramInt 1 d *ᵥ w) : ℤ) : ℝ) := by
      exact_mod_cast dotProduct_candGramInt_ge_eight (le_refl 1) hd1 hd8 hw
    rw [hfreq]; nlinarith [Real.pi_pos]

private lemma abs_det_candBasis_inv {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    |(candBasis 1 d).det|⁻¹ = Real.sqrt (candGram 1 d).det := by
  have hB := candBasis_det_ne_zero (le_refl 1) hd1 hd8
  have hdet : (candGram 1 d).det = (|(candBasis 1 d).det|⁻¹) ^ 2 := by
    have h1 := congrArg Matrix.det (candBasis_inv_mul_inv_transpose (le_refl 1) hd1 hd8)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at h1
    rw [← h1, inv_pow, sq_abs, sq]
    ring
  rw [hdet, Real.sqrt_sq (inv_nonneg.mpr (abs_nonneg _))]

/-- Closed-form expression for `volumeNormEigenvalue 1 (candBasis 1 d)` (`1 ≤ d ≤ 8`). -/
theorem volumeNormEigenvalue_candBasis_one {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    volumeNormEigenvalue 1 (candBasis 1 d) =
      8 * Real.pi ^ 2 * (kappa 1 : ℝ) ^ 2 * (candGram 1 d).det ^ (-(1 : ℝ) / d) := by
  have hB := candBasis_det_ne_zero (le_refl 1) hd1 hd8
  have habs : 0 < |(candBasis 1 d).det| := abs_pos.mpr hB
  have hdet : (candGram 1 d).det = |(candBasis 1 d).det| ^ (-2 : ℝ) := by
    have h1 := congrArg Matrix.det (candBasis_inv_mul_inv_transpose (le_refl 1) hd1 hd8)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at h1
    have hsq : ((candBasis 1 d).det)⁻¹ * ((candBasis 1 d).det)⁻¹ =
        (|(candBasis 1 d).det| ^ (2 : ℕ))⁻¹ := by
      rw [sq_abs]; ring
    rw [← h1, hsq, ← Real.rpow_natCast |(candBasis 1 d).det| 2,
      ← Real.rpow_neg habs.le, Nat.cast_ofNat]
  rw [volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det 1 hB,
    laplaceEigenvalue_candBasis_one hd1 hd8, hdet, ← Real.rpow_mul habs.le,
    show (-2 : ℝ) * (-(1 : ℝ) / d) = (2 : ℝ) / d by ring, kappa_one]
  push_cast; ring

/-- Table 1 (`d = 1`): $\Lambda_{1,1}(B^\circ_{1,1}) = 4\pi^2$. -/
theorem volumeNormEigenvalue_candBasis_one_d1 :
    volumeNormEigenvalue 1 (candBasis 1 1) = 4 * Real.pi ^ 2 := by
  rw [volumeNormEigenvalue_candBasis_one (by decide) (by decide)]
  simp only [Nat.cast_one]
  exact candLamFormula_k1_d1

/-- Table 1 (`d = 2`): $\Lambda_{1,2}(B^\circ_{1,2}) = 8\pi^2 / \sqrt{3}$. -/
theorem volumeNormEigenvalue_candBasis_one_d2 :
    volumeNormEigenvalue 1 (candBasis 1 2) = 8 * Real.pi ^ 2 / √3 := by
  rw [volumeNormEigenvalue_candBasis_one (by decide) (by decide)]
  simp only [Nat.cast_ofNat]
  exact candLamFormula_k1_d2

/-- Table 1 (`d = 3`): $\Lambda_{1,3}(B^\circ_{1,3}) = 4\pi^2 \cdot 2^{1/3}$. -/
theorem volumeNormEigenvalue_candBasis_one_d3 :
    volumeNormEigenvalue 1 (candBasis 1 3) = 4 * Real.pi ^ 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [volumeNormEigenvalue_candBasis_one (by decide) (by decide)]
  simp only [Nat.cast_ofNat]
  exact candLamFormula_k1_d3

/-- Table 1 (`d = 4`): $\Lambda_{1,4}(B^\circ_{1,4}) = 4\pi^2 \sqrt{2}$. -/
theorem volumeNormEigenvalue_candBasis_one_d4 :
    volumeNormEigenvalue 1 (candBasis 1 4) = 4 * Real.pi ^ 2 * √2 := by
  rw [volumeNormEigenvalue_candBasis_one (by decide) (by decide)]
  simp only [Nat.cast_ofNat]
  exact candLamFormula_k1_d4

/-- Table 1 (`d = 5`): $\Lambda_{1,5}(B^\circ_{1,5}) = 4\pi^2 \cdot 2^{3/5}$. -/
theorem volumeNormEigenvalue_candBasis_one_d5 :
    volumeNormEigenvalue 1 (candBasis 1 5) = 4 * Real.pi ^ 2 * (2 : ℝ) ^ ((3 : ℝ) / 5) := by
  rw [volumeNormEigenvalue_candBasis_one (by decide) (by decide)]
  simp only [Nat.cast_ofNat]
  exact candLamFormula_k1_d5

/-- Table 1 (`d = 6`): $\Lambda_{1,6}(B^\circ_{1,6}) = 8\pi^2 \cdot 3^{-1/6}$. -/
theorem volumeNormEigenvalue_candBasis_one_d6 :
    volumeNormEigenvalue 1 (candBasis 1 6) = 8 * Real.pi ^ 2 * (3 : ℝ) ^ (-(1 : ℝ) / 6) := by
  rw [volumeNormEigenvalue_candBasis_one (by decide) (by decide)]
  simp only [Nat.cast_ofNat]
  exact candLamFormula_k1_d6

/-- Table 1 (`d = 7`): $\Lambda_{1,7}(B^\circ_{1,7}) = 4\pi^2 \cdot 2^{6/7}$. -/
theorem volumeNormEigenvalue_candBasis_one_d7 :
    volumeNormEigenvalue 1 (candBasis 1 7) = 4 * Real.pi ^ 2 * (2 : ℝ) ^ ((6 : ℝ) / 7) := by
  rw [volumeNormEigenvalue_candBasis_one (by decide) (by decide)]
  simp only [Nat.cast_ofNat]
  exact candLamFormula_k1_d7

/-- Table 1 (`d = 8`): $\Lambda_{1,8}(B^\circ_{1,8}) = 8\pi^2$. -/
theorem volumeNormEigenvalue_candBasis_one_d8 :
    volumeNormEigenvalue 1 (candBasis 1 8) = 8 * Real.pi ^ 2 := by
  rw [volumeNormEigenvalue_candBasis_one (by decide) (by decide)]
  simp only [Nat.cast_ofNat]
  exact candLamFormula_k1_d8

/-- Kissing number formula for the candidate dual lattices in dimensions $1 \le d \le 8$:
`τ((candBasis 1 d)*) = 2 * candHalfMultK12 d`. -/
theorem kissingNumber_candBasis_one {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    (EuclideanGeometry.contactNeighbors
        (Real.sqrt (TauCeti.Manifold.laplaceEigenvalue (TorusModel d)
          (LatticeFlatTorus (candBasis_det_ne_zero (le_refl 1) hd1 hd8)) 1 / (16 * Real.pi ^ 2)))
        (dualLatticeSubmodule (candBasis 1 d) : Set (EuclideanSpace ℝ (Fin d))) 0).ncard =
      2 * candHalfMultK12 d := by
  have hB := candBasis_det_ne_zero (le_refl 1) hd1 hd8
  rw [kissingNumber_eq_multiplicity_one hd1 hB, ncard_laplaceEigenvalue_eq_latticeFreq_eq hd1 hB,
    laplaceEigenvalue_candBasis_one hd1 hd8]
  have hset : {n : Fin d → ℤ | latticeFreq (candBasis 1 d) n = 32 * Real.pi ^ 2} =
      {w : Fin d → ℤ | w ⬝ᵥ (candGramInt 1 d *ᵥ w) = 2 * (kappa 1 : ℤ) ^ 2} := by
    ext w
    simp only [Set.mem_ofPred_eq, latticeFreq_def,
      norm_sq_toLp_candBasis_inv_transpose_mulVec (le_refl 1) hd1 hd8 w, kappa_one]
    have hpi4 : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    constructor
    · intro h
      have h8 : ((w ⬝ᵥ (candGramInt 1 d *ᵥ w) : ℤ) : ℝ) = (8 : ℝ) := by
        apply mul_left_cancel₀ hpi4; linarith
      exact_mod_cast h8
    · intro h
      have h8 : w ⬝ᵥ (candGramInt 1 d *ᵥ w) = 8 := by norm_num at h; exact h
      rw [h8]; push_cast; ring
  rw [hset, ncard_candGramInt_eq_two_K_k12 (le_refl 1) (by decide) hd1 hd8]

/-- Table 1 (`d = 1`): kissing number of $A_1$ is `2`. -/
theorem kissingNumber_candBasis_one_d1 :
    (EuclideanGeometry.contactNeighbors
        (Real.sqrt (TauCeti.Manifold.laplaceEigenvalue (TorusModel 1)
          (LatticeFlatTorus (candBasis_det_ne_zero (d :=
            1) (le_refl 1) (by decide) (by decide))) 1 /
          (16 * Real.pi ^ 2)))
        (dualLatticeSubmodule (candBasis 1 1) : Set (EuclideanSpace ℝ (Fin 1))) 0).ncard = 2 := by
  exact (kissingNumber_candBasis_one (d := 1) (by decide) (by decide)).trans rfl

/-- Table 1 (`d = 2`): kissing number of $A_2$ is `6`. -/
theorem kissingNumber_candBasis_one_d2 :
    (EuclideanGeometry.contactNeighbors
        (Real.sqrt (TauCeti.Manifold.laplaceEigenvalue (TorusModel 2)
          (LatticeFlatTorus (candBasis_det_ne_zero (d :=
            2) (le_refl 1) (by decide) (by decide))) 1 /
          (16 * Real.pi ^ 2)))
        (dualLatticeSubmodule (candBasis 1 2) : Set (EuclideanSpace ℝ (Fin 2))) 0).ncard = 6 := by
  exact (kissingNumber_candBasis_one (d := 2) (by decide) (by decide)).trans rfl

/-- Table 1 (`d = 3`): kissing number of $A_3 = D_3$ is `12`. -/
theorem kissingNumber_candBasis_one_d3 :
    (EuclideanGeometry.contactNeighbors
        (Real.sqrt (TauCeti.Manifold.laplaceEigenvalue (TorusModel 3)
          (LatticeFlatTorus (candBasis_det_ne_zero (d :=
            3) (le_refl 1) (by decide) (by decide))) 1 /
          (16 * Real.pi ^ 2)))
        (dualLatticeSubmodule (candBasis 1 3) : Set (EuclideanSpace ℝ (Fin 3))) 0).ncard = 12 := by
  exact (kissingNumber_candBasis_one (d := 3) (by decide) (by decide)).trans rfl

/-- Table 1 (`d = 4`): kissing number of $D_4$ is `24`. -/
theorem kissingNumber_candBasis_one_d4 :
    (EuclideanGeometry.contactNeighbors
        (Real.sqrt (TauCeti.Manifold.laplaceEigenvalue (TorusModel 4)
          (LatticeFlatTorus (candBasis_det_ne_zero (d :=
            4) (le_refl 1) (by decide) (by decide))) 1 /
          (16 * Real.pi ^ 2)))
        (dualLatticeSubmodule (candBasis 1 4) : Set (EuclideanSpace ℝ (Fin 4))) 0).ncard = 24 := by
  exact (kissingNumber_candBasis_one (d := 4) (by decide) (by decide)).trans rfl

/-- Table 1 (`d = 5`): kissing number of $D_5$ is `40`. -/
theorem kissingNumber_candBasis_one_d5 :
    (EuclideanGeometry.contactNeighbors
        (Real.sqrt (TauCeti.Manifold.laplaceEigenvalue (TorusModel 5)
          (LatticeFlatTorus (candBasis_det_ne_zero (d :=
            5) (le_refl 1) (by decide) (by decide))) 1 /
          (16 * Real.pi ^ 2)))
        (dualLatticeSubmodule (candBasis 1 5) : Set (EuclideanSpace ℝ (Fin 5))) 0).ncard = 40 := by
  exact (kissingNumber_candBasis_one (d := 5) (by decide) (by decide)).trans rfl

/-- Table 1 (`d = 6`): kissing number of $E_6$ is `72`. -/
theorem kissingNumber_candBasis_one_d6 :
    (EuclideanGeometry.contactNeighbors
        (Real.sqrt (TauCeti.Manifold.laplaceEigenvalue (TorusModel 6)
          (LatticeFlatTorus (candBasis_det_ne_zero (d :=
            6) (le_refl 1) (by decide) (by decide))) 1 /
          (16 * Real.pi ^ 2)))
        (dualLatticeSubmodule (candBasis 1 6) : Set (EuclideanSpace ℝ (Fin 6))) 0).ncard = 72 := by
  exact (kissingNumber_candBasis_one (d := 6) (by decide) (by decide)).trans rfl

/-- Table 1 (`d = 7`): kissing number of $E_7$ is `126`. -/
theorem kissingNumber_candBasis_one_d7 :
    (EuclideanGeometry.contactNeighbors
        (Real.sqrt (TauCeti.Manifold.laplaceEigenvalue (TorusModel 7)
          (LatticeFlatTorus (candBasis_det_ne_zero (d :=
            7) (le_refl 1) (by decide) (by decide))) 1 /
          (16 * Real.pi ^ 2)))
        (dualLatticeSubmodule (candBasis 1 7) : Set (EuclideanSpace ℝ (Fin 7))) 0).ncard = 126 := by
  exact (kissingNumber_candBasis_one (d := 7) (by decide) (by decide)).trans rfl

/-- Table 1 (`d = 8`): kissing number of $E_8$ is `240`. -/
theorem kissingNumber_candBasis_one_d8 :
    (EuclideanGeometry.contactNeighbors
        (Real.sqrt (TauCeti.Manifold.laplaceEigenvalue (TorusModel 8)
          (LatticeFlatTorus (candBasis_det_ne_zero (d :=
            8) (le_refl 1) (by decide) (by decide))) 1 /
          (16 * Real.pi ^ 2)))
        (dualLatticeSubmodule (candBasis 1 8) : Set (EuclideanSpace ℝ (Fin 8))) 0).ncard = 240 := by
  exact (kissingNumber_candBasis_one (d := 8) (by decide) (by decide)).trans rfl

private lemma canonicalPackingDensity_candBasis_one_eq {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    ZLattice.canonicalPackingDensity (dualLatticeSubmodule (candBasis 1 d)) =
      (√2) ^ d *
        volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) /
        Real.sqrt (candGram 1 d).det := by
  have hB := candBasis_det_ne_zero (le_refl 1) hd1 hd8
  have _ : DiscreteTopology (dualLatticeSubmodule (candBasis 1 d)) :=
    discreteTopology_dualLatticeSubmodule hB
  have _ : IsZLattice ℝ (dualLatticeSubmodule (candBasis 1 d)) :=
    isZLattice_dualLatticeSubmodule hB
  rw [ZLattice.canonicalPackingDensity_eq_mul_volume_unitBall hd1,
    ← packingRadius_eq_minNorm_div_two hd1 hB, laplaceEigenvalue_candBasis_one hd1 hd8,
    volume_real_ball_eq_euclideanUnitBall, covolume_dualLatticeSubmodule hB,
    abs_det_candBasis_inv hd1 hd8]
  have hpi : (16 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  rw [show 32 * Real.pi ^ 2 / (16 * Real.pi ^ 2) = 2 by field_simp [hpi]; norm_num]

private lemma unitBallVol_add_two (d : ℕ) :
    volume.real (ConvexBody.euclideanUnitBall (d + 2) : Set (EuclideanSpace ℝ (Fin (d + 2)))) =
      (2 * Real.pi / ((d : ℝ) + 2)) *
        volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [ConvexBody.volume_real_euclideanUnitBall, ConvexBody.volume_real_euclideanUnitBall]
  have hpos : (0 : ℝ) < (d : ℝ) / 2 + 1 := by positivity
  have h1 : ((d + 2 : ℕ) : ℝ) / 2 = (d : ℝ) / 2 + 1 := by push_cast; ring
  rw [h1, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.Gamma_add_one hpos.ne']
  have hG : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  field_simp [hG, hpos.ne']

private lemma unitBallVol_one :
    volume.real (ConvexBody.euclideanUnitBall 1 : Set (EuclideanSpace ℝ (Fin 1))) = 2 := by
  rw [ConvexBody.volume_real_euclideanUnitBall]
  have hG : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [Nat.cast_one, hG, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq]

private lemma unitBallVol_two :
    volume.real (ConvexBody.euclideanUnitBall 2 : Set (EuclideanSpace ℝ (Fin 2))) = Real.pi := by
  rw [ConvexBody.volume_real_euclideanUnitBall]
  norm_num [show (2 : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]

/-- Table 1 (`d = 1`): canonical packing density of $A_1$ is `1`. -/
theorem canonicalPackingDensity_candBasis_one_d1 :
    ZLattice.canonicalPackingDensity (dualLatticeSubmodule (candBasis 1 1)) = 1 := by
  rw [canonicalPackingDensity_candBasis_one_eq (by decide) (by decide), unitBallVol_one,
    det_candGram_one, pow_one]
  have h8 : Real.sqrt 8 = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h8]; field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]

/-- Table 1 (`d = 2`): canonical packing density of $A_2$ is $\pi / (2\sqrt{3})$. -/
theorem canonicalPackingDensity_candBasis_one_d2 :
    ZLattice.canonicalPackingDensity (dualLatticeSubmodule (candBasis 1 2)) =
      Real.pi / (2 * √3) := by
  rw [canonicalPackingDensity_candBasis_one_eq (by decide) (by decide), unitBallVol_two,
    det_candGram_two (by decide), kappa_one]
  norm_num
  have h48 : Real.sqrt 48 = 4 * √3 := by
    rw [show (48 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h48]; ring

/-- Table 1 (`d = 3`): canonical packing density of $A_3 = D_3$ is $\pi / (3\sqrt{2})$. -/
theorem canonicalPackingDensity_candBasis_one_d3 :
    ZLattice.canonicalPackingDensity (dualLatticeSubmodule (candBasis 1 3)) =
      Real.pi / (3 * √2) := by
  rw [canonicalPackingDensity_candBasis_one_eq (by decide) (by decide),
    unitBallVol_add_two 1, unitBallVol_one, det_candGram_three (by decide), kappa_one]
  norm_num
  have h256 : Real.sqrt 256 = 16 := by
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow : (√2 : ℝ) ^ 3 = 2 * √2 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num)]
  rw [h256, hpow]
  have hsq2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hsq2]; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Table 1 (`d = 4`): canonical packing density of $D_4$ is $\pi^2 / 16$. -/
theorem canonicalPackingDensity_candBasis_one_d4 :
    ZLattice.canonicalPackingDensity (dualLatticeSubmodule (candBasis 1 4)) =
      Real.pi ^ 2 / 16 := by
  rw [canonicalPackingDensity_candBasis_one_eq (by decide) (by decide),
    unitBallVol_add_two 2, unitBallVol_two, det_candGram_four (by decide), kappa_one]
  norm_num
  have h1024 : Real.sqrt 1024 = 32 := by
    rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow : (√2 : ℝ) ^ 4 = 4 := by
    rw [show (√2 : ℝ) ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h1024, hpow]; ring

/-- Table 1 (`d = 5`): canonical packing density of $D_5$ is $(4\pi^2 / 15) \cdot 2^{-5/2}$. -/
theorem canonicalPackingDensity_candBasis_one_d5 :
    ZLattice.canonicalPackingDensity (dualLatticeSubmodule (candBasis 1 5)) =
      (4 * Real.pi ^ 2 / 15) * (2 : ℝ) ^ (-(5 : ℝ) / 2) := by
  rw [canonicalPackingDensity_candBasis_one_eq (by decide) (by decide),
    unitBallVol_add_two 3, unitBallVol_add_two 1, unitBallVol_one,
    det_candGram_five (by decide), kappa_one]
  norm_num
  have h4096 : Real.sqrt 4096 = 64 := by
    rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow : (√2 : ℝ) ^ 5 = 4 * √2 := by
    rw [show (√2 : ℝ) ^ 5 = (√2 ^ 2) ^ 2 * √2 by ring, Real.sq_sqrt (by norm_num)]; ring
  have hrpow : (2 : ℝ) ^ (-(5 / 2 : ℝ)) = √2 / 8 := by
    rw [show -(5 / 2 : ℝ) = (1 / 2 : ℝ) + (-3 : ℝ) by norm_num,
      Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow, Real.rpow_neg (by norm_num),
      show ((2 : ℝ) ^ (3 : ℝ)) = 8 by norm_num]
    ring
  rw [h4096, hpow, hrpow]; ring

/-- Table 1 (`d = 6`): canonical packing density of $E_6$ is $\pi^3 / (48\sqrt{3})$. -/
theorem canonicalPackingDensity_candBasis_one_d6 :
    ZLattice.canonicalPackingDensity (dualLatticeSubmodule (candBasis 1 6)) =
      Real.pi ^ 3 / (48 * √3) := by
  rw [canonicalPackingDensity_candBasis_one_eq (by decide) (by decide),
    unitBallVol_add_two 4, unitBallVol_add_two 2, unitBallVol_two,
    det_candGram_six (by decide), kappa_one]
  norm_num
  have h12288 : Real.sqrt 12288 = 64 * √3 := by
    rw [show (12288 : ℝ) = 64 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hpow : (√2 : ℝ) ^ 6 = 8 := by
    rw [show (√2 : ℝ) ^ 6 = (√2 ^ 2) ^ 3 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h12288, hpow]; ring

/-- Table 1 (`d = 7`): canonical packing density of $E_7$ is $\pi^3 / 105$. -/
theorem canonicalPackingDensity_candBasis_one_d7 :
    ZLattice.canonicalPackingDensity (dualLatticeSubmodule (candBasis 1 7)) =
      Real.pi ^ 3 / 105 := by
  rw [canonicalPackingDensity_candBasis_one_eq (by decide) (by decide),
    unitBallVol_add_two 5, unitBallVol_add_two 3, unitBallVol_add_two 1, unitBallVol_one,
    det_candGram_seven (by decide), kappa_one]
  norm_num
  have h32768 : Real.sqrt 32768 = 128 * √2 := by
    rw [show (32768 : ℝ) = 128 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hpow : (√2 : ℝ) ^ 7 = 8 * √2 := by
    rw [show (√2 : ℝ) ^ 7 = (√2 ^ 2) ^ 3 * √2 by ring, Real.sq_sqrt (by norm_num)]; ring
  rw [h32768, hpow]
  have hsq2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hsq2]; ring

/-- Table 1 (`d = 8`): canonical packing density of $E_8$ is $\pi^4 / 384$. -/
theorem canonicalPackingDensity_candBasis_one_d8 :
    ZLattice.canonicalPackingDensity (dualLatticeSubmodule (candBasis 1 8)) =
      Real.pi ^ 4 / 384 := by
  rw [canonicalPackingDensity_candBasis_one_eq (by decide) (by decide),
    unitBallVol_add_two 6, unitBallVol_add_two 4, unitBallVol_add_two 2, unitBallVol_two,
    det_candGram_eight (by decide), kappa_one]
  norm_num
  have h65536 : Real.sqrt 65536 = 256 := by
    rw [show (65536 : ℝ) = 256 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow : (√2 : ℝ) ^ 8 = 16 := by
    rw [show (√2 : ℝ) ^ 8 = (√2 ^ 2) ^ 4 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h65536, hpow]; ring

end TableOne

/-! ### Section 5: Remark 3.5 (Voronoi Perfection and Eutaxy) -/

section VoronoiRemark

/-- A positive-definite quadratic form `G₀` with minimal-vector half-family `v` is **perfect** if
every `v j` is a nonzero minimal vector of `G₀` and the rank-one symmetric outer products
`{v_j v_jᵀ}` span the space `symmMatSubmodule d` of all real symmetric `d × d` matrices. -/
def IsPerfectForm {d m' : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin m' → (Fin d → ℤ)) : Prop :=
  G₀.PosDef ∧
    (∀ j : Fin m', v j ≠ 0 ∧ ∀ w : Fin d → ℤ, w ≠ 0 →
      ((fun i ↦ (v j i : ℝ)) ⬝ᵥ (G₀ *ᵥ fun i ↦ (v j i : ℝ))) ≤
        ((fun i ↦ (w i : ℝ)) ⬝ᵥ (G₀ *ᵥ fun i ↦ (w i : ℝ)))) ∧
    Submodule.span ℝ (Set.range fun j : Fin m' ↦
      Matrix.vecMulVec (fun i ↦ (v j i : ℝ)) (fun i ↦ (v j i : ℝ))) =
    symmMatSubmodule d

/-- Definitional unfolding of `IsPerfectForm`. -/
theorem isPerfectForm_def {d m' : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin m' → (Fin d → ℤ)) :
    IsPerfectForm G₀ v =
      (G₀.PosDef ∧
        (∀ j : Fin m', v j ≠ 0 ∧ ∀ w : Fin d → ℤ, w ≠ 0 →
          ((fun i ↦ (v j i : ℝ)) ⬝ᵥ (G₀ *ᵥ fun i ↦ (v j i : ℝ))) ≤
            ((fun i ↦ (w i : ℝ)) ⬝ᵥ (G₀ *ᵥ fun i ↦ (w i : ℝ)))) ∧
        Submodule.span ℝ (Set.range fun j : Fin m' ↦
          Matrix.vecMulVec (fun i ↦ (v j i : ℝ)) (fun i ↦ (v j i : ℝ))) =
        symmMatSubmodule d) := by rfl

/-- Characterization of `IsPerfectForm`. -/
@[simp]
theorem isPerfectForm_iff {d m' : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin m' → (Fin d → ℤ)) :
    IsPerfectForm G₀ v ↔
      G₀.PosDef ∧
        (∀ j : Fin m', v j ≠ 0 ∧ ∀ w : Fin d → ℤ, w ≠ 0 →
          ((fun i ↦ (v j i : ℝ)) ⬝ᵥ (G₀ *ᵥ fun i ↦ (v j i : ℝ))) ≤
            ((fun i ↦ (w i : ℝ)) ⬝ᵥ (G₀ *ᵥ fun i ↦ (w i : ℝ)))) ∧
        Submodule.span ℝ (Set.range fun j : Fin m' ↦
          Matrix.vecMulVec (fun i ↦ (v j i : ℝ)) (fun i ↦ (v j i : ℝ))) =
        symmMatSubmodule d := Iff.rfl

/-- A positive-definite quadratic form `G₀` with minimal-vector half-family `v` is **eutactic** if
`G₀⁻¹` lies in the strict positive cone of `{v_j v_jᵀ}`, i.e., `∑ c_j v_j v_jᵀ = G₀⁻¹` for some
strictly positive weights `c_j > 0`. -/
def IsEutacticForm {d m' : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin m' → (Fin d → ℤ)) : Prop :=
  G₀.PosDef ∧
    ∃ c : Fin m' → ℝ, (∀ j, 0 < c j) ∧
      ∑ j : Fin m', c j • Matrix.vecMulVec (fun i ↦ (v j i : ℝ)) (fun i ↦ (v j i : ℝ)) = G₀⁻¹

/-- Definitional unfolding of `IsEutacticForm`. -/
theorem isEutacticForm_def {d m' : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin m' → (Fin d → ℤ)) :
    IsEutacticForm G₀ v =
      (G₀.PosDef ∧
        ∃ c : Fin m' → ℝ, (∀ j, 0 < c j) ∧
          ∑ j : Fin m', c j • Matrix.vecMulVec (fun i ↦ (v j i : ℝ)) (fun i ↦ (v j i : ℝ)) =
            G₀⁻¹) := by rfl

/-- Characterization of `IsEutacticForm`. -/
@[simp]
theorem isEutacticForm_iff {d m' : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin m' → (Fin d → ℤ)) :
    IsEutacticForm G₀ v ↔
      G₀.PosDef ∧
        ∃ c : Fin m' → ℝ, (∀ j, 0 < c j) ∧
          ∑ j : Fin m', c j • Matrix.vecMulVec (fun i ↦ (v j i : ℝ)) (fun i ↦ (v j i : ℝ)) =
            G₀⁻¹ := Iff.rfl

/-- Eutaxy of `G₀` with common minimal value `μ` implies the Gordan stationarity condition
`IsStationaryPoint G₀ Λ v` for `Λ = 4π² (det G₀)^(-1/d) μ`. -/
theorem isEutacticForm_implies_isStationaryPoint {d m' : ℕ} (hd : 1 ≤ d) (hm' : 0 < m')
    {G₀ : Matrix (Fin d) (Fin d) ℝ} {v : Fin m' → (Fin d → ℤ)} {μ Λ : ℝ}
    (heut : IsEutacticForm G₀ v)
    (hval : ∀ j : Fin m', ((fun i ↦ (v j i : ℝ)) ⬝ᵥ (G₀ *ᵥ fun i ↦ (v j i : ℝ))) = μ)
    (hΛ : Λ = 4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / d) * μ) :
    IsStationaryPoint G₀ Λ v := by
  obtain ⟨hG₀, c, hc_pos, hsum⟩ := heut
  rw [isStationaryPoint_iff_exists_nonneg_comb hG₀ Λ v]
  refine ⟨c, fun j ↦ (hc_pos j).le, ⟨⟨0, hm'⟩, (hc_pos ⟨0, hm'⟩).ne'⟩, ?_⟩
  have hsymm : G₀ᵀ = G₀ := (Matrix.isHermitian_iff_isSymm.mp hG₀.isHermitian).eq
  have hinv_symm : (G₀⁻¹)ᵀ = G₀⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsymm]
  have htrace_inv : frobInner G₀⁻¹ G₀ = (d : ℝ) := by
    rw [frobInner_def, hinv_symm, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG₀.det_pos.ne'),
      Matrix.trace_one, Fintype.card_fin]
  have hsum_frob : (∑ j : Fin m', c j) * μ = (d : ℝ) := by
    have h1 := congrArg (fun M ↦ frobInner M G₀) hsum
    rw [htrace_inv] at h1
    have hlin : frobInner
        (∑ j : Fin m', c j • Matrix.vecMulVec (fun i ↦ (v j i : ℝ)) (fun i ↦ (v j i : ℝ))) G₀ =
        (∑ j : Fin m', c j) * μ := by
      have hadd : ∀ s : Finset (Fin m'),
          frobInner
            (∑ j ∈ s, c j • Matrix.vecMulVec (fun i ↦ (v j i : ℝ)) (fun i ↦ (v j i : ℝ))) G₀ =
            ∑ j ∈ s, c j * μ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [frobInner_def]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_left, frobInner_smul_left,
            frobInner_vecMulVec_eq, hval a, ih]
      rw [hadd Finset.univ, Finset.sum_mul]
    linarith
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoeff : (∑ j : Fin m', c j) * (-(Λ / d)) + 4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / d) =
      0 := by
    rw [hΛ]
    have hmul : (∑ j : Fin m', c j) * (-(4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / d) * μ / d)) =
        -(4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / d)) * ((∑ j : Fin m', c j) * μ / d) := by ring
    rw [hmul, hsum_frob, div_self hd_ne, mul_one, neg_add_cancel]
  simp_rw [perturbationMatrix_def, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
    ← Finset.sum_mul]
  have hsecond : ∑ j : Fin m',
      (c j * (4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / d))) •
        Matrix.vecMulVec (fun i ↦ (v j i : ℝ)) (fun i ↦ (v j i : ℝ)) =
      (4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / d)) • G₀⁻¹ := by
    rw [← hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_comm]
  rw [hsecond, ← add_smul, hcoeff, zero_smul]

/-- **Remark 3.5 (`main.tex:625-629`)**: if `G₀` is both perfect and eutactic with common minimal
value `μ = v_jᵀ G₀ v_j` and `Λ = 4π² (det G₀)^(-1/d) μ`, then both the outer-product spanning
condition of Theorem 3.3 and the stationarity condition
`IsStationaryPoint G₀ Λ v` of Theorem 3.4 hold. -/
theorem voronoi_implies_necessary_conditions {d m' : ℕ} (hd : 1 ≤ d) (hm' : 0 < m')
    {G₀ : Matrix (Fin d) (Fin d) ℝ} {v : Fin m' → (Fin d → ℤ)} {μ Λ : ℝ}
    (hperf : IsPerfectForm G₀ v) (heut : IsEutacticForm G₀ v)
    (hval : ∀ j : Fin m', ((fun i ↦ (v j i : ℝ)) ⬝ᵥ (G₀ *ᵥ fun i ↦ (v j i : ℝ))) = μ)
    (hΛ : Λ = 4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / d) * μ) :
    Submodule.span ℝ (Set.range fun j : Fin m' ↦
        Matrix.vecMulVec (fun i ↦ (v j i : ℝ)) (fun i ↦ (v j i : ℝ))) =
      symmMatSubmodule d ∧
    IsStationaryPoint G₀ Λ v :=
  ⟨hperf.2.2, isEutacticForm_implies_isStationaryPoint hd hm' heut hval hΛ⟩

/-- Unconditional non-degenerate ($d = 2$, $A_2$ hexagonal lattice) joint-hypothesis witness for
`IsPerfectForm`, `IsEutacticForm`, `isEutacticForm_implies_isStationaryPoint`, and
`voronoi_implies_necessary_conditions`. -/
theorem nonvacuity_perfect_eutactic_A2 :
    IsPerfectForm (candGram 1 2) (lattVecsK12Dim 2 (by decide) (by decide)) ∧
    IsEutacticForm (candGram 1 2) (lattVecsK12Dim 2 (by decide) (by decide)) ∧
    (∀ j : Fin (candHalfMultK12 2),
      ((fun i ↦ (lattVecsK12Dim 2 (by decide) (by decide) j i : ℝ)) ⬝ᵥ
        (candGram 1 2 *ᵥ fun i ↦ (lattVecsK12Dim 2 (by decide) (by decide) j i : ℝ))) = 8) ∧
    8 * Real.pi ^ 2 / √3 =
      4 * Real.pi ^ 2 * (candGram 1 2).det ^ (-(1 : ℝ) / 2) * 8 := by
  let v := lattVecsK12Dim 2 (by decide) (by decide)
  have hG : candGram 1 2 = Matrix.of ![![8, -4], ![-4, 8]] := by
    ext r c
    rw [candGram_apply (by decide : 2 ≤ 8), calG_apply, calGInt_apply]
    fin_cases r <;> fin_cases c <;> norm_num [kappa_one]
  have hv0Z : v ⟨0, by decide⟩ = ![0, 1] := by decide
  have hv1Z : v ⟨1, by decide⟩ = ![1, 0] := by decide
  have hv2Z : v ⟨2, by decide⟩ = ![1, 1] := by decide
  have hv0 : (fun i : Fin 2 ↦ (v ⟨0, by decide⟩ i : ℝ)) = ![0, 1] := by
    ext i; rw [hv0Z]; fin_cases i <;> norm_num
  have hv1 : (fun i : Fin 2 ↦ (v ⟨1, by decide⟩ i : ℝ)) = ![1, 0] := by
    ext i; rw [hv1Z]; fin_cases i <;> norm_num
  have hv2 : (fun i : Fin 2 ↦ (v ⟨2, by decide⟩ i : ℝ)) = ![1, 1] := by
    ext i; rw [hv2Z]; fin_cases i <;> norm_num
  have hpos : (candGram 1 2).PosDef := candGram_posDef (by decide) (by decide) (by decide)
  have hval : ∀ j : Fin (candHalfMultK12 2),
      ((fun i ↦ (v j i : ℝ)) ⬝ᵥ (candGram 1 2 *ᵥ fun i ↦ (v j i : ℝ))) = 8 := fun j ↦ by
    rcases j with ⟨n, hn⟩
    have hn3 : n = 0 ∨ n = 1 ∨ n = 2 := by change n < 3 at hn; omega
    rcases hn3 with rfl | rfl | rfl
    · rw [hv0, hG]; norm_num [dotProduct, mulVec, Fin.sum_univ_two]
    · rw [hv1, hG]; norm_num [dotProduct, mulVec, Fin.sum_univ_two]
    · rw [hv2, hG]; norm_num [dotProduct, mulVec, Fin.sum_univ_two]
  have hmin : ∀ w : Fin 2 → ℤ, w ≠ 0 →
      (8 : ℝ) ≤ ((fun i ↦ (w i : ℝ)) ⬝ᵥ (candGram 1 2 *ᵥ fun i ↦ (w i : ℝ))) := fun w hw ↦ by
    have hZ : (8 : ℤ) ≤ w ⬝ᵥ (candGramInt 1 2 *ᵥ w) :=
      dotProduct_candGramInt_ge_eight (by decide) (by decide) (by decide) hw
    have hcast : ((w ⬝ᵥ (candGramInt 1 2 *ᵥ w) : ℤ) : ℝ) =
        ((fun i ↦ (w i : ℝ)) ⬝ᵥ (candGram 1 2 *ᵥ fun i ↦ (w i : ℝ))) := by
      simp [dotProduct, mulVec]
    rw [← hcast]
    exact_mod_cast hZ
  have hperf : IsPerfectForm (candGram 1 2) v := by
    rw [isPerfectForm_iff]
    refine ⟨hpos, fun j ↦ ⟨?_, fun w hw ↦ by rw [hval j]; exact hmin w hw⟩, ?_⟩
    · intro h0
      have h8 := hval j
      have : (fun i : Fin 2 ↦ (v j i : ℝ)) = 0 := by ext i; simp [h0]
      rw [this] at h8
      simp at h8
    · apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, mem_symmMatSubmodule_iff]
        ext r c
        simp [Matrix.vecMulVec_apply, mul_comm]
      · intro A hA
        rw [mem_symmMatSubmodule_iff] at hA
        have h10 : A 1 0 = A 0 1 := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hA 0) 1
        have hdecomp : A =
            (A 1 1 - A 0 1) • Matrix.vecMulVec (fun i ↦ (v ⟨0, by decide⟩ i : ℝ))
              (fun i ↦ (v ⟨0, by decide⟩ i : ℝ)) +
            (A 0 0 - A 0 1) • Matrix.vecMulVec (fun i ↦ (v ⟨1, by decide⟩ i : ℝ))
              (fun i ↦ (v ⟨1, by decide⟩ i : ℝ)) +
            A 0 1 • Matrix.vecMulVec (fun i ↦ (v ⟨2, by decide⟩ i : ℝ))
              (fun i ↦ (v ⟨2, by decide⟩ i : ℝ)) := by
          rw [hv0, hv1, hv2]
          ext r c
          fin_cases r <;> fin_cases c <;> simp [h10]
        rw [hdecomp]
        exact Submodule.add_mem _
          (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by decide⟩, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, by decide⟩, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨2, by decide⟩, rfl⟩))
  have heut : IsEutacticForm (candGram 1 2) v := by
    rw [isEutacticForm_iff]
    refine ⟨hpos, fun _ ↦ (1 / 12 : ℝ), fun _ ↦ by norm_num, ?_⟩
    have hsum : ∑ j : Fin (candHalfMultK12 2), (1 / 12 : ℝ) •
        Matrix.vecMulVec (fun i ↦ (v j i : ℝ)) (fun i ↦ (v j i : ℝ)) =
        Matrix.of ![![1 / 6, 1 / 12], ![1 / 12, 1 / 6]] := by
      have huniv : (Finset.univ : Finset (Fin (candHalfMultK12 2))) =
          {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, hv0, hv1, hv2]
      ext r c
      fin_cases r <;> fin_cases c <;> norm_num [Matrix.vecMulVec_apply]
    rw [hsum]
    symm
    refine Matrix.inv_eq_right_inv ?_
    rw [hG]
    ext r c
    fin_cases r <;> fin_cases c <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hΛ : 8 * Real.pi ^ 2 / √3 =
      4 * Real.pi ^ 2 * (candGram 1 2).det ^ (-(1 : ℝ) / 2) * 8 := by
    have h2 := candLamFormula_k1_d2
    rw [kappa_one] at h2
    linarith
  exact ⟨hperf, heut, hval, hΛ⟩

end VoronoiRemark

end Papers.arxiv_2202_08351
