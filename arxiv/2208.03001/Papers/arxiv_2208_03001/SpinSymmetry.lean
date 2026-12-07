module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Samuel, "Born-Oppenheimer and the
   Geometry of Ray Space", arXiv:2208.03001 (v2), https://arxiv.org/abs/2208.03001v2, DOI:
   https://doi.org/10.1088/1751-8121/aca63b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2208_03001.Defs
public import Papers.arxiv_2208_03001.RaySpace
public import Papers.arxiv_2208_03001.ToyModel
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Basic.Real.Basic

/-!
# Spin-State Symmetry of `V_dyn`, `A_geom`, and `V_geom` (Section 8)

Formalization of the Section 8 conclusion theorem (`mainclean.tex:600-603`) of Joseph Samuel,
*Born-Oppenheimer and the Geometry of Ray Space: an application to cold atoms*
(`arXiv:2208.03001v2`):

Passing from the spin-up ground eigenstate `|+⟩ = e` to the orthogonal spin-down partner
`|-⟩ = spinFlip e`:
1. Flips the dynamical eigenvalue `pauliHam μ B` from `-μ ‖B R‖` (`V_dyn`) to `+μ ‖B R‖`
   (`-V_dyn`).
2. Negates the Berry connection `A_geom` (`berryConnection (spinFlip e) i R = -berryConnection e i
   R`) and the Berry curvature `F = dA`.
3. Leaves the geometric scalar potential `V_geom` completely invariant
   (`geomScalarPotential coeff (spinFlip e) R = geomScalarPotential coeff e R`).

## Source correspondence

Corresponds to Section 8 (`mainclean.tex:600-603`) of `arXiv:2208.03001v2`.

## Formalization Notes

None in Section 8.
-/

public section

namespace Papers.arxiv_2208_03001

open Complex InnerProductSpace
open scoped ComplexConjugate Topology

section SpinFlipSymmetry

/-- Quaternionic anti-unitary spin-flip operator `Θ(u₀, u₁) = (-u₁*, u₀*)` on `ℂ²` as an
`ℝ`-linear isometric equivalence. -/
noncomputable def spinFlipLIE :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun u := !₂[-star (u 1), star (u 0)]
  invFun u := !₂[star (u 1), -star (u 0)]
  map_add' u v := by
    ext k; fin_cases k <;> simp [add_comm]
  map_smul' c u := by
    ext k; fin_cases k <;> simp [Complex.real_smul]
  left_inv u := by
    ext k; fin_cases k <;> simp
  right_inv u := by
    ext k; fin_cases k <;> simp
  norm_map' u := by
    have h1 : ‖!₂[-star (u 1), star (u 0)]‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        norm_neg, norm_star]
      ring
    calc ‖!₂[-star (u 1), star (u 0)]‖
        = Real.sqrt (‖!₂[-star (u 1), star (u 0)]‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (‖u‖ ^ 2) := by rw [h1]
      _ = ‖u‖ := Real.sqrt_sq (norm_nonneg u)

/-- Spin-flipped eigenstate family `spinFlip e R = (-star (e R 1), star (e R 0))`. -/
noncomputable def spinFlip {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2))
    (R : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin 2) :=
  spinFlipLIE (e R)

theorem spinFlip_def {d : ℕ} (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2))
    (R : EuclideanSpace ℝ (Fin d)) :
    spinFlip e R = !₂[-star (e R 1), star (e R 0)] := by rfl

@[simp]
theorem spinFlip_apply_zero {d : ℕ} (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2))
    (R : EuclideanSpace ℝ (Fin d)) :
    spinFlip e R 0 = -star (e R 1) := by rfl

@[simp]
theorem spinFlip_apply_one {d : ℕ} (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2))
    (R : EuclideanSpace ℝ (Fin d)) :
    spinFlip e R 1 = star (e R 0) := by rfl

theorem norm_spinFlip {d : ℕ} (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2))
    (R : EuclideanSpace ℝ (Fin d)) :
    ‖spinFlip e R‖ = ‖e R‖ :=
  spinFlipLIE.norm_map (e R)

theorem inner_spinFlip {d : ℕ} (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2))
    (R : EuclideanSpace ℝ (Fin d)) :
    ⟪e R, spinFlip e R⟫_ℂ = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, spinFlip_apply_zero,
    spinFlip_apply_one, ← RCLike.star_def]
  ring

theorem blochVec_spinFlip (u : EuclideanSpace ℂ (Fin 2)) :
    blochVec (spinFlipLIE u) = -blochVec u := by
  have h0 : spinFlipLIE u 0 = -star (u 1) := rfl
  have h1 : spinFlipLIE u 1 = star (u 0) := rfl
  ext k; fin_cases k
  · change blochVec (spinFlipLIE u) 0 = (-blochVec u) 0
    simp only [blochVec_apply_zero, PiLp.neg_apply, h0, h1, star_neg, star_star]
    have hmul : (-u 1) * star (u 0) = -(star (u 0) * u 1) := by ring
    rw [hmul, Complex.neg_re]; ring
  · change blochVec (spinFlipLIE u) 1 = (-blochVec u) 1
    simp only [blochVec_apply_one, PiLp.neg_apply, h0, h1, star_neg, star_star]
    have hmul : (-u 1) * star (u 0) = -(star (u 0) * u 1) := by ring
    rw [hmul, Complex.neg_im]; ring
  · change blochVec (spinFlipLIE u) 2 = (-blochVec u) 2
    simp only [blochVec_apply_two, PiLp.neg_apply, h0, h1, norm_neg, norm_star]
    ring

theorem ketBra_add_spinFlip {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    ketBra u u + ketBra (spinFlipLIE u) (spinFlipLIE u) = 1 := by
  rw [ketBra_self_eq_blochDensityMatrix hu,
    ketBra_self_eq_blochDensityMatrix (by rw [spinFlipLIE.norm_map, hu]),
    blochVec_spinFlip, blochDensityMatrix_def, blochDensityMatrix_def, WithLp.ofLp_neg,
    TauCeti.pauli.map_neg]
  ext i j; simp; ring

theorem inner_spinFlipLIE (u v : EuclideanSpace ℂ (Fin 2)) :
    ⟪spinFlipLIE u, spinFlipLIE v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  have h0 (w : EuclideanSpace ℂ (Fin 2)) : spinFlipLIE w 0 = -star (w 1) := rfl
  have h1 (w : EuclideanSpace ℂ (Fin 2)) : spinFlipLIE w 1 = star (w 0) := rfl
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, h0, h1, ← RCLike.star_def,
    star_neg, star_star, star_add, star_mul']
  ring

theorem partialDeriv_spinFlip {d : ℕ}
    {e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2)} {R : EuclideanSpace ℝ (Fin d)}
    (he : DifferentiableAt ℝ e R) (i : Fin d) :
    partialDeriv i (spinFlip e) R = spinFlipLIE (partialDeriv i e R) := by
  have hfn : spinFlip e = spinFlipLIE.toContinuousLinearMap ∘ e := rfl
  rw [hfn, partialDeriv_def, partialDeriv_def,
    (spinFlipLIE.toContinuousLinearMap.hasFDerivAt.comp R he.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]
  rfl

/-- **Section 8 Spin-State Symmetry (`mainclean.tex:600-603`)**:
For any `C²` normalized eigenstate family `e` of `pauliHam μ B` near `R` with dynamical eigenvalue
`V_dyn(R) = -μ ‖B R‖`, the orthogonal spin-flipped partner `spinFlip e` has:
1. Opposite dynamical eigenvalue `+μ ‖B R‖ = -V_dyn(R)` for `pauliHam μ B`.
2. Negated Berry connection `berryConnection (spinFlip e) i = -berryConnection e i` near `R`,
   and negated Berry curvature `Fᵢⱼ(spinFlip e) = -Fᵢⱼ(e)`.
3. Identical geometric scalar potential
   `geomScalarPotential coeff (spinFlip e) R = geomScalarPotential coeff e R`. -/
theorem spinFlip_opposite_dyn_berry_same_vgeom {d : ℕ} (μ coeff : ℝ)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    {e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2)} {R : EuclideanSpace ℝ (Fin d)}
    (hnorm : ∀ᶠ x in 𝓝 R, ‖e x‖ = 1) (he : ContDiffAt ℝ 2 e R)
    (heig : (pauliHam μ B R).toEuclideanLin (e R) = ((-μ * ‖B R‖ : ℝ) : ℂ) • e R) :
    ‖spinFlip e R‖ = 1 ∧
    ⟪e R, spinFlip e R⟫_ℂ = 0 ∧
    (pauliHam μ B R).toEuclideanLin (spinFlip e R) = ((μ * ‖B R‖ : ℝ) : ℂ) • spinFlip e R ∧
    (∀ i : Fin d, berryConnection (spinFlip e) i R = -berryConnection e i R) ∧
    (∀ i j : Fin d,
      berryCurvatureFromConn (berryConnection (spinFlip e)) i j R =
        -berryCurvatureFromConn (berryConnection e) i j R) ∧
    geomScalarPotential coeff (spinFlip e) R = geomScalarPotential coeff e R := by
  have he_norm : ‖e R‖ = 1 := hnorm.self_of_nhds
  have hflip_norm : ‖spinFlip e R‖ = 1 := by rw [norm_spinFlip, he_norm]
  have he_diff : DifferentiableAt ℝ e R := he.differentiableAt two_ne_zero
  have heig_flip :
      (pauliHam μ B R).toEuclideanLin (spinFlip e R) = ((μ * ‖B R‖ : ℝ) : ℂ) • spinFlip e R := by
    by_cases hμ : μ = 0
    · subst hμ; simp [pauliHam_def]
    · by_cases hB : B R = 0
      · simp [pauliHam_def, hB]
      · have hbloch := (pauliHam_eigen_neg_iff hμ hB he_norm).mp heig
        refine (pauliHam_eigen_pos_iff hμ hB hflip_norm).mpr ?_
        change blochVec (spinFlipLIE (e R)) = -unitVec (B R)
        rw [blochVec_spinFlip, hbloch]
  have hconn_near : ∀ᶠ x in 𝓝 R,
      ∀ i : Fin d, berryConnection (spinFlip e) i x = -berryConnection e i x := by
    have hev_diff : ∀ᶠ x in 𝓝 R, DifferentiableAt ℝ e x :=
      (he.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt two_ne_zero
    filter_upwards [hnorm.eventually_nhds, hev_diff] with x hnx hdx i
    have hre := re_inner_partialDeriv_eq_zero_of_norm_eq_one hnx hdx i
    rw [berryConnection_def, berryConnection_def, partialDeriv_spinFlip hdx i]
    change ⟪spinFlipLIE (e x), spinFlipLIE (partialDeriv i e x)⟫_ℂ = -⟪e x, partialDeriv i e x⟫_ℂ
    rw [inner_spinFlipLIE]
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re, Complex.neg_re, hre, neg_zero]
    · simp only [Complex.star_def, Complex.conj_im, Complex.neg_im]
  have hconn := hconn_near.self_of_nhds
  have hcurv : ∀ i j : Fin d,
      berryCurvatureFromConn (berryConnection (spinFlip e)) i j R =
        -berryCurvatureFromConn (berryConnection e) i j R := fun i j ↦ by
    rw [berryCurvatureFromConn_def, berryCurvatureFromConn_def]
    have hi : berryConnection (spinFlip e) i =ᶠ[𝓝 R] fun x ↦ -berryConnection e i x :=
      hconn_near.mono fun x hx ↦ hx i
    have hj : berryConnection (spinFlip e) j =ᶠ[𝓝 R] fun x ↦ -berryConnection e j x :=
      hconn_near.mono fun x hx ↦ hx j
    rw [partialDeriv_def, partialDeriv_def, partialDeriv_def, partialDeriv_def,
      Filter.EventuallyEq.fderiv_eq hj, Filter.EventuallyEq.fderiv_eq hi, fderiv_fun_neg,
      fderiv_fun_neg]
    simp only [neg_apply]
    ring
  have hvgeom : geomScalarPotential coeff (spinFlip e) R = geomScalarPotential coeff e R := by
    rw [geomScalarPotential_def, geomScalarPotential_def]
    refine congrArg (coeff * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hpd : partialDeriv i (spinFlip e) R = spinFlipLIE (partialDeriv i e R) :=
      partialDeriv_spinFlip he_diff i
    have hn : ‖partialDeriv i (spinFlip e) R‖ = ‖partialDeriv i e R‖ := by
      rw [hpd, spinFlipLIE.norm_map]
    have hc : ‖⟪spinFlip e R, partialDeriv i (spinFlip e) R⟫_ℂ‖ =
        ‖⟪e R, partialDeriv i e R⟫_ℂ‖ := by
      rw [← berryConnection_def, ← berryConnection_def, hconn i, norm_neg]
    rw [hn, hc]
  exact ⟨hflip_norm, inner_spinFlip e R, heig_flip, hconn, hcurv, hvgeom⟩

end SpinFlipSymmetry

end Papers.arxiv_2208_03001
