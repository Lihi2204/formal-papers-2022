module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huangjun Zhu, Yunting Li, Tianyi Chen,
   "Efficient Verification of Ground States of Frustration-Free Hamiltonians", arXiv:2206.15292
   (v1), https://arxiv.org/abs/2206.15292, DOI: https://doi.org/10.22331/q-2024-01-10-1221.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15292.AKLTBond
public import Papers.arxiv_2206_15292.VerificationGap

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# AKLT Spherical-Design Characterization and Multi-Site Spin Lifting

This module formalizes Theorem 3, the center-symmetry degree
reduction (`EVGS.tex:1111`), and the multi-site AKLT tensor-product Hilbert space and two-site
operator lifting of Zhu, Li, and Chen (`arXiv:2206.15292v1`) under standard
Lean axioms.

## Main declarations

- `bondVerificationOp_eq_homogeneous_of_spectralGap_eq`,
  `isHomogeneous_of_bondVerificationOp_eq`, `spectralGap_eq_of_isHomogeneous_bondVerificationOp`,
  `isSphericalDesign_of_bondVerificationOp_eq_homogeneous`, `aklt_bond_homogeneous_design_tfae`,
  `isSphericalDesign_symmetrize_odd_iff_even`: four-way equivalence between optimal bond spectral
  gap, explicit homogeneous form, homogeneity, and spherical `(d₁ + d₂)`-design property of the
  center-symmetrized distribution, plus odd/even design reduction.
- `GraphSpinConfig`, `GraphSpinSpace`, `bondSwapEquiv`, `liftBondOp`: multi-site AKLT Hilbert
  space `⨂_{v ∈ V} ℂ^(deg(v) + 1)` on an arbitrary finite simple graph, two-site swap symmetry,
  and two-site operator lifting with full `*`-algebra, Loewner-order, norm, and disjoint-support
  commutation properties.
- `trace_bondLowSpinProj`, `trace_bondTestProj_mul`: low-spin bond rank `4 S₁ S₂` and
  `tr(R_{e,r} R_{e,s})` decomposition.

## Source correspondence

- `\label{thm:homoDesignGen}`,
  `EVGS.tex:1111` (`EVGS.tex`):
  `bondVerificationOp_eq_homogeneous_of_spectralGap_eq`,
  `isHomogeneous_of_bondVerificationOp_eq`, `spectralGap_eq_of_isHomogeneous_bondVerificationOp`,
  `isSphericalDesign_of_bondVerificationOp_eq_homogeneous`, `aklt_bond_homogeneous_design_tfae`,
  `subspaceSpectralGap_bondVerificationOp_eq_iff_isSphericalDesign`,
  `bondVerificationOp_eq_homogeneous_iff_isSphericalDesign`,
  `isHomogeneous_bondVerificationOp_iff_isSphericalDesign`,
  `isSphericalDesign_symmetrize_odd_iff_even`.
- `\label{sec:AKLT}` (`EVGS.tex:1030-1035`, `1086`),
  `\label{lem:ErEsOverlap}` (`EVGS.tex:2061-2065`):
  `GraphSpinConfig`, `GraphSpinSpace`, `bondSwapEquiv`, `liftBondOp`, `trace_bondLowSpinProj`,
  `trace_bondTestProj_mul`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Complex InnerProductSpace
open scoped ENNReal BigOperators Finset Hypergraph

namespace Papers.arxiv_2206_15292

section Theorem3Equivalence

private lemma selfAdjoint_eq_zero_of_nonneg_of_trace_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    {D : H →L[ℂ] H} (hD_sa : IsSelfAdjoint D) (hD_nn : loewnerLE 0 D)
    (htr : LinearMap.trace ℂ H D.toLinearMap = 0) : D = 0 := by
  have hsym : (D : H →ₗ[ℂ] H).IsSymmetric := hD_sa.isSymmetric
  set n := Module.finrank ℂ H
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℂ H = n)
  let lam := hsym.eigenvalues (rfl : Module.finrank ℂ H = n)
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := fun i ↦
    _root_.eigenvalue_nonneg_of_nonneg
      (hsym.hasEigenvalue_eigenvalues (rfl : Module.finrank ℂ H = n) i)
      fun u ↦ by simpa using hD_nn u
  have heig : ∀ i : Fin n, D (b i) = (lam i : ℂ) • b i := fun i ↦
    hsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = n) i
  have htr_lam : LinearMap.trace ℂ H D.toLinearMap = ∑ i : Fin n, (lam i : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrepr : ∀ y : H, b.toBasis.repr y i = inner ℂ (b i) y := fun y ↦ by
      have h2 := congrArg (inner ℂ (b i)) (b.toBasis.sum_repr y)
      simp only [OrthonormalBasis.coe_toBasis, inner_sum, inner_smul_right] at h2
      rw [Finset.sum_eq_single i] at h2
      · rwa [b.inner_eq_one, mul_one] at h2
      · intro j _ hji; rw [b.inner_eq_zero hji.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hrepr]
    change inner ℂ (b i) (D (b i)) = (lam i : ℂ)
    rw [heig, inner_smul_right, b.inner_eq_one, mul_one]
  have hre : ∑ i : Fin n, lam i = 0 := by
    have h1 := congrArg Complex.re (htr_lam.symm.trans htr)
    rw [← Complex.ofReal_sum, Complex.ofReal_re] at h1
    exact h1
  have hlam0 : ∀ i : Fin n, lam i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hlam_nn j).mp hre i (Finset.mem_univ i)
  ext x
  rw [← b.toBasis.sum_repr x, map_sum, zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, OrthonormalBasis.coe_toBasis, heig i, hlam0 i, Complex.ofReal_zero, zero_smul,
    smul_zero]

/-- Implication `1 ⇒ 2` of Theorem 3: achieving the optimal bond
spectral gap `2 / (d₁ + d₂ + 1)` forces `Ω_e(μ) = Q_e + ((d₁ + d₂ - 1) / (d₁ + d₂ + 1)) P_e`. -/
theorem bondVerificationOp_eq_homogeneous_of_spectralGap_eq {d₁ d₂ : ℕ} (hd : 1 ≤ d₁ + d₂)
    (μ : Measure Sphere3) [IsProbabilityMeasure μ]
    (hgap : subspaceSpectralGap (bondLowSpinProj d₁ d₂) (bondVerificationOp d₁ d₂ μ) =
      2 / ((d₁ + d₂ : ℝ) + 1)) :
    bondVerificationOp d₁ d₂ μ =
      bondLowSpinProj d₁ d₂ +
        ((((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1) : ℝ) : ℂ) • bondMaxSpinProj d₁ d₂ := by
  set P := bondMaxSpinProj d₁ d₂
  set Q := bondLowSpinProj d₁ d₂
  set O := bondVerificationOp d₁ d₂ μ - Q
  set c : ℝ := ((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1)
  set D := (c : ℂ) • P - O
  have hP := isOrthProj_bondMaxSpinProj d₁ d₂
  have hQ := isOrthProj_bondLowSpinProj d₁ d₂
  have hO_sa : IsSelfAdjoint O := (isSelfAdjoint_bondVerificationOp d₁ d₂ μ).sub hQ.1
  have hden_pos : (0 : ℝ) < (d₁ + d₂ : ℝ) + 1 := by positivity
  have hnorm_O : ‖O‖ = c := by
    rw [subspaceSpectralGap_def, subspaceBeta_def] at hgap
    change 1 - ‖O‖ = 2 / ((d₁ + d₂ : ℝ) + 1) at hgap
    have heq : ‖O‖ = 1 - 2 / ((d₁ + d₂ : ℝ) + 1) := by linarith
    rw [heq]
    dsimp only [c]
    field_simp
    ring
  have hD_sa : IsSelfAdjoint D := by
    refine IsSelfAdjoint.sub ?_ hO_sa
    change star ((c : ℂ) • P) = (c : ℂ) • P
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, hP.1.star_eq]
  have hOPO : P * O * P = O := by
    have hcomp := sub_proj_eq_comp_one_sub hQ (isSubspaceTest_bondVerificationOp hd μ)
    have h1Q : 1 - Q = P := by dsimp only [Q]; rw [bondLowSpinProj_def]; abel
    rw [h1Q] at hcomp
    calc
      P * O * P = P * (P * bondVerificationOp d₁ d₂ μ * P) * P := by rw [← hcomp]
      _ = (P * P) * bondVerificationOp d₁ d₂ μ * (P * P) := by simp only [mul_assoc]
      _ = P * bondVerificationOp d₁ d₂ μ * P := by rw [hP.2]
      _ = O := hcomp.symm
  have hD_nn : loewnerLE 0 D := by
    intro x
    rw [sub_zero]
    change 0 ≤ Complex.re (inner ℂ x (((c : ℂ) • P) x - O x))
    rw [inner_sub_right, Complex.sub_re, smul_apply, inner_smul_right, Complex.re_ofReal_mul,
      ← hP.norm_sq_eq_re_inner x]
    have hOx : inner ℂ x (O x) = inner ℂ (P x) (O (P x)) := by
      calc
        inner ℂ x (O x) = inner ℂ x ((P * O * P) x) := by rw [hOPO]
        _ = inner ℂ x (P.adjoint (O (P x))) := by rw [hP.1.adjoint_eq]; rfl
        _ = inner ℂ (P x) (O (P x)) := ContinuousLinearMap.adjoint_inner_right P x (O (P x))
    have hO_le : Complex.re (inner ℂ x (O x)) ≤ c * ‖P x‖ ^ 2 := by
      rw [hOx]
      calc
        Complex.re (inner ℂ (P x) (O (P x))) ≤ ‖inner ℂ (P x) (O (P x))‖ := Complex.re_le_norm _
        _ ≤ ‖P x‖ * ‖O (P x)‖ := norm_inner_le_norm _ _
        _ ≤ ‖P x‖ * (‖O‖ * ‖P x‖) := mul_le_mul_of_nonneg_left (O.le_opNorm _) (norm_nonneg _)
        _ = c * ‖P x‖ ^ 2 := by rw [hnorm_O]; ring
    linarith
  have htr_D : LinearMap.trace ℂ (BondSpace d₁ d₂) D.toLinearMap = 0 := by
    dsimp only [D]
    rw [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul, map_sub,
      map_smul, smul_eq_mul, trace_bondMaxSpinProj, trace_bondVerificationOp_sub_bondLowSpinProj]
    have hd1 : (d₁ : ℂ) + (d₂ : ℂ) + 1 ≠ 0 := by exact_mod_cast hden_pos.ne'
    dsimp only [c]
    push_cast
    field_simp [hd1]
    ring
  have hD0 : D = 0 := selfAdjoint_eq_zero_of_nonneg_of_trace_eq_zero hD_sa hD_nn htr_D
  exact eq_add_of_sub_eq' (sub_eq_zero.mp hD0).symm

/-- Implication `2 ⇒ 3` of Theorem 3: the explicit form
`Ω_e(μ) = Q_e + ((d₁ + d₂ - 1) / (d₁ + d₂ + 1)) P_e` is homogeneous when `1 ≤ d₁ + d₂`. -/
theorem isHomogeneous_of_bondVerificationOp_eq {d₁ d₂ : ℕ} (hd : 1 ≤ d₁ + d₂)
    (μ : Measure Sphere3)
    (heq : bondVerificationOp d₁ d₂ μ =
      bondLowSpinProj d₁ d₂ +
        ((((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1) : ℝ) : ℂ) • bondMaxSpinProj d₁ d₂) :
    ∃ lam : ℝ,
      isHomogeneousVerificationOp (bondLowSpinProj d₁ d₂) (bondVerificationOp d₁ d₂ μ) lam := by
  have hd_real : (1 : ℝ) ≤ (d₁ : ℝ) + (d₂ : ℝ) := by exact_mod_cast hd
  have hden_pos : (0 : ℝ) < (d₁ : ℝ) + (d₂ : ℝ) + 1 := by linarith
  refine ⟨((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1), ?_, div_nonneg (by linarith) hden_pos.le,
    (div_lt_one hden_pos).mpr (by linarith)⟩
  have h1Q : 1 - bondLowSpinProj d₁ d₂ = bondMaxSpinProj d₁ d₂ := by
    rw [bondLowSpinProj_def]; abel
  rw [h1Q]
  exact heq

/-- Implication `3 ⇒ 1` of Theorem 3: every homogeneous bond
verification operator `Ω_e(μ)` has spectral gap `2 / (d₁ + d₂ + 1)`. -/
theorem spectralGap_eq_of_isHomogeneous_bondVerificationOp {d₁ d₂ : ℕ} (_hd : 1 ≤ d₁ + d₂)
    (μ : Measure Sphere3) [IsProbabilityMeasure μ]
    (hhom : ∃ lam : ℝ,
      isHomogeneousVerificationOp (bondLowSpinProj d₁ d₂) (bondVerificationOp d₁ d₂ μ) lam) :
    subspaceSpectralGap (bondLowSpinProj d₁ d₂) (bondVerificationOp d₁ d₂ μ) =
      2 / ((d₁ + d₂ : ℝ) + 1) := by
  obtain ⟨lam, hlam⟩ := hhom
  have h1Q : 1 - bondLowSpinProj d₁ d₂ = bondMaxSpinProj d₁ d₂ := by
    rw [bondLowSpinProj_def]; abel
  have hsub : bondVerificationOp d₁ d₂ μ - bondLowSpinProj d₁ d₂ =
      (lam : ℂ) • bondMaxSpinProj d₁ d₂ := by
    rw [← h1Q]
    exact sub_eq_of_eq_add' hlam.1
  have htr := congrArg (fun T : BondSpace d₁ d₂ →L[ℂ] BondSpace d₁ d₂ ↦
    Complex.re (LinearMap.trace ℂ (BondSpace d₁ d₂) T.toLinearMap)) hsub
  rw [trace_bondVerificationOp_sub_bondLowSpinProj, ContinuousLinearMap.toLinearMap_smul,
    map_smul, smul_eq_mul, trace_bondMaxSpinProj] at htr
  have hre : (d₁ + d₂ : ℝ) - 1 = lam * ((d₁ + d₂ : ℝ) + 1) := by
    have h1 : Complex.re (((d₁ + d₂ : ℂ) - 1)) =
        Complex.re ((lam : ℂ) * (d₁ + d₂ + 1 : ℂ)) := htr
    simpa [add_assoc] using h1
  have hden_pos : (0 : ℝ) < (d₁ + d₂ : ℝ) + 1 := by positivity
  have hlam_eq : lam = ((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1) := by
    field_simp [hden_pos.ne']
    linarith
  have hgap := (subspaceSpectralGap_of_isHomogeneous (isOrthProj_bondLowSpinProj d₁ d₂)
    (bondLowSpinProj_ne_one d₁ d₂) hlam).2
  rw [hgap, hlam_eq]
  field_simp [hden_pos.ne']
  ring

/-- Implication `2 ⇒ 4` of Theorem 3: the homogeneous bond form
`Ω_e(μ) = Q_e + ((d₁ + d₂ - 1) / (d₁ + d₂ + 1)) P_e` implies `symmetrizeSphereMeasure μ` is a
spherical `(d₁ + d₂)`-design. -/
theorem isSphericalDesign_of_bondVerificationOp_eq_homogeneous {d₁ d₂ : ℕ}
    (μ : Measure Sphere3) [IsProbabilityMeasure μ]
    (heq : bondVerificationOp d₁ d₂ μ =
      bondLowSpinProj d₁ d₂ +
        ((((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1) : ℝ) : ℂ) • bondMaxSpinProj d₁ d₂) :
    IsSphericalDesign (d₁ + d₂) (symmetrizeSphereMeasure μ) := by
  set c : ℝ := ((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1)
  have hsub : bondVerificationOp d₁ d₂ μ - bondLowSpinProj d₁ d₂ =
      (c : ℂ) • bondMaxSpinProj d₁ d₂ := sub_eq_of_eq_add' heq
  have hsq : (bondVerificationOp d₁ d₂ μ - bondLowSpinProj d₁ d₂) ^ 2 =
      ((c ^ 2 : ℝ) : ℂ) • bondMaxSpinProj d₁ d₂ := by
    rw [hsub, sq, smul_mul_smul_comm, (isOrthProj_bondMaxSpinProj d₁ d₂).2]
    congr 1
    push_cast
    ring
  have htr : Complex.re (LinearMap.trace ℂ (BondSpace d₁ d₂)
      ((bondVerificationOp d₁ d₂ μ - bondLowSpinProj d₁ d₂) ^ 2).toLinearMap) =
      ((d₁ + d₂ : ℝ) - 1) ^ 2 / ((d₁ + d₂ : ℝ) + 1) := by
    rw [hsq, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, trace_bondMaxSpinProj]
    have hden_pos : (0 : ℝ) < (d₁ + d₂ : ℝ) + 1 := by positivity
    have hcast : ((c ^ 2 : ℝ) : ℂ) * (d₁ + d₂ + 1 : ℂ) =
        ((c ^ 2 * ((d₁ + d₂ : ℝ) + 1) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
    dsimp only [c]
    field_simp [hden_pos.ne']
  exact (bondVerificationOp_sub_sq_trace_eq_iff d₁ d₂ μ).mp htr

/-- **Theorem 3**: four-way equivalence for AKLT bond verification
protocols generated by a probability distribution `μ` on `S²` when `1 ≤ d₁ + d₂` (`S_e ≥ 1/2`). -/
theorem aklt_bond_homogeneous_design_tfae {d₁ d₂ : ℕ} (hd : 1 ≤ d₁ + d₂)
    (μ : Measure Sphere3) [IsProbabilityMeasure μ] :
    List.TFAE
      [subspaceSpectralGap (bondLowSpinProj d₁ d₂) (bondVerificationOp d₁ d₂ μ) =
        2 / ((d₁ + d₂ : ℝ) + 1),
       bondVerificationOp d₁ d₂ μ =
        bondLowSpinProj d₁ d₂ +
          ((((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1) : ℝ) : ℂ) • bondMaxSpinProj d₁ d₂,
       ∃ lam : ℝ,
        isHomogeneousVerificationOp (bondLowSpinProj d₁ d₂) (bondVerificationOp d₁ d₂ μ) lam,
       IsSphericalDesign (d₁ + d₂) (symmetrizeSphereMeasure μ)] := by
  tfae_have 1 → 2 := bondVerificationOp_eq_homogeneous_of_spectralGap_eq hd μ
  tfae_have 2 → 3 := isHomogeneous_of_bondVerificationOp_eq hd μ
  tfae_have 3 → 1 := spectralGap_eq_of_isHomogeneous_bondVerificationOp hd μ
  tfae_have 2 → 4 := isSphericalDesign_of_bondVerificationOp_eq_homogeneous μ
  tfae_have 4 → 2 := bondVerificationOp_eq_homogeneous_of_isSphericalDesign μ
  tfae_finish

/-- Equivalence `(1 ↔ 4)` of Theorem 3: `ν(Ω_e(μ)) = 2 / (d₁ + d₂ + 1)` iff
`symmetrizeSphereMeasure μ` is a spherical `(d₁ + d₂)`-design. -/
theorem subspaceSpectralGap_bondVerificationOp_eq_iff_isSphericalDesign {d₁ d₂ : ℕ}
    (hd : 1 ≤ d₁ + d₂) (μ : Measure Sphere3) [IsProbabilityMeasure μ] :
    subspaceSpectralGap (bondLowSpinProj d₁ d₂) (bondVerificationOp d₁ d₂ μ) =
        2 / ((d₁ + d₂ : ℝ) + 1) ↔
      IsSphericalDesign (d₁ + d₂) (symmetrizeSphereMeasure μ) :=
  (aklt_bond_homogeneous_design_tfae hd μ).out 1 4

/-- Equivalence `(2 ↔ 4)` of Theorem 3: explicit homogeneous form of `Ω_e(μ)` iff
`symmetrizeSphereMeasure μ` is a spherical `(d₁ + d₂)`-design. -/
theorem bondVerificationOp_eq_homogeneous_iff_isSphericalDesign (d₁ d₂ : ℕ)
    (μ : Measure Sphere3) [IsProbabilityMeasure μ] :
    bondVerificationOp d₁ d₂ μ =
        bondLowSpinProj d₁ d₂ +
          ((((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1) : ℝ) : ℂ) • bondMaxSpinProj d₁ d₂ ↔
      IsSphericalDesign (d₁ + d₂) (symmetrizeSphereMeasure μ) :=
  ⟨isSphericalDesign_of_bondVerificationOp_eq_homogeneous μ,
   bondVerificationOp_eq_homogeneous_of_isSphericalDesign μ⟩

/-- Equivalence `(3 ↔ 4)` of Theorem 3: `Ω_e(μ)` is homogeneous iff `symmetrizeSphereMeasure μ` is
a spherical `(d₁ + d₂)`-design. -/
theorem isHomogeneous_bondVerificationOp_iff_isSphericalDesign {d₁ d₂ : ℕ} (hd : 1 ≤ d₁ + d₂)
    (μ : Measure Sphere3) [IsProbabilityMeasure μ] :
    (∃ lam : ℝ,
        isHomogeneousVerificationOp (bondLowSpinProj d₁ d₂) (bondVerificationOp d₁ d₂ μ) lam) ↔
      IsSphericalDesign (d₁ + d₂) (symmetrizeSphereMeasure μ) :=
  (aklt_bond_homogeneous_design_tfae hd μ).out 3 4

/-- Center-symmetry degree equivalence (`EVGS.tex:1111`): `symmetrizeSphereMeasure μ` is a
`(d₁ + d₂)`-design iff it is a `(2 * ((d₁ + d₂) / 2))`-design (`2 ⌊S_e⌋`-design). -/
theorem isSphericalDesign_symmetrize_odd_iff_even (d₁ d₂ : ℕ) (μ : Measure Sphere3)
    [IsProbabilityMeasure μ] :
    IsSphericalDesign (d₁ + d₂) (symmetrizeSphereMeasure μ) ↔
      IsSphericalDesign (2 * ((d₁ + d₂) / 2)) (symmetrizeSphereMeasure μ) :=
  isSphericalDesign_symmetrize_iff_even_part (d₁ + d₂) μ

/-- Bond spectral-gap optimality `ν(Ω_e(μ)) = 2 / (d₁ + d₂ + 1)` iff `symmetrizeSphereMeasure μ`
is a `(2 * ((d₁ + d₂) / 2))`-design (`EVGS.tex:1111`). -/
theorem subspaceSpectralGap_bondVerificationOp_eq_iff_isSphericalDesign_even_part {d₁ d₂ : ℕ}
    (hd : 1 ≤ d₁ + d₂) (μ : Measure Sphere3) [IsProbabilityMeasure μ] :
    subspaceSpectralGap (bondLowSpinProj d₁ d₂) (bondVerificationOp d₁ d₂ μ) =
        2 / ((d₁ + d₂ : ℝ) + 1) ↔
      IsSphericalDesign (2 * ((d₁ + d₂) / 2)) (symmetrizeSphereMeasure μ) :=
  (subspaceSpectralGap_bondVerificationOp_eq_iff_isSphericalDesign hd μ).trans
    (isSphericalDesign_symmetrize_odd_iff_even d₁ d₂ μ)

end Theorem3Equivalence

section GraphAKLTHamiltonian

private lemma exists_endpoints_of_hypergraphEdge {V : Type*} {G' : SimpleGraph V}
    (e : E(hypergraphOfSimpleGraph G')) : ∃ u v : V, G'.Adj u v ∧ e.1 = {u, v} :=
  e.2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Multi-site AKLT spin configuration assigning a Dicke basis index in `Fin (G'.degree v + 1)` to
each vertex `v : V` (`EVGS.tex:1031`). -/
abbrev GraphSpinConfig (G' : SimpleGraph V) [DecidableRel G'.Adj] : Type _ :=
  ∀ v : V, Fin (G'.degree v + 1)

/-- Multi-site AKLT Hilbert space `⨂_{v ∈ V} ℂ^(deg(v) + 1)` (`EVGS.tex:1031`). -/
abbrev GraphSpinSpace (G' : SimpleGraph V) [DecidableRel G'.Adj] : Type _ :=
  EuclideanSpace ℂ (GraphSpinConfig G')

/-! ### Bond Swap Symmetry -/

/-- Canonical unitary swap `BondSpace d₁ d₂ ≃ₗᵢ[ℂ] BondSpace d₂ d₁` exchanging the two spins. -/
noncomputable def bondSwapEquiv (d₁ d₂ : ℕ) : BondSpace d₁ d₂ ≃ₗᵢ[ℂ] BondSpace d₂ d₁ where
  toFun ψ := WithLp.toLp 2 fun p ↦ ψ (p.2, p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := WithLp.toLp 2 fun p ↦ ψ (p.2, p.1)
  left_inv ψ := by ext p; rfl
  right_inv ψ := by ext p; rfl
  norm_map' ψ := by
    have hinner :
        inner ℂ (WithLp.toLp 2 fun p : Fin (d₂ + 1) × Fin (d₁ + 1) ↦ ψ (p.2, p.1))
          (WithLp.toLp 2 fun p : Fin (d₂ + 1) × Fin (d₁ + 1) ↦ ψ (p.2, p.1)) =
        inner ℂ ψ ψ := by
      simp only [PiLp.inner_apply]
      exact Fintype.sum_equiv (Equiv.prodComm (Fin (d₂ + 1)) (Fin (d₁ + 1))) _ _ fun _ ↦ rfl
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    have hsq : ‖(WithLp.toLp 2 fun p : Fin (d₂ + 1) × Fin (d₁ + 1) ↦ ψ (p.2, p.1))‖ ^ 2 =
        ‖ψ‖ ^ 2 := by exact_mod_cast hinner
    change ‖WithLp.toLp 2 fun p : Fin (d₂ + 1) × Fin (d₁ + 1) ↦ ψ (p.2, p.1)‖ = ‖ψ‖
    nlinarith [norm_nonneg (WithLp.toLp 2 fun p : Fin (d₂ + 1) × Fin (d₁ + 1) ↦ ψ (p.2, p.1)),
      norm_nonneg ψ]

/-- Entrywise evaluation of `bondSwapEquiv`. -/
@[simp]
theorem bondSwapEquiv_apply (d₁ d₂ : ℕ) (ψ : BondSpace d₁ d₂)
    (p : Fin (d₂ + 1) × Fin (d₁ + 1)) :
    bondSwapEquiv d₁ d₂ ψ p = ψ (p.2, p.1) := by
  rfl

/-- The inverse of `bondSwapEquiv d₁ d₂` is `bondSwapEquiv d₂ d₁`. -/
@[simp]
theorem bondSwapEquiv_symm (d₁ d₂ : ℕ) :
    (bondSwapEquiv d₁ d₂).symm = bondSwapEquiv d₂ d₁ := by
  ext ψ p; rfl

@[simp]
private lemma bondSwapEquiv_bondCoherentPlus (d₁ d₂ : ℕ) (r : Sphere3) :
    bondSwapEquiv d₁ d₂ (bondCoherentPlus d₁ d₂ r) = bondCoherentPlus d₂ d₁ r := by
  ext p
  rw [bondSwapEquiv_apply, bondCoherentPlus_def, bondCoherentPlus_def,
    bondTensorVec_apply, bondTensorVec_apply, mul_comm]

@[simp]
private lemma bondSwapEquiv_bondCoherentMinus (d₁ d₂ : ℕ) (r : Sphere3) :
    bondSwapEquiv d₁ d₂ (bondCoherentMinus d₁ d₂ r) = bondCoherentMinus d₂ d₁ r := by
  rw [← bondCoherentPlus_neg, ← bondCoherentPlus_neg, bondSwapEquiv_bondCoherentPlus]

private lemma bondSwapEquiv_comp_symm (d₁ d₂ : ℕ) :
    (bondSwapEquiv d₁ d₂).toContinuousLinearMap.comp
      (bondSwapEquiv d₁ d₂).symm.toContinuousLinearMap = 1 := by
  ext x q
  change bondSwapEquiv d₁ d₂ ((bondSwapEquiv d₁ d₂).symm x) q = x q
  rw [(bondSwapEquiv d₁ d₂).apply_symm_apply]

/-- Conjugating the bond test projector `bondTestProj d₁ d₂ r` by `bondSwapEquiv d₁ d₂` yields
`bondTestProj d₂ d₁ r`. -/
theorem bondSwapEquiv_conj_bondTestProj (d₁ d₂ : ℕ) (r : Sphere3) :
    ((bondSwapEquiv d₁ d₂).toContinuousLinearMap.comp (bondTestProj d₁ d₂ r)).comp
      (bondSwapEquiv d₁ d₂).symm.toContinuousLinearMap = bondTestProj d₂ d₁ r := by
  set U := (bondSwapEquiv d₁ d₂).toContinuousLinearMap
  set Uinv := (bondSwapEquiv d₁ d₂).symm.toContinuousLinearMap
  have hconj : ∀ u : BondSpace d₁ d₂,
      (U.comp (rankOne ℂ u u)).comp Uinv =
        rankOne ℂ (bondSwapEquiv d₁ d₂ u) (bondSwapEquiv d₁ d₂ u) := fun u ↦ by
    ext ψ p
    have hinner : inner ℂ u ((bondSwapEquiv d₁ d₂).symm ψ) =
        inner ℂ (bondSwapEquiv d₁ d₂ u) ψ := by
      rw [← (bondSwapEquiv d₁ d₂).inner_map_map, (bondSwapEquiv d₁ d₂).apply_symm_apply]
    change (bondSwapEquiv d₁ d₂ (rankOne ℂ u u ((bondSwapEquiv d₁ d₂).symm ψ))) p = _
    rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, map_smul, hinner]
  have hcomp1 : U.comp (1 : BondSpace d₁ d₂ →L[ℂ] BondSpace d₁ d₂) = U := by ext x q; rfl
  rw [bondTestProj_def, bondTestProj_def, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.sub_comp,
    hcomp1, bondSwapEquiv_comp_symm d₁ d₂, hconj, hconj, bondSwapEquiv_bondCoherentPlus,
    bondSwapEquiv_bondCoherentMinus]

/-- Conjugating `bondVerificationOp d₁ d₂ μ` by `bondSwapEquiv d₁ d₂` yields
`bondVerificationOp d₂ d₁ μ`. -/
theorem bondSwapEquiv_conj_bondVerificationOp (d₁ d₂ : ℕ) (μ : Measure Sphere3)
    [IsFiniteMeasure μ] :
    ((bondSwapEquiv d₁ d₂).toContinuousLinearMap.comp (bondVerificationOp d₁ d₂ μ)).comp
      (bondSwapEquiv d₁ d₂).symm.toContinuousLinearMap = bondVerificationOp d₂ d₁ μ := by
  set U := (bondSwapEquiv d₁ d₂).toContinuousLinearMap
  set Uinv := (bondSwapEquiv d₁ d₂).symm.toContinuousLinearMap
  let conjU : (BondSpace d₁ d₂ →L[ℂ] BondSpace d₁ d₂) →L[ℝ]
      (BondSpace d₂ d₁ →L[ℂ] BondSpace d₂ d₁) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ (U.comp A).comp Uinv
        map_add' := fun A B ↦ by ext ψ p; simp
        map_smul' := fun c A ↦ by ext ψ p; simp }
  have hint : Integrable (bondTestProj d₁ d₂) μ :=
    (continuous_bondTestProj d₁ d₂).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [bondVerificationOp_def, bondVerificationOp_def]
  change conjU (∫ r, bondTestProj d₁ d₂ r ∂μ) = ∫ r, bondTestProj d₂ d₁ r ∂μ
  rw [← conjU.integral_comp_comm hint]
  exact integral_congr_ae (Filter.Eventually.of_forall (bondSwapEquiv_conj_bondTestProj d₁ d₂))

/-- Conjugating `bondMaxSpinProj d₁ d₂` by `bondSwapEquiv d₁ d₂` yields `bondMaxSpinProj d₂ d₁`. -/
theorem bondSwapEquiv_conj_bondMaxSpinProj (d₁ d₂ : ℕ) :
    ((bondSwapEquiv d₁ d₂).toContinuousLinearMap.comp (bondMaxSpinProj d₁ d₂)).comp
      (bondSwapEquiv d₁ d₂).symm.toContinuousLinearMap = bondMaxSpinProj d₂ d₁ := by
  have hcomp1 : (bondSwapEquiv d₁ d₂).toContinuousLinearMap.comp
      (1 : BondSpace d₁ d₂ →L[ℂ] BondSpace d₁ d₂) =
      (bondSwapEquiv d₁ d₂).toContinuousLinearMap := by ext x q; rfl
  have hiso := bondSwapEquiv_conj_bondVerificationOp d₁ d₂ isotropicSphereMeasure
  have hform : ∀ a b : ℕ, bondVerificationOp a b isotropicSphereMeasure =
      1 - ((2 / ((a + b : ℝ) + 1) : ℝ) : ℂ) • bondMaxSpinProj a b := fun a b ↦ by
    rw [bondVerificationOp_isotropic a b, bondLowSpinProj_def]
    have hden : (a : ℂ) + (b : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < a + b + 1).ne'
    have hc : (((((a + b : ℝ) - 1) / ((a + b : ℝ) + 1) : ℝ) : ℂ) - 1) =
        -((2 / ((a + b : ℝ) + 1) : ℝ) : ℂ) := by push_cast; field_simp [hden]; ring
    rw [sub_eq_add_neg _ (_ • _), ← neg_smul, ← hc, sub_smul, one_smul]
    abel
  rw [hform d₁ d₂, hform d₂ d₁] at hiso
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, hcomp1,
    bondSwapEquiv_comp_symm d₁ d₂, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    add_comm (d₂ : ℝ) (d₁ : ℝ)] at hiso
  have hsmul := congrArg (fun T : BondSpace d₂ d₁ →L[ℂ] BondSpace d₂ d₁ ↦ 1 - T) hiso
  simp only [sub_sub_cancel] at hsmul
  have hc_ne : ((2 / ((d₁ + d₂ : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 / ((d₁ + d₂ : ℝ) + 1)).ne'
  exact smul_right_injective (BondSpace d₂ d₁ →L[ℂ] BondSpace d₂ d₁) hc_ne hsmul

/-! ### Two-Site Operator Lifting -/

private noncomputable def bondSlice {G' : SimpleGraph V} [DecidableRel G'.Adj]
    (u v : V) (c : GraphSpinConfig G') (ψ : GraphSpinSpace G') :
    BondSpace (G'.degree u) (G'.degree v) :=
  WithLp.toLp 2 fun p ↦ ψ (Function.update (Function.update c u p.1) v p.2)

@[simp]
private lemma bondSlice_apply {G' : SimpleGraph V} [DecidableRel G'.Adj]
    (u v : V) (c : GraphSpinConfig G') (ψ : GraphSpinSpace G')
    (p : Fin (G'.degree u + 1) × Fin (G'.degree v + 1)) :
    bondSlice u v c ψ p = ψ (Function.update (Function.update c u p.1) v p.2) := rfl

private lemma bondSlice_update {G' : SimpleGraph V} [DecidableRel G'.Adj]
    {u v : V} (huv : u ≠ v) (c : GraphSpinConfig G') (ψ : GraphSpinSpace G')
    (q : Fin (G'.degree u + 1) × Fin (G'.degree v + 1)) :
    bondSlice u v (Function.update (Function.update c u q.1) v q.2) ψ = bondSlice u v c ψ := by
  ext p
  simp only [bondSlice_apply]
  refine congrArg ψ (funext fun w ↦ ?_)
  by_cases hwv : w = v
  · subst hwv; simp
  · by_cases hwu : w = u
    · subst hwu; simp [huv]
    · simp [hwu, hwv]

/-- Lift a two-site operator `A` on `BondSpace (G'.degree u) (G'.degree v)` (`u ≠ v`) to
`GraphSpinSpace G'`, acting as `A` on sites `(u, v)` and as the identity on all other vertices
(`EVGS.tex:1032`). -/
noncomputable def liftBondOp (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (u v : V) (_huv : u ≠ v)
    (A : BondSpace (G'.degree u) (G'.degree v) →L[ℂ] BondSpace (G'.degree u) (G'.degree v)) :
    GraphSpinSpace G' →L[ℂ] GraphSpinSpace G' :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 fun c : GraphSpinConfig G' ↦
        A (bondSlice u v c ψ) (c u, c v)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext c
        have hadd : bondSlice u v c (ψ₁ + ψ₂) = bondSlice u v c ψ₁ + bondSlice u v c ψ₂ := by
          ext p; simp [bondSlice_apply]
        simp [hadd]
      map_smul' := fun α ψ ↦ by
        ext c
        have hsmul : bondSlice u v c (α • ψ) = α • bondSlice u v c ψ := by
          ext p; simp [bondSlice_apply]
        simp [hsmul] }

/-- Entrywise evaluation of `liftBondOp` via `bondSlice`. -/
@[simp]
theorem liftBondOp_apply (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (u v : V) (huv : u ≠ v)
    (A : BondSpace (G'.degree u) (G'.degree v) →L[ℂ] BondSpace (G'.degree u) (G'.degree v))
    (ψ : GraphSpinSpace G') (c : GraphSpinConfig G') :
    liftBondOp G' u v huv A ψ c =
      A (WithLp.toLp 2 fun p ↦ ψ (Function.update (Function.update c u p.1) v p.2)) (c u, c v) :=
  by rfl

/-- Explicit matrix-element sum formula for `liftBondOp` in the standard product basis. -/
theorem liftBondOp_apply_sum (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (u v : V) (huv : u ≠ v)
    (A : BondSpace (G'.degree u) (G'.degree v) →L[ℂ] BondSpace (G'.degree u) (G'.degree v))
    (ψ : GraphSpinSpace G') (c : GraphSpinConfig G') :
    liftBondOp G' u v huv A ψ c =
      ∑ p : Fin (G'.degree u + 1) × Fin (G'.degree v + 1),
        inner ℂ (EuclideanSpace.single (c u, c v) (1 : ℂ))
          (A (EuclideanSpace.single p (1 : ℂ))) *
          ψ (Function.update (Function.update c u p.1) v p.2) := by
  rw [liftBondOp_apply]
  have hexp :
      (WithLp.toLp 2 fun p : Fin (G'.degree u + 1) × Fin (G'.degree v + 1) ↦
          ψ (Function.update (Function.update c u p.1) v p.2)) =
        ∑ p : Fin (G'.degree u + 1) × Fin (G'.degree v + 1),
          ψ (Function.update (Function.update c u p.1) v p.2) •
            EuclideanSpace.single p (1 : ℂ) := by
    ext q
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      PiLp.ofLp_single, Pi.single_apply]
    rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hpq; simp [hpq.symm]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  rw [hexp, map_sum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, mul_comm]

@[simp]
theorem liftBondOp_zero (G' : SimpleGraph V) [DecidableRel G'.Adj] (u v : V) (huv : u ≠ v) :
    liftBondOp G' u v huv 0 = 0 := by
  ext ψ c; simp

@[simp]
theorem liftBondOp_one (G' : SimpleGraph V) [DecidableRel G'.Adj] (u v : V) (huv : u ≠ v) :
    liftBondOp G' u v huv 1 = 1 := by
  ext ψ c
  simp only [liftBondOp_apply, one_apply_eq_self]
  change ψ (Function.update (Function.update c u (c u)) v (c v)) = ψ c
  rw [Function.update_eq_self, Function.update_eq_self]

theorem liftBondOp_add (G' : SimpleGraph V) [DecidableRel G'.Adj] (u v : V) (huv : u ≠ v)
    (A B : BondSpace (G'.degree u) (G'.degree v) →L[ℂ] BondSpace (G'.degree u) (G'.degree v)) :
    liftBondOp G' u v huv (A + B) = liftBondOp G' u v huv A + liftBondOp G' u v huv B := by
  ext ψ c; simp

theorem liftBondOp_sub (G' : SimpleGraph V) [DecidableRel G'.Adj] (u v : V) (huv : u ≠ v)
    (A B : BondSpace (G'.degree u) (G'.degree v) →L[ℂ] BondSpace (G'.degree u) (G'.degree v)) :
    liftBondOp G' u v huv (A - B) = liftBondOp G' u v huv A - liftBondOp G' u v huv B := by
  ext ψ c; simp

theorem liftBondOp_smul (G' : SimpleGraph V) [DecidableRel G'.Adj] (u v : V) (huv : u ≠ v)
    (α : ℂ)
    (A : BondSpace (G'.degree u) (G'.degree v) →L[ℂ] BondSpace (G'.degree u) (G'.degree v)) :
    liftBondOp G' u v huv (α • A) = α • liftBondOp G' u v huv A := by
  ext ψ c; simp

theorem liftBondOp_mul (G' : SimpleGraph V) [DecidableRel G'.Adj] (u v : V) (huv : u ≠ v)
    (A B : BondSpace (G'.degree u) (G'.degree v) →L[ℂ] BondSpace (G'.degree u) (G'.degree v)) :
    liftBondOp G' u v huv (A * B) = liftBondOp G' u v huv A * liftBondOp G' u v huv B := by
  ext ψ c
  change A (B (bondSlice u v c ψ)) (c u, c v) =
    A (bondSlice u v c (liftBondOp G' u v huv B ψ)) (c u, c v)
  refine congrArg (fun x : BondSpace (G'.degree u) (G'.degree v) ↦ x (c u, c v)) (congrArg A ?_)
  apply PiLp.ext
  intro q
  simp only [bondSlice_apply, liftBondOp_apply]
  have h1 : (Function.update (Function.update c u q.1) v q.2) u = q.1 := by
    rw [Function.update_of_ne huv, Function.update_self]
  have h2 : (Function.update (Function.update c u q.1) v q.2) v = q.2 :=
    Function.update_self _ _ _
  change _ = B (bondSlice u v (Function.update (Function.update c u q.1) v q.2) ψ)
    ((Function.update (Function.update c u q.1) v q.2) u,
      (Function.update (Function.update c u q.1) v q.2) v)
  rw [h1, h2, bondSlice_update huv c ψ q]

private abbrev RestSpinConfig (G' : SimpleGraph V) [DecidableRel G'.Adj] (u v : V) : Type _ :=
  ∀ w : {w : V // w ≠ u ∧ w ≠ v}, Fin (G'.degree w.1 + 1)

private noncomputable def mkConfig (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (u v : V) (r : RestSpinConfig G' u v)
    (p : Fin (G'.degree u + 1) × Fin (G'.degree v + 1)) : GraphSpinConfig G' :=
  Function.update (Function.update
    (fun w : V ↦ if h : w ≠ u ∧ w ≠ v then r ⟨w, h⟩ else ⟨0, Nat.succ_pos _⟩) u p.1) v p.2

private lemma mkConfig_u (G' : SimpleGraph V) [DecidableRel G'.Adj] (u v : V) (huv : u ≠ v)
    (r : RestSpinConfig G' u v) (p : Fin (G'.degree u + 1) × Fin (G'.degree v + 1)) :
    mkConfig G' u v r p u = p.1 := by
  dsimp only [mkConfig]
  rw [Function.update_of_ne huv, Function.update_self]

private lemma mkConfig_v (G' : SimpleGraph V) [DecidableRel G'.Adj] (u v : V)
    (r : RestSpinConfig G' u v) (p : Fin (G'.degree u + 1) × Fin (G'.degree v + 1)) :
    mkConfig G' u v r p v = p.2 := by
  dsimp only [mkConfig]
  rw [Function.update_self]

private lemma mkConfig_update (G' : SimpleGraph V) [DecidableRel G'.Adj] (u v : V) (huv : u ≠ v)
    (r : RestSpinConfig G' u v) (q p : Fin (G'.degree u + 1) × Fin (G'.degree v + 1)) :
    Function.update (Function.update (mkConfig G' u v r q) u p.1) v p.2 =
      mkConfig G' u v r p := by
  funext w
  by_cases hwv : w = v
  · subst hwv; rw [Function.update_self, mkConfig_v]
  · by_cases hwu : w = u
    · subst hwu; rw [Function.update_of_ne hwv, Function.update_self, mkConfig_u _ _ _ huv]
    · rw [Function.update_of_ne hwv, Function.update_of_ne hwu]
      dsimp only [mkConfig]
      rw [Function.update_of_ne hwv, Function.update_of_ne hwu,
        Function.update_of_ne hwv, Function.update_of_ne hwu]

private noncomputable def configSplitEquiv (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (u v : V) (huv : u ≠ v) :
    GraphSpinConfig G' ≃
      RestSpinConfig G' u v × (Fin (G'.degree u + 1) × Fin (G'.degree v + 1)) where
  toFun c := (fun w ↦ c w.1, (c u, c v))
  invFun rp := mkConfig G' u v rp.1 rp.2
  left_inv c := by
    funext w
    dsimp only
    by_cases hwv : w = v
    · subst hwv; rw [mkConfig_v]
    · by_cases hwu : w = u
      · subst hwu; rw [mkConfig_u _ _ _ huv]
      · dsimp only [mkConfig]
        rw [Function.update_of_ne hwv, Function.update_of_ne hwu]
        split_ifs with h
        · rfl
        · exact absurd ⟨hwu, hwv⟩ h
  right_inv rp := by
    rcases rp with ⟨r, p⟩
    refine Prod.ext (funext fun w ↦ ?_) (Prod.ext (mkConfig_u G' u v huv r p)
      (mkConfig_v G' u v r p))
    dsimp only [mkConfig]
    rw [Function.update_of_ne w.2.2, Function.update_of_ne w.2.1]
    split_ifs with h
    · rfl
    · exact absurd w.2 h

private noncomputable def restSlice {G' : SimpleGraph V} [DecidableRel G'.Adj]
    (u v : V) (ψ : GraphSpinSpace G') (r : RestSpinConfig G' u v) :
    BondSpace (G'.degree u) (G'.degree v) :=
  WithLp.toLp 2 fun p ↦ ψ (mkConfig G' u v r p)

private lemma restSlice_liftBondOp {G' : SimpleGraph V} [DecidableRel G'.Adj]
    (u v : V) (huv : u ≠ v)
    (A : BondSpace (G'.degree u) (G'.degree v) →L[ℂ] BondSpace (G'.degree u) (G'.degree v))
    (ψ : GraphSpinSpace G') (r : RestSpinConfig G' u v) :
    restSlice u v (liftBondOp G' u v huv A ψ) r = A (restSlice u v ψ r) := by
  apply PiLp.ext
  intro q
  simp only [restSlice, liftBondOp_apply, mkConfig_u _ _ _ huv, mkConfig_v]
  refine congrArg (fun x : BondSpace (G'.degree u) (G'.degree v) ↦ x q) (congrArg A ?_)
  apply PiLp.ext
  intro p
  exact congrArg ψ (mkConfig_update G' u v huv r q p)

private lemma inner_eq_sum_restSlice {G' : SimpleGraph V} [DecidableRel G'.Adj]
    (u v : V) (huv : u ≠ v) (φ ψ : GraphSpinSpace G') :
    inner ℂ φ ψ = ∑ r : RestSpinConfig G' u v,
      inner ℂ (restSlice u v φ r) (restSlice u v ψ r) := by
  rw [PiLp.inner_apply]
  have hsum := Fintype.sum_equiv (configSplitEquiv G' u v huv)
    (fun c : GraphSpinConfig G' ↦ inner ℂ (φ c) (ψ c))
    (fun rp ↦ inner ℂ (restSlice u v φ rp.1 rp.2) (restSlice u v ψ rp.1 rp.2))
    fun c ↦ by
      have hc : mkConfig G' u v (configSplitEquiv G' u v huv c).1
          (configSplitEquiv G' u v huv c).2 = c :=
        (configSplitEquiv G' u v huv).left_inv c
      simp only [restSlice]
      rw [hc]
  rw [hsum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [PiLp.inner_apply]

theorem liftBondOp_adjoint (G' : SimpleGraph V) [DecidableRel G'.Adj] (u v : V) (huv : u ≠ v)
    (A : BondSpace (G'.degree u) (G'.degree v) →L[ℂ] BondSpace (G'.degree u) (G'.degree v)) :
    (liftBondOp G' u v huv A).adjoint = liftBondOp G' u v huv A.adjoint := by
  apply ContinuousLinearMap.ext; intro ψ
  apply ext_inner_left ℂ; intro φ
  rw [ContinuousLinearMap.adjoint_inner_right, inner_eq_sum_restSlice u v huv,
    inner_eq_sum_restSlice u v huv]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [restSlice_liftBondOp, restSlice_liftBondOp, ContinuousLinearMap.adjoint_inner_right]

theorem liftBondOp_star (G' : SimpleGraph V) [DecidableRel G'.Adj] (u v : V) (huv : u ≠ v)
    (A : BondSpace (G'.degree u) (G'.degree v) →L[ℂ] BondSpace (G'.degree u) (G'.degree v)) :
    star (liftBondOp G' u v huv A) = liftBondOp G' u v huv (star A) :=
  liftBondOp_adjoint G' u v huv A

theorem liftBondOp_isSelfAdjoint (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (u v : V) (huv : u ≠ v)
    {A : BondSpace (G'.degree u) (G'.degree v) →L[ℂ] BondSpace (G'.degree u) (G'.degree v)}
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (liftBondOp G' u v huv A) := by
  change star (liftBondOp G' u v huv A) = liftBondOp G' u v huv A
  rw [liftBondOp_star, hA.star_eq]

theorem liftBondOp_isOrthProj (G' : SimpleGraph V) [DecidableRel G'.Adj] (u v : V) (huv : u ≠ v)
    {P : BondSpace (G'.degree u) (G'.degree v) →L[ℂ] BondSpace (G'.degree u) (G'.degree v)}
    (hP : IsOrthProj P) : IsOrthProj (liftBondOp G' u v huv P) := by
  rw [isOrthProj_def] at hP ⊢
  exact ⟨liftBondOp_isSelfAdjoint G' u v huv hP.1, by rw [← liftBondOp_mul, hP.2]⟩

theorem liftBondOp_loewnerLE (G' : SimpleGraph V) [DecidableRel G'.Adj] (u v : V) (huv : u ≠ v)
    {A B : BondSpace (G'.degree u) (G'.degree v) →L[ℂ] BondSpace (G'.degree u) (G'.degree v)}
    (hAB : loewnerLE A B) :
    loewnerLE (liftBondOp G' u v huv A) (liftBondOp G' u v huv B) := by
  intro ψ
  rw [← liftBondOp_sub, inner_eq_sum_restSlice u v huv, Complex.re_sum]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  rw [restSlice_liftBondOp]
  exact hAB (restSlice u v ψ r)

theorem liftBondOp_isSubspaceTest (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (u v : V) (huv : u ≠ v)
    {Q A : BondSpace (G'.degree u) (G'.degree v) →L[ℂ] BondSpace (G'.degree u) (G'.degree v)}
    (hQA : IsSubspaceTest Q A) :
    IsSubspaceTest (liftBondOp G' u v huv Q) (liftBondOp G' u v huv A) := by
  refine ⟨liftBondOp_isSelfAdjoint G' u v huv hQA.1, ?_, ?_, ?_⟩
  · rw [← liftBondOp_zero G' u v huv]; exact liftBondOp_loewnerLE G' u v huv hQA.2.1
  · rw [← liftBondOp_one G' u v huv]; exact liftBondOp_loewnerLE G' u v huv hQA.2.2.1
  · rw [← liftBondOp_mul, hQA.2.2.2]

theorem liftBondOp_norm (G' : SimpleGraph V) [DecidableRel G'.Adj] (u v : V) (huv : u ≠ v)
    (A : BondSpace (G'.degree u) (G'.degree v) →L[ℂ] BondSpace (G'.degree u) (G'.degree v)) :
    ‖liftBondOp G' u v huv A‖ = ‖A‖ := by
  have hnorm_sq : ∀ ψ : GraphSpinSpace G',
      ‖ψ‖ ^ 2 = ∑ r : RestSpinConfig G' u v, ‖restSlice u v ψ r‖ ^ 2 := by
    intro ψ
    have h1 := congrArg Complex.re (inner_eq_sum_restSlice u v huv ψ ψ)
    rw [Complex.re_sum] at h1
    have hl : Complex.re (inner ℂ ψ ψ) = ‖ψ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hr : ∀ r : RestSpinConfig G' u v,
        Complex.re (inner ℂ (restSlice u v ψ r) (restSlice u v ψ r)) = ‖restSlice u v ψ r‖ ^ 2 :=
      fun r ↦ by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hl] at h1
    simpa only [hr] using h1
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun ψ ↦ ?_
    have hsq : ‖liftBondOp G' u v huv A ψ‖ ^ 2 ≤ (‖A‖ * ‖ψ‖) ^ 2 := by
      rw [hnorm_sq, mul_pow, hnorm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [restSlice_liftBondOp]
      have hle := A.le_opNorm (restSlice u v ψ r)
      nlinarith [norm_nonneg (A (restSlice u v ψ r)), norm_nonneg A,
        norm_nonneg (restSlice u v ψ r)]
    nlinarith [norm_nonneg (liftBondOp G' u v huv A ψ), mul_nonneg (norm_nonneg A) (norm_nonneg ψ)]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let r₀ : RestSpinConfig G' u v := fun _ ↦ ⟨0, Nat.succ_pos _⟩
    let ψ : GraphSpinSpace G' := WithLp.toLp 2 fun c : GraphSpinConfig G' ↦
      if (fun w : {w : V // w ≠ u ∧ w ≠ v} ↦ c w.1) = r₀ then x (c u, c v) else 0
    have hslice : ∀ r : RestSpinConfig G' u v,
        restSlice u v ψ r = if r = r₀ then x else 0 := by
      intro r
      ext p
      have hrest : (fun w : {w : V // w ≠ u ∧ w ≠ v} ↦ mkConfig G' u v r p w.1) = r := by
        ext w
        dsimp only [mkConfig]
        rw [Function.update_of_ne w.2.2, Function.update_of_ne w.2.1]
        split_ifs with h
        · rfl
        · exact absurd w.2 h
      simp only [restSlice, ψ, hrest]
      split_ifs with hrr₀
      · rw [mkConfig_u _ _ _ huv, mkConfig_v]
      · rfl
    have hψ_norm : ‖ψ‖ = ‖x‖ := by
      have hsq := hnorm_sq ψ
      simp_rw [hslice] at hsq
      rw [Finset.sum_eq_single r₀] at hsq
      · simp only [↓reduceIte] at hsq
        nlinarith [norm_nonneg ψ, norm_nonneg x]
      · intro r _ hrr₀; simp [hrr₀]
      · intro hr₀; exact absurd (Finset.mem_univ r₀) hr₀
    have hAψ_norm : ‖liftBondOp G' u v huv A ψ‖ = ‖A x‖ := by
      have hsq := hnorm_sq (liftBondOp G' u v huv A ψ)
      simp_rw [restSlice_liftBondOp, hslice] at hsq
      rw [Finset.sum_eq_single r₀] at hsq
      · simp only [↓reduceIte] at hsq
        nlinarith [norm_nonneg (liftBondOp G' u v huv A ψ), norm_nonneg (A x)]
      · intro r _ hrr₀; simp [hrr₀]
      · intro hr₀; exact absurd (Finset.mem_univ r₀) hr₀
    have hle := (liftBondOp G' u v huv A).le_opNorm ψ
    rwa [hψ_norm, hAψ_norm] at hle

theorem liftBondOp_commute_of_disjoint (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {u₁ v₁ u₂ v₂ : V} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂)
    (hdisj : Disjoint ({u₁, v₁} : Set V) {u₂, v₂})
    (A : BondSpace (G'.degree u₁) (G'.degree v₁) →L[ℂ] BondSpace (G'.degree u₁) (G'.degree v₁))
    (B : BondSpace (G'.degree u₂) (G'.degree v₂) →L[ℂ] BondSpace (G'.degree u₂) (G'.degree v₂)) :
    Commute (liftBondOp G' u₁ v₁ h₁ A) (liftBondOp G' u₂ v₂ h₂ B) := by
  have hu₁u₂ : u₁ ≠ u₂ := fun h ↦
    Set.disjoint_left.mp hdisj (Set.mem_insert u₁ {v₁}) (by rw [h]; exact Set.mem_insert u₂ {v₂})
  have hu₁v₂ : u₁ ≠ v₂ := fun h ↦
    Set.disjoint_left.mp hdisj (Set.mem_insert u₁ {v₁})
      (by rw [h]; exact Set.mem_insert_of_mem u₂ rfl)
  have hv₁u₂ : v₁ ≠ u₂ := fun h ↦
    Set.disjoint_left.mp hdisj (Set.mem_insert_of_mem u₁ rfl)
      (by rw [h]; exact Set.mem_insert u₂ {v₂})
  have hv₁v₂ : v₁ ≠ v₂ := fun h ↦
    Set.disjoint_left.mp hdisj (Set.mem_insert_of_mem u₁ rfl)
      (by rw [h]; exact Set.mem_insert_of_mem u₂ rfl)
  ext ψ c
  change liftBondOp G' u₁ v₁ h₁ A (liftBondOp G' u₂ v₂ h₂ B ψ) c =
    liftBondOp G' u₂ v₂ h₂ B (liftBondOp G' u₁ v₁ h₁ A ψ) c
  rw [liftBondOp_apply_sum, liftBondOp_apply_sum]
  simp_rw [liftBondOp_apply_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  have h1u : Function.update (Function.update c u₁ p.1) v₁ p.2 u₂ = c u₂ := by
    rw [Function.update_of_ne hv₁u₂.symm, Function.update_of_ne hu₁u₂.symm]
  have h1v : Function.update (Function.update c u₁ p.1) v₁ p.2 v₂ = c v₂ := by
    rw [Function.update_of_ne hv₁v₂.symm, Function.update_of_ne hu₁v₂.symm]
  have h2u : Function.update (Function.update c u₂ q.1) v₂ q.2 u₁ = c u₁ := by
    rw [Function.update_of_ne hu₁v₂, Function.update_of_ne hu₁u₂]
  have h2v : Function.update (Function.update c u₂ q.1) v₂ q.2 v₁ = c v₁ := by
    rw [Function.update_of_ne hv₁v₂, Function.update_of_ne hv₁u₂]
  have hupd :
      Function.update (Function.update (Function.update (Function.update c u₁ p.1) v₁ p.2)
          u₂ q.1) v₂ q.2 =
        Function.update (Function.update (Function.update (Function.update c u₂ q.1) v₂ q.2)
          u₁ p.1) v₁ p.2 := by
    rw [Function.update_comm hv₁u₂, Function.update_comm hu₁u₂,
      Function.update_comm hv₁v₂, Function.update_comm hu₁v₂]
  rw [h1u, h1v, h2u, h2v, hupd]
  ring

theorem liftBondOp_swap (G' : SimpleGraph V) [DecidableRel G'.Adj] (u v : V) (huv : u ≠ v)
    (A : BondSpace (G'.degree u) (G'.degree v) →L[ℂ] BondSpace (G'.degree u) (G'.degree v)) :
    liftBondOp G' v u huv.symm
        (((bondSwapEquiv (G'.degree u) (G'.degree v)).toContinuousLinearMap.comp A).comp
          (bondSwapEquiv (G'.degree u) (G'.degree v)).symm.toContinuousLinearMap) =
      liftBondOp G' u v huv A := by
  ext ψ c
  rw [liftBondOp_apply, liftBondOp_apply]
  change (bondSwapEquiv (G'.degree u) (G'.degree v)
    (A ((bondSwapEquiv (G'.degree u) (G'.degree v)).symm
      (bondSlice v u c ψ)))) (c v, c u) = A (bondSlice u v c ψ) (c u, c v)
  rw [bondSwapEquiv_apply]
  refine congrArg (fun x : BondSpace (G'.degree u) (G'.degree v) ↦ x (c u, c v)) (congrArg A ?_)
  apply PiLp.ext
  intro p
  simp only [bondSwapEquiv_symm, bondSwapEquiv_apply, bondSlice_apply]
  rw [Function.update_comm huv]

end GraphAKLTHamiltonian

section BondTraceCorollaries

/-- Trace (rank) of the low-spin bond projector `Q_e = 1 - P_e`:
`tr(Q_e) = (d₁ + 1)(d₂ + 1) - (d₁ + d₂ + 1) = d₁ d₂ = 4 S₁ S₂` (`EVGS.tex:1086`). -/
theorem trace_bondLowSpinProj (d₁ d₂ : ℕ) :
    LinearMap.trace ℂ (BondSpace d₁ d₂) (bondLowSpinProj d₁ d₂).toLinearMap =
      ((d₁ : ℂ) * (d₂ : ℂ)) := by
  rw [bondLowSpinProj_def, ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one,
    map_sub, LinearMap.trace_one, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, trace_bondMaxSpinProj]
  push_cast
  ring

/-- Overlap trace decomposition (`EVGS.tex:2061-2065`):
`tr(R_{e, r} R_{e, s}) = tr[(R_{e, r} - Q_e)(R_{e, s} - Q_e)] + tr(Q_e)`. -/
theorem trace_bondTestProj_mul (d₁ d₂ : ℕ) (r s : Sphere3) :
    LinearMap.trace ℂ (BondSpace d₁ d₂) (bondTestProj d₁ d₂ r * bondTestProj d₁ d₂ s).toLinearMap =
      LinearMap.trace ℂ (BondSpace d₁ d₂)
        ((bondTestProj d₁ d₂ r - bondLowSpinProj d₁ d₂) *
          (bondTestProj d₁ d₂ s - bondLowSpinProj d₁ d₂)).toLinearMap +
        LinearMap.trace ℂ (BondSpace d₁ d₂) (bondLowSpinProj d₁ d₂).toLinearMap := by
  set Q := bondLowSpinProj d₁ d₂
  have hQ := isOrthProj_bondLowSpinProj d₁ d₂
  have hRrQ : bondTestProj d₁ d₂ r * Q = Q := bondTestProj_mul_bondLowSpinProj d₁ d₂ r
  have hQRs : Q * bondTestProj d₁ d₂ s = Q := by
    calc
      Q * bondTestProj d₁ d₂ s = star Q * star (bondTestProj d₁ d₂ s) := by
        rw [hQ.1.star_eq, (isSelfAdjoint_bondTestProj d₁ d₂ s).star_eq]
      _ = star (bondTestProj d₁ d₂ s * Q) := (star_mul _ _).symm
      _ = Q := by rw [bondTestProj_mul_bondLowSpinProj d₁ d₂ s, hQ.1.star_eq]
  have hmul :
      (bondTestProj d₁ d₂ r - Q) * (bondTestProj d₁ d₂ s - Q) + Q =
        bondTestProj d₁ d₂ r * bondTestProj d₁ d₂ s := by
    rw [sub_mul, mul_sub, mul_sub, hRrQ, hQRs, hQ.2]
    abel
  rw [← hmul, ContinuousLinearMap.toLinearMap_add, map_add]

end BondTraceCorollaries

end Papers.arxiv_2206_15292
