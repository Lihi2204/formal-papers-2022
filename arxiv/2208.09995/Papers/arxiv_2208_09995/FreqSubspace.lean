module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yushi Shi, Ting Li, and Jiandong Zhu,
"A Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
nonidentical Kuramoto oscillators", arXiv:2208.09995 (v1), https://arxiv.org/abs/2208.09995v1.
Original paper copyright (c) 2022 Yushi Shi, Ting Li, and Jiandong Zhu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2208_09995.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# High-Dimensional Nonidentical Kuramoto Oscillators: Norm Conservation, Planar Reduction, and `W`

Norm conservation and radial normalization to the unit sphere, the $n = 2$ planar embedding
equivalence with the classical Kuramoto phase model, and the Cayley–Hamilton and structural
characterizations of the frequency agreement subspace $W$ from Yushi Shi, Ting Li, and Jiandong
Zhu, *A Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
nonidentical Kuramoto oscillators* (`arXiv:2208.09995v1`).

## Main declarations

* Norm conservation and radial scaling:
  `Papers.arxiv_2208_09995.norm_eq_of_isKuramotoGeneralSolution`,
  `Papers.arxiv_2208_09995.isKuramotoSphereSolution_iff_isKuramotoGeneralSolution`,
  `Papers.arxiv_2208_09995.isKuramotoSphereSolution_inv_norm_smul`,
  `Papers.arxiv_2208_09995.isKuramotoSphereSolution_inv_norm_smul_of_norm_eq`.
* Planar $n = 2$ embedding equivalence:
  `Papers.arxiv_2208_09995.isClassicalKuramotoSolution_iff_isKuramotoSphereSolution`.
* Frequency agreement subspace $W$ and structural characterizations:
  `Papers.arxiv_2208_09995.freqSyncSubspace_eq_iInf_ker_sub_zero`,
  `Papers.arxiv_2208_09995.freqSyncSubspace_eq_iInf_range_ker_mul_pow`,
  `Papers.arxiv_2208_09995.freqSyncSubspace_eq_iInf_nat_ker_mul_pow`,
  `Papers.arxiv_2208_09995.toEuclideanLin_mem_freqSyncSubspace`,
  `Papers.arxiv_2208_09995.freqSyncSubspace_eq_top_of_forall_eq`,
  `Papers.arxiv_2208_09995.rank_freqSyncSubspace_two_pos_iff`,
  `Papers.arxiv_2208_09995.freqSyncSubspace_eq_ker_of_smul`,
  `Papers.arxiv_2208_09995.freqSyncSubspace_eq_iInf_ker_of_commute`,
  `Papers.arxiv_2208_09995.rank_freqSyncSubspace_pos_iff_det_eq_zero_of_smul`,
  `Papers.arxiv_2208_09995.det_eq_zero_of_odd_of_skewSymm`,
  `Papers.arxiv_2208_09995.freqSyncSubspace_ne_bot_of_span_eq_iInf_ker`.

## Source correspondence

* Section 1 (`Shi_Zhu_820.tex`, lines 97–114):
  Eq. `\label{eq01}` norm conservation and radial normalization
  (`norm_eq_of_isKuramotoGeneralSolution`, `isKuramotoSphereSolution_inv_norm_smul`,
  `isKuramotoSphereSolution_inv_norm_smul_of_norm_eq`), Eq. `\label{eq001}` equivalence
  (`isKuramotoSphereSolution_iff_isKuramotoGeneralSolution`).
* Section 2 (lines 211–229): planar $n = 2$ embedding equivalence
  (`isClassicalKuramotoSolution_iff_isKuramotoSphereSolution`).
* Section 3 (lines 254–257, 295–330, 425–437): Eq. `\label{eqn006}`
  (`freqSyncSubspace_eq_iInf_ker_sub_zero`), Lemma 4 (`\label{lem5}`,
  `freqSyncSubspace_eq_iInf_range_ker_mul_pow`, `freqSyncSubspace_eq_iInf_nat_ker_mul_pow`,
  `toEuclideanLin_mem_freqSyncSubspace`), Remark 1 (`\label{rek1}`,
  `rank_freqSyncSubspace_two_pos_iff`), Remark 2 (`\label{rek021}`,
  `freqSyncSubspace_eq_top_of_forall_eq`, `freqSyncSubspace_eq_ker_of_smul`,
  `freqSyncSubspace_eq_iInf_ker_of_commute`), Remark 3 (`\label{rem2}`,
  `rank_freqSyncSubspace_pos_iff_det_eq_zero_of_smul`, `det_eq_zero_of_odd_of_skewSymm`),
  Remark 4 (`\label{rem4}`, `freqSyncSubspace_ne_bot_of_span_eq_iInf_ker`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_09995

open Filter Matrix Set Topology
open scoped Polynomial

/-! ### 1. Norm Conservation and Radial Scaling -/

section NormConservationAndScaling

private lemma inner_self_toEuclideanLin_eq_zero_of_skewSymm {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = -M) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (M.toEuclideanLin x) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply]
  have h1 : (M *ᵥ x.ofLp) ⬝ᵥ x.ofLp = x.ofLp ⬝ᵥ (Mᵀ *ᵥ x.ofLp) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hM, Matrix.neg_mulVec, dotProduct_neg, dotProduct_comm] at h1
  rw [dotProduct_comm]; linarith

private lemma eq_of_hasDerivWithinAt_zero_Ici {f : ℝ → ℝ}
    (hd : ∀ s ≥ 0, HasDerivWithinAt f 0 (Ici 0) s) {t : ℝ} (ht : t ≥ 0) : f t = f 0 := by
  refine (convex_Ici 0).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hd s hs).differentiableWithinAt) (fun s hs ↦ ?_) ht (le_rfl : (0 : ℝ) ∈ Ici 0)
  ext1; simp [(hd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]

/-- **Norm conservation for the high-dimensional Kuramoto model**: if every natural-frequency
matrix `Ω i` is skew-symmetric, then along any forward solution of `kuramotoGeneralField` each
oscillator state norm `‖r t i‖` remains constant for all `t ≥ 0`. -/
theorem norm_eq_of_isKuramotoGeneralSolution {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) (hr : IsKuramotoGeneralSolution Ω k A r)
    {t : ℝ} (ht : t ≥ 0) (i : Fin m) : ‖r t i‖ = ‖r 0 i‖ := by
  have hsq : ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ inner ℝ (r u i) (r u i)) 0 (Ici 0) s := by
    intro s hs; obtain ⟨hne, hd⟩ := isKuramotoGeneralSolution_iff.mp hr s hs
    have hdi := hasDerivWithinAt_pi.mp hd i
    have hinner0 : inner ℝ (r s i) (kuramotoGeneralField Ω k A (r s) i) = 0 := by
      have hself_ne : inner ℝ (r s i) (r s i) ≠ 0 := inner_self_ne_zero.mpr (hne i)
      rw [kuramotoGeneralField_apply, inner_add_right,
        inner_self_toEuclideanLin_eq_zero_of_skewSymm (hΩ i), zero_add, inner_smul_right, inner_sum]
      suffices ∑ j, inner ℝ (r s i)
          (A i j • (r s j - (inner ℝ (r s i) (r s j) / inner ℝ (r s i) (r s i)) • r s i)) = 0 by
        rw [this, mul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [inner_smul_right, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hself_ne,
        sub_self, mul_zero]
    have hd_sq := hdi.inner ℝ hdi
    rwa [real_inner_comm (r s i) (kuramotoGeneralField Ω k A (r s) i), hinner0, add_zero] at hd_sq
  have heq := eq_of_hasDerivWithinAt_zero_Ici hsq ht
  simp only [real_inner_self_eq_norm_sq] at heq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq

/-- Under skew-symmetric natural-frequency matrices, a curve `r` is a unit-sphere Kuramoto solution
if and only if it starts on the unit sphere (`‖r 0 i‖ = 1`) and solves the general Kuramoto
system. -/
theorem isKuramotoSphereSolution_iff_isKuramotoGeneralSolution {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)} (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) :
    IsKuramotoSphereSolution Ω k A r ↔
      (∀ i, ‖r 0 i‖ = 1) ∧ IsKuramotoGeneralSolution Ω k A r := by
  have hfield_eq : ∀ u : Fin m → EuclideanSpace ℝ (Fin n), (∀ i, ‖u i‖ = 1) →
      kuramotoGeneralField Ω k A u = kuramotoSphereField Ω k A u := fun u hu ↦ by
    ext i : 1; simp [kuramotoGeneralField_apply, kuramotoSphereField_apply, hu i]
  rw [isKuramotoSphereSolution_iff, isKuramotoGeneralSolution_iff]
  refine ⟨fun hr ↦ ⟨(hr 0 le_rfl).1, fun t ht ↦ ?_⟩, fun ⟨h0, hr⟩ t ht ↦ ?_⟩
  · obtain ⟨hnorm, hd⟩ := hr t ht
    exact ⟨fun i hzero ↦ by simpa [hzero] using hnorm i, hfield_eq (r t) hnorm ▸ hd⟩
  · have hr' : IsKuramotoGeneralSolution Ω k A r := isKuramotoGeneralSolution_iff.mpr hr
    have hnorm : ∀ i, ‖r t i‖ = 1 := fun i ↦
      (norm_eq_of_isKuramotoGeneralSolution hΩ hr' ht i).trans (h0 i)
    exact ⟨hnorm, hfield_eq (r t) hnorm ▸ (hr t ht).2⟩

/-- **Radial normalization to the unit sphere**: if `r` solves `kuramotoGeneralField` with
skew-symmetric `Ω i`, then `t i ↦ ‖r 0 i‖⁻¹ • r t i` solves `kuramotoSphereField` with the
positively rescaled coupling matrix `(i, j) ↦ A i j * (‖r 0 j‖ / ‖r 0 i‖)`. -/
theorem isKuramotoSphereSolution_inv_norm_smul {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) (hr : IsKuramotoGeneralSolution Ω k A r) :
    IsKuramotoSphereSolution Ω k (Matrix.of fun i j ↦ A i j * (‖r 0 j‖ / ‖r 0 i‖))
      (fun t i ↦ (‖r 0 i‖)⁻¹ • r t i) := by
  rw [isKuramotoSphereSolution_iff]
  intro t ht
  have h0_ne : ∀ i, ‖r 0 i‖ ≠ 0 := fun i ↦
    norm_ne_zero_iff.mpr ((isKuramotoGeneralSolution_iff.mp hr 0 le_rfl).1 i)
  have h0_pos : ∀ i, 0 < ‖r 0 i‖ := fun i ↦
    norm_pos_iff.mpr ((isKuramotoGeneralSolution_iff.mp hr 0 le_rfl).1 i)
  have hnorm_t : ∀ i, ‖r t i‖ = ‖r 0 i‖ := norm_eq_of_isKuramotoGeneralSolution hΩ hr ht
  refine ⟨fun i ↦ ?_, hasDerivWithinAt_pi.mpr fun i ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (h0_pos i), hnorm_t i,
      inv_mul_cancel₀ (h0_ne i)]
  · refine ((hasDerivWithinAt_pi.mp (isKuramotoGeneralSolution_iff.mp hr t ht).2 i).const_smul
        (‖r 0 i‖)⁻¹).congr_deriv ?_
    rw [kuramotoGeneralField_apply, kuramotoSphereField_apply, smul_add, LinearMap.map_smul,
      smul_comm (‖r 0 i‖)⁻¹ k, Finset.smul_sum]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hci := h0_ne i; have hcj := h0_ne j
    simp only [Matrix.of_apply, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hnorm_t i, smul_sub, smul_smul]
    congr 1 <;> congr 1 <;> field_simp

/-- When all oscillators have equal initial radii `‖r 0 i‖ = ‖r 0 j‖`, radial normalization
`t i ↦ ‖r 0 i‖⁻¹ • r t i` maps any forward solution of `kuramotoGeneralField` directly to a
unit-sphere solution of `kuramotoSphereField` with the unchanged adjacency matrix `A`. -/
theorem isKuramotoSphereSolution_inv_norm_smul_of_norm_eq {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) (hr : IsKuramotoGeneralSolution Ω k A r)
    (hnorm : ∀ i j, ‖r 0 i‖ = ‖r 0 j‖) :
    IsKuramotoSphereSolution Ω k A (fun t i ↦ (‖r 0 i‖)⁻¹ • r t i) := by
  have hA : (Matrix.of fun i j ↦ A i j * (‖r 0 j‖ / ‖r 0 i‖)) = A := by
    ext i j
    rw [Matrix.of_apply, hnorm j i,
      div_self (norm_ne_zero_iff.mpr ((isKuramotoGeneralSolution_iff.mp hr 0 le_rfl).1 i)),
      mul_one]
  exact hA ▸ isKuramotoSphereSolution_inv_norm_smul hΩ hr

end NormConservationAndScaling

/-! ### 2. Planar `n = 2` Reduction -/

section PlanarReduction

private noncomputable def circleTangentVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-Real.sin θ, Real.cos θ]

private lemma circleTangentVec_ne_zero (θ : ℝ) : circleTangentVec θ ≠ 0 := by
  have hnorm : ‖circleTangentVec θ‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [circleTangentVec, add_comm, Real.cos_sq_add_sin_sq]
  intro h0; rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm

private lemma hasDerivWithinAt_circlePhaseVec {φ : ℝ → ℝ} {d t : ℝ} {s : Set ℝ}
    (hφ : HasDerivWithinAt φ d s t) :
    HasDerivWithinAt (fun u ↦ circlePhaseVec (φ u)) (d • circleTangentVec (φ t)) s t := by
  simp_rw [circlePhaseVec_def]
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  have hpi : HasDerivWithinAt (fun u : ℝ ↦ ![Real.cos (φ u), Real.sin (φ u)])
      (fun i : Fin 2 ↦ d * (![-Real.sin (φ t), Real.cos (φ t)] i)) s t := by
    rw [hasDerivWithinAt_pi]; intro i; fin_cases i
    · exact hφ.cos.congr_deriv (by simp; ring)
    · exact hφ.sin.congr_deriv (by simp; ring)
  exact (e.symm.hasFDerivAt.comp_hasDerivWithinAt t hpi).congr_deriv (by
    ext i; fin_cases i <;> simp [e, circleTangentVec])

private lemma kuramotoSphereField_circlePhaseVec {m : ℕ} (ω : Fin m → ℝ) (k : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (θ : Fin m → ℝ) (i : Fin m) :
    kuramotoSphereField (fun j ↦ planarSkewMatrix (ω j)) k A (fun j ↦ circlePhaseVec (θ j)) i =
      classicalKuramotoField ω k A θ i • circleTangentVec (θ i) := by
  have hskew : (planarSkewMatrix (ω i)).toEuclideanLin (circlePhaseVec (θ i)) =
      ω i • circleTangentVec (θ i) := by
    ext idx
    fin_cases idx <;> simp [planarSkewMatrix_def, circlePhaseVec_def, circleTangentVec] <;> ring
  have hterm : ∀ j : Fin m,
      circlePhaseVec (θ j) - inner ℝ (circlePhaseVec (θ i)) (circlePhaseVec (θ j)) •
        circlePhaseVec (θ i) = Real.sin (θ j - θ i) • circleTangentVec (θ i) := fun j ↦ by
    have hinner : inner ℝ (circlePhaseVec (θ i)) (circlePhaseVec (θ j)) =
        Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [circlePhaseVec_def]; ring
    rw [hinner]
    have hcs := Real.cos_sq_add_sin_sq (θ i)
    ext idx; fin_cases idx
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, circlePhaseVec_def,
        circleTangentVec, Real.sin_sub]; dsimp
      have hsin_sq : Real.sin (θ i) ^ 2 = 1 - Real.cos (θ i) ^ 2 := by linarith
      calc Real.cos (θ j) -
            (Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j)) * Real.cos (θ i)
          = Real.cos (θ j) * (1 - Real.cos (θ i) ^ 2) -
              Real.sin (θ j) * Real.cos (θ i) * Real.sin (θ i) := by ring
        _ = Real.cos (θ j) * Real.sin (θ i) ^ 2 -
              Real.sin (θ j) * Real.cos (θ i) * Real.sin (θ i) := by rw [hsin_sq]
        _ = (Real.sin (θ j) * Real.cos (θ i) - Real.cos (θ j) * Real.sin (θ i)) *
              -Real.sin (θ i) := by ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, circlePhaseVec_def,
        circleTangentVec, Real.sin_sub]; dsimp
      have hcos_sq : Real.cos (θ i) ^ 2 = 1 - Real.sin (θ i) ^ 2 := by linarith
      calc Real.sin (θ j) -
            (Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j)) * Real.sin (θ i)
          = Real.sin (θ j) * (1 - Real.sin (θ i) ^ 2) -
              Real.cos (θ j) * Real.sin (θ i) * Real.cos (θ i) := by ring
        _ = Real.sin (θ j) * Real.cos (θ i) ^ 2 -
              Real.cos (θ j) * Real.sin (θ i) * Real.cos (θ i) := by rw [hcos_sq]
        _ = (Real.sin (θ j) * Real.cos (θ i) - Real.cos (θ j) * Real.sin (θ i)) *
              Real.cos (θ i) := by ring
  rw [kuramotoSphereField_apply, hskew, classicalKuramotoField_apply, add_smul, mul_smul]
  congr 2; rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hterm j, smul_smul]

/-- **Planar reduction equivalence**: for any phase trajectory `θ : ℝ → Fin m → ℝ` differentiable
on `[0, +∞)`, `θ` solves the classical Kuramoto phase model if and only if its circle lift
`t i ↦ circlePhaseVec (θ t i)` solves the `2`-dimensional unit-sphere Kuramoto model with
frequency matrices `planarSkewMatrix (ω i)`. -/
theorem isClassicalKuramotoSolution_iff_isKuramotoSphereSolution {m : ℕ}
    {ω : Fin m → ℝ} {k : ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {θ : ℝ → Fin m → ℝ}
    (hθ : ∀ t ≥ 0, DifferentiableWithinAt ℝ θ (Ici 0) t) :
    IsClassicalKuramotoSolution ω k A θ ↔
      IsKuramotoSphereSolution (fun i ↦ planarSkewMatrix (ω i)) k A
        (fun t i ↦ circlePhaseVec (θ t i)) := by
  rw [isClassicalKuramotoSolution_iff, isKuramotoSphereSolution_iff]
  refine ⟨fun hsol t ht ↦ ⟨fun i ↦ norm_circlePhaseVec (θ t i),
    hasDerivWithinAt_pi.mpr fun i ↦ (hasDerivWithinAt_circlePhaseVec
      (hasDerivWithinAt_pi.mp (hsol t ht) i)).congr_deriv
      (kuramotoSphereField_circlePhaseVec ω k A (θ t) i).symm⟩, fun hsol t ht ↦ ?_⟩
  refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
  have hd_θ := ((differentiableWithinAt_pi.mp (hθ t ht)) i).hasDerivWithinAt
  have hd1 := hasDerivWithinAt_circlePhaseVec hd_θ
  have hd2 := (hasDerivWithinAt_pi.mp (hsol t ht).2 i).congr_deriv
    (kuramotoSphereField_circlePhaseVec ω k A (θ t) i)
  have huniq := uniqueDiffOn_Ici 0 t ht
  have heq_smul : derivWithin (fun s ↦ θ s i) (Ici 0) t • circleTangentVec (θ t i) =
      classicalKuramotoField ω k A (θ t) i • circleTangentVec (θ t i) := by
    rw [← hd1.derivWithin huniq, hd2.derivWithin huniq]
  exact (smul_left_injective ℝ (circleTangentVec_ne_zero (θ t i)) heq_smul) ▸ hd_θ

end PlanarReduction

/-! ### 3. Frequency Agreement Subspace `W`: Krylov-Kernel and Structural Characterizations -/

section FreqSyncSubspaceTheory

/-- For a nonempty oscillator ensemble (`[NeZero m]`), `freqSyncSubspace Ω` equals the intersection
over `l ∈ [1, n]` and `i ≠ 0` of `ker (Ω_i^l - Ω_0^l)`. -/
theorem freqSyncSubspace_eq_iInf_ker_sub_zero {m n : ℕ} [NeZero m]
    (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    freqSyncSubspace Ω = ⨅ (l ∈ Finset.Icc 1 n), ⨅ (i ≠ (0 : Fin m)),
      LinearMap.ker (((Ω i ^ l) - (Ω 0 ^ l)).toEuclideanLin) := by
  ext ξ
  simp only [mem_freqSyncSubspace_iff, Submodule.mem_iInf, LinearMap.mem_ker, map_sub,
    LinearMap.sub_apply, sub_eq_zero]
  refine ⟨fun h l hl i _ ↦ h l hl i 0, fun h l hl i j ↦ ?_⟩
  have hzero : ∀ a : Fin m, (Ω a ^ l).toEuclideanLin ξ = (Ω 0 ^ l).toEuclideanLin ξ := fun a ↦ by
    rcases eq_or_ne a 0 with rfl | hne; · rfl
    exact h l hl a hne
  exact (hzero i).trans (hzero j).symm

/-- Finite-horizon Krylov-kernel characterization of `freqSyncSubspace Ω`:
`W = ⋂_{s=0}^{n-1} ⋂_{i ≠ 0} ker ((Ω_i - Ω_0) Ω_0^s)`. -/
theorem freqSyncSubspace_eq_iInf_range_ker_mul_pow {m n : ℕ} [NeZero m]
    (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    freqSyncSubspace Ω = ⨅ (s ∈ Finset.range n), ⨅ (i ≠ (0 : Fin m)),
      LinearMap.ker (((Ω i - Ω 0) * (Ω 0 ^ s)).toEuclideanLin) := by
  rw [freqSyncSubspace_eq_iInf_ker_sub_zero]; ext ξ
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_Icc, Finset.mem_range]
  refine ⟨fun h s hs i hi ↦ ?_, fun h l hl i hi ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simpa [pow_zero, pow_one] using h 1 ⟨le_rfl, hs⟩ i hi
    · have hs1 : (Ω i ^ s).toEuclideanLin ξ = (Ω 0 ^ s).toEuclideanLin ξ := by
        have h1 := h s ⟨hs_pos, hs.le⟩ i hi
        rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
      have hs2 : (Ω i ^ (s + 1)).toEuclideanLin ξ = (Ω 0 ^ (s + 1)).toEuclideanLin ξ := by
        have h2 := h (s + 1) ⟨by omega, by omega⟩ i hi
        rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at h2
      rw [sub_mul, map_sub, LinearMap.sub_apply, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply, LinearMap.comp_apply]
      nth_rw 1 [← hs1]
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← pow_succ',
        ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← pow_succ', hs2, sub_self]
  · obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    suffices ∀ r < n, (Ω i ^ (r + 1)).toEuclideanLin ξ = (Ω 0 ^ (r + 1)).toEuclideanLin ξ by
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]; exact this k (by omega)
    intro r hr; induction r with
    | zero =>
      have h0 := h 0 hr i hi
      rw [pow_zero, mul_one, map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
      simpa [pow_one] using h0
    | succ r ih =>
      have hprev := ih (Nat.lt_of_succ_lt hr); have hstep := h (r + 1) hr i hi
      rw [sub_mul, map_sub, LinearMap.sub_apply, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply, LinearMap.comp_apply, sub_eq_zero] at hstep
      rw [pow_succ' (Ω i), Matrix.toLpLin_mul_same, LinearMap.comp_apply, hprev, hstep,
        ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← pow_succ']

/-- Infinite-horizon Krylov-kernel characterization of `freqSyncSubspace Ω` via the Cayley–Hamilton
theorem: `W = ⋂_{s ∈ ℕ} ⋂_{i ≠ 0} ker ((Ω_i - Ω_0) Ω_0^s)`. -/
theorem freqSyncSubspace_eq_iInf_nat_ker_mul_pow {m n : ℕ} [NeZero m]
    (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    freqSyncSubspace Ω =
      ⨅ (s : ℕ), ⨅ (i ≠ (0 : Fin m)), LinearMap.ker (((Ω i - Ω 0) * (Ω 0 ^ s)).toEuclideanLin) := by
  rw [freqSyncSubspace_eq_iInf_range_ker_mul_pow]; ext ξ
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range]
  refine ⟨fun h s i hi ↦ ?_, fun h s _ i hi ↦ h s i hi⟩
  let p : ℝ[X] := (Ω 0).charpoly
  have hp_deg : p.natDegree = n := by simp [p]
  have hp_lead : p.coeff n = 1 := hp_deg ▸ (Matrix.charpoly_monic (Ω 0)).leadingCoeff
  have hCH : Ω 0 ^ n = -∑ k ∈ Finset.range n, p.coeff k • (Ω 0 ^ k) := by
    have haeval : Polynomial.aeval (Ω 0) p = 0 := Matrix.aeval_self_charpoly (Ω 0)
    rw [Polynomial.aeval_eq_sum_range, hp_deg, Finset.sum_range_succ, hp_lead, one_smul] at haeval
    exact eq_neg_of_add_eq_zero_right haeval
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases hs : s < n
    · exact h s hs i hi
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hs)
      have hpow : Ω 0 ^ (n + r) = -∑ k ∈ Finset.range n, p.coeff k • (Ω 0 ^ (k + r)) := by
        rw [pow_add, hCH, neg_mul, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_mul_assoc, ← pow_add]
      rw [hpow, mul_neg, map_neg, LinearMap.neg_apply, neg_eq_zero, Matrix.mul_sum, map_sum,
        LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [mul_smul_comm, map_smul, LinearMap.smul_apply, ih (k + r) (by omega), smul_zero]

/-- `freqSyncSubspace Ω` is invariant under `(Ω i).toEuclideanLin` for every oscillator `i`. -/
theorem toEuclideanLin_mem_freqSyncSubspace {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ freqSyncSubspace Ω) (i : Fin m) :
    (Ω i).toEuclideanLin ξ ∈ freqSyncSubspace Ω := by
  have : NeZero m := ⟨i.pos.ne'⟩
  rw [toEuclideanLin_eq_of_mem_freqSyncSubspace hξ i 0]
  rw [freqSyncSubspace_eq_iInf_nat_ker_mul_pow] at hξ ⊢
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hξ ⊢
  intro s j hj; have hstep := hξ (s + 1) j hj
  rwa [pow_succ, ← mul_assoc, Matrix.toLpLin_mul_same, LinearMap.comp_apply] at hstep

/-- For identical oscillators (`∀ i j, Ω i = Ω j`), `freqSyncSubspace Ω` is the entire space `⊤`. -/
theorem freqSyncSubspace_eq_top_of_forall_eq {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, Ω i = Ω j) : freqSyncSubspace Ω = ⊤ := by
  ext ξ; simp only [mem_freqSyncSubspace_iff, Submodule.mem_top, iff_true]
  intro l _ i j; rw [h i j]

/-- In dimension `n = 2`, for skew-symmetric frequency matrices `Ω i`, `freqSyncSubspace Ω` has
positive dimension if and only if all `Ω i` are identical. -/
theorem rank_freqSyncSubspace_two_pos_iff {m : ℕ}
    {Ω : Fin m → Matrix (Fin 2) (Fin 2) ℝ} (hΩ : ∀ i, (Ω i)ᵀ = -Ω i) :
    0 < Module.rank ℝ (freqSyncSubspace Ω) ↔ ∀ i j, Ω i = Ω j := by
  rw [rank_freqSyncSubspace_pos_iff_ne_bot]
  refine ⟨fun hne i j ↦ ?_, fun hall ↦ ?_⟩
  · have hex : ∃ ξ ∈ freqSyncSubspace Ω, ξ ≠ 0 := by
      contrapose! hne; exact (Submodule.eq_bot_iff _).mpr hne
    obtain ⟨ξ, hξ_mem, hξ_ne⟩ := hex
    have heq := toEuclideanLin_eq_of_mem_freqSyncSubspace hξ_mem i j
    rw [eq_planarSkewMatrix_of_skewSymm (hΩ i), eq_planarSkewMatrix_of_skewSymm (hΩ j)] at heq ⊢
    by_contra hmat_ne
    have hω_ne : Ω i 1 0 - Ω j 1 0 ≠ 0 := fun hsub ↦ hmat_ne (by rw [sub_eq_zero.mp hsub])
    have h0 : ((planarSkewMatrix (Ω i 1 0)).toEuclideanLin ξ).ofLp 0 =
        ((planarSkewMatrix (Ω j 1 0)).toEuclideanLin ξ).ofLp 0 := by rw [heq]
    have h1 : ((planarSkewMatrix (Ω i 1 0)).toEuclideanLin ξ).ofLp 1 =
        ((planarSkewMatrix (Ω j 1 0)).toEuclideanLin ξ).ofLp 1 := by rw [heq]
    simp only [planarSkewMatrix_def, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, of_apply] at h0 h1; dsimp at h0 h1
    have hξ1 : ξ.ofLp 1 = 0 :=
      (mul_eq_zero.mp (show (Ω i 1 0 - Ω j 1 0) * ξ.ofLp 1 = 0 by linarith)).resolve_left hω_ne
    have hξ0 : ξ.ofLp 0 = 0 :=
      (mul_eq_zero.mp (show (Ω i 1 0 - Ω j 1 0) * ξ.ofLp 0 = 0 by linarith)).resolve_left hω_ne
    apply hξ_ne; ext idx; fin_cases idx
    · exact hξ0
    · exact hξ1
  · rw [freqSyncSubspace_eq_top_of_forall_eq hall]; exact top_ne_bot

/-- For proportional nonidentical oscillators (`Ω i = l i • B` with `l i ≠ l j` for some `i, j` and
`1 ≤ n`), `freqSyncSubspace Ω` equals `ker B`. -/
theorem freqSyncSubspace_eq_ker_of_smul {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {l : Fin m → ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hn : 1 ≤ n) (hΩ : ∀ i, Ω i = l i • B) (hl : ∃ i j, l i ≠ l j) :
    freqSyncSubspace Ω = LinearMap.ker B.toEuclideanLin := by
  ext ξ; rw [mem_freqSyncSubspace_iff, LinearMap.mem_ker]
  refine ⟨fun h ↦ ?_, fun hB r hr i j ↦ ?_⟩
  · obtain ⟨i, j, hij⟩ := hl
    have h1 := h 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) i j
    rw [pow_one, pow_one, hΩ i, hΩ j, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h1
    exact h1.resolve_left (sub_ne_zero.mpr hij)
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by have := (Finset.mem_Icc.mp hr).1; omega)
    have hBpow : (B ^ (k + 1)).toEuclideanLin ξ = 0 := by
      rw [pow_succ, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hB, map_zero]
    rw [hΩ i, hΩ j, smul_pow, smul_pow, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, hBpow, smul_zero, smul_zero]

/-- When every `Ω i` (`i ≠ 0`) commutes with `Ω 0` and `1 ≤ n`, `freqSyncSubspace Ω` simplifies to
`⋂_{i ≠ 0} ker (Ω_i - Ω_0)`. -/
theorem freqSyncSubspace_eq_iInf_ker_of_commute {m n : ℕ} [NeZero m]
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} (hn : 1 ≤ n)
    (hcomm : ∀ i, i ≠ 0 → Ω i * Ω 0 = Ω 0 * Ω i) :
    freqSyncSubspace Ω = ⨅ (i ≠ (0 : Fin m)), LinearMap.ker ((Ω i - Ω 0).toEuclideanLin) := by
  rw [freqSyncSubspace_eq_iInf_range_ker_mul_pow]; ext ξ
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range]
  refine ⟨fun h i hi ↦ by simpa [pow_zero] using h 0 hn i hi, fun h s _ i hi ↦ ?_⟩
  have hc := (Commute.sub_left (hcomm i hi) (Commute.refl (Ω 0))).pow_right s
  rw [hc.eq, Matrix.toLpLin_mul_same, LinearMap.comp_apply, h i hi, map_zero]

/-- For proportional nonidentical oscillators (`Ω i = l i • B` with `l i ≠ l j` and `1 ≤ n`),
`0 < Module.rank ℝ (freqSyncSubspace Ω)` holds if and only if `B.det = 0`. -/
theorem rank_freqSyncSubspace_pos_iff_det_eq_zero_of_smul {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {l : Fin m → ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hn : 1 ≤ n) (hΩ : ∀ i, Ω i = l i • B) (hl : ∃ i j, l i ≠ l j) :
    0 < Module.rank ℝ (freqSyncSubspace Ω) ↔ B.det = 0 := by
  rw [rank_freqSyncSubspace_pos_iff_ne_bot, freqSyncSubspace_eq_ker_of_smul hn hΩ hl,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun hne ↦ ?_, fun ⟨v, hv_ne, hv_ker⟩ hbot ↦ ?_⟩
  · have hex : ∃ ξ ∈ LinearMap.ker B.toEuclideanLin, ξ ≠ 0 := by
      contrapose! hne; exact (Submodule.eq_bot_iff _).mpr hne
    obtain ⟨ξ, hker, hξ_ne⟩ := hex
    refine ⟨ξ.ofLp, fun h0 ↦ hξ_ne ((WithLp.ofLp_injective 2) h0), ?_⟩
    simpa [LinearMap.mem_ker, Matrix.toLpLin_apply] using congr_arg WithLp.ofLp hker
  · have hmem : WithLp.toLp 2 v ∈ LinearMap.ker B.toEuclideanLin := by
      simp [LinearMap.mem_ker, Matrix.toLpLin_apply, hv_ker]
    exact hv_ne (congr_arg WithLp.ofLp ((Submodule.eq_bot_iff _).mp hbot _ hmem))

/-- Every odd-dimensional real skew-symmetric matrix has determinant zero. -/
theorem det_eq_zero_of_odd_of_skewSymm {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hn : Odd n) (hB : Bᵀ = -B) : B.det = 0 := by
  have hdet : Bᵀ.det = B.det := Matrix.det_transpose B
  rw [hB, Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow, neg_one_mul] at hdet; linarith

/-- If a nonzero vector `v` spans the common kernel `⋂_i ker Ω_i`, then `freqSyncSubspace Ω` is
nontrivial (`freqSyncSubspace Ω ≠ ⊥`). -/
theorem freqSyncSubspace_ne_bot_of_span_eq_iInf_ker {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (hspan : Submodule.span ℝ {v} = ⨅ i, LinearMap.ker (Ω i).toEuclideanLin) :
    freqSyncSubspace Ω ≠ ⊥ := by
  have hv_ker : ∀ i, (Ω i).toEuclideanLin v = 0 := by
    have hv_mem : v ∈ ⨅ i, LinearMap.ker (Ω i).toEuclideanLin :=
      hspan ▸ Submodule.mem_span_singleton_self v
    simpa [Submodule.mem_iInf, LinearMap.mem_ker] using hv_mem
  have hv_mem : v ∈ freqSyncSubspace Ω := mem_freqSyncSubspace_iff.mpr fun l hl i j ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by have := (Finset.mem_Icc.mp hl).1; omega)
    rw [pow_succ, pow_succ, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, LinearMap.comp_apply, hv_ker i, hv_ker j, map_zero, map_zero]
  exact fun hbot ↦ hv ((Submodule.eq_bot_iff _).mp hbot v hv_mem)

end FreqSyncSubspaceTheory

end Papers.arxiv_2208_09995
