module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cuevas, Javier Álvarez-Vizoso,
   Carlos Beltrán, Ignacio Santamaría, Vít Tuček, and Gunnar Peters, "Constellations on the Sphere
   with Efficient Encoding-Decoding for Noncoherent Communications", arXiv:2209.04172 (v1),
   https://arxiv.org/abs/2209.04172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04172.Defs
public import Papers.arxiv_2209_04172.EncodingDecoding
public import Papers.arxiv_2209_04172.MappingTheta1
public import Papers.arxiv_2209_04172.MappingTheta2

import Mathlib.Data.Set.Card
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Grass-Lattice Decoders, Minimum Chordal Distance, and Coherent Baseline

This module formalizes the single-antenna and multi-antenna decoders (Section 4) and performance
analysis properties (Section 5) of Cuevas, Álvarez-Vizoso, Beltrán, Santamaría, Tuček, and Peters,
*"Constellations on the Sphere with Efficient Encoding-Decoding for Noncoherent Communications"*
(`arXiv:2209.04172v1`), under standard Lean axioms:

1. **Single-antenna ($N = 1$) chordal-distance optimality and Step 1–4 recovery**: open-ball
   membership, closed-form norm identity, chordal-distance minimization and uniqueness (Step 1),
   strict monotonicity and unique radial root inversion $s f_{T-1}(s) = \|\mathbf{w}\|_2$
   (Step 2), Voronoi nearest-point lattice optimality (Step 4), and exact noiseless recovery.
2. **Multi-antenna ($N > 1$) Eckart–Young denoising and Rayleigh quotient**: leading left singular
   vector unit norm, Rayleigh-quotient optimality, Eckart–Young best rank-`1` Frobenius
   approximation, and exact noiseless MIMO recovery.
3. **Section 5 performance properties**: minimum chordal distance `minChordalDist` and its strict
   positivity for $0 < \alpha < 1/2$ (Section 5.2), and coherent pilot-based baseline
   `coherentPilotSignal` with unit average transmit power normalization (Section 5.3).

## Main declarations

* `euclidVec_ne_zero_of_head_ne_zero`, `euclidNormSq_decodeUnitBall`,
  `decodeUnitBall_mem_complexUnitBall`, `vartheta3_decodeUnitBall_eq`,
  `decodeUnitBall_chordalDist_le`, `decodeUnitBall_chordalDist_eq_iff`,
  `decodeUnitBall_smul_codewordVec`, `existsUnique_nonneg_mul_fRadial`,
  `existsUnique_pos_mul_fRadial`, `vartheta2Inv_eq_smul_div_norm`,
  `nearestLatticePoint_mem_latticeSet`, `nearestLatticePoint_eq_of_mem`,
  `abs_sub_nearestLatticePoint_le`, `decodeSIMO_smul_codewordVec`.
* `norm_euclidVec_leadingLeftSingularVec`, `mlMetric_le_leadingLeftSingularVec`,
  `span_leadingLeftSingularVec_eq_topLeftSingularSubspace`, `eckartYoung_rankOne_frobenius`,
  `eckartYoung_rankOne_frobenius_conj`, `exists_unitary_smul_leadingLeftSingularVec_noiseless`,
  `decodeUnitBall_leadingLeftSingularVec_noiseless`, `leadingLeftSingularVec_smul_codewordVec`,
  `decodeMIMO_noiseless`.
* `minChordalDist`, `minChordalDist_def`, `minChordalDist_le`,
  `exists_eq_minChordalDist`, `minChordalDist_pos`,
  `coherentPilotSignal`, `coherentPilotSignal_def`, `coherentPilotSignal_apply`,
  `euclidNormSq_coherentPilotSignal`, `integral_euclidNormSq_coherentPilotSignal`.

## Source correspondence

* Section 4: single-antenna Steps 1–4 (`decodeUnitBall_chordalDist_le`,
  `existsUnique_nonneg_mul_fRadial`, `abs_sub_nearestLatticePoint_le`,
  `decodeSIMO_smul_codewordVec`) and multi-antenna Eckart–Young / Rayleigh quotient decoding
  (`eckartYoung_rankOne_frobenius`, `mlMetric_le_leadingLeftSingularVec`, `decodeMIMO_noiseless`).
* Section 5: minimum chordal distance (`minChordalDist_pos`, Section 5.2)
  and coherent pilot baseline (`euclidNormSq_coherentPilotSignal`,
  `integral_euclidNormSq_coherentPilotSignal`, Section 5.3).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Module Filter Matrix NormedSpace
open scoped Topology ComplexOrder MatrixOrder InnerProductSpace NNReal

namespace Papers.arxiv_2209_04172

/-! ### 4. Section 4: Single-Antenna ($N = 1$) Chordal Optimality and Step 1–4 Recovery -/

/-- Helper splitting `euclidNormSq T y` into head squared norm plus tail squared norms for
`1 ≤ T`. -/
private theorem euclidNormSq_eq_head_add_tail {T : ℕ} (hT : 1 ≤ T) (y : Fin T → ℂ) :
    euclidNormSq T y = ‖y ⟨0, hT⟩‖ ^ 2 + ∑ k : Fin (T - 1), ‖y ⟨k.1 + 1, by omega⟩‖ ^ 2 := by
  rw [euclidNormSq_def]
  let e : Fin 1 ⊕ Fin (T - 1) ≃ Fin T :=
    finSumFinEquiv.trans (finCongr (by omega : 1 + (T - 1) = T))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fin.sum_univ_one]
  have h0 : e (Sum.inl 0) = ⟨0, hT⟩ := by ext; rfl
  rw [h0]
  refine congrArg (‖y ⟨0, hT⟩‖ ^ 2 + ·) ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : e (Sum.inr k) = ⟨k.1 + 1, by omega⟩ := by
    ext
    exact Nat.add_comm 1 k.1
  rw [hk]

/-- Nonvanishing of the head coordinate `y ⟨0, hT⟩` implies `euclidVec T y ≠ 0`. -/
theorem euclidVec_ne_zero_of_head_ne_zero {T : ℕ} (hT : 1 ≤ T) {y : Fin T → ℂ}
    (hy0 : y ⟨0, hT⟩ ≠ 0) :
    euclidVec T y ≠ 0 := by
  intro h0
  apply hy0
  exact congrFun (congrArg WithLp.ofLp h0) ⟨0, hT⟩

/-- Squared Euclidean norm of the Step-1 open-ball projection `decodeUnitBall T hT y` when
`y ⟨0, hT⟩ ≠ 0`. -/
theorem euclidNormSq_decodeUnitBall {T : ℕ} (hT : 1 ≤ T) {y : Fin T → ℂ}
    (hy0 : y ⟨0, hT⟩ ≠ 0) :
    euclidNormSq (T - 1) (decodeUnitBall T hT y) =
      1 - ‖y ⟨0, hT⟩‖ ^ 2 / ‖euclidVec T y‖ ^ 2 := by
  have hy : euclidVec T y ≠ 0 := euclidVec_ne_zero_of_head_ne_zero hT hy0
  have hsplit := euclidNormSq_eq_head_add_tail hT y
  rw [← norm_sq_euclidVec] at hsplit
  have htail : (∑ k : Fin (T - 1), ‖y ⟨k.1 + 1, by omega⟩‖ ^ 2) =
      ‖euclidVec T y‖ ^ 2 - ‖y ⟨0, hT⟩‖ ^ 2 := by
    linarith
  have hy0_norm : ‖y ⟨0, hT⟩‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
  have hy_norm : ‖euclidVec T y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hscale_norm : ‖((‖y ⟨0, hT⟩‖ : ℝ) : ℂ) /
      (y ⟨0, hT⟩ * ((‖euclidVec T y‖ : ℝ) : ℂ))‖ ^ 2 =
      (‖euclidVec T y‖ ^ 2)⁻¹ := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    field_simp
  rw [euclidNormSq_def]
  simp_rw [decodeUnitBall_apply, norm_mul, mul_pow, ← Finset.mul_sum, hscale_norm, htail]
  field_simp

/-- For `1 ≤ T` and every received vector `y : Fin T → ℂ`, Step 1 (`decodeUnitBall T hT y`)
produces a point strictly inside the open complex unit ball `complexUnitBall (T - 1)`. -/
theorem decodeUnitBall_mem_complexUnitBall {T : ℕ} (hT : 1 ≤ T) (y : Fin T → ℂ) :
    decodeUnitBall T hT y ∈ complexUnitBall (T - 1) := by
  rw [mem_complexUnitBall_iff_normSq]
  rcases eq_or_ne (y ⟨0, hT⟩) 0 with hy0 | hy0
  · have hzero : euclidNormSq (T - 1) (decodeUnitBall T hT y) = 0 := by
      rw [euclidNormSq_def]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [decodeUnitBall_apply, hy0]
    rw [hzero]
    exact zero_lt_one
  · have hy : euclidVec T y ≠ 0 := euclidVec_ne_zero_of_head_ne_zero hT hy0
    rw [euclidNormSq_decodeUnitBall hT hy0]
    have hpos : 0 < ‖y ⟨0, hT⟩‖ ^ 2 / ‖euclidVec T y‖ ^ 2 :=
      div_pos (sq_pos_of_pos (norm_pos_iff.mpr hy0)) (sq_pos_of_pos (norm_pos_iff.mpr hy))
    linarith

/-- When `y ⟨0, hT⟩ ≠ 0`, `vartheta3 T hT (decodeUnitBall T hT y)` coincides with the exact
Grassmannian line spanned by `y`. -/
theorem vartheta3_decodeUnitBall_eq {T : ℕ} (hT : 1 ≤ T) (y : Fin T → ℂ)
    (hy0 : y ⟨0, hT⟩ ≠ 0) :
    have hy : euclidVec T y ≠ 0 := euclidVec_ne_zero_of_head_ne_zero hT hy0
    vartheta3 T hT (decodeUnitBall T hT y) =
      TauCeti.finiteGrassmannian.ofUnitVec
        (‖euclidVec T y‖⁻¹ • euclidVec T y) (norm_smul_inv_norm hy) := by
  intro hy
  set w := decodeUnitBall T hT y
  have hw : w ∈ complexUnitBall (T - 1) := decodeUnitBall_mem_complexUnitBall hT y
  rw [vartheta3_of_mem hT hw]
  set c : ℂ := ((‖y ⟨0, hT⟩‖ : ℝ) : ℂ) / y ⟨0, hT⟩
  have hc : c ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy0)) hy0
  have hy_norm : ‖euclidVec T y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hnorm_w : euclidNormSq (T - 1) w = 1 - ‖y ⟨0, hT⟩‖ ^ 2 / ‖euclidVec T y‖ ^ 2 :=
    euclidNormSq_decodeUnitBall hT hy0
  have hvec : euclidVec T (theta3Vec T hT w) = c • (‖euclidVec T y‖⁻¹ • euclidVec T y) := by
    ext i
    rcases eq_or_ne i.1 0 with hi0 | hi0
    · have hi : i = ⟨0, hT⟩ := Fin.ext hi0
      subst hi
      rw [WithLp.ofLp_toLp, theta3Vec_def, vecCons_zero, hnorm_w]
      have hsub : 1 - (1 - ‖y ⟨0, hT⟩‖ ^ 2 / ‖euclidVec T y‖ ^ 2) =
          (‖y ⟨0, hT⟩‖ / ‖euclidVec T y‖) ^ 2 := by
        ring
      rw [hsub, Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Complex.real_smul, c]
      rw [Complex.ofReal_div, Complex.ofReal_inv]
      have hy_c : ((‖euclidVec T y‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_norm
      field_simp
    · set k : Fin (T - 1) := ⟨i.1 - 1, by omega⟩
      have hi : i = ⟨k.1 + 1, by omega⟩ := by ext; dsimp [k]; omega
      rw [hi, WithLp.ofLp_toLp, theta3Vec_def, vecCons_succ]
      simp only [w, decodeUnitBall_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Complex.real_smul, c]
      rw [Complex.ofReal_inv]
      ring
  have hnorm_c : ‖c • (‖euclidVec T y‖⁻¹ • euclidVec T y)‖ = 1 := by
    rw [← hvec]
    exact norm_euclidVec_theta3Vec hT hw
  have hcong : TauCeti.finiteGrassmannian.ofUnitVec (euclidVec T (theta3Vec T hT w))
      (norm_euclidVec_theta3Vec hT hw) =
      TauCeti.finiteGrassmannian.ofUnitVec
        (c • (‖euclidVec T y‖⁻¹ • euclidVec T y)) hnorm_c := by
    congr 1
  exact hcong.trans (ofUnitVec_smul_eq_self (norm_smul_inv_norm hy) hc hnorm_c)

/-- Chordal-distance optimality of Step 1 (`decodeUnitBall`): for any `y : Fin T → ℂ` with
`y ⟨0, hT⟩ ≠ 0` and any `w : Fin (T - 1) → ℂ`, `decodeUnitBall T hT y` minimizes the
chordal distance between `vartheta3 T hT w` and the received line `[y]`. -/
theorem decodeUnitBall_chordalDist_le {T : ℕ} (hT : 1 ≤ T) (y : Fin T → ℂ)
    (hy0 : y ⟨0, hT⟩ ≠ 0) (w : Fin (T - 1) → ℂ) :
    have hy : euclidVec T y ≠ 0 := euclidVec_ne_zero_of_head_ne_zero hT hy0
    TauCeti.finiteGrassmannian.chordalDist
        (vartheta3 T hT (decodeUnitBall T hT y))
        (TauCeti.finiteGrassmannian.ofUnitVec
          (‖euclidVec T y‖⁻¹ • euclidVec T y) (norm_smul_inv_norm hy)) ≤
      TauCeti.finiteGrassmannian.chordalDist
        (vartheta3 T hT w)
        (TauCeti.finiteGrassmannian.ofUnitVec
          (‖euclidVec T y‖⁻¹ • euclidVec T y) (norm_smul_inv_norm hy)) := by
  intro hy
  rw [vartheta3_decodeUnitBall_eq hT y hy0, TauCeti.finiteGrassmannian.chordalDist_self]
  exact TauCeti.finiteGrassmannian.chordalDist_nonneg _ _

/-- Equality characterization for `decodeUnitBall_chordalDist_le`: equality holds if and only
if `w = decodeUnitBall T hT y`. -/
theorem decodeUnitBall_chordalDist_eq_iff {T : ℕ} (hT : 1 ≤ T) (y : Fin T → ℂ)
    (hy0 : y ⟨0, hT⟩ ≠ 0) {w : Fin (T - 1) → ℂ} (hw : w ∈ complexUnitBall (T - 1)) :
    have hy : euclidVec T y ≠ 0 := euclidVec_ne_zero_of_head_ne_zero hT hy0
    TauCeti.finiteGrassmannian.chordalDist
        (vartheta3 T hT (decodeUnitBall T hT y))
        (TauCeti.finiteGrassmannian.ofUnitVec
          (‖euclidVec T y‖⁻¹ • euclidVec T y) (norm_smul_inv_norm hy)) =
      TauCeti.finiteGrassmannian.chordalDist
        (vartheta3 T hT w)
        (TauCeti.finiteGrassmannian.ofUnitVec
          (‖euclidVec T y‖⁻¹ • euclidVec T y) (norm_smul_inv_norm hy)) ↔
      w = decodeUnitBall T hT y := by
  intro hy
  rw [vartheta3_decodeUnitBall_eq hT y hy0, TauCeti.finiteGrassmannian.chordalDist_self, eq_comm,
    TauCeti.finiteGrassmannian.chordalDist_eq_zero_iff,
    ← vartheta3_decodeUnitBall_eq hT y hy0]
  exact ⟨fun h => vartheta3_injective_on_ball hT hw (decodeUnitBall_mem_complexUnitBall hT y) h,
    fun h => h ▸ rfl⟩

/-- Step 1 (`decodeUnitBall`) recovers `w` from any nonzero complex scalar multiple
`h • theta3Vec T hT w` whenever `w ∈ complexUnitBall (T - 1)`. -/
theorem decodeUnitBall_smul_theta3Vec {T : ℕ} (hT : 1 ≤ T) {w : Fin (T - 1) → ℂ}
    (hw : w ∈ complexUnitBall (T - 1)) {h : ℂ} (hh : h ≠ 0) :
    decodeUnitBall T hT (h • theta3Vec T hT w) = w := by
  have hxnorm : ‖euclidVec T (theta3Vec T hT w)‖ = 1 := norm_euclidVec_theta3Vec hT hw
  have hynorm : ‖euclidVec T (h • theta3Vec T hT w)‖ = ‖h‖ := by
    have hsmul : euclidVec T (h • theta3Vec T hT w) = h • euclidVec T (theta3Vec T hT w) := rfl
    rw [hsmul, norm_smul, hxnorm, mul_one]
  set r₀ : ℝ := Real.sqrt (1 - euclidNormSq (T - 1) w)
  have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr (sub_pos.mpr ((mem_complexUnitBall_iff_normSq w).1 hw))
  have hy0 : (h • theta3Vec T hT w) ⟨0, hT⟩ = h * (r₀ : ℂ) := by
    simp [theta3Vec_def, vecCons_zero, r₀]
  ext k
  rw [decodeUnitBall_apply, hy0, hynorm]
  have hyk : (h • theta3Vec T hT w) ⟨k.1 + 1, by omega⟩ = h * w k := by
    simp [theta3Vec_def, vecCons_succ]
  rw [hyk, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
  have hr₀_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
  have hnorm_ne : ((‖h‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hh)
  field_simp
  push_cast
  ring

/-- Step 1 (`decodeUnitBall`) recovers `vartheta2 T (vartheta1 T p)` from any nonzero scalar
multiple `h • codewordVec T hT p`. -/
theorem decodeUnitBall_smul_codewordVec {T : ℕ} (hT : 2 ≤ T) (p : HypercubePoint T)
    {h : ℂ} (hh : h ≠ 0) :
    decodeUnitBall T (by omega) (h • codewordVec T hT p) = vartheta2 T (vartheta1 T p) := by
  rw [codewordVec_def]
  exact decodeUnitBall_smul_theta3Vec (by omega)
    (vartheta2_mem_complexUnitBall hT (vartheta1 T p)) hh

/-- For `2 ≤ T` and `w ∈ complexUnitBall (T - 1)`, the Step-2 radial equation
$s f_{T-1}(s) = \|\mathbf{w}\|_2$ has a unique nonnegative solution $s \ge 0$. -/
theorem existsUnique_nonneg_mul_fRadial {T : ℕ} (hT : 2 ≤ T) {w : Fin (T - 1) → ℂ}
    (hw : w ∈ complexUnitBall (T - 1)) :
    ∃! s : ℝ, 0 ≤ s ∧ s * fRadial (T - 1) s = ‖euclidVec (T - 1) w‖ := by
  have hd : 1 ≤ T - 1 := by omega
  have hsq_eq : ∀ s : ℝ, 0 ≤ s →
      (s * fRadial (T - 1) s = ‖euclidVec (T - 1) w‖ ↔
        radialSqForward (T - 1) (s ^ 2) = euclidNormSq (T - 1) w) := by
    intro s hs
    have hmul_nn : 0 ≤ s * fRadial (T - 1) s :=
      mul_nonneg hs (by
        rw [fRadial_def]
        exact (Real.rpow_pos_of_pos (radialKernel_pos hd (s ^ 2)) _).le)
    have hpow : (s * fRadial (T - 1) s) ^ 2 = radialSqForward (T - 1) (s ^ 2) := by
      set H := radialKernel (T - 1) (s ^ 2)
      rw [mul_pow, fRadial_def, ← Real.rpow_natCast (H ^ (1 / (2 * ((T - 1 : ℕ) : ℝ)))) 2,
        ← Real.rpow_mul (radialKernel_pos hd (s ^ 2)).le, radialSqForward_def]
      congr 2; push_cast; field_simp
    rw [← sq_eq_sq₀ hmul_nn (norm_nonneg _), hpow, norm_sq_euclidVec]
  set u := radialSqInverse (T - 1) (euclidNormSq (T - 1) w)
  have hu_nn : 0 ≤ u := by
    dsimp only [u]; rw [radialSqInverse_def]; exact Real.sInf_nonneg fun _ hx => hx.1
  have hu_fwd : radialSqForward (T - 1) u = euclidNormSq (T - 1) w :=
    radialSqForward_radialSqInverse hd
      ⟨euclidNormSq_nonneg w, (mem_complexUnitBall_iff_normSq w).1 hw⟩
  refine ⟨Real.sqrt u, ⟨Real.sqrt_nonneg u, (hsq_eq _ (Real.sqrt_nonneg u)).2 ?_⟩, ?_⟩
  · rwa [Real.sq_sqrt hu_nn]
  · rintro s ⟨hs, hsf⟩
    have hs_sq : s ^ 2 = u := (strictMonoOn_radialSqForward hd).injOn
      (sq_nonneg s) hu_nn (((hsq_eq s hs).1 hsf).trans hu_fwd.symm)
    rw [← Real.sqrt_sq hs, hs_sq]

/-- For `2 ≤ T` and nonzero `w ∈ complexUnitBall (T - 1)`, the Step-2 radial equation
$s f_{T-1}(s) = \|\mathbf{w}\|_2$ has a unique strictly positive solution $s > 0$. -/
theorem existsUnique_pos_mul_fRadial {T : ℕ} (hT : 2 ≤ T) {w : Fin (T - 1) → ℂ}
    (hw : w ∈ complexUnitBall (T - 1)) (hw0 : w ≠ 0) :
    ∃! s : ℝ, 0 < s ∧ s * fRadial (T - 1) s = ‖euclidVec (T - 1) w‖ := by
  have hvec : euclidVec (T - 1) w ≠ 0 :=
    fun h0 => hw0 (funext fun k => congrFun (congrArg WithLp.ofLp h0) k)
  have hnorm_pos : 0 < ‖euclidVec (T - 1) w‖ := norm_pos_iff.mpr hvec
  obtain ⟨s, ⟨hs_nn, hs_eq⟩, hs_uniq⟩ := existsUnique_nonneg_mul_fRadial hT hw
  have hs_pos : 0 < s := by
    refine lt_of_le_of_ne hs_nn ?_
    rintro rfl
    rw [zero_mul] at hs_eq
    linarith
  exact ⟨s, ⟨hs_pos, hs_eq⟩, fun s' ⟨hs', hsf'⟩ => hs_uniq s' ⟨hs'.le, hsf'⟩⟩

/-- Step-2 direction-and-norm representation of `vartheta2Inv`: for `2 ≤ T` and nonzero
`w ∈ complexUnitBall (T - 1)`, there exists `s > 0` with $s f_{T-1}(s) = \|\mathbf{w}\|_2$ and
$\vartheta_2^{-1}(\mathbf{w}) = (s / \|\mathbf{w}\|_2) \mathbf{w}$. -/
theorem vartheta2Inv_eq_smul_div_norm {T : ℕ} (hT : 2 ≤ T) {w : Fin (T - 1) → ℂ}
    (hw : w ∈ complexUnitBall (T - 1)) (hw0 : w ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ s * fRadial (T - 1) s = ‖euclidVec (T - 1) w‖ ∧
      vartheta2Inv T w = (s / ‖euclidVec (T - 1) w‖) • w := by
  obtain ⟨s, ⟨hs_pos, hs_eq⟩, _⟩ := existsUnique_pos_mul_fRadial hT hw hw0
  refine ⟨s, hs_pos, hs_eq, ?_⟩
  have hvec : euclidVec (T - 1) w ≠ 0 :=
    fun h0 => hw0 (funext fun k => congrFun (congrArg WithLp.ofLp h0) k)
  have hnorm_pos : 0 < ‖euclidVec (T - 1) w‖ := norm_pos_iff.mpr hvec
  set c : ℝ := s / ‖euclidVec (T - 1) w‖
  have hnorm_cw : ‖euclidVec (T - 1) (c • w)‖ = s := by
    change ‖c • euclidVec (T - 1) w‖ = s
    rw [norm_smul, Real.norm_of_nonneg (div_pos hs_pos hnorm_pos).le]
    exact div_mul_cancel₀ s hnorm_pos.ne'
  have hv2 : vartheta2 T (c • w) = w := by
    rw [vartheta2_eq_fRadial_smul, hnorm_cw, smul_smul, mul_div_assoc',
      mul_comm (fRadial (T - 1) s) s, hs_eq, div_self hnorm_pos.ne', one_smul]
  have hinv := congrArg (vartheta2Inv T) hv2
  rwa [vartheta2Inv_vartheta2 hT, eq_comm] at hinv

/-- Every output of `nearestLatticePoint B α` lies in `latticeSet B α`. -/
theorem nearestLatticePoint_mem_latticeSet (B : ℕ) (α x : ℝ) :
    nearestLatticePoint B α x ∈ latticeSet B α := by
  rw [mem_latticeSet_iff, nearestLatticePoint_def]
  exact ⟨_, rfl⟩

/-- Step 4 (`nearestLatticePoint B α`) leaves every point of `latticeSet B α` fixed. -/
theorem nearestLatticePoint_eq_of_mem {B : ℕ} {α x : ℝ} (hx : x ∈ latticeSet B α) :
    nearestLatticePoint B α x = x := by
  obtain ⟨p₀, rfl⟩ := mem_latticeSet_iff.mp hx
  set ex := Finset.exists_min_image Finset.univ
    (fun p : Fin (2 ^ B) => |latticePoint B α p₀ - latticePoint B α p|)
    ⟨⟨0, Nat.two_pow_pos B⟩, Finset.mem_univ _⟩
  have hmin : |latticePoint B α p₀ - latticePoint B α ex.choose| ≤
      |latticePoint B α p₀ - latticePoint B α p₀| :=
    ex.choose_spec.2 p₀ (Finset.mem_univ p₀)
  rw [sub_self, abs_zero] at hmin
  have habs : |latticePoint B α p₀ - latticePoint B α ex.choose| = 0 :=
    le_antisymm hmin (abs_nonneg _)
  rw [nearestLatticePoint_def]
  exact (sub_eq_zero.mp (abs_eq_zero.mp habs)).symm

/-- Step-4 Voronoi optimality: `nearestLatticePoint B α x` minimizes $|x - y|$ over all
`y ∈ latticeSet B α`. -/
theorem abs_sub_nearestLatticePoint_le (B : ℕ) (α x : ℝ) :
    ∀ y ∈ latticeSet B α, |x - nearestLatticePoint B α x| ≤ |x - y| := by
  intro y hy
  obtain ⟨p, rfl⟩ := mem_latticeSet_iff.mp hy
  rw [nearestLatticePoint_def]
  exact (Finset.exists_min_image Finset.univ (fun q : Fin (2 ^ B) => |x - latticePoint B α q|)
    ⟨⟨0, Nat.two_pow_pos B⟩, Finset.mem_univ _⟩).choose_spec.2 p (Finset.mem_univ p)

/-- Exact noiseless single-antenna (`N = 1`) Grass-Lattice decoding: for `2 ≤ T`, `1 ≤ B`,
`0 < α < 1 / 2`, any lattice point `p ∈ grassLatticeGrid T B α`, and any nonzero channel scalar
`h : ℂ`, `decodeSIMO T B hT α (h • codewordVec T hT p) = p`. -/
theorem decodeSIMO_smul_codewordVec {T B : ℕ} (hT : 2 ≤ T) (hB : 1 ≤ B) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) {p : HypercubePoint T}
    (hp : p ∈ grassLatticeGrid T B α) {h : ℂ} (hh : h ≠ 0) :
    decodeSIMO T B hT α (h • codewordVec T hT p) = p := by
  rw [decodeSIMO_def, decodeUnitBall_smul_codewordVec hT p hh, vartheta2Inv_vartheta2 hT]
  dsimp only
  have hinv := vartheta1Inv_vartheta1 (grassLatticeGrid_subset_hypercubeOpen hB hα₀ hα₁ hp)
  rw [mem_grassLatticeGrid_iff] at hp
  ext k
  · change nearestLatticePoint B α (gaussianHalfCdf (vartheta1 T p k).re) = p.1 k
    have hk1 : gaussianHalfCdf (vartheta1 T p k).re = p.1 k :=
      congrFun (congrArg Prod.fst hinv) k
    rw [hk1]
    exact nearestLatticePoint_eq_of_mem (hp.1 k)
  · change nearestLatticePoint B α (gaussianHalfCdf (vartheta1 T p k).im) = p.2 k
    have hk2 : gaussianHalfCdf (vartheta1 T p k).im = p.2 k :=
      congrFun (congrArg Prod.snd hinv) k
    rw [hk2]
    exact nearestLatticePoint_eq_of_mem (hp.2 k)

/-! ### 5. Section 4: Multi-Antenna ($N > 1$) Eckart–Young Theorem and MIMO Decoding -/

/-- Helper identifying `euclidVec T (leadingLeftSingularVec hT Y)` with the `0`-th eigenvector
of `(Matrix.toEuclideanLin Y) ∘ₗ (Matrix.toEuclideanLin Y).adjoint`. -/
private theorem euclidVec_leadingLeftSingularVec_eq {T N : ℕ} (hT : 1 ≤ T)
    (Y : Matrix (Fin T) (Fin N) ℂ) :
    euclidVec T (leadingLeftSingularVec hT Y) =
      (Matrix.toEuclideanLin Y).isSymmetric_self_comp_adjoint.eigenvectorBasis
        (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := T)) ⟨0, hT⟩ := by
  rw [leadingLeftSingularVec_def]

/-- The leading left singular vector `leadingLeftSingularVec hT Y` has unit Euclidean norm. -/
theorem norm_euclidVec_leadingLeftSingularVec {T N : ℕ} (hT : 1 ≤ T)
    (Y : Matrix (Fin T) (Fin N) ℂ) :
    ‖euclidVec T (leadingLeftSingularVec hT Y)‖ = 1 := by
  rw [euclidVec_leadingLeftSingularVec_eq]
  exact ((Matrix.toEuclideanLin Y).isSymmetric_self_comp_adjoint.eigenvectorBasis
    (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := T))).orthonormal.1 ⟨0, hT⟩

/-- Rayleigh-quotient identity: `mlMetric Y r` equals the real quadratic form
`RCLike.re ⟪(Z ∘ₗ Z.adjoint) (euclidVec T r), euclidVec T r⟫_ℂ` for `Z = Matrix.toEuclideanLin Y`.
-/
private theorem mlMetric_eq_re_inner_self_comp_adjoint {T N : ℕ}
    (Y : Matrix (Fin T) (Fin N) ℂ) (r : Fin T → ℂ) :
    let Z := Matrix.toEuclideanLin Y
    mlMetric Y r = RCLike.re ⟪(Z ∘ₗ Z.adjoint) (euclidVec T r), euclidVec T r⟫_ℂ := by
  intro Z
  rw [mlMetric_eq_norm_conjTranspose_mulVec]
  have hadj : Z.adjoint (euclidVec T r) =
      (WithLp.toLp 2 (Yᴴ *ᵥ r) : EuclideanSpace ℂ (Fin N)) := by
    change (Matrix.toEuclideanLin Y).adjoint (euclidVec T r) = _
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rfl
  rw [← hadj, norm_sq_eq_re_inner (𝕜 := ℂ) (x := Z.adjoint (euclidVec T r)),
    LinearMap.adjoint_inner_left]
  have hsymm : ⟪euclidVec T r, (Z ∘ₗ Z.adjoint) (euclidVec T r)⟫_ℂ =
      ⟪(Z ∘ₗ Z.adjoint) (euclidVec T r), euclidVec T r⟫_ℂ :=
    (Z.isSymmetric_self_comp_adjoint (euclidVec T r) (euclidVec T r)).symm
  change RCLike.re ⟪euclidVec T r, (Z ∘ₗ Z.adjoint) (euclidVec T r)⟫_ℂ = _
  rw [hsymm]

/-- Variational Rayleigh-quotient characterization: among all unit vectors `r : Fin T → ℂ`,
`leadingLeftSingularVec hT Y` maximizes the ML correlation objective `mlMetric Y r`. -/
theorem mlMetric_le_leadingLeftSingularVec {T N : ℕ} (hT : 1 ≤ T)
    (Y : Matrix (Fin T) (Fin N) ℂ) (r : Fin T → ℂ) (hr : ‖euclidVec T r‖ = 1) :
    mlMetric Y r ≤ mlMetric Y (leadingLeftSingularVec hT Y) := by
  set Z := Matrix.toEuclideanLin Y
  have hS : (Z ∘ₗ Z.adjoint).IsSymmetric := Z.isSymmetric_self_comp_adjoint
  have hdimT : finrank ℂ (EuclideanSpace ℂ (Fin T)) = T := finrank_euclideanSpace_fin
  set b := hS.eigenvectorBasis hdimT
  set μ := hS.eigenvalues hdimT
  rw [mlMetric_eq_re_inner_self_comp_adjoint Y r,
    mlMetric_eq_re_inner_self_comp_adjoint Y (leadingLeftSingularVec hT Y),
    hS.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hdimT (euclidVec T r),
    euclidVec_leadingLeftSingularVec_eq hT Y]
  have heig0 : RCLike.re ⟪(Z ∘ₗ Z.adjoint) (b ⟨0, hT⟩), b ⟨0, hT⟩⟫_ℂ = μ ⟨0, hT⟩ := by
    change RCLike.re ⟪(Z ∘ₗ Z.adjoint) (hS.eigenvectorBasis hdimT ⟨0, hT⟩),
      hS.eigenvectorBasis hdimT ⟨0, hT⟩⟫_ℂ = hS.eigenvalues hdimT ⟨0, hT⟩
    rw [hS.apply_eigenvectorBasis hdimT ⟨0, hT⟩, inner_smul_left, RCLike.conj_ofReal,
      inner_self_eq_one_of_norm_eq_one ((hS.eigenvectorBasis hdimT).orthonormal.1 ⟨0, hT⟩)]
    simp
  rw [heig0]
  calc ∑ i : Fin T, μ i * ‖b.repr (euclidVec T r) i‖ ^ 2
      ≤ ∑ i : Fin T, μ ⟨0, hT⟩ * ‖b.repr (euclidVec T r) i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right
          (hS.eigenvalues_antitone hdimT (Fin.mk_le_mk.mpr (Nat.zero_le i.1)))
          (sq_nonneg _)
    _ = μ ⟨0, hT⟩ * ∑ i : Fin T, ‖b.repr (euclidVec T r) i‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = μ ⟨0, hT⟩ := by
        have hparseval : ∑ i : Fin T, ‖b.repr (euclidVec T r) i‖ ^ 2 = ‖euclidVec T r‖ ^ 2 := by
          simp_rw [b.repr_apply_apply]
          exact b.sum_sq_norm_inner_right (euclidVec T r)
        rw [hparseval, hr, one_pow, mul_one]

/-- When `Matrix.toEuclideanLin Y` has a strict top singular-value gap (`σ₁ < σ₀`), the line
spanned by `leadingLeftSingularVec hT Y` equals
`TauCeti.finiteGrassmannian.topLeftSingularSubspace`. -/
theorem span_leadingLeftSingularVec_eq_topLeftSingularSubspace {T N : ℕ} (hT : 1 ≤ T)
    (Y : Matrix (Fin T) (Fin N) ℂ)
    (hgap : TauCeti.finiteGrassmannian.HasTopLeftSingularGap (Matrix.toEuclideanLin Y) 1) :
    TauCeti.finiteGrassmannian.ofUnitVec (euclidVec T (leadingLeftSingularVec hT Y))
        (norm_euclidVec_leadingLeftSingularVec hT Y) =
      TauCeti.finiteGrassmannian.topLeftSingularSubspace (Matrix.toEuclideanLin Y) hgap := by
  refine TauCeti.finiteGrassmannian.topLeftSingularSubspace_eq_of_orthonormal_eigenvectors
    (Matrix.toEuclideanLin Y) hgap
    (u := fun _ : Fin 1 => euclidVec T (leadingLeftSingularVec hT Y)) ?_ ?_
  · rw [Set.range_const, TauCeti.finiteGrassmannian.toEuclidean_ofUnitVec]
  · intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have heig := (Matrix.toEuclideanLin Y).isSymmetric_self_comp_adjoint.apply_eigenvectorBasis
      (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := T)) ⟨0, hT⟩
    have hsv := (Matrix.toEuclideanLin Y).sq_singularValues_eq_eigenvalues_self_comp_adjoint
      (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := T)) (by omega : 0 < T)
    rw [euclidVec_leadingLeftSingularVec_eq hT Y]
    change ((Matrix.toEuclideanLin Y) ∘ₗ (Matrix.toEuclideanLin Y).adjoint)
      ((Matrix.toEuclideanLin Y).isSymmetric_self_comp_adjoint.eigenvectorBasis
        (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := T)) ⟨0, hT⟩) =
      (((Matrix.toEuclideanLin Y).singularValues (0 : Fin 1).1 ^ 2 : ℝ) : ℂ) •
        (Matrix.toEuclideanLin Y).isSymmetric_self_comp_adjoint.eigenvectorBasis
          (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := T)) ⟨0, hT⟩
    rw [heig, ← hsv]
    rfl

/-- Helper identity decomposing columnwise Frobenius approximation error into orthogonal projection
error plus scalar mismatch. -/
private theorem sum_norm_sub_mul_eq_norm_sq_sub_mlMetric {T N : ℕ}
    (Y : Matrix (Fin T) (Fin N) ℂ) (r : Fin T → ℂ) (hr : ‖euclidVec T r‖ = 1)
    (g : Fin N → ℂ) :
    (∑ t : Fin T, ∑ n : Fin N, ‖Y t n - r t * g n‖ ^ 2) =
      (∑ n : Fin N, ‖euclidVec T (fun t => Y t n)‖ ^ 2) - mlMetric Y r +
        ∑ n : Fin N, ‖g n - ⟪euclidVec T r, euclidVec T (fun t => Y t n)⟫_ℂ‖ ^ 2 := by
  rw [Finset.sum_comm]
  have hcol : ∀ n : Fin N,
      (∑ t : Fin T, ‖Y t n - r t * g n‖ ^ 2) =
        ‖euclidVec T (fun t => Y t n)‖ ^ 2 -
          ‖⟪euclidVec T r, euclidVec T (fun t => Y t n)⟫_ℂ‖ ^ 2 +
          ‖g n - ⟪euclidVec T r, euclidVec T (fun t => Y t n)⟫_ℂ‖ ^ 2 := by
    intro n
    set yn : EuclideanSpace ℂ (Fin T) := euclidVec T (fun t => Y t n)
    set u : EuclideanSpace ℂ (Fin T) := euclidVec T r
    have hnorm : (∑ t : Fin T, ‖Y t n - r t * g n‖ ^ 2) = ‖yn - g n • u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [yn, u, mul_comm]
    rw [hnorm, norm_sub_sq (𝕜 := ℂ) yn (g n • u), norm_smul, hr, mul_one,
      norm_sub_sq (𝕜 := ℂ) (g n) ⟪u, yn⟫_ℂ]
    have hre1 : RCLike.re ⟪yn, g n • u⟫_ℂ = RCLike.re (star (g n) * ⟪u, yn⟫_ℂ) := by
      have hre_conj : (⟪yn, u⟫_ℂ).re = (⟪u, yn⟫_ℂ).re := by
        simpa only [Complex.conj_re] using congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) u yn)
      have him_conj : (⟪yn, u⟫_ℂ).im = -(⟪u, yn⟫_ℂ).im := by
        have h : -(⟪yn, u⟫_ℂ).im = (⟪u, yn⟫_ℂ).im := by
          simpa only [Complex.conj_im] using congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) u yn)
        exact neg_eq_iff_eq_neg.mp h
      rw [inner_smul_right]
      change (g n * ⟪yn, u⟫_ℂ).re = (star (g n) * ⟪u, yn⟫_ℂ).re
      rw [Complex.mul_re, Complex.mul_re, hre_conj, him_conj, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    have hre2 : RCLike.re ⟪g n, ⟪u, yn⟫_ℂ⟫_ℂ = RCLike.re (star (g n) * ⟪u, yn⟫_ℂ) := by
      simp [RCLike.inner_apply]
      ring
    rw [hre1, hre2]
    ring
  simp_rw [hcol, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hml : (∑ n : Fin N, ‖⟪euclidVec T r, euclidVec T (fun t => Y t n)⟫_ℂ‖ ^ 2) =
      mlMetric Y r := by
    rw [mlMetric_def]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hstar : ⟪euclidVec T r, euclidVec T (fun t => Y t n)⟫_ℂ =
        star (∑ t : Fin T, star (Y t n) * r t) := by
      rw [PiLp.inner_apply, star_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [RCLike.inner_apply, mul_comm]
    rw [hstar, norm_star]
  rw [hml]

/-- Eckart–Young best rank-`1` Frobenius approximation theorem: for any
`Y : Matrix (Fin T) (Fin N) ℂ`, unit vector `r : Fin T → ℂ`, and vector `g : Fin N → ℂ`, the
rank-`1` outer product formed from `leadingLeftSingularVec hT Y` and
`star ∘ (Yᴴ *ᵥ leadingLeftSingularVec hT Y)` minimizes the squared Frobenius distance to `Y`. -/
theorem eckartYoung_rankOne_frobenius {T N : ℕ} (hT : 1 ≤ T)
    (Y : Matrix (Fin T) (Fin N) ℂ) (r : Fin T → ℂ) (hr : ‖euclidVec T r‖ = 1)
    (g : Fin N → ℂ) :
    ∑ t : Fin T, ∑ n : Fin N,
        ‖Y t n - leadingLeftSingularVec hT Y t *
          star ((Yᴴ *ᵥ leadingLeftSingularVec hT Y) n)‖ ^ 2 ≤
      ∑ t : Fin T, ∑ n : Fin N, ‖Y t n - r t * g n‖ ^ 2 := by
  set r₀ := leadingLeftSingularVec hT Y
  have hr₀ : ‖euclidVec T r₀‖ = 1 := norm_euclidVec_leadingLeftSingularVec hT Y
  set g₀ : Fin N → ℂ := fun n => star ((Yᴴ *ᵥ r₀) n)
  have hg₀ : ∀ n : Fin N, g₀ n = ⟪euclidVec T r₀, euclidVec T (fun t => Y t n)⟫_ℂ := by
    intro n
    dsimp [g₀]
    rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
    change (starRingEnd ℂ) (∑ i : Fin T, Yᴴ n i * r₀ i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [RCLike.inner_apply, Matrix.conjTranspose_apply, mul_comm]
  rw [sum_norm_sub_mul_eq_norm_sq_sub_mlMetric Y r₀ hr₀ g₀,
    sum_norm_sub_mul_eq_norm_sq_sub_mlMetric Y r hr g]
  have hzero :
      (∑ n : Fin N, ‖g₀ n - ⟪euclidVec T r₀, euclidVec T (fun t => Y t n)⟫_ℂ‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [hg₀ n, sub_self, norm_zero, zero_pow two_ne_zero]
  have hnn : 0 ≤ ∑ n : Fin N, ‖g n - ⟪euclidVec T r, euclidVec T (fun t => Y t n)⟫_ℂ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hml := mlMetric_le_leadingLeftSingularVec hT Y r hr
  linarith

/-- Conjugate-transpose form $\mathbf{Y} \approx \mathbf{r}\mathbf{g}^{\mathrm{H}}$ of the
Eckart–Young best rank-`1` Frobenius approximation theorem. -/
theorem eckartYoung_rankOne_frobenius_conj {T N : ℕ} (hT : 1 ≤ T)
    (Y : Matrix (Fin T) (Fin N) ℂ) (r : Fin T → ℂ) (hr : ‖euclidVec T r‖ = 1)
    (g : Fin N → ℂ) :
    ∑ t : Fin T, ∑ n : Fin N,
        ‖Y t n - leadingLeftSingularVec hT Y t *
          star ((Yᴴ *ᵥ leadingLeftSingularVec hT Y) n)‖ ^ 2 ≤
      ∑ t : Fin T, ∑ n : Fin N, ‖Y t n - r t * star (g n)‖ ^ 2 :=
  eckartYoung_rankOne_frobenius hT Y r hr (fun n => star (g n))

/-- In the noiseless SIMO channel with `N` receive antennas and any nonzero channel vector
`h : Fin N → ℂ`, the leading left singular vector of `simoReceivedSignal x h ρ 0` equals `u • x`
for some unit-modulus complex scalar `u`. -/
theorem exists_unitary_smul_leadingLeftSingularVec_noiseless {T N : ℕ} (hT : 1 ≤ T)
    (x : Fin T → ℂ) (hx : ‖euclidVec T x‖ = 1) (h : Fin N → ℂ) (hh : h ≠ 0) (ρ : ℝ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      leadingLeftSingularVec hT (simoReceivedSignal x h ρ 0) = u • x := by
  set Y := simoReceivedSignal x h ρ 0
  set r := leadingLeftSingularVec hT Y
  have hr : ‖euclidVec T r‖ = 1 := norm_euclidVec_leadingLeftSingularVec hT Y
  have hml_r : mlMetric Y r = ‖euclidVec N h‖ ^ 2 * ‖⟪euclidVec T x, euclidVec T r⟫_ℂ‖ ^ 2 :=
    mlMetric_noiseless_eq x r h ρ
  have hml_x : mlMetric Y x = ‖euclidVec N h‖ ^ 2 := by
    rw [mlMetric_noiseless_eq, inner_self_eq_one_of_norm_eq_one hx]
    simp
  have hle : ‖euclidVec N h‖ ^ 2 ≤
      ‖euclidVec N h‖ ^ 2 * ‖⟪euclidVec T x, euclidVec T r⟫_ℂ‖ ^ 2 := by
    calc ‖euclidVec N h‖ ^ 2 = mlMetric Y x := hml_x.symm
      _ ≤ mlMetric Y r := mlMetric_le_leadingLeftSingularVec hT Y x hx
      _ = ‖euclidVec N h‖ ^ 2 * ‖⟪euclidVec T x, euclidVec T r⟫_ℂ‖ ^ 2 := hml_r
  have hh_vec : euclidVec N h ≠ 0 :=
    fun h0 => hh (funext fun n => congrFun (congrArg WithLp.ofLp h0) n)
  have hh_pos : (0 : ℝ) < ‖euclidVec N h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh_vec)
  have hinner_ge : (1 : ℝ) ^ 2 ≤ ‖⟪euclidVec T x, euclidVec T r⟫_ℂ‖ ^ 2 := by nlinarith
  have hinner_le : ‖⟪euclidVec T x, euclidVec T r⟫_ℂ‖ ≤ 1 := by
    simpa [hx, hr] using norm_inner_le_norm (euclidVec T x) (euclidVec T r)
  have hinner_norm : ‖⟪euclidVec T x, euclidVec T r⟫_ℂ‖ = 1 :=
    le_antisymm hinner_le (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hinner_ge)
  set u : ℂ := ⟪euclidVec T x, euclidVec T r⟫_ℂ
  have hdiff : ‖euclidVec T r - u • euclidVec T x‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ) (euclidVec T r) (u • euclidVec T x), norm_smul, hinner_norm, hx, hr]
    have hre : RCLike.re ⟪euclidVec T r, u • euclidVec T x⟫_ℂ = 1 := by
      rw [inner_smul_right, ← inner_conj_symm (𝕜 := ℂ) (euclidVec T r) (euclidVec T x)]
      change RCLike.re (u * (starRingEnd ℂ) u) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hinner_norm, one_pow,
        Complex.ofReal_one, RCLike.one_re]
    rw [hre]
    norm_num
  have hvec : euclidVec T r = u • euclidVec T x :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  exact ⟨u, hinner_norm, funext fun t => congrFun (congrArg WithLp.ofLp hvec) t⟩

/-- For `2 ≤ T` and any nonzero channel vector `h : Fin N → ℂ`, Step 1 (`decodeUnitBall`) applied
to the leading left singular vector of `simoReceivedSignal (codewordVec T hT p) h ρ 0` recovers
`vartheta2 T (vartheta1 T p)` exactly. -/
theorem decodeUnitBall_leadingLeftSingularVec_noiseless {T N : ℕ} (hT : 2 ≤ T)
    (p : HypercubePoint T) (h : Fin N → ℂ) (hh : h ≠ 0) (ρ : ℝ) :
    decodeUnitBall T (by omega)
        (leadingLeftSingularVec (by omega)
          (simoReceivedSignal (codewordVec T hT p) h ρ 0)) =
      vartheta2 T (vartheta1 T p) := by
  obtain ⟨u, hu, hvec⟩ := exists_unitary_smul_leadingLeftSingularVec_noiseless (by omega)
    (codewordVec T hT p) (norm_euclidVec_codewordVec hT p) h hh ρ
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  rw [hvec, decodeUnitBall_smul_codewordVec hT p hu0]

/-- Specialization of `decodeUnitBall_leadingLeftSingularVec_noiseless` to a uniform nonzero
channel vector `fun _ : Fin N => h` (`1 ≤ N`, `h ≠ 0`). -/
theorem leadingLeftSingularVec_smul_codewordVec {T N : ℕ} (hT : 2 ≤ T) (hN : 1 ≤ N)
    (p : HypercubePoint T) {h : ℂ} (hh : h ≠ 0) (ρ : ℝ) :
    decodeUnitBall T (by omega)
        (leadingLeftSingularVec (by omega)
          (simoReceivedSignal (codewordVec T hT p) (fun _ : Fin N => h) ρ 0)) =
      vartheta2 T (vartheta1 T p) :=
  decodeUnitBall_leadingLeftSingularVec_noiseless hT p _ (fun h0 => hh (congrFun h0 ⟨0, hN⟩)) ρ

/-- Exact noiseless multi-antenna (`N ≥ 1`) Grass-Lattice decoding: for `2 ≤ T`, `1 ≤ B`,
`0 < α < 1 / 2`, any lattice point `p ∈ grassLatticeGrid T B α`, and any nonzero channel vector
`h : Fin N → ℂ`, `decodeMIMO T N B hT α (simoReceivedSignal (codewordVec T hT p) h ρ 0) = p`. -/
theorem decodeMIMO_noiseless {T N B : ℕ} (hT : 2 ≤ T) (hB : 1 ≤ B) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) {p : HypercubePoint T}
    (hp : p ∈ grassLatticeGrid T B α) (h : Fin N → ℂ) (hh : h ≠ 0) (ρ : ℝ) :
    decodeMIMO T N B hT α (simoReceivedSignal (codewordVec T hT p) h ρ 0) = p := by
  obtain ⟨u, hu, hvec⟩ := exists_unitary_smul_leadingLeftSingularVec_noiseless (by omega)
    (codewordVec T hT p) (norm_euclidVec_codewordVec hT p) h hh ρ
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  rw [decodeMIMO_def, hvec, decodeSIMO_smul_codewordVec hT hB hα₀ hα₁ hp hu0]

/-! ### 6. Section 5: Minimum Chordal Distance and Coherent Pilot Baseline -/

private theorem distinctGridPairs_nonempty {T B : ℕ} (hT : 2 ≤ T) (hB : 1 ≤ B) :
    ((Finset.univ ×ˢ Finset.univ).filter fun uv :
        ((Fin (T - 1) → Fin (2 ^ B)) × (Fin (T - 1) → Fin (2 ^ B))) ×
          ((Fin (T - 1) → Fin (2 ^ B)) × (Fin (T - 1) → Fin (2 ^ B))) =>
        uv.1 ≠ uv.2).Nonempty := by
  have h2B : 2 ≤ 2 ^ B := Nat.le_self_pow (by omega) 2
  refine ⟨((fun _ => ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩),
    (fun _ => ⟨1, by omega⟩, fun _ => ⟨0, by omega⟩)), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun h => ?_⟩⟩
  have h0 := congrArg (fun x => (x.1 ⟨0, by omega⟩).1) h
  simp at h0

/-- Minimum pairwise chordal distance between distinct codewords in the Grass-Lattice
constellation `grassLatticeGrid T B α` (for `2 ≤ T` and `1 ≤ B`). -/
def minChordalDist (T B : ℕ) (hT : 2 ≤ T) (hB : 1 ≤ B) (α : ℝ) : ℝ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun uv :
      ((Fin (T - 1) → Fin (2 ^ B)) × (Fin (T - 1) → Fin (2 ^ B))) ×
        ((Fin (T - 1) → Fin (2 ^ B)) × (Fin (T - 1) → Fin (2 ^ B))) =>
      uv.1 ≠ uv.2).inf' (distinctGridPairs_nonempty hT hB)
    fun uv =>
      TauCeti.finiteGrassmannian.chordalDist
        (vartheta T hT (fun k => latticePoint B α (uv.1.1 k),
          fun k => latticePoint B α (uv.1.2 k)))
        (vartheta T hT (fun k => latticePoint B α (uv.2.1 k),
          fun k => latticePoint B α (uv.2.2 k)))

/-- Definitional formula for `minChordalDist`. -/
theorem minChordalDist_def (T B : ℕ) (hT : 2 ≤ T) (hB : 1 ≤ B) (α : ℝ) :
    minChordalDist T B hT hB α =
      ((Finset.univ ×ˢ Finset.univ).filter fun uv :
          ((Fin (T - 1) → Fin (2 ^ B)) × (Fin (T - 1) → Fin (2 ^ B))) ×
            ((Fin (T - 1) → Fin (2 ^ B)) × (Fin (T - 1) → Fin (2 ^ B))) =>
          uv.1 ≠ uv.2).inf'
        (by
          have : 2 ≤ 2 ^ B := Nat.le_self_pow (by omega) 2
          refine ⟨((fun _ => ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩),
            (fun _ => ⟨1, by omega⟩, fun _ => ⟨0, by omega⟩)),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              fun h => ?_⟩⟩
          have h0 := congrArg (fun x => (x.1 ⟨0, by omega⟩).1) h
          simp at h0)
        fun uv =>
          TauCeti.finiteGrassmannian.chordalDist
            (vartheta T hT (fun k => latticePoint B α (uv.1.1 k),
              fun k => latticePoint B α (uv.1.2 k)))
            (vartheta T hT (fun k => latticePoint B α (uv.2.1 k),
              fun k => latticePoint B α (uv.2.2 k))) := by
  rfl

private theorem mem_grassLatticeGrid_iff_exists_gridIdx {T B : ℕ} {α : ℝ}
    {p : HypercubePoint T} :
    p ∈ grassLatticeGrid T B α ↔
      ∃ u : (Fin (T - 1) → Fin (2 ^ B)) × (Fin (T - 1) → Fin (2 ^ B)),
        (fun k => latticePoint B α (u.1 k), fun k => latticePoint B α (u.2 k)) = p := by
  rw [mem_grassLatticeGrid_iff]
  refine ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
  · choose u hu using fun k => mem_latticeSet_iff.mp (h1 k)
    choose v hv using fun k => mem_latticeSet_iff.mp (h2 k)
    exact ⟨(u, v), Prod.ext (funext hu) (funext hv)⟩
  · rintro ⟨⟨u, v⟩, rfl⟩
    exact ⟨fun k => mem_latticeSet_iff.mpr ⟨u k, rfl⟩,
      fun k => mem_latticeSet_iff.mpr ⟨v k, rfl⟩⟩

/-- Lower bound: for any two distinct points `p ≠ q` in `grassLatticeGrid T B α` (with `2 ≤ T`,
`1 ≤ B`, `0 < α < 1 / 2`), `minChordalDist T B hT hB α` is at most the chordal distance between
`vartheta T hT p` and `vartheta T hT q`. -/
theorem minChordalDist_le {T B : ℕ} (hT : 2 ≤ T) (hB : 1 ≤ B) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) {p q : HypercubePoint T}
    (hp : p ∈ grassLatticeGrid T B α) (hq : q ∈ grassLatticeGrid T B α) (hpq : p ≠ q) :
    minChordalDist T B hT hB α ≤
      TauCeti.finiteGrassmannian.chordalDist (vartheta T hT p) (vartheta T hT q) := by
  have hne_v : vartheta T hT p ≠ vartheta T hT q := fun h =>
    hpq (vartheta_injOn_hypercubeOpen hT
      (grassLatticeGrid_subset_hypercubeOpen hB hα₀ hα₁ hp)
      (grassLatticeGrid_subset_hypercubeOpen hB hα₀ hα₁ hq) h)
  obtain ⟨u, rfl⟩ := mem_grassLatticeGrid_iff_exists_gridIdx.mp hp
  obtain ⟨v, rfl⟩ := mem_grassLatticeGrid_iff_exists_gridIdx.mp hq
  have hmem : (u, v) ∈ (Finset.univ ×ˢ Finset.univ).filter fun uv :
      ((Fin (T - 1) → Fin (2 ^ B)) × (Fin (T - 1) → Fin (2 ^ B))) ×
        ((Fin (T - 1) → Fin (2 ^ B)) × (Fin (T - 1) → Fin (2 ^ B))) => uv.1 ≠ uv.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      fun h => hne_v (by dsimp at h; subst h; rfl)⟩
  rw [minChordalDist_def]
  exact Finset.inf'_le _ hmem

/-- Attainment of `minChordalDist`: for `2 ≤ T`, `1 ≤ B`, and `α < 1 / 2`, there exist
distinct points `p, q ∈ grassLatticeGrid T B α` whose Grassmannian images realize
`minChordalDist T B hT hB α`. -/
theorem exists_eq_minChordalDist {T B : ℕ} (hT : 2 ≤ T) (hB : 1 ≤ B) {α : ℝ}
    (hα : α < 1 / 2) :
    ∃ p ∈ grassLatticeGrid T B α, ∃ q ∈ grassLatticeGrid T B α, p ≠ q ∧
      TauCeti.finiteGrassmannian.chordalDist (vartheta T hT p) (vartheta T hT q) =
        minChordalDist T B hT hB α := by
  obtain ⟨⟨u, v⟩, huv_mem, huv_eq⟩ :=
    Finset.exists_mem_eq_inf' (α := ℝ) (distinctGridPairs_nonempty hT hB)
      (fun uv : ((Fin (T - 1) → Fin (2 ^ B)) × (Fin (T - 1) → Fin (2 ^ B))) ×
          ((Fin (T - 1) → Fin (2 ^ B)) × (Fin (T - 1) → Fin (2 ^ B))) =>
        TauCeti.finiteGrassmannian.chordalDist
          (vartheta T hT (fun k => latticePoint B α (uv.1.1 k),
            fun k => latticePoint B α (uv.1.2 k)))
          (vartheta T hT (fun k => latticePoint B α (uv.2.1 k),
            fun k => latticePoint B α (uv.2.2 k))))
  have huv : u ≠ v := (Finset.mem_filter.mp huv_mem).2
  have hlat := (strictMono_latticePoint hB hα).injective
  refine ⟨_, mem_grassLatticeGrid_iff_exists_gridIdx.mpr ⟨u, rfl⟩,
    _, mem_grassLatticeGrid_iff_exists_gridIdx.mpr ⟨v, rfl⟩, fun hpq => huv ?_, ?_⟩
  · exact Prod.ext
      (funext fun k => hlat (congrFun (congrArg Prod.fst hpq) k))
      (funext fun k => hlat (congrFun (congrArg Prod.snd hpq) k))
  · rw [minChordalDist_def, huv_eq]

/-- Strict positivity of the minimum chordal distance `0 < minChordalDist T B hT hB α` for `2 ≤ T`,
`1 ≤ B`, and `0 < α < 1 / 2`. -/
theorem minChordalDist_pos {T B : ℕ} (hT : 2 ≤ T) (hB : 1 ≤ B) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    0 < minChordalDist T B hT hB α := by
  obtain ⟨p, hp, q, hq, hpq, heq⟩ := exists_eq_minChordalDist hT hB hα₁
  rw [← heq, TauCeti.finiteGrassmannian.chordalDist_pos_iff]
  exact fun h => hpq (vartheta_injOn_hypercubeOpen hT
    (grassLatticeGrid_subset_hypercubeOpen hB hα₀ hα₁ hp)
    (grassLatticeGrid_subset_hypercubeOpen hB hα₀ hα₁ hq) h)

/-- Coherent pilot-based baseline transmit vector
$\mathbf{x}_{\mathrm{coh}} = [1, x_d]^{\mathrm{T}} / \sqrt{2} \in \mathbb{C}^2$ for $T = 2$. -/
def coherentPilotSignal (x_d : ℂ) : Fin 2 → ℂ :=
  fun i => if i = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else x_d / ((Real.sqrt 2 : ℝ) : ℂ)

/-- Definitional formula for `coherentPilotSignal`. -/
theorem coherentPilotSignal_def (x_d : ℂ) :
    coherentPilotSignal x_d =
      fun i => if i = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else x_d / ((Real.sqrt 2 : ℝ) : ℂ) := by
  rfl

/-- Entrywise evaluation of `coherentPilotSignal`. -/
@[simp, grind =]
theorem coherentPilotSignal_apply (x_d : ℂ) (i : Fin 2) :
    coherentPilotSignal x_d i =
      if i = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else x_d / ((Real.sqrt 2 : ℝ) : ℂ) := by
  rfl

/-- Instantaneous squared Euclidean norm of `coherentPilotSignal x_d`:
$\|\mathbf{x}_{\mathrm{coh}}\|_2^2 = \frac{1 + |x_d|^2}{2}$. -/
theorem euclidNormSq_coherentPilotSignal (x_d : ℂ) :
    euclidNormSq 2 (coherentPilotSignal x_d) = (1 + ‖x_d‖ ^ 2) / 2 := by
  rw [euclidNormSq_def, Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [coherentPilotSignal_apply, ↓reduceIte, h10]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_div, Complex.norm_real,
    Real.norm_of_nonneg hs2.le, one_div, inv_pow, div_pow, hsq]
  ring

/-- Unit average transmit power normalization $\mathbb{E}[\mathbf{x}_{\mathrm{coh}}^{\mathrm{H}}
\mathbf{x}_{\mathrm{coh}}] = 1$ whenever the data symbol satisfies $\mathbb{E}[|x_d|^2] = 1$. -/
theorem integral_euclidNormSq_coherentPilotSignal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x_d : Ω → ℂ}
    (hint : Integrable (fun ω => ‖x_d ω‖ ^ 2) P)
    (hunit : ∫ ω, ‖x_d ω‖ ^ 2 ∂P = 1) :
    ∫ ω, euclidNormSq 2 (coherentPilotSignal (x_d ω)) ∂P = 1 := by
  simp_rw [euclidNormSq_coherentPilotSignal]
  rw [integral_div, integral_add (integrable_const (1 : ℝ)) hint, hunit]
  simp

end Papers.arxiv_2209_04172
