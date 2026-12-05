module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Boily, Dominic Rochon, "On the
   Algebraic Foundation of the Mandelbulb", arXiv:2206.06332 (v1),
   https://arxiv.org/abs/2206.06332, DOI: https://doi.org/10.1142/S0218348X23500627. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2206_06332.QuaternionicMandelbrot
public import Papers.arxiv_2206_06332.SphericalMandelbrot

/-!
# Variations of the Spherical Mandelbrot Set and Counterexample Witnesses

Section 4.3 of Boily and Rochon, *On the Algebraic Foundation of the Mandelbulb*
(`arXiv:2206.06332v1`), defining the two-parameter spherical squaring $\times_s^{(a,b)}$ and
generalized Mandelbrot sets $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}^{(a,b)}$, proving that the
$z = 0$ slice of $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}^{(1,2)}$ has the same dynamics as
$\mathcal{M}$, proving the quaternionic conjugation formula for $\times_s^{(1,2)}$
(`\label{theo:link}`), proving that $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}^{(2,1)}$ has the same
dynamics as $\mathcal{H}(1,i,j)$ (`\label{theo:spher21}`), and providing concrete non-vacuity and
intermediate proof-step counterexample witnesses.

## Main declarations

* `Papers.arxiv_2206_06332.sphericalVarSq`: two-parameter spherical square
  $q \times_s^{(a,b)} q$ (Definition 9).
* `Papers.arxiv_2206_06332.sphericalVarMap`,
  `Papers.arxiv_2206_06332.sphericalVarMandelbrotSet`,
  `Papers.arxiv_2206_06332.goldenbulbSet`: $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}^{(a,b)}$ and
  the Goldenbulb $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}^{(\varphi, 2)}$ (Definition 10).
* `Papers.arxiv_2206_06332.xyToPureQuat`,
  `Papers.arxiv_2206_06332.iterate_sphericalVarMap_one_two_xy`,
  `Papers.arxiv_2206_06332.mem_sphericalVarMandelbrotSet_one_two_xy_iff`:
  Section 4.3 Theorem 13 ($z = 0$ slice dynamics of
  $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}^{(1,2)}$).
* `Papers.arxiv_2206_06332.sphericalVarSq_one_two_eq_conj`,
  `Papers.arxiv_2206_06332.sphericalVarSq_one_two_eq_rotateVec_of_norm_one`:
  `\label{theo:link}` and its unitary rotation interpretation.
* `Papers.arxiv_2206_06332.swapOneK`,
  `Papers.arxiv_2206_06332.iterate_sphericalVarMap_two_one_eq`,
  `Papers.arxiv_2206_06332.mem_sphericalVarMandelbrotSet_two_one_iff`,
  `Papers.arxiv_2206_06332.quatSlice_one_ij_image_eq_sphericalVarMandelbrotSet_two_one`:
  `\label{theo:spher21}` (dynamical equivalence with $\mathcal{H}(1,i,j)$).
* `Papers.arxiv_2206_06332.mlemma_intermediate_step_counterexample`,
  `Papers.arxiv_2206_06332.spher21_proof_invariant_counterexample`:
  compiling witnesses for the two intermediate proof-step notes documented in `README.md`.

## Source correspondence

* `Article_Final_05.tex` (`\label{sec:mandelbrot}`, §4.3):
  - Definition 9: `sphericalVarSq`.
  - Definition 10: `sphericalVarMap`, `sphericalVarMandelbrotSet`, `goldenbulbSet`,
    `goldenbulbMultibrotSet`.
  - Theorem 13: `xyToPureQuat`, `iterate_sphericalVarMap_one_two_xy`,
    `mem_sphericalVarMandelbrotSet_one_two_xy_iff`,
    `mem_sphericalVarMandelbrotSet_one_two_of_imK_eq_zero`.
  - Theorem 14 (`\label{theo:link}`): `sphericalVarSq_one_two_eq_conj`,
    `sphericalVarSq_one_two_eq_rotateVec_of_norm_one`.
  - Theorem 15 (`\label{theo:spher21}`): `swapOneK`, `iterate_sphericalVarMap_two_one_eq`,
    `mem_sphericalVarMandelbrotSet_two_one_iff`,
    `quatSlice_one_ij_image_eq_sphericalVarMandelbrotSet_two_one`,
    `sphericalVarMandelbrotSet_two_one_eq_rot_mandelbrotSet`.

Section 5 below provides compiling counterexamples (`mlemma_intermediate_step_counterexample`
and `spher21_proof_invariant_counterexample`) for two intermediate proof steps in Section 4 of
the source (Lemma 4 at line 875 and Theorem 15 at lines 1135–1168; see `README.md`); all
theorem statements hold unconditionally.
-/

public section

namespace Papers.arxiv_2206_06332

open scoped Quaternion

/-! ### 1. Two-Parameter Variations `×ₛ^{(a,b)}` and `ℳ_{Im ℍ}^{(a,b)}` -/

/-- Two-parameter spherical square `q ×ₛ^{(a,b)} q` on `PureQuat`:
`ρ^2 (i sin(aφ) cos(bθ) + j sin(aφ) sin(bθ) + k cos(aφ))`. -/
noncomputable def sphericalVarSq (a b : ℝ) (q : PureQuat) : PureQuat :=
  fromSpherical (sphericalRho q ^ 2) (b * sphericalTheta q) (a * sphericalPhi q)

/-- Definitional formula for `sphericalVarSq`. -/
theorem sphericalVarSq_def (a b : ℝ) (q : PureQuat) :
    sphericalVarSq a b q =
      fromSpherical (sphericalRho q ^ 2) (b * sphericalTheta q) (a * sphericalPhi q) := by
  rfl

@[simp]
theorem sphericalVarSq_zero (a b : ℝ) : sphericalVarSq a b 0 = 0 := by
  simp [sphericalVarSq_def]

theorem sphericalVarSq_two_two (q : PureQuat) :
    sphericalVarSq 2 2 q = sphericalPow 2 q := by
  rw [sphericalVarSq_def, sphericalPow_def, Nat.cast_ofNat]

theorem norm_sphericalVarSq (a b : ℝ) (q : PureQuat) :
    ‖(sphericalVarSq a b q : ℍ)‖ = ‖(q : ℍ)‖ ^ 2 := by
  rw [sphericalVarSq_def, norm_fromSpherical_of_nonneg (sq_nonneg _), sphericalRho_def]

/-- Iteration map `Q_c(q) = q ×ₛ^{(a,b)} q + c` for the `(a,b)`-variation. -/
noncomputable def sphericalVarMap (a b : ℝ) (c q : PureQuat) : PureQuat :=
  sphericalVarSq a b q + c

/-- Definitional formula for `sphericalVarMap`. -/
theorem sphericalVarMap_def (a b : ℝ) (c q : PureQuat) :
    sphericalVarMap a b c q = sphericalVarSq a b q + c := by
  rfl

@[simp]
theorem sphericalVarMap_zero_right (a b : ℝ) (c : PureQuat) :
    sphericalVarMap a b c 0 = c := by
  simp [sphericalVarMap_def]

/-- Generalized Mandelbrot set `ℳ_{Im ℍ}^{(a,b)}` for parameters `(a, b) ∈ ℝ × ℝ`. -/
def sphericalVarMandelbrotSet (a b : ℝ) : Set PureQuat :=
  {c : PureQuat | Bornology.IsBounded (Set.range fun n : ℕ ↦ (sphericalVarMap a b c)^[n] 0)}

/-- Definitional formula for `sphericalVarMandelbrotSet`. -/
theorem sphericalVarMandelbrotSet_def (a b : ℝ) :
    sphericalVarMandelbrotSet a b =
      {c : PureQuat |
        Bornology.IsBounded (Set.range fun n : ℕ ↦ (sphericalVarMap a b c)^[n] 0)} := by
  rfl

@[simp]
theorem mem_sphericalVarMandelbrotSet_iff_isBounded {a b : ℝ} {c : PureQuat} :
    c ∈ sphericalVarMandelbrotSet a b ↔
      Bornology.IsBounded (Set.range fun n : ℕ ↦ (sphericalVarMap a b c)^[n] 0) :=
  Iff.rfl

/-- The quadratic Goldenbulb `ℳ_{Im ℍ}^{(φ, 2)}` where `φ = Real.goldenRatio`. -/
noncomputable def goldenbulbSet : Set PureQuat :=
  sphericalVarMandelbrotSet Real.goldenRatio 2

/-- Higher-power Goldenbulb `ℳ_{Im ℍ}^{(φ, n)}` (where `φ` scales `φ` and `n` scales `θ` and `ρ`).
-/
noncomputable def goldenbulbMultibrotSet (n : ℕ) : Set PureQuat :=
  {c : PureQuat | Bornology.IsBounded (Set.range fun k : ℕ ↦
    (fun q : PureQuat ↦
      fromSpherical (sphericalRho q ^ n) ((n : ℝ) * sphericalTheta q)
        (Real.goldenRatio * sphericalPhi q) + c)^[k] 0)}

/-! ### 2. The `z = 0` Slice of `ℳ_{Im ℍ}^{(1,2)}` -/

/-- Canonical embedding `x + y I ↦ x i + y j` of `ℂ` onto the `z = 0` plane of `PureQuat`. -/
noncomputable def xyToPureQuat : ℂ →ₗᵢ[ℝ] PureQuat where
  toFun z := z.re • pureI + z.im • pureJ
  map_add' z w := by
    ext <;> simp
  map_smul' r z := by
    ext <;> simp
  norm_map' z := by
    change ‖z.re • pureI + z.im • pureJ‖ = ‖z‖
    have hsq : ‖z.re • pureI + z.im • pureJ‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [norm_pureQuat_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    nlinarith [norm_nonneg (z.re • pureI + z.im • pureJ), norm_nonneg z]

@[simp] theorem imI_xyToPureQuat (z : ℂ) : (xyToPureQuat z : ℍ).imI = z.re := by
  simp [xyToPureQuat]
@[simp] theorem imJ_xyToPureQuat (z : ℂ) : (xyToPureQuat z : ℍ).imJ = z.im := by
  simp [xyToPureQuat]
@[simp] theorem imK_xyToPureQuat (z : ℂ) : (xyToPureQuat z : ℍ).imK = 0 := by
  simp [xyToPureQuat]

private lemma sphericalVarSq_one_two_xyToPureQuat (z : ℂ) :
    sphericalVarSq 1 2 (xyToPureQuat z) = xyToPureQuat (z ^ 2) := by
  by_cases hz : z = 0
  · subst hz
    simp
  have hne : xyToPureQuat z ≠ 0 := by
    intro h0
    apply hz
    have hnorm := congrArg norm h0
    simpa using hnorm
  have hρ_eq : sphericalRho (xyToPureQuat z) = ‖z‖ := by
    rw [sphericalRho_def]
    exact xyToPureQuat.norm_map z
  have hφ_eq : sphericalPhi (xyToPureQuat z) = Real.pi / 2 := by
    rw [sphericalPhi_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne, imK_xyToPureQuat,
      zero_div, Real.arccos_zero]
  have hnorm_z : Real.sqrt (z.re ^ 2 + z.im ^ 2) = ‖z‖ := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg z)]
  have hrcos : ‖z‖ * Real.cos (sphericalTheta (xyToPureQuat z)) = z.re := by
    rw [sphericalTheta_def, imJ_xyToPureQuat, imI_xyToPureQuat, ← hnorm_z,
      norm_mul_cos_arctan2Nonneg]
  have hrsin : ‖z‖ * Real.sin (sphericalTheta (xyToPureQuat z)) = z.im := by
    rw [sphericalTheta_def, imJ_xyToPureQuat, imI_xyToPureQuat, ← hnorm_z,
      norm_mul_sin_arctan2Nonneg]
  rw [sphericalVarSq_def, hρ_eq, hφ_eq, one_mul]
  set θ := sphericalTheta (xyToPureQuat z)
  ext
  · simp only [imI_fromSpherical, Real.sin_pi_div_two, mul_one, imI_xyToPureQuat, sq,
      Complex.mul_re]
    calc ‖z‖ * ‖z‖ * Real.cos (2 * θ)
        = (‖z‖ * Real.cos θ) ^ 2 - (‖z‖ * Real.sin θ) ^ 2 := by rw [Real.cos_two_mul']; ring
      _ = z.re * z.re - z.im * z.im := by rw [hrcos, hrsin]; ring
  · simp only [imJ_fromSpherical, Real.sin_pi_div_two, mul_one, imJ_xyToPureQuat, sq,
      Complex.mul_im]
    calc ‖z‖ * ‖z‖ * Real.sin (2 * θ)
        = 2 * (‖z‖ * Real.sin θ) * (‖z‖ * Real.cos θ) := by rw [Real.sin_two_mul]; ring
      _ = z.re * z.im + z.im * z.re := by rw [hrsin, hrcos]; ring
  · simp [Real.cos_pi_div_two]

/-- Orbit equivalence on the `z = 0` plane (`\label{sec:mandelbrot}`, Theorem 13):
`Q_{xy(c)}^[n] (xy(z)) = xy (P_c^[n] z)` for all `n : ℕ`. -/
theorem iterate_sphericalVarMap_one_two_xy (c z : ℂ) (n : ℕ) :
    (sphericalVarMap 1 2 (xyToPureQuat c))^[n] (xyToPureQuat z) =
      xyToPureQuat ((Complex.quadraticMap c)^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, sphericalVarMap_def,
      sphericalVarSq_one_two_xyToPureQuat, Complex.quadraticMap_def, ← map_add]

/-- Theorem 13 (`\label{sec:mandelbrot}`): the `z = 0` slice of `ℳ_{Im ℍ}^{(1,2)}` corresponds
identically to the classical Mandelbrot set `ℳ` in `ℂ`. -/
theorem mem_sphericalVarMandelbrotSet_one_two_xy_iff (c : ℂ) :
    xyToPureQuat c ∈ sphericalVarMandelbrotSet 1 2 ↔ c ∈ Complex.mandelbrotSet := by
  have horb : ∀ n : ℕ,
      ‖((sphericalVarMap 1 2 (xyToPureQuat c))^[n] 0 : ℍ)‖ = ‖(Complex.quadraticMap c)^[n] 0‖ := by
    intro n
    have h := iterate_sphericalVarMap_one_two_xy c 0 n
    rw [map_zero] at h
    rw [h]
    exact xyToPureQuat.norm_map _
  rw [mem_sphericalVarMandelbrotSet_iff_isBounded, Complex.mem_mandelbrotSet_iff,
    Polynomial.mem_filledJuliaSet_iff, Complex.eval_quadraticPoly_eq_quadraticMap,
    Metric.isBounded_iff_subset_closedBall 0, Metric.isBounded_iff_subset_closedBall 0]
  simp only [Set.subset_def, Set.mem_range, Metric.mem_closedBall, dist_zero_right,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine exists_congr fun r ↦ forall_congr' fun n ↦ ?_
  change ‖((sphericalVarMap 1 2 (xyToPureQuat c))^[n] 0 : ℍ)‖ ≤ r ↔ _
  rw [horb n]

/-- Coordinate-slice version of Theorem 13: any pure quaternion `q` with `q.imK = 0` lies in
`ℳ_{Im ℍ}^{(1,2)}` iff `q.imI + q.imJ * I ∈ ℳ`. -/
theorem mem_sphericalVarMandelbrotSet_one_two_of_imK_eq_zero {q : PureQuat}
    (hk : (q : ℍ).imK = 0) :
    q ∈ sphericalVarMandelbrotSet 1 2 ↔
      ((q : ℍ).imI : ℂ) + ((q : ℍ).imJ : ℂ) * Complex.I ∈ Complex.mandelbrotSet := by
  let c : ℂ := ((q : ℍ).imI : ℂ) + ((q : ℍ).imJ : ℂ) * Complex.I
  have hq : q = xyToPureQuat c := by
    ext <;> simp [c, hk]
  have h := mem_sphericalVarMandelbrotSet_one_two_xy_iff c
  rwa [← hq] at h

/-! ### 3. Quaternionic Conjugation Formula for `×ₛ^{(1,2)}` (`\label{theo:link}`) -/

/-- Theorem 14 (`\label{theo:link}`): for every pure quaternion `q`, with `ρ = sphericalRho q` and
`θ = sphericalTheta q`,
`q ×ₛ^{(1,2)} q = ρ (cos(θ/2) + k sin(θ/2)) * q * (cos(θ/2) - k sin(θ/2))`. -/
theorem sphericalVarSq_one_two_eq_conj (q : PureQuat) :
    (sphericalVarSq 1 2 q : ℍ) =
      (sphericalRho q : ℍ) *
        ((Real.cos (sphericalTheta q / 2) : ℍ) + Real.sin (sphericalTheta q / 2) • qK) *
          (q : ℍ) *
        ((Real.cos (sphericalTheta q / 2) : ℍ) - Real.sin (sphericalTheta q / 2) • qK) := by
  set ρ := sphericalRho q
  set θ := sphericalTheta q
  set φ := sphericalPhi q
  have hq : (q : ℍ) = (fromSpherical ρ θ φ : ℍ) :=
    congrArg Subtype.val (fromSpherical_toSpherical q).symm
  have hcos_half : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    have h := (Real.cos_two_mul' (θ / 2)).symm
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have hsin_half : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
    have h := (Real.sin_two_mul (θ / 2)).symm
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have hcs_half : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (θ / 2)
  have hcos_2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hsin_2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  rw [sphericalVarSq_def, one_mul, two_mul, ← two_mul θ]
  conv_rhs => rw [hq]
  ext
  · simp [(isPure_coe _).re_eq_zero, re_qK, imI_qK, imJ_qK, imK_qK]
    ring
  · simp only [imI_fromSpherical, Quaternion.imI_mul, Quaternion.re_mul, Quaternion.re_coe,
      QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, re_qK, smul_eq_mul, mul_zero,
      add_zero, Quaternion.imI_coe, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_smul,
      imI_qK, sub_zero, Quaternion.imJ_coe, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_smul,
      imJ_qK, Quaternion.imK_coe, QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_smul, imK_qK,
      mul_one, zero_add, zero_mul, sub_self, Quaternion.imJ_mul, imJ_fromSpherical,
      Quaternion.imK_mul, imK_fromSpherical, QuaternionAlgebra.imI_sub, QuaternionAlgebra.re_sub,
      QuaternionAlgebra.imK_sub, zero_sub, mul_neg, QuaternionAlgebra.imJ_sub]
    rw [hcos_2]
    linear_combination
      -(ρ ^ 2 * Real.sin φ * Real.cos θ) * hcos_half +
        (ρ ^ 2 * Real.sin φ * Real.sin θ) * hsin_half
  · simp only [imJ_fromSpherical, Quaternion.imJ_mul, Quaternion.re_mul, Quaternion.re_coe,
      QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, re_qK, smul_eq_mul, mul_zero,
      add_zero, Quaternion.imI_coe, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_smul,
      imI_qK, sub_zero, Quaternion.imJ_coe, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_smul,
      imJ_qK, Quaternion.imK_coe, QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_smul, imK_qK,
      mul_one, zero_add, zero_mul, Quaternion.imI_mul, sub_self, imI_fromSpherical,
      Quaternion.imK_mul, imK_fromSpherical, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
      zero_sub, mul_neg, sub_neg_eq_add, QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub]
    rw [hsin_2]
    linear_combination
      -(ρ ^ 2 * Real.sin φ * Real.cos θ) * hsin_half -
        (ρ ^ 2 * Real.sin φ * Real.sin θ) * hcos_half
  · simp [(isPure_coe _).re_eq_zero, re_qK, imI_qK, imJ_qK, imK_qK]
    linear_combination -(ρ ^ 2 * Real.cos φ) * hcs_half

/-- Unitary rotation corollary of `\label{theo:link}`: when `‖q‖ = 1`, `q ×ₛ^{(1,2)} q` equals
the rotation of `q` around `k` through angle `sphericalTheta q`. -/
theorem sphericalVarSq_one_two_eq_rotateVec_of_norm_one {q : PureQuat} (hq : ‖(q : ℍ)‖ = 1) :
    (sphericalVarSq 1 2 q : ℍ) =
      Quaternion.ofVec
        (Quaternion.rotateVec (Quaternion.axisAngleQuat (WithLp.toLp 2 ![0, 0, (1 : ℝ)])
          (sphericalTheta q / 2)) (Quaternion.vecPart (q : ℍ))) := by
  have hρ : sphericalRho q = 1 := by
    rw [sphericalRho_def]
    exact hq
  have hlink := sphericalVarSq_one_two_eq_conj q
  rw [hρ, Quaternion.coe_one, one_mul] at hlink
  have hk_ne : pureK ≠ 0 := by
    intro h
    have hk := congrArg (fun p : PureQuat ↦ (p : ℍ).imK) h
    simp at hk
  have hrot := conj_axisAngle_eq_rotateVec q pureK hk_ne (sphericalTheta q / 2)
  dsimp only at hrot
  have hnorm_k : ‖(pureK : ℍ)‖ = 1 := by simp
  have hvec_k : Quaternion.vecPart (pureK : ℍ) = WithLp.toLp 2 ![0, 0, (1 : ℝ)] := by
    ext i
    fin_cases i <;> simp [Quaternion.vecPart_def]
  have hvec_k_norm : ‖Quaternion.vecPart (pureK : ℍ)‖ = 1 := by
    rw [hvec_k]
    have hsq : ‖(WithLp.toLp 2 ![0, 0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 3))]
  have haxis : ‖Quaternion.vecPart (pureK : ℍ)‖⁻¹ • Quaternion.vecPart (pureK : ℍ) =
      WithLp.toLp 2 ![0, 0, (1 : ℝ)] := by
    rw [hvec_k_norm, inv_one, one_smul, hvec_k]
  have hq_axis : (Real.cos (sphericalTheta q / 2) : ℍ) +
      (Real.sin (sphericalTheta q / 2) / ‖(pureK : ℍ)‖) • (pureK : ℍ) =
      (Real.cos (sphericalTheta q / 2) : ℍ) + Real.sin (sphericalTheta q / 2) • qK := by
    rw [hnorm_k, div_one, coe_pureK]
  have hq_inv : ((Real.cos (sphericalTheta q / 2) : ℍ) +
      Real.sin (sphericalTheta q / 2) • qK)⁻¹ =
      (Real.cos (sphericalTheta q / 2) : ℍ) - Real.sin (sphericalTheta q / 2) • qK := by
    apply inv_eq_of_mul_eq_one_right
    have hmul : ((Real.cos (sphericalTheta q / 2) : ℍ) + Real.sin (sphericalTheta q / 2) • qK) *
          ((Real.cos (sphericalTheta q / 2) : ℍ) - Real.sin (sphericalTheta q / 2) • qK) =
        (((Real.cos (sphericalTheta q / 2) ^ 2 + Real.sin (sphericalTheta q / 2) ^ 2 : ℝ) :
            ℍ)) := by
      ext
      · simp [re_qK, ← sq]
      · simp [imI_qK]
      · simp [imJ_qK]
      · simp [imK_qK]; ring
    rw [hmul, Real.cos_sq_add_sin_sq, Quaternion.coe_one]
  rw [hq_axis, hq_inv, haxis] at hrot
  exact hlink.trans hrot

/-! ### 4. Dynamical Equivalence Between `ℳ_{Im ℍ}^{(2,1)}` and `ℋ(1,i,j)` (`\label{theo:spher21}`)
-/

/-- Canonical linear map `a + b i + c j + d k ↦ a k + b i + c j` carrying `ℍ(1,i,j)`
isometrically onto `PureQuat` (`Im ℍ`). -/
def swapOneK : ℍ →ₗ[ℝ] PureQuat where
  toFun p := p.re • pureK + p.imI • pureI + p.imJ • pureJ
  map_add' p q := by ext <;> simp
  map_smul' r p := by ext <;> simp

@[simp] theorem imI_swapOneK (p : ℍ) : (swapOneK p : ℍ).imI = p.imI := by simp [swapOneK]
@[simp] theorem imJ_swapOneK (p : ℍ) : (swapOneK p : ℍ).imJ = p.imJ := by simp [swapOneK]
@[simp] theorem imK_swapOneK (p : ℍ) : (swapOneK p : ℍ).imK = p.re := by simp [swapOneK]

private lemma imK_eq_zero_of_mem_quatSubspace_one_ij {p : ℍ}
    (hp : p ∈ quatSubspace 1 qI qJ) : p.imK = 0 := by
  rw [quatSubspace_def] at hp
  have hk0 : ∀ x ∈ ({1, qI, qJ} : Set ℍ), x.imK = 0 := by
    rintro x (rfl | rfl | rfl) <;> simp
  induction hp using Submodule.span_induction with
  | mem x hx => exact hk0 x hx
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

/-- `swapOneK` preserves norms on the 3D slice `quatSubspace 1 qI qJ`. -/
theorem norm_swapOneK_eq {p : ℍ} (hp : p ∈ quatSubspace 1 qI qJ) :
    ‖(swapOneK p : ℍ)‖ = ‖p‖ := by
  have hk : p.imK = 0 := imK_eq_zero_of_mem_quatSubspace_one_ij hp
  have hsq : ‖(swapOneK p : ℍ)‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, sq, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', Quaternion.normSq_def']
    simp [hk, (isPure_coe _).re_eq_zero]
    ring
  nlinarith [norm_nonneg (swapOneK p : ℍ), norm_nonneg p]

/-- `swapOneK` maps `quatSubspace 1 qI qJ` surjectively onto `PureQuat`: inverse map `a k + b i +
c j ↦ a + b i + c j`. -/
def swapOneKInv (q : PureQuat) : ℍ :=
  ⟨(q : ℍ).imK, (q : ℍ).imI, (q : ℍ).imJ, 0⟩

@[simp]
theorem swapOneKInv_mem (q : PureQuat) : swapOneKInv q ∈ quatSubspace 1 qI qJ := by
  have h : swapOneKInv q = (q : ℍ).imK • (1 : ℍ) + (q : ℍ).imI • qI + (q : ℍ).imJ • qJ := by
    ext <;> simp [swapOneKInv]
  rw [h]
  exact add_smul_mem_quatSubspace 1 qI qJ _ _ _

@[simp]
theorem swapOneK_swapOneKInv (q : PureQuat) : swapOneK (swapOneKInv q) = q := by
  ext <;> simp [swapOneKInv]

@[simp]
theorem swapOneKInv_swapOneK {p : ℍ} (hp : p ∈ quatSubspace 1 qI qJ) :
    swapOneKInv (swapOneK p) = p := by
  have hk : p.imK = 0 := imK_eq_zero_of_mem_quatSubspace_one_ij hp
  ext <;> simp [swapOneKInv, hk]

private lemma sphericalVarSq_two_one_swapOneK {p : ℍ} (hp : p ∈ quatSubspace 1 qI qJ) :
    sphericalVarSq 2 1 (swapOneK p) = swapOneK (p ^ 2) := by
  have hk : p.imK = 0 := imK_eq_zero_of_mem_quatSubspace_one_ij hp
  by_cases hp0 : p = 0
  · subst hp0
    simp
  have hw0 : swapOneK p ≠ 0 := by
    intro h
    have hnorm := congrArg (fun u : PureQuat ↦ ‖(u : ℍ)‖) h
    rw [norm_swapOneK_eq hp, ZeroMemClass.coe_zero, norm_zero, norm_eq_zero] at hnorm
    exact hp0 hnorm
  set a := p.re
  set b := p.imI
  set c := p.imJ
  set ρ := sphericalRho (swapOneK p)
  set θ := sphericalTheta (swapOneK p)
  set φ := sphericalPhi (swapOneK p)
  have hρ_def : ρ = ‖(swapOneK p : ℍ)‖ := sphericalRho_def (swapOneK p)
  have hρ_pos : 0 < ρ := by
    rw [hρ_def]
    exact norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hw0)
  have hρ_sq : ρ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    have hnorm_sq : ‖(swapOneK p : ℍ)‖ ^ 2 = ‖swapOneK p‖ ^ 2 := rfl
    rw [hρ_def, hnorm_sq, norm_pureQuat_sq]
    simp only [imI_swapOneK, imJ_swapOneK, imK_swapOneK]
    ring
  have ha_le : |a| ≤ ρ := by
    have hsq : a ^ 2 ≤ ρ ^ 2 := by linarith [sq_nonneg b, sq_nonneg c]
    nlinarith [sq_abs a, abs_nonneg a, hρ_pos]
  have hdiv_mem : a / ρ ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp ((abs_div a ρ).trans_le
      (by rw [abs_of_pos hρ_pos]; exact (div_le_one hρ_pos).mpr ha_le))
  have hφ_eq : φ = Real.arccos (a / ρ) := by
    rw [show φ = sphericalPhi (swapOneK p) from rfl, sphericalPhi_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h hw0, imK_swapOneK, ← hρ_def]
  have hcos_φ : Real.cos φ = a / ρ := by
    rw [hφ_eq]
    exact Real.cos_arccos hdiv_mem.1 hdiv_mem.2
  have hsin_φ : Real.sin φ = Real.sqrt (b ^ 2 + c ^ 2) / ρ := by
    rw [hφ_eq, Real.sin_arccos]
    have h1 : 1 - (a / ρ) ^ 2 = (b ^ 2 + c ^ 2) / ρ ^ 2 := by
      field_simp [hρ_pos.ne']
      linarith [hρ_sq]
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hρ_pos.le]
  have hcos_2φ : Real.cos (2 * φ) = (a ^ 2 - b ^ 2 - c ^ 2) / ρ ^ 2 := by
    rw [Real.cos_two_mul, hcos_φ]
    field_simp [hρ_pos.ne']
    linarith [hρ_sq]
  have hsin_2φ : Real.sin (2 * φ) = 2 * a * Real.sqrt (b ^ 2 + c ^ 2) / ρ ^ 2 := by
    rw [Real.sin_two_mul, hsin_φ, hcos_φ]
    ring
  have hrcos : Real.sqrt (b ^ 2 + c ^ 2) * Real.cos θ = b := by
    rw [show θ = sphericalTheta (swapOneK p) from rfl, sphericalTheta_def, imJ_swapOneK,
      imI_swapOneK, norm_mul_cos_arctan2Nonneg]
  have hrsin : Real.sqrt (b ^ 2 + c ^ 2) * Real.sin θ = c := by
    rw [show θ = sphericalTheta (swapOneK p) from rfl, sphericalTheta_def, imJ_swapOneK,
      imI_swapOneK, norm_mul_sin_arctan2Nonneg]
  rw [sphericalVarSq_def, one_mul]
  ext
  · rw [imI_fromSpherical, imI_swapOneK, hsin_2φ,
      show (p ^ 2).imI = (p * p).imI by rw [sq], Quaternion.imI_mul]
    simp only [hk, mul_zero, zero_mul, sub_zero, add_zero]
    have hmul : ρ ^ 2 * (2 * a * Real.sqrt (b ^ 2 + c ^ 2) / ρ ^ 2) * Real.cos θ =
        2 * a * (Real.sqrt (b ^ 2 + c ^ 2) * Real.cos θ) := by
      field_simp [hρ_pos.ne']
    rw [hmul, hrcos]
    dsimp [a, b]
    ring
  · rw [imJ_fromSpherical, imJ_swapOneK, hsin_2φ,
      show (p ^ 2).imJ = (p * p).imJ by rw [sq], Quaternion.imJ_mul]
    simp only [hk, mul_zero, zero_mul, sub_zero, add_zero]
    have hmul : ρ ^ 2 * (2 * a * Real.sqrt (b ^ 2 + c ^ 2) / ρ ^ 2) * Real.sin θ =
        2 * a * (Real.sqrt (b ^ 2 + c ^ 2) * Real.sin θ) := by
      field_simp [hρ_pos.ne']
    rw [hmul, hrsin]
    dsimp [a, c]
    ring
  · rw [imK_fromSpherical, imK_swapOneK, hcos_2φ,
      show (p ^ 2).re = (p * p).re by rw [sq], Quaternion.re_mul]
    simp only [hk, mul_zero, sub_zero]
    have hmul : ρ ^ 2 * ((a ^ 2 - b ^ 2 - c ^ 2) / ρ ^ 2) = a ^ 2 - b ^ 2 - c ^ 2 := by
      field_simp [hρ_pos.ne']
    rw [hmul]
    dsimp [a, b, c]
    ring

private lemma iterate_quatQuadraticMap_mem_subspace_one_ij {p z : ℍ}
    (hp : p ∈ quatSubspace 1 qI qJ) (hz : z ∈ quatSubspace 1 qI qJ) (n : ℕ) :
    (quatQuadraticMap p)^[n] z ∈ quatSubspace 1 qI qJ := by
  have hmem_of_imK : ∀ q : ℍ, q.imK = 0 → q ∈ quatSubspace 1 qI qJ := fun q hqk ↦ by
    have hq : q = q.re • (1 : ℍ) + q.imI • qI + q.imJ • qJ := by
      ext <;> simp [hqk]
    rw [hq]
    exact add_smul_mem_quatSubspace 1 qI qJ _ _ _
  have hpk : p.imK = 0 := imK_eq_zero_of_mem_quatSubspace_one_ij hp
  have hzk : z.imK = 0 := imK_eq_zero_of_mem_quatSubspace_one_ij hz
  have hiterk : ((quatQuadraticMap p)^[n] z).imK = 0 := by
    induction n with
    | zero => exact hzk
    | succ n ih =>
      rw [Function.iterate_succ_apply', quatQuadraticMap_def, sq, Quaternion.imK_add,
        Quaternion.imK_mul, ih, hpk]
      ring
  exact hmem_of_imK _ hiterk

/-- Orbit conjugacy for `\label{theo:spher21}`: for all `p, z ∈ ℍ(1,i,j)` and `n : ℕ`,
`Q_{swapOneK p}^[n] (swapOneK z) = swapOneK (P_p^[n] z)`. -/
theorem iterate_sphericalVarMap_two_one_eq {p z : ℍ} (hp : p ∈ quatSubspace 1 qI qJ)
    (hz : z ∈ quatSubspace 1 qI qJ) (n : ℕ) :
    (sphericalVarMap 2 1 (swapOneK p))^[n] (swapOneK z) =
      swapOneK ((quatQuadraticMap p)^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, sphericalVarMap_def,
      sphericalVarSq_two_one_swapOneK (iterate_quatQuadraticMap_mem_subspace_one_ij hp hz n),
      quatQuadraticMap_def, ← map_add]

/-- Theorem 15 (`\label{theo:spher21}`): for every `p ∈ ℍ(1,i,j)`,
`swapOneK p ∈ ℳ_{Im ℍ}^{(2,1)} ↔ p ∈ ℋ(1,i,j)`. -/
theorem mem_sphericalVarMandelbrotSet_two_one_iff {p : ℍ} (hp : p ∈ quatSubspace 1 qI qJ) :
    swapOneK p ∈ sphericalVarMandelbrotSet 2 1 ↔ p ∈ quatSlice 1 qI qJ := by
  have horb : ∀ n : ℕ,
      ‖((sphericalVarMap 2 1 (swapOneK p))^[n] 0 : ℍ)‖ = ‖(quatQuadraticMap p)^[n] 0‖ := by
    intro n
    have h := iterate_sphericalVarMap_two_one_eq hp (Submodule.zero_mem _) n
    rw [map_zero] at h
    rw [h,
      norm_swapOneK_eq (iterate_quatQuadraticMap_mem_subspace_one_ij hp (Submodule.zero_mem _) n)]
  rw [mem_sphericalVarMandelbrotSet_iff_isBounded, mem_quatSlice_iff, and_iff_right hp,
    mem_quatMandelbrotSet_iff_isBounded, Metric.isBounded_iff_subset_closedBall 0,
    Metric.isBounded_iff_subset_closedBall 0]
  simp only [Set.subset_def, Set.mem_range, Metric.mem_closedBall, dist_zero_right,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine exists_congr fun r ↦ forall_congr' fun n ↦ ?_
  change ‖((sphericalVarMap 2 1 (swapOneK p))^[n] 0 : ℍ)‖ ≤ r ↔ _
  rw [horb n]

/-- Set-level equivalence for `\label{theo:spher21}`: the isometric isomorphism `swapOneK` maps
`ℋ(1,i,j)` onto `ℳ_{Im ℍ}^{(2,1)}`. -/
theorem quatSlice_one_ij_image_eq_sphericalVarMandelbrotSet_two_one :
    swapOneK '' quatSlice 1 qI qJ = sphericalVarMandelbrotSet 2 1 := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' := mem_quatSlice_iff.mp hp
    exact (mem_sphericalVarMandelbrotSet_two_one_iff hp'.1).mpr hp
  · intro hq
    refine ⟨swapOneKInv q, ?_, swapOneK_swapOneKInv q⟩
    exact (mem_sphericalVarMandelbrotSet_two_one_iff (swapOneKInv_mem q)).mp
      (by rwa [swapOneK_swapOneKInv])

/-- Rotational geometry corollary of `\label{theo:spher21}` and `\label{theo:quatslice}`:
`ℳ_{Im ℍ}^{(2,1)}` is the rotation of the classical Mandelbrot set `ℳ` around the `k`-axis. -/
theorem sphericalVarMandelbrotSet_two_one_eq_rot_mandelbrotSet (q : PureQuat) :
    q ∈ sphericalVarMandelbrotSet 2 1 ↔
      ∃ z ∈ Complex.mandelbrotSet, ∃ α : ℝ,
        q = z.re • pureK + (z.im * Real.cos α) • pureI + (z.im * Real.sin α) • pureJ := by
  have hmem : swapOneKInv q ∈ quatSlice 1 qI qJ ↔ q ∈ sphericalVarMandelbrotSet 2 1 := by
    have h := (mem_sphericalVarMandelbrotSet_two_one_iff (swapOneKInv_mem q)).symm
    rwa [swapOneK_swapOneKInv] at h
  rw [← hmem, quatSlice_one_ij_eq_rot_mandelbrotSet]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ exists_congr fun α ↦ ?_
  constructor
  · intro h
    have h1 := congrArg swapOneK h
    rw [swapOneK_swapOneKInv] at h1
    rw [h1]
    ext <;> simp
  · intro h
    have h1 := congrArg swapOneKInv h
    rw [h1]
    ext <;> simp [swapOneKInv]

/-! ### 5. Non-Vacuity Witnesses and Intermediate Proof-Step Counterexamples -/

/-- Non-vacuity witness for `ℳ_{Im ℍ}` and `ℳ_{Im ℍ}^8`: `-pureK` lies in both `ℳ_{Im ℍ}` and
`ℳ_{Im ℍ}^8`, while `pureK` escapes both sets. -/
theorem neg_pureK_mem_and_pureK_notMem :
    -pureK ∈ sphericalMandelbrotSet ∧ -pureK ∈ sphericalMultibrotSet 8 ∧
      pureK ∉ sphericalMandelbrotSet ∧ pureK ∉ sphericalMultibrotSet 8 := by
  have hcos_two_pi : ∀ t : ℕ, Real.cos ((t : ℝ) * (2 * Real.pi)) = 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.cos_add_two_pi, ih]
  have hsin_two_pi : ∀ t : ℕ, Real.sin ((t : ℝ) * (2 * Real.pi)) = 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add_two_pi, ih]
  have hneg_pow : ∀ m : ℕ, Even m → sphericalPow m (-pureK) = pureK := by
    intro m ⟨t, ht⟩
    subst ht
    obtain ⟨hρ, hθ, hφ⟩ := toSpherical_smul_pureK_neg (c := -1) (by norm_num)
    have hneg_eq : (-pureK : PureQuat) = (-1 : ℝ) • pureK := by ext <;> simp
    rw [sphericalPow_def, hneg_eq, hρ, hθ, hφ, abs_neg, abs_one, one_pow, mul_zero]
    have hcos : Real.cos (((t : ℝ) + (t : ℝ)) * Real.pi) = 1 := by
      have h : ((t : ℝ) + (t : ℝ)) * Real.pi = (t : ℝ) * (2 * Real.pi) := by ring
      rw [h, hcos_two_pi]
    have hsin : Real.sin (((t : ℝ) + (t : ℝ)) * Real.pi) = 0 := by
      have h : ((t : ℝ) + (t : ℝ)) * Real.pi = (t : ℝ) * (2 * Real.pi) := by ring
      rw [h, hsin_two_pi]
    ext <;> simp [hcos, hsin]
  have horb_mem : ∀ m : ℕ, m ≠ 0 → Even m → -pureK ∈ sphericalMultibrotSet m := by
    intro m hm0 hm
    rw [mem_sphericalMultibrotSet_iff_isBounded]
    have horb : ∀ n : ℕ, (sphericalMultibrotMap m (-pureK))^[n] 0 = 0 ∨
        (sphericalMultibrotMap m (-pureK))^[n] 0 = -pureK := by
      intro n
      induction n with
      | zero => left; rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h
        · right; rw [h, sphericalMultibrotMap_zero_right hm0]
        · left; rw [h, sphericalMultibrotMap_def, hneg_pow m hm]; simp
    refine ({0, -pureK} : Set PureQuat).toFinite.isBounded.subset ?_
    rintro _ ⟨n, rfl⟩
    exact horb n
  have hpos_pow : ∀ (m : ℕ) (r : ℝ), 0 ≤ r → sphericalPow m (r • pureK) = (r ^ m) • pureK := by
    intro m r hr
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp
      · simp [hm_pos.ne']
    · obtain ⟨hρ, hθ, hφ⟩ := toSpherical_smul_pureK_pos hr_pos
      rw [sphericalPow_def, hρ, hθ, hφ, mul_zero]
      ext <;> simp
  have hk_esc : ∀ m : ℕ, 2 ≤ m → pureK ∉ sphericalMultibrotSet m := by
    intro m hm hmem
    have hle := mem_sphericalMultibrotSet_iff hm |>.mp hmem 2
    have h2 : (sphericalMultibrotMap m pureK)^[2] 0 = (2 : ℝ) • pureK := by
      rw [Function.iterate_succ_apply', Function.iterate_one,
        sphericalMultibrotMap_zero_right (by omega : m ≠ 0), sphericalMultibrotMap_def]
      have h1 : sphericalPow m pureK = pureK := by
        simpa using hpos_pow m 1 zero_le_one
      rw [h1, ← two_smul ℝ pureK]
    rw [h2] at hle
    have hnorm2 : ‖(((2 : ℝ) • pureK : PureQuat) : ℍ)‖ = 2 := by
      rw [SetLike.val_smul, coe_pureK, norm_smul, Real.norm_of_nonneg (by norm_num), norm_qK,
        mul_one]
    rw [hnorm2] at hle
    have hR_lt : (2 : ℝ) ^ (1 / ((m : ℝ) - 1)) ≤ 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      calc (2 : ℝ) ^ (1 / ((m : ℝ) - 1))
          ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (div_le_one_of_le₀ hm1 (by linarith))
        _ = 2 := Real.rpow_one 2
    have h3 : ‖((sphericalMultibrotMap m pureK)^[3] 0 : ℍ)‖ ≤ 2 :=
      (mem_sphericalMultibrotSet_iff hm |>.mp hmem 3).trans hR_lt
    have h3_eq : (sphericalMultibrotMap m pureK)^[3] 0 = ((2 : ℝ) ^ m + 1) • pureK := by
      rw [Function.iterate_succ_apply', h2, sphericalMultibrotMap_def,
        hpos_pow m 2 (by norm_num), add_smul, one_smul]
    have hnorm3 : ‖((sphericalMultibrotMap m pureK)^[3] 0 : ℍ)‖ = (2 : ℝ) ^ m + 1 := by
      rw [h3_eq, SetLike.val_smul, coe_pureK, norm_smul, Real.norm_of_nonneg (by positivity),
        norm_qK, mul_one]
    rw [hnorm3] at h3
    have hpow2 : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    linarith
  rw [← sphericalMultibrotSet_two]
  exact ⟨horb_mem 2 (by decide) ⟨1, rfl⟩, horb_mem 8 (by decide) ⟨4, rfl⟩,
    hk_esc 2 (by decide), hk_esc 8 (by decide)⟩

/-- Concrete non-vacuity and slice witnesses for `\label{theo:borne}`, `ℋ(i,j,k)`,
`ℳ_{Im ℍ}^{(1,2)}`, and `ℳ_{Im ℍ}^{(2,1)}`. -/
theorem slice_and_variation_witnesses :
    pureJ ∈ sphericalVarMandelbrotSet 1 2 ∧ pureI ∉ sphericalVarMandelbrotSet 1 2 ∧
      (-pureK) ∈ sphericalVarMandelbrotSet 2 1 ∧ pureK ∉ sphericalVarMandelbrotSet 2 1 ∧
      qI ∈ quatSlice qI qJ qK ∧ ((2 : ℝ) • qI) ∉ quatSlice qI qJ qK := by
  have hj_mem : pureJ ∈ sphericalVarMandelbrotSet 1 2 := by
    have heq : pureJ = xyToPureQuat Complex.I := by ext <;> simp [xyToPureQuat]
    rw [heq, mem_sphericalVarMandelbrotSet_one_two_xy_iff]
    exact Complex.I_mem_mandelbrotSet
  have hi_not : pureI ∉ sphericalVarMandelbrotSet 1 2 := by
    have heq : pureI = xyToPureQuat 1 := by ext <;> simp [xyToPureQuat]
    rw [heq, mem_sphericalVarMandelbrotSet_one_two_xy_iff]
    exact Complex.notMem_mandelbrotSet_one
  have hnk_mem : (-pureK) ∈ sphericalVarMandelbrotSet 2 1 := by
    have hneg1 : (-1 : ℂ) ∈ Complex.mandelbrotSet := by
      simpa using (Complex.ofReal_mem_mandelbrotSet_iff (x := -1)).mpr (by norm_num)
    rw [sphericalVarMandelbrotSet_two_one_eq_rot_mandelbrotSet]
    refine ⟨-1, hneg1, 0, ?_⟩
    ext <;> simp
  have hpk_not : pureK ∉ sphericalVarMandelbrotSet 2 1 := by
    rw [sphericalVarMandelbrotSet_two_one_eq_rot_mandelbrotSet]
    rintro ⟨z, hz, α, heq⟩
    have hk := congrArg (fun p : PureQuat ↦ (p : ℍ).imK) heq
    have hi := congrArg (fun p : PureQuat ↦ (p : ℍ).imI) heq
    have hj := congrArg (fun p : PureQuat ↦ (p : ℍ).imJ) heq
    simp only [coe_pureK, imK_qK, imI_qK, imJ_qK, Submodule.coe_add, SetLike.val_smul,
      coe_pureI, coe_pureJ, Quaternion.imK_add, Quaternion.imK_smul, Quaternion.imI_add,
      Quaternion.imI_smul, Quaternion.imJ_add, Quaternion.imJ_smul, imI_qI, imJ_qI, imK_qI,
      imI_qJ, imJ_qJ, imK_qJ, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hk hi hj
    have hzim : z.im = 0 := by
      have hsq : z.im ^ 2 = (z.im * Real.cos α) ^ 2 + (z.im * Real.sin α) ^ 2 := by
        calc z.im ^ 2 = z.im ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = (z.im * Real.cos α) ^ 2 + (z.im * Real.sin α) ^ 2 := by ring
      rw [← hi, ← hj] at hsq
      nlinarith
    have hz1 : z = (1 : ℂ) := Complex.ext hk.symm hzim
    rw [hz1] at hz
    exact Complex.notMem_mandelbrotSet_one hz
  have hqI_mem : qI ∈ quatSlice qI qJ qK := by
    rw [mem_quatSlice_ijk_iff]
    refine ⟨Quaternion.isPure_iff.mpr re_qI, ?_⟩
    simpa [norm_qI] using Complex.I_mem_mandelbrotSet
  have h2_not : ((2 : ℝ) • qI) ∉ quatSlice qI qJ qK := by
    rw [mem_quatSlice_ijk_iff]
    rintro ⟨_, hmem⟩
    have hnorm : ‖((2 : ℝ) • qI : ℍ)‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_qI, mul_one]
    rw [hnorm] at hmem
    have hle := Complex.mem_mandelbrotSet_iff_forall_norm_iterate_le_two.mp hmem 2
    have h2_eq : (Complex.quadraticMap ((2 : ℝ) * Complex.I))^[2] 0 =
        ((-4 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
        Complex.quadraticMap_def, zero_pow two_ne_zero, zero_add]
      push_cast
      linear_combination (2 : ℂ) ^ 2 * Complex.I_sq
    rw [h2_eq] at hle
    have hnorm_sq : ‖((-4 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I‖ ^ 2 = 20 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
      norm_num
    have hle_sq : ‖((-4 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (((-4 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I)]
    rw [hnorm_sq] at hle_sq
    linarith
  exact ⟨hj_mem, hi_not, hnk_mem, hpk_not, hqI_mem, h2_not⟩

/-- Intermediate proof-step counterexample (`\label{mlemma}`, `Article_Final_05.tex` line 875):
the intermediate inequality `2^(m/(m-1)) - 2^(1/(m-1)) ≥ 2^(1/(m-1)) (2^m - 1)` in the proof
of Lemma 4 fails for `m = 2` (the LHS equals `2`, while the RHS equals `6`; the true identity is
`2^(m/(m-1)) - 2^(1/(m-1)) = 2^(1/(m-1)) * (2 - 1) = 2^(1/(m-1))`). -/
theorem mlemma_intermediate_step_counterexample :
    ¬ ((2 : ℝ) ^ (1 / ((2 : ℝ) - 1)) * (2 ^ 2 - 1) ≤
        (2 : ℝ) ^ ((2 : ℝ) / ((2 : ℝ) - 1)) - (2 : ℝ) ^ (1 / ((2 : ℝ) - 1))) := by
  norm_num

/-- Intermediate proof-step counterexample (`\label{theo:spher21}`, `Article_Final_05.tex` lines
1135–1168):
for `q = pureI - pureK` (`a = -1, b = 1, c = 0`, so `√(b^2 + c^2) = 1 ≠ 0`),
the second iterate under `sphericalVarMap 2 1 q` is `-pureI - pureK`, whose spherical azimuthal
angle shifts to `π ≠ 0 = sphericalTheta q`, so it admits no representation
`ρ₂ (k cos φ₂ + sin φ₂ • pureI)` with `ρ₂ ≥ 0` and `φ₂ ∈ [0, π]`. -/
theorem spher21_proof_invariant_counterexample :
    let q : PureQuat := pureI - pureK
    sphericalTheta q = 0 ∧
      (sphericalVarMap 2 1 q)^[2] 0 = -pureI - pureK ∧
      sphericalTheta ((sphericalVarMap 2 1 q)^[2] 0) = Real.pi ∧
      ¬ ∃ (ρ₂ φ₂ : ℝ), 0 ≤ ρ₂ ∧ φ₂ ∈ Set.Icc 0 Real.pi ∧
        (sphericalVarMap 2 1 q)^[2] 0 = ρ₂ • (Real.cos φ₂ • pureK + Real.sin φ₂ • pureI) := by
  intro q
  have hθq : sphericalTheta q = 0 := by
    rw [sphericalTheta_def]
    have hi : (q : ℍ).imI = 1 := by simp [q]
    have hj : (q : ℍ).imJ = 0 := by simp [q]
    rw [hj, hi, arctan2Nonneg_def, Real.arctan2_def]
    simp
  have hq_swap : q = swapOneK ((-1 : ℍ) + qI) := by
    ext <;> simp [q, swapOneK]
  have h2_eq : (sphericalVarMap 2 1 q)^[2] 0 = -pureI - pureK := by
    have hmem : (-1 : ℍ) + qI ∈ quatSubspace 1 qI qJ := by
      have h : (-1 : ℍ) + qI = (-1 : ℝ) • (1 : ℍ) + (1 : ℝ) • qI + (0 : ℝ) • qJ := by
        ext <;> simp
      rw [h]
      exact add_smul_mem_quatSubspace 1 qI qJ _ _ _
    have hit := iterate_sphericalVarMap_two_one_eq hmem (Submodule.zero_mem _) 2
    rw [map_zero, ← hq_swap] at hit
    rw [hit]
    have hpow : (quatQuadraticMap ((-1 : ℍ) + qI))^[2] 0 = (-1 : ℍ) - qI := by
      rw [Function.iterate_succ_apply', Function.iterate_one, quatQuadraticMap_def,
        quatQuadraticMap_def, zero_pow two_ne_zero, zero_add]
      ext <;> simp [qI_def, sq]
    rw [hpow]
    ext <;> simp [swapOneK]
  have hθ2 : sphericalTheta ((sphericalVarMap 2 1 q)^[2] 0) = Real.pi := by
    rw [h2_eq, sphericalTheta_def]
    have hi : ((-pureI - pureK : PureQuat) : ℍ).imI = -1 := by simp
    have hj : ((-pureI - pureK : PureQuat) : ℍ).imJ = 0 := by simp
    rw [hj, hi, arctan2Nonneg_def, Real.arctan2_def]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.arg_neg_one]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd Real.pi_pos.le h]
  refine ⟨hθq, h2_eq, hθ2, ?_⟩
  rintro ⟨ρ₂, φ₂, hρ₂, hφ₂, hrep⟩
  rw [h2_eq] at hrep
  have hi := congrArg (fun p : PureQuat ↦ (p : ℍ).imI) hrep
  simp only [Submodule.coe_sub, Submodule.coe_neg, coe_pureI, coe_pureK, Quaternion.imI_sub,
    Quaternion.imI_neg, imI_qI, imI_qK, sub_zero, SetLike.val_smul, Submodule.coe_add,
    Quaternion.imI_smul, Quaternion.imI_add, smul_eq_mul, mul_zero, mul_one, zero_add] at hi
  have hsin : 0 ≤ Real.sin φ₂ := Real.sin_nonneg_of_nonneg_of_le_pi hφ₂.1 hφ₂.2
  have hnonneg : 0 ≤ ρ₂ * Real.sin φ₂ := mul_nonneg hρ₂ hsin
  linarith

end Papers.arxiv_2206_06332
