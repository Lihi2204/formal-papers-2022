module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Richard Montgomery, "Dropping Bodies",
arXiv:2207.02582 (v1), https://arxiv.org/abs/2207.02582. Original paper copyright (c) 2022
Richard Montgomery, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2207_02582.HoleInShapeSpace

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Closed-Form Planar Three-Body Calogero Brake Witness

Joint non-vacuity construction for Sections 3 and 4 of Richard Montgomery, *Dropping Bodies*
(`arXiv:2207.02582v1`, `Try4.tex`):

- **Ermakov–Pinney radial scale and harmonic-plus-Calogero three-body potential**: closed-form
  smooth $\pi$-periodic separation scale $r(t) = \sqrt{(5 + 3 \cos(2t)) / 2}$
  (`Papers.arxiv_2207_02582.calogeroScale`) solving $r'' = -r + 4 / r^3$, together with the
  planar three-body potential `Papers.arxiv_2207_02582.calogeroPotential` and acceleration field
  `Papers.arxiv_2207_02582.calogeroAccel` with their $C^\infty$ regularity, Fréchet gradient
  identity, and Euclidean/transposition equivariances.
- **Global collision-free planar three-body periodic brake trajectory**: closed-form trajectory
  `Papers.arxiv_2207_02582.calogeroBrakeOrbit` with minimal positive period $T = 2\pi$, global
  collision avoidance, center-of-mass invariance, affinely independent general-position brake
  triangles at $t = 0$ and $t = \pi$, horizontal reflection syzygy at $t = \pi / 2$, and
  central-inversion-plus-transposition Euler midpoint crossing
  (`Papers.arxiv_2207_02582.exists_planar_threeBody_collisionFree_periodic_brake_symm_witness`).

## Main declarations

- `Papers.arxiv_2207_02582.calogeroScale`,
  `Papers.arxiv_2207_02582.one_le_calogeroScale`,
  `Papers.arxiv_2207_02582.contDiff_calogeroScale`,
  `Papers.arxiv_2207_02582.hasDerivAt_calogeroScale`,
  `Papers.arxiv_2207_02582.hasDerivAt_deriv_calogeroScale`: smooth $\pi$-periodic Ermakov–Pinney
  radial scale $r(t) \ge 1$ and its second-order ODE.
- `Papers.arxiv_2207_02582.calogeroPotential`,
  `Papers.arxiv_2207_02582.calogeroAccel`,
  `Papers.arxiv_2207_02582.isOpen_calogeroNoncollision`,
  `Papers.arxiv_2207_02582.contDiffAt_calogeroAccel`,
  `Papers.arxiv_2207_02582.hasFDerivAt_calogeroPotential`,
  `Papers.arxiv_2207_02582.calogeroPotential_comp_linearIsometry`,
  `Papers.arxiv_2207_02582.calogeroAccel_comp_linearIsometry`,
  `Papers.arxiv_2207_02582.calogeroPotential_comp_swap`,
  `Papers.arxiv_2207_02582.calogeroAccel_comp_swap`: planar three-body harmonic-plus-Calogero
  potential, gradient acceleration field, smoothness, and orthogonal/transposition equivariances.
- `Papers.arxiv_2207_02582.calogeroBrakeOrbit`,
  `Papers.arxiv_2207_02582.isCollisionFree_calogeroBrakeOrbit`,
  `Papers.arxiv_2207_02582.calogeroBrakeOrbit_mem_centerOfMassSubspace`,
  `Papers.arxiv_2207_02582.contDiff_calogeroBrakeOrbit`,
  `Papers.arxiv_2207_02582.deriv_calogeroBrakeOrbit_zero`,
  `Papers.arxiv_2207_02582.periodic_calogeroBrakeOrbit`,
  `Papers.arxiv_2207_02582.not_periodic_calogeroBrakeOrbit_of_mem_Ioo`,
  `Papers.arxiv_2207_02582.hasDerivAt_deriv_calogeroBrakeOrbit`,
  `Papers.arxiv_2207_02582.differentiableAt_and_hasDerivAt_deriv_calogeroBrakeOrbit`,
  `Papers.arxiv_2207_02582.affineIndependent_calogeroBrakeOrbit_zero`,
  `Papers.arxiv_2207_02582.calogeroBrakeOrbit_pi`,
  `Papers.arxiv_2207_02582.calogeroBrakeOrbit_pi_div_two_apply_one`,
  `Papers.arxiv_2207_02582.calogeroBrakeOrbit_pi_div_two_one_eq_midpoint`: global collision-free
  periodic brake solution, general-position endpoints, and quarter-period reflection/Euler midpoint
  syzygies.
- `Papers.arxiv_2207_02582.exists_planar_threeBody_collisionFree_periodic_brake_symm_witness`:
  joint intended-domain planar three-body collision-free periodic brake witness simultaneously
  realizing both reflection and central-inversion-plus-transposition symmetry mechanisms.

## Source correspondence

From `Try4.tex` (`arXiv:2207.02582v1`):
- Section 3 (`lines 400–410`, Figures 2 and 3) and Section 4
  (`lines 454–468`): joint non-vacuity of collision-free planar three-body periodic brake orbits
  with general-position endpoints under reflection and central-inversion-plus-transposition
  symmetries, realized in closed form on $\mathrm{Fin}\, 3 \to \mathbb{R}^2$ —
  `Papers.arxiv_2207_02582.calogeroScale`,
  `Papers.arxiv_2207_02582.calogeroPotential`,
  `Papers.arxiv_2207_02582.calogeroAccel`,
  `Papers.arxiv_2207_02582.calogeroBrakeOrbit`,
  `Papers.arxiv_2207_02582.exists_planar_threeBody_collisionFree_periodic_brake_symm_witness`.
-/

public section

namespace Papers.arxiv_2207_02582

open Dynamics

open scoped ContDiff EuclideanSpace InnerProductSpace

/-! ### Smooth collision-free planar three-body harmonic-Calogero brake witness -/

section CalogeroWitness

/-- Smooth $\pi$-periodic Ermakov–Pinney radial scale
$r(t) = \sqrt{(5 + 3 \cos(2t)) / 2}$ governing the horizontal separation of the outer bodies in
`Papers.arxiv_2207_02582.calogeroBrakeOrbit`. -/
noncomputable def calogeroScale (t : ℝ) : ℝ :=
  Real.sqrt ((5 + 3 * Real.cos (2 * t)) / 2)

/-- Definitional equality for `Papers.arxiv_2207_02582.calogeroScale`. -/
lemma calogeroScale_def (t : ℝ) :
    calogeroScale t = Real.sqrt ((5 + 3 * Real.cos (2 * t)) / 2) := by rfl

private lemma one_le_calogeroRadicand (t : ℝ) :
    1 ≤ (5 + 3 * Real.cos (2 * t)) / 2 := by linarith [Real.neg_one_le_cos (2 * t)]

/-- Uniform collision-avoidance lower bound $1 \le r(t)$ for
`Papers.arxiv_2207_02582.calogeroScale`. -/
theorem one_le_calogeroScale (t : ℝ) : 1 ≤ calogeroScale t := by
  rw [calogeroScale_def, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (one_le_calogeroRadicand t)

lemma calogeroScale_pos (t : ℝ) : 0 < calogeroScale t :=
  lt_of_lt_of_le zero_lt_one (one_le_calogeroScale t)

lemma calogeroScale_ne_zero (t : ℝ) : calogeroScale t ≠ 0 := (calogeroScale_pos t).ne'

lemma calogeroScale_sq (t : ℝ) :
    calogeroScale t ^ 2 = (5 + 3 * Real.cos (2 * t)) / 2 := by
  rw [calogeroScale_def]
  exact Real.sq_sqrt (le_trans zero_le_one (one_le_calogeroRadicand t))

@[simp, grind =]
theorem calogeroScale_zero : calogeroScale 0 = 2 := by
  rw [calogeroScale_def, show (5 + 3 * Real.cos (2 * 0)) / 2 = (2 : ℝ) ^ 2 by
    norm_num [Real.cos_zero], Real.sqrt_sq (by norm_num)]

@[simp, grind =]
theorem calogeroScale_pi_div_two : calogeroScale (Real.pi / 2) = 1 := by
  rw [calogeroScale_def, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  norm_num

/-- Periodicity $r(t + \pi) = r(t)$ of `Papers.arxiv_2207_02582.calogeroScale`. -/
theorem calogeroScale_add_pi (t : ℝ) : calogeroScale (t + Real.pi) = calogeroScale t := by
  rw [calogeroScale_def, calogeroScale_def, show 2 * (t + Real.pi) = 2 * t + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

theorem periodic_calogeroScale : Function.Periodic calogeroScale Real.pi := calogeroScale_add_pi

@[simp, grind =]
theorem calogeroScale_neg (t : ℝ) : calogeroScale (-t) = calogeroScale t := by
  rw [calogeroScale_def, calogeroScale_def, mul_neg, Real.cos_neg]

/-- Global $C^\infty$ smoothness of `Papers.arxiv_2207_02582.calogeroScale`. -/
theorem contDiff_calogeroScale : ContDiff ℝ ∞ calogeroScale := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hrad : ContDiff ℝ ∞ (fun s ↦ (5 + 3 * Real.cos (2 * s)) / 2) :=
    (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id)))).div_const 2
  exact hrad.contDiffAt.sqrt (lt_of_lt_of_le zero_lt_one (one_le_calogeroRadicand t)).ne'

/-- First derivative $r'(t) = -3 \sin(2t) / (2 r(t))$ of
`Papers.arxiv_2207_02582.calogeroScale`. -/
theorem hasDerivAt_calogeroScale (t : ℝ) :
    HasDerivAt calogeroScale (-3 * Real.sin (2 * t) / (2 * calogeroScale t)) t := by
  have hrad : HasDerivAt (fun s ↦ (5 + 3 * Real.cos (2 * s)) / 2) (-3 * Real.sin (2 * t)) t := by
    have hcos := ((Real.hasDerivAt_cos (2 * t)).comp t
      ((hasDerivAt_id t).const_mul 2)).const_mul 3
    exact ((hasDerivAt_const t (5 : ℝ)).add hcos |>.div_const 2).congr_deriv (by ring)
  exact hrad.sqrt (lt_of_lt_of_le zero_lt_one (one_le_calogeroRadicand t)).ne'

lemma deriv_calogeroScale (t : ℝ) :
    deriv calogeroScale t = -3 * Real.sin (2 * t) / (2 * calogeroScale t) :=
  (hasDerivAt_calogeroScale t).deriv

/-- Brake initial condition $r'(0) = 0$ for `Papers.arxiv_2207_02582.calogeroScale`. -/
@[simp, grind =]
theorem deriv_calogeroScale_zero : deriv calogeroScale 0 = 0 := by simp [deriv_calogeroScale]

/-- **Ermakov–Pinney ODE** for `Papers.arxiv_2207_02582.calogeroScale`:
$r''(t) = -r(t) + 4 / r(t)^3$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_deriv_calogeroScale (t : ℝ) :
    HasDerivAt (deriv calogeroScale) (-calogeroScale t + 4 / calogeroScale t ^ 3) t := by
  have hnum : HasDerivAt (fun s ↦ -3 * Real.sin (2 * s)) (-6 * Real.cos (2 * t)) t :=
    (((Real.hasDerivAt_sin (2 * t)).comp t
      ((hasDerivAt_id t).const_mul 2)).const_mul (-3)).congr_deriv (by ring)
  have hden := (hasDerivAt_calogeroScale t).const_mul 2
  have hne : 2 * calogeroScale t ≠ 0 := mul_ne_zero two_ne_zero (calogeroScale_ne_zero t)
  refine (hnum.div hden hne).congr_of_eventuallyEq
    (.of_forall fun s ↦ by simp [deriv_calogeroScale]) |>.congr_deriv ?_
  have hr_ne : calogeroScale t ≠ 0 := calogeroScale_ne_zero t
  have hr_sq : calogeroScale t ^ 2 = (5 + 3 * Real.cos (2 * t)) / 2 := calogeroScale_sq t
  have htrig : Real.sin (2 * t) ^ 2 = 1 - Real.cos (2 * t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (2 * t)]
  field_simp [hr_ne]
  rw [show calogeroScale t ^ 4 = (calogeroScale t ^ 2) ^ 2 by ring, hr_sq, htrig]
  ring

/-- Planar three-body harmonic-plus-Calogero potential
$V(q) = \frac{1}{6}(\|q_0 - q_1\|^2 + \|q_1 - q_2\|^2 + \|q_0 - q_2\|^2) + 16 / \|q_0 - q_2\|^2$
on $\mathrm{Fin}\, 3 \to \mathbb{R}^2$. -/
noncomputable def calogeroPotential (q : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 6 : ℝ) * (‖q 0 - q 1‖ ^ 2 + ‖q 1 - q 2‖ ^ 2 + ‖q 0 - q 2‖ ^ 2) + 16 / ‖q 0 - q 2‖ ^ 2

/-- Definitional equality for `Papers.arxiv_2207_02582.calogeroPotential`. -/
lemma calogeroPotential_def (q : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    calogeroPotential q =
      (1 / 6 : ℝ) * (‖q 0 - q 1‖ ^ 2 + ‖q 1 - q 2‖ ^ 2 + ‖q 0 - q 2‖ ^ 2) +
        16 / ‖q 0 - q 2‖ ^ 2 := by rfl

/-- Acceleration vector field $-\nabla V(q)$ for `Papers.arxiv_2207_02582.calogeroPotential` on
unit-mass planar three-body configurations. -/
noncomputable def calogeroAccel
    (q : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![-(1 / 3 : ℝ) • (2 • q 0 - q 1 - q 2) + (32 / ‖q 0 - q 2‖ ^ 4) • (q 0 - q 2),
    -(1 / 3 : ℝ) • (2 • q 1 - q 0 - q 2),
    -(1 / 3 : ℝ) • (2 • q 2 - q 0 - q 1) - (32 / ‖q 0 - q 2‖ ^ 4) • (q 0 - q 2)]

/-- Definitional equality for `Papers.arxiv_2207_02582.calogeroAccel`. -/
lemma calogeroAccel_def (q : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    calogeroAccel q =
      ![-(1 / 3 : ℝ) • (2 • q 0 - q 1 - q 2) + (32 / ‖q 0 - q 2‖ ^ 4) • (q 0 - q 2),
        -(1 / 3 : ℝ) • (2 • q 1 - q 0 - q 2),
        -(1 / 3 : ℝ) • (2 • q 2 - q 0 - q 1) - (32 / ‖q 0 - q 2‖ ^ 4) • (q 0 - q 2)] := by rfl

@[simp, grind =]
lemma calogeroAccel_apply_zero (q : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    calogeroAccel q 0 =
      -(1 / 3 : ℝ) • (2 • q 0 - q 1 - q 2) + (32 / ‖q 0 - q 2‖ ^ 4) • (q 0 - q 2) := by rfl

@[simp, grind =]
lemma calogeroAccel_apply_one (q : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    calogeroAccel q 1 = -(1 / 3 : ℝ) • (2 • q 1 - q 0 - q 2) := by rfl

@[simp, grind =]
lemma calogeroAccel_apply_two (q : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    calogeroAccel q 2 =
      -(1 / 3 : ℝ) • (2 • q 2 - q 0 - q 1) - (32 / ‖q 0 - q 2‖ ^ 4) • (q 0 - q 2) := by rfl

/-- Openness of the regular domain $\{q \mid q_0 \ne q_2\}$ of
`Papers.arxiv_2207_02582.calogeroPotential` and `Papers.arxiv_2207_02582.calogeroAccel`. -/
theorem isOpen_calogeroNoncollision :
    IsOpen {q : Fin 3 → EuclideanSpace ℝ (Fin 2) | q 0 ≠ q 2} :=
  isOpen_ne_fun (continuous_apply 0) (continuous_apply 2)

/-- Local $C^\infty$ smoothness of `Papers.arxiv_2207_02582.calogeroAccel` away from the pair
collision $q_0 = q_2$. -/
theorem contDiffAt_calogeroAccel {q : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hq : q 0 ≠ q 2) :
    ContDiffAt ℝ ∞ calogeroAccel q := by
  rw [contDiffAt_pi]
  let projE := fun a : Fin 3 ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) a
  have h0 : ContDiff ℝ ∞ (fun y : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ y 0) := (projE 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun y : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ y 1) := (projE 1).contDiff
  have h2 : ContDiff ℝ ∞ (fun y : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ y 2) := (projE 2).contDiff
  have hnorm4 : ContDiff ℝ ∞ (fun y : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ ‖y 0 - y 2‖ ^ 4) := by
    simpa [← pow_mul] using ((h0.sub h2).norm_sq ℝ).pow 2
  have hne4 : ‖q 0 - q 2‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq))
  have hrep : ContDiffAt ℝ ∞
      (fun y : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ (32 / ‖y 0 - y 2‖ ^ 4) • (y 0 - y 2)) q :=
    (contDiffAt_const.div hnorm4.contDiffAt hne4).smul (h0.sub h2).contDiffAt
  intro a
  fin_cases a
  · exact ((((h0.const_smul (2 : ℕ)).sub h1).sub h2).const_smul (-(1 / 3 : ℝ))).contDiffAt.add hrep
  · exact ((((h1.const_smul (2 : ℕ)).sub h0).sub h2).const_smul (-(1 / 3 : ℝ))).contDiffAt
  · exact ((((h2.const_smul (2 : ℕ)).sub h0).sub h1).const_smul (-(1 / 3 : ℝ))).contDiffAt.sub hrep

/-- Fréchet derivative of `Papers.arxiv_2207_02582.calogeroPotential` away from $q_0 = q_2$:
$dV(q)(\delta q) = \langle -\mathrm{calogeroAccel}(q), \delta q \rangle_1$. -/
theorem hasFDerivAt_calogeroPotential {q : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hq : q 0 ≠ q 2) :
    HasFDerivAt calogeroPotential (massInnerSL (fun _ ↦ 1) (-calogeroAccel q)) q := by
  let projE := fun a : Fin 3 ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) a
  have hsq : ∀ a b : Fin 3,
      HasFDerivAt (fun y : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ ‖y a - y b‖ ^ 2)
        ((2 : ℝ) • ((innerSL ℝ (q a - q b)).comp (projE a - projE b))) q := by
    intro a b
    refine ((hasStrictFDerivAt_norm_sq (q a - q b)).hasFDerivAt.comp q
      (projE a - projE b).hasFDerivAt).congr_fderiv ?_
    ext δq
    simp only [projE, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.proj_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul]
  have hne_sq : ‖q 0 - q 2‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq))
  have hinv : HasFDerivAt (fun y : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ 16 * (‖y 0 - y 2‖ ^ 2)⁻¹)
      ((-(32 / ‖q 0 - q 2‖ ^ 4)) • ((innerSL ℝ (q 0 - q 2)).comp (projE 0 - projE 2))) q := by
    refine (((hasDerivAt_inv hne_sq).comp_hasFDerivAt q (hsq 0 2)).const_mul 16).congr_fderiv ?_
    ext δq
    simp only [projE, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hspring := (((hsq 0 1).add (hsq 1 2)).add (hsq 0 2)).const_mul (1 / 6 : ℝ)
  refine (hspring.add hinv).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp [calogeroPotential_def, div_eq_mul_inv]) |>.congr_fderiv ?_
  ext δq
  simp only [projE, add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, massInnerSL_apply,
    massInner_def, Fin.sum_univ_three, Pi.neg_apply, one_mul, calogeroAccel_apply_zero,
    calogeroAccel_apply_one, calogeroAccel_apply_two, two_nsmul]
  simp only [inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left,
    inner_sub_right]
  ring

/-- Orthogonal-group invariance of `Papers.arxiv_2207_02582.calogeroPotential` under all linear
isometries of $\mathbb{R}^2$. -/
@[simp, grind =]
theorem calogeroPotential_comp_linearIsometry
    (L : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (q : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    calogeroPotential (L ∘ q) = calogeroPotential q := by
  simp only [calogeroPotential_def, Function.comp_apply, ← map_sub, L.norm_map]

/-- Orthogonal-group equivariance of `Papers.arxiv_2207_02582.calogeroAccel` under all linear
isometries of $\mathbb{R}^2$ (rotations and reflections). -/
@[simp, grind =]
theorem calogeroAccel_comp_linearIsometry
    (L : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (q : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    calogeroAccel (L ∘ q) = L ∘ calogeroAccel q := by
  have hnorm : ‖L (q 0) - L (q 2)‖ = ‖q 0 - q 2‖ := by rw [← map_sub, L.norm_map]
  funext a
  fin_cases a
  · simp only [Fin.zero_eta, calogeroAccel_apply_zero, Function.comp_apply, hnorm, map_add,
      map_smul, map_sub, map_nsmul]
  · simp only [Fin.mk_one, calogeroAccel_apply_one, Function.comp_apply, map_smul, map_sub,
      map_nsmul]
  · simp only [Fin.reduceFinMk, calogeroAccel_apply_two, Function.comp_apply, hnorm, map_sub,
      map_smul, map_nsmul]

/-- Invariance of `Papers.arxiv_2207_02582.calogeroPotential` under swapping outer bodies $0$ and
$2$. -/
@[simp, grind =]
theorem calogeroPotential_comp_swap (q : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    calogeroPotential (q ∘ Equiv.swap (0 : Fin 3) 2) = calogeroPotential q := by
  rw [calogeroPotential_def, calogeroPotential_def]
  have h0 : (q ∘ Equiv.swap (0 : Fin 3) 2) 0 = q 2 := rfl
  have h1 : (q ∘ Equiv.swap (0 : Fin 3) 2) 1 = q 1 := rfl
  have h2 : (q ∘ Equiv.swap (0 : Fin 3) 2) 2 = q 0 := rfl
  rw [h0, h1, h2, norm_sub_rev (q 2) (q 1), norm_sub_rev (q 1) (q 0), norm_sub_rev (q 2) (q 0)]
  ring

/-- Equivariance of `Papers.arxiv_2207_02582.calogeroAccel` under swapping outer bodies $0$ and
$2$. -/
@[simp, grind =]
theorem calogeroAccel_comp_swap (q : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    calogeroAccel (q ∘ Equiv.swap (0 : Fin 3) 2) = calogeroAccel q ∘ Equiv.swap (0 : Fin 3) 2 := by
  have h0 : (q ∘ Equiv.swap (0 : Fin 3) 2) 0 = q 2 := rfl
  have h1 : (q ∘ Equiv.swap (0 : Fin 3) 2) 1 = q 1 := rfl
  have h2 : (q ∘ Equiv.swap (0 : Fin 3) 2) 2 = q 0 := rfl
  funext a
  fin_cases a
  · change calogeroAccel (q ∘ Equiv.swap (0 : Fin 3) 2) 0 = calogeroAccel q 2
    rw [calogeroAccel_apply_zero, calogeroAccel_apply_two, h0, h1, h2, norm_sub_rev (q 2) (q 0)]
    module
  · change calogeroAccel (q ∘ Equiv.swap (0 : Fin 3) 2) 1 = calogeroAccel q 1
    rw [calogeroAccel_apply_one, calogeroAccel_apply_one, h0, h1, h2]
    module
  · change calogeroAccel (q ∘ Equiv.swap (0 : Fin 3) 2) 2 = calogeroAccel q 0
    rw [calogeroAccel_apply_two, calogeroAccel_apply_zero, h0, h1, h2, norm_sub_rev (q 2) (q 0)]
    module

/-- Closed-form collision-free planar three-body periodic brake trajectory
$q(t) = ((r(t), -\cos t),\, (0, 2\cos t),\, (-r(t), -\cos t))$ with
$r(t) = \mathrm{calogeroScale}(t)$. -/
noncomputable def calogeroBrakeOrbit (t : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![calogeroScale t, -Real.cos t],
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 2 * Real.cos t],
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-calogeroScale t, -Real.cos t]]

/-- Definitional equality for `Papers.arxiv_2207_02582.calogeroBrakeOrbit`. -/
lemma calogeroBrakeOrbit_def (t : ℝ) :
    calogeroBrakeOrbit t =
      ![(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![calogeroScale t, -Real.cos t],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 2 * Real.cos t],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-calogeroScale t, -Real.cos t]] := by rfl

@[simp, grind =]
lemma calogeroBrakeOrbit_apply_zero (t : ℝ) :
    calogeroBrakeOrbit t 0 =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![calogeroScale t, -Real.cos t] := by rfl

@[simp, grind =]
lemma calogeroBrakeOrbit_apply_one (t : ℝ) :
    calogeroBrakeOrbit t 1 =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 2 * Real.cos t] := by rfl

@[simp, grind =]
lemma calogeroBrakeOrbit_apply_two (t : ℝ) :
    calogeroBrakeOrbit t 2 =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-calogeroScale t, -Real.cos t] := by rfl

@[simp]
private lemma equiv_symm_ofLp_apply (f : Fin 2 → ℝ) (i : Fin 2) :
    ((WithLp.equiv 2 (Fin 2 → ℝ)).symm f).ofLp i = f i := rfl

@[simp, grind =]
lemma calogeroBrakeOrbit_neg (t : ℝ) :
    calogeroBrakeOrbit (-t) = calogeroBrakeOrbit t := by
  ext a i; fin_cases a <;> fin_cases i <;> simp

/-- **Global collision avoidance**: `Papers.arxiv_2207_02582.calogeroBrakeOrbit` is collision-free
at every instant $t \in \mathbb{R}$, since the horizontal coordinates satisfy $-r(t) < 0 < r(t)$. -/
theorem isCollisionFree_calogeroBrakeOrbit (t : ℝ) :
    IsCollisionFree (calogeroBrakeOrbit t) := by
  rw [isCollisionFree_iff]
  have hr : 0 < calogeroScale t := calogeroScale_pos t
  have h0 : (calogeroBrakeOrbit t 0) 0 = calogeroScale t := rfl
  have h1 : (calogeroBrakeOrbit t 1) 0 = 0 := rfl
  have h2 : (calogeroBrakeOrbit t 2) 0 = -calogeroScale t := rfl
  intro a b hab heq
  have hcoord : (calogeroBrakeOrbit t a) 0 = (calogeroBrakeOrbit t b) 0 :=
    congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  fin_cases a <;> fin_cases b <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hab hcoord
  all_goals first | exact hab rfl | linarith [h0, h1, h2]

/-- `Papers.arxiv_2207_02582.calogeroBrakeOrbit` lies in the equal-mass
`Dynamics.centerOfMassSubspace` at every instant $t \in \mathbb{R}$. -/
theorem calogeroBrakeOrbit_mem_centerOfMassSubspace (t : ℝ) :
    calogeroBrakeOrbit t ∈ centerOfMassSubspace (fun _ ↦ 1) (EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_centerOfMassSubspace_iff, Fin.sum_univ_three]
  ext i
  fin_cases i
  · simp
  · simp; ring

private noncomputable def euclideanPairCLM : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (Fin.cases (ContinuousLinearMap.snd ℝ ℝ ℝ) (fun i ↦ Fin.elim0 i))))

private lemma euclideanPairCLM_apply (p : ℝ × ℝ) :
    euclideanPairCLM p = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2] := by
  ext i; fin_cases i <;> rfl

private lemma contDiff_pair {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun s ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![f s, g s]) := by
  rw [show (fun s ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![f s, g s]) =
      fun s ↦ euclideanPairCLM (f s, g s) from
      funext fun s ↦ (euclideanPairCLM_apply (f s, g s)).symm]
  exact euclideanPairCLM.contDiff.comp (hf.prodMk hg)

private lemma hasDerivAt_pair {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![f s, g s])
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![f', g']) t := by
  refine (euclideanPairCLM.hasFDerivAt.comp_hasDerivAt t (hf.prodMk hg)).congr_of_eventuallyEq
    (.of_forall fun s ↦ (euclideanPairCLM_apply (f s, g s)).symm) |>.congr_deriv ?_
  exact euclideanPairCLM_apply (f', g')

/-- Global $C^\infty$ smoothness of `Papers.arxiv_2207_02582.calogeroBrakeOrbit`. -/
theorem contDiff_calogeroBrakeOrbit : ContDiff ℝ ∞ calogeroBrakeOrbit := by
  rw [contDiff_pi]
  intro a
  fin_cases a
  · exact contDiff_pair contDiff_calogeroScale Real.contDiff_cos.neg
  · exact contDiff_pair contDiff_const (contDiff_const.mul Real.contDiff_cos)
  · exact contDiff_pair contDiff_calogeroScale.neg Real.contDiff_cos.neg

/-- First time derivative of `Papers.arxiv_2207_02582.calogeroBrakeOrbit`. -/
theorem hasDerivAt_calogeroBrakeOrbit (t : ℝ) :
    HasDerivAt calogeroBrakeOrbit
      ![(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![deriv calogeroScale t, Real.sin t],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -2 * Real.sin t],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-deriv calogeroScale t, Real.sin t]] t := by
  rw [hasDerivAt_pi]
  have hr : HasDerivAt calogeroScale (deriv calogeroScale t) t :=
    (hasDerivAt_calogeroScale t).congr_deriv (deriv_calogeroScale t).symm
  have hcos : HasDerivAt (fun s ↦ -Real.cos s) (Real.sin t) t :=
    (Real.hasDerivAt_cos t).neg.congr_deriv (neg_neg _)
  intro a
  fin_cases a
  · exact hasDerivAt_pair hr hcos
  · refine (hasDerivAt_pair (hasDerivAt_const t (0 : ℝ))
      ((Real.hasDerivAt_cos t).const_mul 2)).congr_deriv ?_
    ext i; fin_cases i <;> simp [neg_mul]
  · exact hasDerivAt_pair hr.neg hcos

lemma deriv_calogeroBrakeOrbit (t : ℝ) :
    deriv calogeroBrakeOrbit t =
      ![(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![deriv calogeroScale t, Real.sin t],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -2 * Real.sin t],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-deriv calogeroScale t, Real.sin t]] :=
  (hasDerivAt_calogeroBrakeOrbit t).deriv

/-- Brake initial condition $\dot{q}(0) = 0$ for `Papers.arxiv_2207_02582.calogeroBrakeOrbit`. -/
@[simp, grind =]
theorem deriv_calogeroBrakeOrbit_zero : deriv calogeroBrakeOrbit 0 = 0 := by
  ext a i; fin_cases a <;> fin_cases i <;> simp [deriv_calogeroBrakeOrbit]

/-- $2\pi$-periodicity of `Papers.arxiv_2207_02582.calogeroBrakeOrbit`. -/
theorem periodic_calogeroBrakeOrbit : Function.Periodic calogeroBrakeOrbit (2 * Real.pi) := by
  intro t
  have hr : calogeroScale (t + 2 * Real.pi) = calogeroScale t := by
    rw [show t + 2 * Real.pi = t + Real.pi + Real.pi by ring, calogeroScale_add_pi,
      calogeroScale_add_pi]
  ext a i; fin_cases a <;> fin_cases i <;> simp [hr, Real.cos_add_two_pi]

/-- **Minimal positive period** $2\pi$ of `Papers.arxiv_2207_02582.calogeroBrakeOrbit`: no
$T' \in (0, 2\pi)$ is a period of `calogeroBrakeOrbit`. -/
theorem not_periodic_calogeroBrakeOrbit_of_mem_Ioo {T' : ℝ} (hT' : T' ∈ Set.Ioo 0 (2 * Real.pi)) :
    ¬ Function.Periodic calogeroBrakeOrbit T' := by
  intro hper
  have heval : (calogeroBrakeOrbit T' 1) 1 = (calogeroBrakeOrbit 0 1) 1 := by
    simpa using congr_arg (fun q : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ (q 1) 1) (hper 0)
  simp only [calogeroBrakeOrbit_apply_one, equiv_symm_ofLp_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, Real.cos_zero, mul_one] at heval
  have hcos : Real.cos T' = 1 := by linarith
  have hzero : T' = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos, hT'.1]) hT'.2).mp hcos
  exact hT'.1.ne' hzero

/-- Second time derivative of `Papers.arxiv_2207_02582.calogeroBrakeOrbit` equals
`Papers.arxiv_2207_02582.calogeroAccel` at every instant $t \in \mathbb{R}$. -/
theorem hasDerivAt_deriv_calogeroBrakeOrbit (t : ℝ) :
    HasDerivAt (deriv calogeroBrakeOrbit) (calogeroAccel (calogeroBrakeOrbit t)) t := by
  have hnorm_sq : ‖calogeroBrakeOrbit t 0 - calogeroBrakeOrbit t 2‖ ^ 2 =
      4 * calogeroScale t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, calogeroBrakeOrbit_apply_zero, calogeroBrakeOrbit_apply_two,
      equiv_symm_ofLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hnorm_four : ‖calogeroBrakeOrbit t 0 - calogeroBrakeOrbit t 2‖ ^ 4 =
      16 * calogeroScale t ^ 4 := by
    rw [show ‖calogeroBrakeOrbit t 0 - calogeroBrakeOrbit t 2‖ ^ 4 =
      (‖calogeroBrakeOrbit t 0 - calogeroBrakeOrbit t 2‖ ^ 2) ^ 2 by ring, hnorm_sq]
    ring
  have hr2 := hasDerivAt_deriv_calogeroScale t
  have hr_ne : calogeroScale t ≠ 0 := calogeroScale_ne_zero t
  have hraw : HasDerivAt (deriv calogeroBrakeOrbit)
      ![(WithLp.equiv 2 (Fin 2 → ℝ)).symm
          ![-calogeroScale t + 4 / calogeroScale t ^ 3, Real.cos t],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -2 * Real.cos t],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm
          ![-(-calogeroScale t + 4 / calogeroScale t ^ 3), Real.cos t]] t := by
    rw [hasDerivAt_pi]
    intro a
    fin_cases a
    · exact (hasDerivAt_pair hr2 (Real.hasDerivAt_sin t)).congr_of_eventuallyEq
        (.of_forall fun s ↦ congr_fun (deriv_calogeroBrakeOrbit s) 0)
    · exact (hasDerivAt_pair (hasDerivAt_const t (0 : ℝ))
        ((Real.hasDerivAt_sin t).const_mul (-2))).congr_of_eventuallyEq
        (.of_forall fun s ↦ congr_fun (deriv_calogeroBrakeOrbit s) 1)
    · exact (hasDerivAt_pair hr2.neg (Real.hasDerivAt_sin t)).congr_of_eventuallyEq
        (.of_forall fun s ↦ congr_fun (deriv_calogeroBrakeOrbit s) 2)
  refine hraw.congr_deriv ?_
  ext a i
  fin_cases a
  · rw [Fin.zero_eta, calogeroAccel_apply_zero, hnorm_four]
    fin_cases i
    · dsimp only [Fin.zero_eta, Matrix.cons_val_zero]
      simp only [two_nsmul, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        calogeroBrakeOrbit_apply_zero, calogeroBrakeOrbit_apply_one, calogeroBrakeOrbit_apply_two,
        equiv_symm_ofLp_apply, Matrix.cons_val_zero, smul_eq_mul]
      field_simp [hr_ne]; ring
    · dsimp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [two_nsmul, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        calogeroBrakeOrbit_apply_zero, calogeroBrakeOrbit_apply_one, calogeroBrakeOrbit_apply_two,
        equiv_symm_ofLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
      ring
  · rw [Fin.mk_one, calogeroAccel_apply_one]
    fin_cases i
    · dsimp only [Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_zero]
      simp only [two_nsmul, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        calogeroBrakeOrbit_apply_zero, calogeroBrakeOrbit_apply_one, calogeroBrakeOrbit_apply_two,
        equiv_symm_ofLp_apply, Matrix.cons_val_zero, smul_eq_mul]
      ring
    · dsimp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      simp only [two_nsmul, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        calogeroBrakeOrbit_apply_zero, calogeroBrakeOrbit_apply_one, calogeroBrakeOrbit_apply_two,
        equiv_symm_ofLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
      ring
  · dsimp only [Fin.reduceFinMk]
    rw [calogeroAccel_apply_two, hnorm_four]
    fin_cases i
    · dsimp only [Fin.zero_eta]
      change -(-calogeroScale t + 4 / calogeroScale t ^ 3) =
        (-(1 / 3 : ℝ) • (2 • calogeroBrakeOrbit t 2 - calogeroBrakeOrbit t 0 -
          calogeroBrakeOrbit t 1) - (32 / (16 * calogeroScale t ^ 4)) •
            (calogeroBrakeOrbit t 0 - calogeroBrakeOrbit t 2)) 0
      simp only [two_nsmul, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        calogeroBrakeOrbit_apply_zero, calogeroBrakeOrbit_apply_one, calogeroBrakeOrbit_apply_two,
        equiv_symm_ofLp_apply, Matrix.cons_val_zero, smul_eq_mul]
      field_simp [hr_ne]; ring
    · dsimp only [Fin.mk_one]
      change Real.cos t =
        (-(1 / 3 : ℝ) • (2 • calogeroBrakeOrbit t 2 - calogeroBrakeOrbit t 0 -
          calogeroBrakeOrbit t 1) - (32 / (16 * calogeroScale t ^ 4)) •
            (calogeroBrakeOrbit t 0 - calogeroBrakeOrbit t 2)) 1
      simp only [two_nsmul, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        calogeroBrakeOrbit_apply_zero, calogeroBrakeOrbit_apply_one, calogeroBrakeOrbit_apply_two,
        equiv_symm_ofLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
      ring

/-- Global solution theorem for `Papers.arxiv_2207_02582.calogeroBrakeOrbit`: at every
$t \in \mathbb{R}$, `calogeroBrakeOrbit` is differentiable and satisfies
$\ddot{q}(t) = \mathrm{calogeroAccel}(q(t))$. -/
theorem differentiableAt_and_hasDerivAt_deriv_calogeroBrakeOrbit (t : ℝ) :
    DifferentiableAt ℝ calogeroBrakeOrbit t ∧
      HasDerivAt (deriv calogeroBrakeOrbit) (calogeroAccel (calogeroBrakeOrbit t)) t :=
  ⟨(hasDerivAt_calogeroBrakeOrbit t).differentiableAt, hasDerivAt_deriv_calogeroBrakeOrbit t⟩

/-- At the initial brake instant $t = 0$, `Papers.arxiv_2207_02582.calogeroBrakeOrbit` forms a
nondegenerate (affinely independent) isosceles triangle $((2, -1),\, (0, 2),\, (-2, -1))$ in
$\mathbb{R}^2$. -/
theorem affineIndependent_calogeroBrakeOrbit_zero :
    AffineIndependent ℝ (calogeroBrakeOrbit 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (1 : Fin 3), Fintype.linearIndependent_iff]
  intro g hg i
  have hg0 : (∑ j : {x : Fin 3 // x ≠ 1}, g j • (calogeroBrakeOrbit 0 ↑j -ᵥ
      calogeroBrakeOrbit 0 1)) 0 = 0 := by rw [hg]; rfl
  have hg1 : (∑ j : {x : Fin 3 // x ≠ 1}, g j • (calogeroBrakeOrbit 0 ↑j -ᵥ
      calogeroBrakeOrbit 0 1)) 1 = 0 := by rw [hg]; rfl
  have hsum : ∀ k : Fin 2, (∑ j : {x : Fin 3 // x ≠ 1}, g j • (calogeroBrakeOrbit 0 ↑j -ᵥ
      calogeroBrakeOrbit 0 1)) k =
      g ⟨0, by decide⟩ * (calogeroBrakeOrbit 0 0 - calogeroBrakeOrbit 0 1) k +
        g ⟨2, by decide⟩ * (calogeroBrakeOrbit 0 2 - calogeroBrakeOrbit 0 1) k := by
    intro k
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 1}) = {⟨0, by decide⟩, ⟨2, by decide⟩} :=
      by decide
    rw [huniv, Finset.sum_pair (by decide)]
    rfl
  rw [hsum 0] at hg0
  rw [hsum 1] at hg1
  simp only [PiLp.sub_apply, calogeroBrakeOrbit_apply_zero, calogeroBrakeOrbit_apply_one,
    calogeroBrakeOrbit_apply_two, equiv_symm_ofLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, calogeroScale_zero, Real.cos_zero] at hg0 hg1
  have hc0 : g ⟨0, by decide⟩ = 0 := by linarith
  have hc2 : g ⟨2, by decide⟩ = 0 := by linarith
  rcases i with ⟨i, hi⟩
  fin_cases i
  · exact hc0
  · exact absurd rfl hi
  · exact hc2

/-- Half-period brake symmetry: at $t = \pi$, `Papers.arxiv_2207_02582.calogeroBrakeOrbit` equals
the spatial inversion of `calogeroBrakeOrbit 0` composed with the transposition swapping bodies $0$
and $2$. -/
theorem calogeroBrakeOrbit_pi :
    calogeroBrakeOrbit Real.pi = fun a ↦ -calogeroBrakeOrbit 0 (Equiv.swap (0 : Fin 3) 2 a) := by
  have hr : calogeroScale Real.pi = 2 := by simpa using calogeroScale_add_pi 0
  have hs0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := rfl
  have hs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := rfl
  have hs2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := rfl
  ext a i
  fin_cases a <;> fin_cases i <;> simp [hs0, hs1, hs2, hr, Real.cos_pi, Real.cos_zero]

/-- Quarter-period collinearity: at $t = \pi / 2$, all three bodies lie on the horizontal axis
($y$-coordinate equal to $0$). -/
theorem calogeroBrakeOrbit_pi_div_two_apply_one (a : Fin 3) :
    (calogeroBrakeOrbit (Real.pi / 2) a) 1 = 0 := by
  fin_cases a <;> simp [Real.cos_pi_div_two]

/-- Quarter-period Euler midpoint syzygy: at $t = \pi / 2$, body $1$ lies at the exact midpoint of
bodies $0$ and $2$. -/
theorem calogeroBrakeOrbit_pi_div_two_one_eq_midpoint :
    calogeroBrakeOrbit (Real.pi / 2) 1 =
      (1 / 2 : ℝ) • (calogeroBrakeOrbit (Real.pi / 2) 0 + calogeroBrakeOrbit (Real.pi / 2) 2) := by
  ext i; fin_cases i <;> simp [Real.cos_pi_div_two]

end CalogeroWitness

/-! ### Joint planar three-body collision-free periodic brake symmetry witness -/

section JointPlanarThreeBodyWitness

private lemma xAxisSpan_reflection_apply (v : EuclideanSpace ℝ (Fin 2)) :
    affineSubspaceReflection (ℝ ∙ EuclideanSpace.single 0 (1 : ℝ)) 0 v =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0, -v 1] := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  change affineSubspaceReflection K 0 v = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0, -v 1]
  rw [affineSubspaceReflection_zero]
  have hv : v = v 0 • e₀ + v 1 • e₁ := by
    ext i
    fin_cases i <;> simp [e₀, e₁]
  have he₀ : K.reflection e₀ = e₀ :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self e₀)
  have he₁_orth : e₁ ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀, e₁]
  have he₁ : K.reflection e₁ = -e₁ :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg he₁_orth
  rw [hv, map_add, map_smul, map_smul, he₀, he₁]
  ext i
  fin_cases i <;> simp [e₀, e₁]

private lemma calogero_comp_affineIsometryEquiv
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (x 0 ≠ x 2 → (Φ ∘ x) 0 ≠ (Φ ∘ x) 2) ∧
      calogeroPotential (Φ ∘ x) = calogeroPotential x ∧
      calogeroAccel (Φ ∘ x) = Φ.linearIsometryEquiv ∘ calogeroAccel x := by
  have hΦ : ∀ y : EuclideanSpace ℝ (Fin 2), Φ y = Φ.linearIsometryEquiv y + Φ 0 := fun y ↦ by
    simpa [vadd_eq_add] using Φ.map_vadd 0 y
  have hsub : ∀ a b : Fin 3,
      (Φ ∘ x) a - (Φ ∘ x) b = Φ.linearIsometryEquiv (x a) - Φ.linearIsometryEquiv (x b) :=
    fun a b ↦ by
      rw [Function.comp_apply, Function.comp_apply, hΦ (x a), hΦ (x b), add_sub_add_right_eq_sub]
  have h2sub : ∀ a b c : Fin 3,
      2 • (Φ ∘ x) a - (Φ ∘ x) b - (Φ ∘ x) c =
        2 • Φ.linearIsometryEquiv (x a) - Φ.linearIsometryEquiv (x b) -
          Φ.linearIsometryEquiv (x c) := fun a b c ↦ by
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
      hΦ (x a), hΦ (x b), hΦ (x c), two_nsmul]
    abel
  refine ⟨fun hx h02 ↦ hx (Φ.injective h02), ?_, ?_⟩
  · rw [calogeroPotential_def, hsub 0 1, hsub 1 2, hsub 0 2]
    exact (calogeroPotential_def (Φ.linearIsometryEquiv.toLinearIsometry ∘ x)).symm.trans
      (calogeroPotential_comp_linearIsometry Φ.linearIsometryEquiv.toLinearIsometry x)
  · have hacc := calogeroAccel_comp_linearIsometry Φ.linearIsometryEquiv.toLinearIsometry x
    funext a
    have ha : calogeroAccel (Φ ∘ x) a =
        calogeroAccel (Φ.linearIsometryEquiv.toLinearIsometry ∘ x) a := by
      fin_cases a
      · simp only [Fin.zero_eta, calogeroAccel_apply_zero, h2sub 0 1 2, hsub 0 2]; rfl
      · simp only [Fin.mk_one, calogeroAccel_apply_one, h2sub 1 0 2]; rfl
      · simp only [Fin.reduceFinMk, calogeroAccel_apply_two, h2sub 2 0 1, hsub 0 2]; rfl
    rw [ha, hacc]; rfl

/-- **Joint intended-domain planar three-body collision-free periodic brake witness**: on
$\mathrm{Fin}\, 3 \to \mathbb{R}^2$ equipped with its standard orientation $o$ and horizontal line
$K = \mathbb{R} \cdot (1, 0)$, the smooth potential system
(`Papers.arxiv_2207_02582.calogeroPotential`, `Papers.arxiv_2207_02582.calogeroAccel`) and
trajectory `Papers.arxiv_2207_02582.calogeroBrakeOrbit` with minimal positive period $T = 2\pi$
simultaneously realize:
- full Euclidean-group $\mathrm{E}(2)$ and transposition $\sigma_{02}$ potential invariance and
  gradient-acceleration equivariance on the open domain $\{x \mid x_0 \ne x_2\}$;
- a $C^\infty$ global collision-free centered dropped orbit with affinely independent (general
  position) distinct brake triangles $q(0) \ne q(\pi)$;
- horizontal reflection symmetry $q(t + \pi)_a = \mathrm{refl}_K(q(t)_a)$ with a collinear syzygy on
  $K$ at the quarter period $t = \pi / 2$; and
- central-inversion-plus-transposition symmetry $q(t + \pi)_a = R_\pi(q(t)_{\sigma_{02}(a)})$ with
  distinct labelled shapes $\mathrm{toShapeSpace}\, o\, (q(0)) \ne
  \mathrm{toShapeSpace}\, o\, (q(\pi))$, unlabelled rotational congruence, and a collision-free
  Euler midpoint configuration at the quarter period $t = \pi / 2$. -/
theorem exists_planar_threeBody_collisionFree_periodic_brake_symm_witness :
    let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ℝ ∙ EuclideanSpace.single 0 (1 : ℝ)
    ∃ (V : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → ℝ)
      (F : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2))
      (Ω : Set (Fin 3 → EuclideanSpace ℝ (Fin 2)))
      (q : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2)) (T : ℝ),
      V = calogeroPotential ∧ F = calogeroAccel ∧ q = calogeroBrakeOrbit ∧ T = 2 * Real.pi ∧
        IsOpen Ω ∧
        (∀ x ∈ Ω, ContDiffAt ℝ ∞ F x ∧ HasFDerivAt V (massInnerSL (fun _ ↦ 1) (-F x)) x) ∧
        (∀ (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) x,
          (x ∈ Ω → Φ ∘ x ∈ Ω) ∧ V (Φ ∘ x) = V x ∧
            F (Φ ∘ x) = Φ.linearIsometryEquiv ∘ F x) ∧
        (∀ x, (x ∈ Ω → x ∘ Equiv.swap (0 : Fin 3) 2 ∈ Ω) ∧
          V (x ∘ Equiv.swap (0 : Fin 3) 2) = V x ∧
          F (x ∘ Equiv.swap (0 : Fin 3) 2) = F x ∘ Equiv.swap (0 : Fin 3) 2) ∧
        ContDiff ℝ ∞ q ∧
        (∀ t, q t ∈ Ω ∧ IsCollisionFree (q t) ∧
          q t ∈ centerOfMassSubspace (fun _ ↦ 1) (EuclideanSpace ℝ (Fin 2))) ∧
        IsDroppedOrbit F q ∧
        0 < T ∧ Function.Periodic q T ∧ (∀ T' ∈ Set.Ioo 0 T, ¬ Function.Periodic q T') ∧
        AffineIndependent ℝ (q 0) ∧ AffineIndependent ℝ (q (T / 2)) ∧
        q 0 ≠ q (T / 2) ∧
        (∀ a, q (T / 2) a = affineSubspaceReflection K 0 (q 0 a)) ∧
        (∀ t a, q (t + T / 2) a = affineSubspaceReflection K 0 (q t a)) ∧
        (∀ a, q (T / 4) a ∈ K) ∧
        (∀ a, q (T / 2) a = o.rotation Real.pi (q 0 ((Equiv.swap (0 : Fin 3) 2) a))) ∧
        (∀ t a, q (t + T / 2) a = o.rotation Real.pi (q t ((Equiv.swap (0 : Fin 3) 2) a))) ∧
        toShapeSpace o (q 0) ≠ toShapeSpace o (q (T / 2)) ∧
        UnlabelledRotCongruent o (q 0) (q (T / 2)) ∧
        IsCollisionFree (q (T / 4)) ∧
        IsEulerMidpointFor 0 2 (q (T / 4)) := by
  let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨calogeroPotential, calogeroAccel, {x | x 0 ≠ x 2}, calogeroBrakeOrbit, 2 * Real.pi,
    rfl, rfl, rfl, rfl, isOpen_calogeroNoncollision,
    fun x hx ↦ ⟨contDiffAt_calogeroAccel hx, hasFDerivAt_calogeroPotential hx⟩,
    calogero_comp_affineIsometryEquiv, ?_, contDiff_calogeroBrakeOrbit, ?_, ?_,
    Real.two_pi_pos, periodic_calogeroBrakeOrbit,
    fun T' hT' ↦ not_periodic_calogeroBrakeOrbit_of_mem_Ioo hT',
    affineIndependent_calogeroBrakeOrbit_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Swap 0 2 equivariance
    intro x
    exact ⟨fun hx h20 ↦ hx h20.symm, calogeroPotential_comp_swap x, calogeroAccel_comp_swap x⟩
  · -- Orbit in Ω, collision-free, centered
    intro t
    have hcf := isCollisionFree_calogeroBrakeOrbit t
    exact ⟨(isCollisionFree_iff.mp hcf) 0 2 (by decide), hcf,
      calogeroBrakeOrbit_mem_centerOfMassSubspace t⟩
  · -- IsDroppedOrbit calogeroAccel calogeroBrakeOrbit
    exact isDroppedOrbit_iff.mpr
      ⟨isSecondOrderSolOn_iff.mpr fun t _ ↦
        differentiableAt_and_hasDerivAt_deriv_calogeroBrakeOrbit t,
        isBrakeAt_iff.mpr deriv_calogeroBrakeOrbit_zero⟩
  · -- AffineIndependent ℝ (calogeroBrakeOrbit ((2 * Real.pi) / 2))
    rw [show (2 * Real.pi) / 2 = Real.pi by ring, calogeroBrakeOrbit_pi]
    have hneg_inj : Function.Injective
        ((-LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toAffineMap) :=
      neg_injective
    exact (affineIndependent_calogeroBrakeOrbit_zero.comp_embedding
      (Equiv.swap (0 : Fin 3) 2).toEmbedding).map' _ hneg_inj
  · -- calogeroBrakeOrbit 0 ≠ calogeroBrakeOrbit ((2 * Real.pi) / 2)
    rw [show (2 * Real.pi) / 2 = Real.pi by ring]
    intro heq
    have h11 : (calogeroBrakeOrbit 0 1) 1 = (calogeroBrakeOrbit Real.pi 1) 1 :=
      congr_arg (fun f : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ (f 1) 1) heq
    simp only [calogeroBrakeOrbit_apply_one, Real.cos_zero, Real.cos_pi] at h11
    change (2 * (1 : ℝ)) = 2 * (-1 : ℝ) at h11
    norm_num at h11
  · -- Endpoint x-axis reflection at t = π
    intro a
    rw [show (2 * Real.pi) / 2 = Real.pi by ring, xAxisSpan_reflection_apply]
    have hr : calogeroScale Real.pi = 2 := by simpa using calogeroScale_add_pi 0
    ext i
    fin_cases a <;> fin_cases i <;> simp [hr, Real.cos_pi, Real.cos_zero]
  · -- Spatio-temporal x-axis reflection for all t
    intro t a
    rw [show (2 * Real.pi) / 2 = Real.pi by ring, xAxisSpan_reflection_apply]
    have hr := calogeroScale_add_pi t
    ext i
    fin_cases a <;> fin_cases i <;> simp [hr, Real.cos_add_pi]
  · -- Quarter-period collinearity on K
    intro a
    rw [show (2 * Real.pi) / 4 = Real.pi / 2 by ring]
    have hy := calogeroBrakeOrbit_pi_div_two_apply_one a
    have heq : calogeroBrakeOrbit (Real.pi / 2) a =
        (calogeroBrakeOrbit (Real.pi / 2) a 0) • EuclideanSpace.single 0 (1 : ℝ) := by
      ext i
      fin_cases i
      · simp
      · simpa using hy
    rw [heq]
    exact Submodule.smul_mem K _ (Submodule.mem_span_singleton_self _)
  · -- Endpoint central-inversion ∘ swap 0 2
    intro a
    rw [show (2 * Real.pi) / 2 = Real.pi by ring, calogeroBrakeOrbit_pi, o.rotation_pi_apply]
  · -- Spatio-temporal central-inversion ∘ swap 0 2 for all t
    intro t a
    rw [show (2 * Real.pi) / 2 = Real.pi by ring, o.rotation_pi_apply]
    have hr := calogeroScale_add_pi t
    have hs0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := rfl
    have hs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := rfl
    have hs2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := rfl
    ext i
    fin_cases a <;> fin_cases i <;> simp [hs0, hs1, hs2, hr, Real.cos_add_pi]
  · -- Distinct labelled shapes in ShapeSpace o 3
    rw [show (2 * Real.pi) / 2 = Real.pi by ring, calogeroBrakeOrbit_pi, ne_eq,
      toShapeSpace_eq_iff, orientedCongruent_neg_comp_swap_iff (by decide : (0 : Fin 3) ≠ 2)
        (isCollisionFree_calogeroBrakeOrbit 0)]
    intro heuler
    have hmid := (isEulerMidpointFor_iff.mp heuler) 1 (by decide) (by decide)
    have h11 : (calogeroBrakeOrbit 0 1) 1 =
        ((1 / 2 : ℝ) • (calogeroBrakeOrbit 0 0 + calogeroBrakeOrbit 0 2)) 1 :=
      congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hmid
    simp only [calogeroBrakeOrbit_apply_zero, calogeroBrakeOrbit_apply_one,
      calogeroBrakeOrbit_apply_two, PiLp.smul_apply, PiLp.add_apply, Real.cos_zero,
      smul_eq_mul] at h11
    change (2 * (1 : ℝ)) = (1 / 2) * (-1 + -1) at h11
    norm_num at h11
  · -- Unlabelled rotational congruence
    rw [show (2 * Real.pi) / 2 = Real.pi by ring, calogeroBrakeOrbit_pi]
    exact unlabelledRotCongruent_neg_comp_swap o 0 2 (calogeroBrakeOrbit 0)
  · -- Quarter-period collision avoidance
    exact isCollisionFree_calogeroBrakeOrbit ((2 * Real.pi) / 4)
  · -- Quarter-period Euler midpoint syzygy
    rw [show (2 * Real.pi) / 4 = Real.pi / 2 by ring, isEulerMidpointFor_iff]
    intro k hk0 hk2
    fin_cases k
    · exact absurd rfl hk0
    · exact calogeroBrakeOrbit_pi_div_two_one_eq_midpoint
    · exact absurd rfl hk2

end JointPlanarThreeBodyWitness

end Papers.arxiv_2207_02582
