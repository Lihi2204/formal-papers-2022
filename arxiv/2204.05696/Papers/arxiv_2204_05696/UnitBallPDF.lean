module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Yuan Xu, "Positive definite
   functions on a regular domain", arXiv:2204.05696v3, https://arxiv.org/abs/2204.05696, DOI:
   https://doi.org/10.1093/imanum/drae074. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05696.SphereBridges

/-!
# Unit Ball Geometry and Positive Definite Functions on $\mathbb{B}^d$

Formalizes the first part of Section 4.1 (unit-ball geodesic distance, hemisphere bijections,
opposite-hemisphere non-isometry, and positive-definite and strictly positive-definite
characterizations together with their errata counterexamples) of Buhmann and Xu, *Positive
definite functions on a regular domain* (`arXiv:2204.05696v3`,
`main.tex`, lines 633--668 and 739--743), under standard Lean
axioms.

Chebyshev weight, Lebesgue density correspondence, orthogonal polynomials
$\mathcal{V}_n(\mathbb{B}^d)$, and the reproducing kernel addition formula are proved in
`Papers.«arxiv-2204.05696».UnitBall`.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2204.05696»`:

* `unitBallCosDist`, `unitBallDist`, `sphereToBall`, `unitBallEquivUpperHemisphere`,
  `openUnitBallEquivOpenUpperHemisphere`, `lowerHemisphere`, `unitBallEquivLowerHemisphere`,
  `inner_upperHemisphere_lowerHemisphere_ne_unitBallCosDist_iff`,
  `exists_distinct_oppositeHemisphere_ne_unitBallCosDist`.
* `isPosDefOnDomain_unitBall_of_gegenbauerCoeff_nonneg`,
  `isPosDefOnDistDomain_unitBall_of_gegenbauerCoeff_nonneg`,
  `isPosDefOnDomain_unitBall_of_hasSum`,
  `isPosDefOnDomain_unitBall_iff_of_even`,
  `isPosDefOnDomain_unitBall_hemisphereCounterexampleFn`,
  `not_isStrictlyPosDefOnDomain_cosh_unitBall`,
  `isStrictlyPosDefOnDomain_openUnitBall_iff`,
  `isStrictlyPosDefOnDistDomain_openUnitBall_iff`,
  `isStrictlyPosDefOnDomain_unitBall_iff`,
  `isStrictlyPosDefOnDistDomain_unitBall_iff`.

## Source correspondence

* `main.tex` (`arXiv:2204.05696v3`), Section 4.1
  (`\label{eq:mapB-S+}`, `\label{thm:PDF-Ball}`, lines 633--668 and 739--743).

## Formalization notes

* **Theorem `\label{thm:PDF-Ball}` (`arXiv:2204.05696v3`, `main.tex`, lines 662--668)**: inherits
  both Section 3 issues on $\mathbb{S}^d_{d+1,+}$; unguarded PDF necessity fails on $\mathbb{B}^2$
  (`isPosDefOnDomain_unitBall_hemisphereCounterexampleFn`) and closed-ball strict positive
  definiteness fails for `Real.cosh` (`not_isStrictlyPosDefOnDomain_cosh_unitBall`). Repaired by
  `isPosDefOnDomain_unitBall_iff_of_even`, `isStrictlyPosDefOnDomain_openUnitBall_iff`, and
  `isStrictlyPosDefOnDomain_unitBall_iff`. Also in line 741, mixed-hemisphere lifting preserves
  distance iff at least one point lies on $\partial\mathbb{B}^d$
  (`inner_upperHemisphere_lowerHemisphere_ne_unitBallCosDist_iff`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix MvPolynomial Nat Polynomial RealInnerProductSpace Topology

namespace Papers.arxiv_2204_05696

open InnerProductSpace Matrix MeasureTheory

section UnitBallGeometry

private lemma one_sub_norm_sq_nonneg {d : ℕ} (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 ≤ 1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
  nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin d))]

/-- Cosine-distance kernel on the closed unit ball $\mathbb{B}^d$. -/
def unitBallCosDist (d : ℕ) (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ +
    Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) *
      Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2)

theorem unitBallCosDist_def (d : ℕ) (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    unitBallCosDist d x y =
      ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ +
        Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) *
          Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by rfl

@[simp, grind =]
theorem unitBallCosDist_apply (d : ℕ) (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    unitBallCosDist d x y =
      ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ +
        Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) *
          Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by rfl

/-- Geodesic distance $\mathsf{d}_{\mathbb{B}}(x, y) = \arccos(\mathrm{unitBallCosDist}\,d\,x\,y)$
on $\mathbb{B}^d$. -/
def unitBallDist (d : ℕ) (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  Real.arccos (unitBallCosDist d x y)

theorem unitBallDist_def (d : ℕ) (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    unitBallDist d x y = Real.arccos (unitBallCosDist d x y) := by rfl

@[simp, grind =]
theorem unitBallDist_apply (d : ℕ) (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    unitBallDist d x y = Real.arccos (unitBallCosDist d x y) := by rfl

theorem unitBallCosDist_symm (d : ℕ) (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    unitBallCosDist d x y = unitBallCosDist d y x := by
  rw [unitBallCosDist_def, unitBallCosDist_def, real_inner_comm, mul_comm]

/-- Every point of the closed unit ball has cosine-distance `1` to itself. -/
theorem unitBallCosDist_self (d : ℕ) (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    unitBallCosDist d x x = 1 := by
  rw [unitBallCosDist_def, real_inner_self_eq_norm_sq,
    Real.mul_self_sqrt (one_sub_norm_sq_nonneg x)]
  ring

/-- Orthogonal projection $\mathbb{S}^d \to \mathbb{B}^d$ dropping the last coordinate. -/
def sphereToBall (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨WithLp.toLp 2 (fun i : Fin d ↦ (ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc i)), by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    have hnorm := mem_sphere_zero_iff_norm.mp ξ.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_castSucc] at hnorm
    exact Real.sqrt_le_one.mpr
      (by linarith [sq_nonneg ‖(ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)‖])⟩

theorem sphereToBall_def (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (sphereToBall d ξ : EuclideanSpace ℝ (Fin d)) =
      WithLp.toLp 2 (fun i : Fin d ↦ (ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc i)) := by
  rfl

@[simp, grind =]
theorem coe_sphereToBall_apply (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (i : Fin d) :
    (sphereToBall d ξ : EuclideanSpace ℝ (Fin d)) i =
      (ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc i) := by rfl

theorem continuous_sphereToBall (d : ℕ) : Continuous (sphereToBall d) :=
  Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.castSucc i)).comp
        continuous_subtype_val)) _

/-- Squared Euclidean norm identity for `sphereToBall d ξ`. -/
theorem norm_sphereToBall_sq (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ‖(sphereToBall d ξ : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
      1 - ((ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)) ^ 2 := by
  have h1 := EuclideanSpace.norm_sq_eq (sphereToBall d ξ : EuclideanSpace ℝ (Fin d))
  have h2 := EuclideanSpace.norm_sq_eq (ξ : EuclideanSpace ℝ (Fin (d + 1)))
  rw [mem_sphere_zero_iff_norm.mp ξ.2, one_pow, Fin.sum_univ_castSucc] at h2
  simp only [coe_sphereToBall_apply, Real.norm_eq_abs, sq_abs] at h1 h2
  linarith

/-- Hemisphere lift $\mathbb{B}^d \to \mathbb{S}^d$ appending last coordinate
`s * √(1 - ‖x‖^2)` for `s^2 = 1`. -/
def ballLiftSphere (d : ℕ) (s : ℝ) (hs : s ^ 2 = 1)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  ⟨WithLp.toLp 2 (Fin.snoc (fun i : Fin d ↦ (x : EuclideanSpace ℝ (Fin d)) i)
      (s * Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2))), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_castSucc]
    have hx := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin d))
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs] at hx ⊢
    rw [mul_pow, hs, one_mul, Real.sq_sqrt (one_sub_norm_sq_nonneg x), ← hx]
    ring⟩

@[simp]
private lemma coe_ballLiftSphere_castSucc (d : ℕ) (s : ℝ) (hs : s ^ 2 = 1)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (i : Fin d) :
    (ballLiftSphere d s hs x : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc i) =
      (x : EuclideanSpace ℝ (Fin d)) i :=
  Fin.snoc_castSucc (α := fun _ : Fin (d + 1) ↦ ℝ)
    (s * Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2))
    (fun j : Fin d ↦ (x : EuclideanSpace ℝ (Fin d)) j) i

@[simp]
private lemma coe_ballLiftSphere_last (d : ℕ) (s : ℝ) (hs : s ^ 2 = 1)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (ballLiftSphere d s hs x : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) =
      s * Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) :=
  Fin.snoc_last (α := fun _ : Fin (d + 1) ↦ ℝ)
    (s * Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2))
    (fun j : Fin d ↦ (x : EuclideanSpace ℝ (Fin d)) j)

private lemma inner_ballLiftSphere (d : ℕ) {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ⟪(ballLiftSphere d s₁ hs₁ x : EuclideanSpace ℝ (Fin (d + 1))),
        (ballLiftSphere d s₂ hs₂ y : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ +
        (s₁ * s₂) * (Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) *
          Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2)) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [coe_ballLiftSphere_castSucc, coe_ballLiftSphere_last, RCLike.inner_apply,
    conj_trivial]
  ring

private lemma eq_fin_last_of_add_one_le {d : ℕ} {i : Fin (d + 1)} (hi : d + 1 ≤ i.1 + 1) :
    i = Fin.last d := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)

/-- Distance-preserving bijection $\mathbb{B}^d \simeq \mathbb{S}^d_{d+1,+}$. -/
def unitBallEquivUpperHemisphere (d : ℕ) :
    closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ sphereQuadrant d (d + 1) where
  toFun x := ⟨ballLiftSphere d 1 (by norm_num) x, fun i hi ↦ by
    rw [eq_fin_last_of_add_one_le hi, coe_ballLiftSphere_last]
    positivity⟩
  invFun ξ := sphereToBall d ξ.1
  left_inv x := by ext i; exact coe_ballLiftSphere_castSucc d 1 (by norm_num) x i
  right_inv ξ := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [coe_ballLiftSphere_last, one_mul, norm_sphereToBall_sq, sub_sub_cancel,
        Real.sqrt_sq_eq_abs, abs_of_nonneg (ξ.2 (Fin.last d) (by simp))]
    · rw [coe_ballLiftSphere_castSucc, coe_sphereToBall_apply]

@[simp]
theorem coe_unitBallEquivUpperHemisphere_apply_castSucc (d : ℕ)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (i : Fin d) :
    (((unitBallEquivUpperHemisphere d x).1 : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc i)) =
      (x : EuclideanSpace ℝ (Fin d)) i :=
  coe_ballLiftSphere_castSucc d 1 (by norm_num) x i

@[simp]
theorem coe_unitBallEquivUpperHemisphere_apply_last (d : ℕ)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (((unitBallEquivUpperHemisphere d x).1 : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)) =
      Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
  change (ballLiftSphere d 1 (by norm_num) x : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) = _
  simpa only [one_mul] using coe_ballLiftSphere_last d 1 (by norm_num) x

@[simp]
theorem unitBallEquivUpperHemisphere_symm_apply (d : ℕ) (ξ : sphereQuadrant d (d + 1)) :
    (unitBallEquivUpperHemisphere d).symm ξ = sphereToBall d ξ.1 := by rfl

theorem inner_unitBallEquivUpperHemisphere (d : ℕ)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ⟪((unitBallEquivUpperHemisphere d x).1 : EuclideanSpace ℝ (Fin (d + 1))),
        ((unitBallEquivUpperHemisphere d y).1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      unitBallCosDist d x y := by
  change ⟪(ballLiftSphere d 1 (by norm_num) x : EuclideanSpace ℝ (Fin (d + 1))),
    (ballLiftSphere d 1 (by norm_num) y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = _
  rw [inner_ballLiftSphere, unitBallCosDist_def]; ring

theorem unitBallCosDist_mem_Icc (d : ℕ) (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    unitBallCosDist d x y ∈ Icc (-1 : ℝ) 1 := by
  rw [← inner_unitBallEquivUpperHemisphere]
  have h := abs_real_inner_le_norm
    ((unitBallEquivUpperHemisphere d x).1 : EuclideanSpace ℝ (Fin (d + 1)))
    ((unitBallEquivUpperHemisphere d y).1 : EuclideanSpace ℝ (Fin (d + 1)))
  rw [mem_sphere_zero_iff_norm.mp (unitBallEquivUpperHemisphere d x).1.2,
    mem_sphere_zero_iff_norm.mp (unitBallEquivUpperHemisphere d y).1.2, mul_one] at h
  exact abs_le.mp h

/-- Cosine of `unitBallDist d x y` recovers `unitBallCosDist d x y`. -/
theorem cos_unitBallDist (d : ℕ) (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Real.cos (unitBallDist d x y) = unitBallCosDist d x y := by
  have h := unitBallCosDist_mem_Icc d x y
  rw [unitBallDist_def, Real.cos_arccos h.1 h.2]

theorem distCosMatrix_unitBallDist_eq (d : ℕ) (f : ℝ → ℝ) {N : ℕ}
    (x : Fin N → closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    distCosMatrix (unitBallDist d) f x = cosDistMatrix (unitBallCosDist d) f x :=
  distCosMatrix_eq_cosDistMatrix_of_eq_arccos (unitBallCosDist_mem_Icc d)
    (fun _ _ ↦ rfl) f x

theorem arccos_inner_unitBallEquivUpperHemisphere (d : ℕ)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Real.arccos ⟪((unitBallEquivUpperHemisphere d x).1 : EuclideanSpace ℝ (Fin (d + 1))) ,
        ((unitBallEquivUpperHemisphere d y).1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      unitBallDist d x y := by
  rw [inner_unitBallEquivUpperHemisphere, unitBallDist_def]

/-- Distance-preserving bijection $\mathring{\mathbb{B}}^d \simeq \mathring{\mathbb{S}}^d_{d+1,+}$.
-/
def openUnitBallEquivOpenUpperHemisphere (d : ℕ) :
    ball (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ openSphereQuadrant d (d + 1) where
  toFun x := ⟨(unitBallEquivUpperHemisphere d ⟨x.1, ball_subset_closedBall x.2⟩).1, fun i hi ↦ by
    rw [eq_fin_last_of_add_one_le hi, coe_unitBallEquivUpperHemisphere_apply_last]
    have hx : ‖(x : EuclideanSpace ℝ (Fin d))‖ < 1 := mem_ball_zero_iff.mp x.2
    exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin d))])⟩
  invFun ξ := ⟨(sphereToBall d ξ.1).1, by
    rw [mem_ball_zero_iff]
    have hpos : 0 < (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) :=
      ξ.2 (Fin.last d) (by simp)
    have hsq := norm_sphereToBall_sq d ξ.1
    nlinarith [norm_nonneg (sphereToBall d ξ.1 : EuclideanSpace ℝ (Fin d)), sq_pos_of_pos hpos]⟩
  left_inv x := Subtype.ext (by
    ext i
    change (sphereToBall d (unitBallEquivUpperHemisphere d
      ⟨x.1, ball_subset_closedBall x.2⟩).1 : EuclideanSpace ℝ (Fin d)) i = _
    rw [coe_sphereToBall_apply, coe_unitBallEquivUpperHemisphere_apply_castSucc])
  right_inv ξ := Subtype.ext (Subtype.ext (by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change (((unitBallEquivUpperHemisphere d (sphereToBall d ξ.1)).1 :
        EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)) = _
      rw [coe_unitBallEquivUpperHemisphere_apply_last, norm_sphereToBall_sq, sub_sub_cancel,
        Real.sqrt_sq_eq_abs, abs_of_pos (ξ.2 (Fin.last d) (by simp))]
    · change (((unitBallEquivUpperHemisphere d (sphereToBall d ξ.1)).1 :
        EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc j)) = _
      rw [coe_unitBallEquivUpperHemisphere_apply_castSucc, coe_sphereToBall_apply]))

@[simp]
theorem coe_openUnitBallEquivOpenUpperHemisphere_apply (d : ℕ)
    (x : ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (openUnitBallEquivOpenUpperHemisphere d x).1 =
      (unitBallEquivUpperHemisphere d ⟨x.1, ball_subset_closedBall x.2⟩).1 := by rfl

@[simp]
theorem coe_openUnitBallEquivOpenUpperHemisphere_symm_apply (d : ℕ)
    (ξ : openSphereQuadrant d (d + 1)) :
    ((openUnitBallEquivOpenUpperHemisphere d).symm ξ : EuclideanSpace ℝ (Fin d)) =
      (sphereToBall d ξ.1 : EuclideanSpace ℝ (Fin d)) := by rfl

theorem inner_openUnitBallEquivOpenUpperHemisphere (d : ℕ)
    (x y : ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ⟪((openUnitBallEquivOpenUpperHemisphere d x).1 : EuclideanSpace ℝ (Fin (d + 1))),
        ((openUnitBallEquivOpenUpperHemisphere d y).1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      unitBallCosDist d ⟨x.1, ball_subset_closedBall x.2⟩ ⟨y.1, ball_subset_closedBall y.2⟩ :=
  inner_unitBallEquivUpperHemisphere d _ _

/-- The closed lower hemisphere $\mathbb{S}^d_{d+1,-}$. -/
def lowerHemisphere (d : ℕ) : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  {ξ | (ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) ≤ 0}

theorem lowerHemisphere_def (d : ℕ) :
    lowerHemisphere d =
      {ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
        (ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) ≤ 0} := by rfl

@[simp, grind =]
theorem mem_lowerHemisphere {d : ℕ} {ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1} :
    ξ ∈ lowerHemisphere d ↔ (ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) ≤ 0 := by rfl

/-- Distance-preserving bijection $\mathbb{B}^d \simeq \mathbb{S}^d_{d+1,-}$. -/
def unitBallEquivLowerHemisphere (d : ℕ) :
    closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ lowerHemisphere d where
  toFun x := ⟨ballLiftSphere d (-1) (by norm_num) x, by
    rw [mem_lowerHemisphere, coe_ballLiftSphere_last]
    linarith [Real.sqrt_nonneg (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2)]⟩
  invFun ξ := sphereToBall d ξ.1
  left_inv x := by ext i; exact coe_ballLiftSphere_castSucc d (-1) (by norm_num) x i
  right_inv ξ := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [coe_ballLiftSphere_last, norm_sphereToBall_sq, sub_sub_cancel, Real.sqrt_sq_eq_abs,
        abs_of_nonpos ξ.2]; ring
    · rw [coe_ballLiftSphere_castSucc, coe_sphereToBall_apply]

@[simp]
theorem coe_unitBallEquivLowerHemisphere_apply_castSucc (d : ℕ)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (i : Fin d) :
    (((unitBallEquivLowerHemisphere d x).1 : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc i)) =
      (x : EuclideanSpace ℝ (Fin d)) i :=
  coe_ballLiftSphere_castSucc d (-1) (by norm_num) x i

@[simp]
theorem coe_unitBallEquivLowerHemisphere_apply_last (d : ℕ)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (((unitBallEquivLowerHemisphere d x).1 : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)) =
      -Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
  change (ballLiftSphere d (-1) (by norm_num) x : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) = _
  simpa only [neg_one_mul] using coe_ballLiftSphere_last d (-1) (by norm_num) x

@[simp]
theorem unitBallEquivLowerHemisphere_symm_apply (d : ℕ) (ξ : lowerHemisphere d) :
    (unitBallEquivLowerHemisphere d).symm ξ = sphereToBall d ξ.1 := by rfl

theorem inner_unitBallEquivLowerHemisphere (d : ℕ)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ⟪((unitBallEquivLowerHemisphere d x).1 : EuclideanSpace ℝ (Fin (d + 1))),
        ((unitBallEquivLowerHemisphere d y).1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      unitBallCosDist d x y := by
  change ⟪(ballLiftSphere d (-1) (by norm_num) x : EuclideanSpace ℝ (Fin (d + 1))),
    (ballLiftSphere d (-1) (by norm_num) y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = _
  rw [inner_ballLiftSphere, unitBallCosDist_def]; ring

/-- **Opposite-hemisphere non-isometry**. -/
theorem inner_upperHemisphere_lowerHemisphere_ne_unitBallCosDist_iff (d : ℕ)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ⟪((unitBallEquivUpperHemisphere d x).1 : EuclideanSpace ℝ (Fin (d + 1))),
        ((unitBallEquivLowerHemisphere d y).1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ -
        Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) *
          Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2) ∧
    (⟪((unitBallEquivUpperHemisphere d x).1 : EuclideanSpace ℝ (Fin (d + 1))),
          ((unitBallEquivLowerHemisphere d y).1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ≠
        unitBallCosDist d x y ↔
      ‖(x : EuclideanSpace ℝ (Fin d))‖ < 1 ∧ ‖(y : EuclideanSpace ℝ (Fin d))‖ < 1) := by
  have hinner :
      ⟪((unitBallEquivUpperHemisphere d x).1 : EuclideanSpace ℝ (Fin (d + 1))),
          ((unitBallEquivLowerHemisphere d y).1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
        ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ -
          Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) *
            Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
    change ⟪(ballLiftSphere d 1 (by norm_num) x : EuclideanSpace ℝ (Fin (d + 1))),
      (ballLiftSphere d (-1) (by norm_num) y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = _
    rw [inner_ballLiftSphere]; ring
  refine ⟨hinner, ?_⟩
  rw [hinner, unitBallCosDist_def]
  have hx_le : ‖(x : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
  have hy_le : ‖(y : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
  constructor
  · intro hne
    have hprod_ne : Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) *
        Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2) ≠ 0 := fun h0 ↦ hne (by linarith)
    refine ⟨lt_of_le_of_ne hx_le fun hx1 ↦ hprod_ne ?_,
      lt_of_le_of_ne hy_le fun hy1 ↦ hprod_ne ?_⟩
    · rw [hx1, one_pow, sub_self, Real.sqrt_zero, zero_mul]
    · rw [hy1, one_pow, sub_self, Real.sqrt_zero, mul_zero]
  · rintro ⟨hx_lt, hy_lt⟩ heq
    have hpos1 : 0 < Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin d))])
    have hpos2 : 0 < Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (y : EuclideanSpace ℝ (Fin d))])
    linarith [mul_pos hpos1 hpos2]

/-- Concrete distinct-point witness showing opposite-hemisphere lifts fail to preserve
`unitBallCosDist`. -/
theorem exists_distinct_oppositeHemisphere_ne_unitBallCosDist {d : ℕ} (hd : 1 ≤ d) :
    ∃ x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, x ≠ y ∧ (x : EuclideanSpace ℝ (Fin d)) =
      -(y : EuclideanSpace ℝ (Fin d)) ∧
      ⟪((unitBallEquivUpperHemisphere d x).1 : EuclideanSpace ℝ (Fin (d + 1))),
          ((unitBallEquivLowerHemisphere d y).1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ≠
        unitBallCosDist d x y := by
  let i₀ : Fin d := ⟨0, hd⟩
  let v : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • EuclideanSpace.single i₀ (1 : ℝ)
  have hv_norm : ‖v‖ = 1 / 2 := by rw [norm_smul, PiLp.norm_single]; norm_num
  let x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨v, mem_closedBall_zero_iff.mpr (by linarith)⟩
  let y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨-v, mem_closedBall_zero_iff.mpr (by rw [norm_neg]; linarith)⟩
  have hxy : x ≠ y := fun h ↦ by
    have h0 := congrArg (fun z : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (z : EuclideanSpace ℝ (Fin d)) i₀) h
    simp only [x, y, v, PiLp.neg_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
      smul_eq_mul, mul_one] at h0
    linarith
  refine ⟨x, y, hxy, by simp [x, y],
    (inner_upperHemisphere_lowerHemisphere_ne_unitBallCosDist_iff d x y).2.mpr ?_⟩
  exact ⟨by change ‖v‖ < 1; linarith, by change ‖-v‖ < 1; rw [norm_neg]; linarith⟩

end UnitBallGeometry

/-! ### Section 4.1(b): Positive Definite Functions on $\mathbb{B}^d$ -/

section UnitBallPDF

theorem isPosDefOnDomain_unitBall_iff_upperHemisphere (d : ℕ) (f : ℝ → ℝ) :
    IsPosDefOnDomain (unitBallCosDist d) f ↔
      IsPosDefOnDomain
        (fun ξ η : sphereQuadrant d (d + 1) ↦
          ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) f :=
  isPosDefOnDomain_congr_equiv (unitBallEquivUpperHemisphere d)
    (inner_unitBallEquivUpperHemisphere d) f

theorem isStrictlyPosDefOnDomain_unitBall_iff_upperHemisphere (d : ℕ) (f : ℝ → ℝ) :
    IsStrictlyPosDefOnDomain (unitBallCosDist d) f ↔
      IsStrictlyPosDefOnDomain
        (fun ξ η : sphereQuadrant d (d + 1) ↦
          ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) f :=
  isStrictlyPosDefOnDomain_congr_equiv (unitBallEquivUpperHemisphere d)
    (inner_unitBallEquivUpperHemisphere d) f

theorem isStrictlyPosDefOnDomain_openUnitBall_iff_openUpperHemisphere (d : ℕ) (f : ℝ → ℝ) :
    IsStrictlyPosDefOnDomain
        (fun x y : ball (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          unitBallCosDist d ⟨x.1, ball_subset_closedBall x.2⟩
            ⟨y.1, ball_subset_closedBall y.2⟩) f ↔
      IsStrictlyPosDefOnDomain
        (fun ξ η : openSphereQuadrant d (d + 1) ↦
          ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) f :=
  isStrictlyPosDefOnDomain_congr_equiv (openUnitBallEquivOpenUpperHemisphere d)
    (inner_openUnitBallEquivOpenUpperHemisphere d) f

/-- **Sufficiency for $\Phi(\mathbb{B}^d)$ (`2 ≤ d`)**. -/
theorem isPosDefOnDomain_unitBall_of_gegenbauerCoeff_nonneg {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsPosDefOnDomain (unitBallCosDist d) f :=
  (isPosDefOnDomain_unitBall_iff_upperHemisphere d f).mpr
    (isPosDefOnDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg hd (d + 1) hf hnn)

/-- **Geodesic-distance sufficiency for $\Phi(\mathbb{B}^d)$ (`2 ≤ d`)**. -/
theorem isPosDefOnDistDomain_unitBall_of_gegenbauerCoeff_nonneg {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsPosDefOnDistDomain (unitBallDist d) f := by
  rw [isPosDefOnDistDomain_iff_of_eq_arccos (unitBallCosDist_mem_Icc d)
    (fun _ _ ↦ unitBallDist_def _ _ _)]
  exact isPosDefOnDomain_unitBall_of_gegenbauerCoeff_nonneg hd hf hnn

/-- **Series-expansion sufficiency on $\mathbb{B}^d$ (`2 ≤ d`)**. -/
theorem isPosDefOnDomain_unitBall_of_hasSum {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ} {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 0 ≤ a n)
    (hsum : Summable (fun n : ℕ ↦ a n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval 1))
    (hhas : ∀ t ∈ Icc (-1 : ℝ) 1,
      HasSum (fun n : ℕ ↦ a n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval t)
        (f t)) :
    IsPosDefOnDomain (unitBallCosDist d) f ∧
      IsPosDefOnDistDomain (unitBallDist d) f := by
  obtain ⟨hf, hnn⟩ := (isPosDefOnDomain_sphere_iff hd f).mp
    ((isPosDefOnDomain_sphere_iff_exists_hasSum hd f).mpr ⟨a, ha, hsum, hhas⟩)
  exact ⟨isPosDefOnDomain_unitBall_of_gegenbauerCoeff_nonneg hd hf hnn,
    isPosDefOnDistDomain_unitBall_of_gegenbauerCoeff_nonneg hd hf hnn⟩

/-- **Repaired characterization of even profiles in $\Phi(\mathbb{B}^d)$ (`2 ≤ d`)**. -/
theorem isPosDefOnDomain_unitBall_iff_of_even {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (heven : ∀ t ∈ Icc (-1 : ℝ) 1, f (-t) = f t) :
    IsPosDefOnDomain (unitBallCosDist d) f ↔
      ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n := by
  rw [isPosDefOnDomain_unitBall_iff_upperHemisphere,
    isPosDefOnDomain_upperHemisphere_iff_of_even hd hf heven]

/-- **Counterexample to unguarded PDF necessity on $\mathbb{B}^2$**. -/
theorem isPosDefOnDomain_unitBall_hemisphereCounterexampleFn :
    IsPosDefOnDomain (unitBallCosDist 2) hemisphereCounterexampleFn ∧
      Polynomial.gegenbauerCoeff (1 / 2) hemisphereCounterexampleFn 0 = -1 / 100 :=
  ⟨(isPosDefOnDomain_unitBall_iff_upperHemisphere 2 hemisphereCounterexampleFn).mpr
      isPosDefOnDomain_upperHemisphere_hemisphereCounterexampleFn,
    gegenbauerCoeff_hemisphereCounterexampleFn_zero⟩

/-- **Counterexample to closed-ball strict positive definiteness** (`2 ≤ d`). -/
theorem not_isStrictlyPosDefOnDomain_cosh_unitBall {d : ℕ} (hd : 2 ≤ d) :
    IsPosDefOnDomain (unitBallCosDist d) Real.cosh ∧
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) Real.cosh n}.Infinite ∧
      ¬ IsStrictlyPosDefOnDomain (unitBallCosDist d) Real.cosh := by
  obtain ⟨hsph, hinf, hnot⟩ :=
    not_isStrictlyPosDefOnDomain_cosh_sphereQuadrant_of_two_le hd (k := d + 1) (by omega)
  obtain ⟨hf, hnn⟩ := (isPosDefOnDomain_sphere_iff hd Real.cosh).mp hsph
  exact ⟨isPosDefOnDomain_unitBall_of_gegenbauerCoeff_nonneg hd hf hnn, hinf,
    mt (isStrictlyPosDefOnDomain_unitBall_iff_upperHemisphere d Real.cosh).mp hnot⟩

/-- **Repaired strict positive definiteness on $\mathring{\mathbb{B}}^d$ (`2 ≤ d`)**. -/
theorem isStrictlyPosDefOnDomain_openUnitBall_iff {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDomain
        (fun x y : ball (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          unitBallCosDist d ⟨x.1, ball_subset_closedBall x.2⟩
            ⟨y.1, ball_subset_closedBall y.2⟩) f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  rw [isStrictlyPosDefOnDomain_openUnitBall_iff_openUpperHemisphere,
    isStrictlyPosDefOnDomain_openSphereQuadrant_iff hd le_rfl hf hnn]

/-- **Geodesic-distance strict positive definiteness on $\mathring{\mathbb{B}}^d$ (`2 ≤ d`)**. -/
theorem isStrictlyPosDefOnDistDomain_openUnitBall_iff {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDistDomain
        (fun x y : ball (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          unitBallDist d ⟨x.1, ball_subset_closedBall x.2⟩
            ⟨y.1, ball_subset_closedBall y.2⟩) f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  rw [isStrictlyPosDefOnDistDomain_iff_of_eq_arccos
    (fun x y ↦ unitBallCosDist_mem_Icc d _ _) (fun _ _ ↦ unitBallDist_def _ _ _)]
  exact isStrictlyPosDefOnDomain_openUnitBall_iff hd hf hnn

/-- **Repaired strict positive definiteness on $\mathbb{B}^d$ (`2 ≤ d`)**. -/
theorem isStrictlyPosDefOnDomain_unitBall_iff {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDomain (unitBallCosDist d) f ↔
      {n : ℕ | Even n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite ∧
        {n : ℕ | Odd n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  rw [isStrictlyPosDefOnDomain_unitBall_iff_upperHemisphere,
    isStrictlyPosDefOnDomain_sphereQuadrant_iff_of_three_le hd (by omega) hf hnn]

/-- **Geodesic-distance strict positive definiteness on $\mathbb{B}^d$ (`2 ≤ d`)**. -/
theorem isStrictlyPosDefOnDistDomain_unitBall_iff {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDistDomain (unitBallDist d) f ↔
      {n : ℕ | Even n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite ∧
        {n : ℕ | Odd n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  rw [isStrictlyPosDefOnDistDomain_iff_of_eq_arccos (unitBallCosDist_mem_Icc d)
    (fun _ _ ↦ unitBallDist_def _ _ _)]
  exact isStrictlyPosDefOnDomain_unitBall_iff hd hf hnn

end UnitBallPDF

end Papers.arxiv_2204_05696

end
