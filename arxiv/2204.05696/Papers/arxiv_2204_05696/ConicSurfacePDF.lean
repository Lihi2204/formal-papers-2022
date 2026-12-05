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

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2204_05696.SphereBridges

/-!
# Conic Surface Geometry, Squaring Map, and Positive Definite Functions

Formalizes Section 4.4 (first part) of Buhmann and Xu, *Positive definite functions on a regular
domain* (`arXiv:2204.05696v3`, `main.tex`), under
standard Lean axioms: the conic surface $\mathbb{V}_0^{d+1}$, its geodesic distance, the quadratic
projection $\mathbb{S}^2 \to \mathbb{V}_0^3$ (Proposition 4.4, Eq. (4.7)), global non-isometry
counterexamples and slit/half-cone sector repairs, global counterexamples to Theorem 4.5
(for $P_2$ and even infinite Legendre series), and sharp repaired $\Phi$/$\mathrm{S}\Phi$
characterizations on half-cone sectors and the upper rim.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2204.05696»`:

* `conicSurface`, `conicSurfaceCosDist`, `conicSurfaceDist`,
  `conicSurfaceCosDist_mem_Icc_zero_one`, `distCosMatrix_conicSurfaceDist_eq`.
* `sphereToConicSurface`, `paperConicLiftVec`, `conicLiftSphere`,
  `conicSurface_sq_identity`, `paperConicLiftVec_notMem_sphere_slit`,
  `sphereToConicSurface_not_injective_on_quadrant`, `conicSurface_not_isometry_counterexample`,
  `conicSurfaceEquivSlitQuadrant`, `inner_conicLiftSphere_eq_cosDist_iff`,
  `upperHalfConicSurface`, `upperHalfConicSurfaceEquiv`, `conicHalfSector`,
  `conicHalfSectorEquiv`.
* `not_isPosDefOnDomain_conicSurface_legendre_two`,
  `not_isStrictlyPosDefOnDomain_conicSurface_even_infinite`,
  `isPosDefOnDomain_conicHalfSector_of_gegenbauerCoeff_nonneg`,
  `isPosDefOnDistDomain_conicHalfSector_of_gegenbauerCoeff_nonneg`,
  `isPosDefOnDomain_conicHalfSector_of_even_hasSum`,
  `isStrictlyPosDefOnDomain_conicHalfSector_iff`,
  `isStrictlyPosDefOnDistDomain_conicHalfSector_iff`,
  `isStrictlyPosDefOnDomain_conicHalfSector_even_hasSum_iff`,
  `isStrictlyPosDefOnDomain_cosh_conicHalfSector`,
  `conicRim`, `isPosDefOnDomain_conicRim_of_even`.

## Source correspondence

* `main.tex` (`arXiv:2204.05696v3`), Section 4.4, Proposition 4.4 (Eq. (4.7)) and Theorem 4.5:
  `conicSurface`, `conicSurfaceCosDist`, `conicSurfaceDist`, `distCosMatrix_conicSurfaceDist_eq`,
  `sphereToConicSurface`, `conicLiftSphere`, `conicSurface_sq_identity`,
  `conicSurfaceEquivSlitQuadrant`, `conicHalfSectorEquiv`,
  `isPosDefOnDomain_conicHalfSector_of_gegenbauerCoeff_nonneg`,
  `isStrictlyPosDefOnDomain_conicHalfSector_iff`, `isPosDefOnDomain_conicRim_of_even` (see
  `README.md` for formalization notes on Proposition 4.4 and Theorem 4.5).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Matrix Nat Polynomial RealInnerProductSpace Topology

namespace Papers.arxiv_2204_05696

open InnerProductSpace Matrix MeasureTheory

/-! ### Section 4.4(a): Conic surface geometry and geodesic distance -/

section ConicSurfaceGeometry

/-- Conic surface $\mathbb{V}_0^{d+1} = \{(x, t) \in \mathbb{R}^d \times \mathbb{R} :
\|x\| = t,\ t \in [0, 1]\}$. -/
@[expose] def conicSurface (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | ‖p.1‖ = p.2 ∧ p.2 ∈ Icc (0 : ℝ) 1}

theorem conicSurface_def (d : ℕ) :
    conicSurface d = {p | ‖p.1‖ = p.2 ∧ p.2 ∈ Icc (0 : ℝ) 1} := rfl
@[simp, grind =] theorem mem_conicSurface {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ conicSurface d ↔ ‖p.1‖ = p.2 ∧ p.2 ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- Membership characterization of `conicSurface d` including `p.1 ∈ closedBall 0 1`. -/
theorem mem_conicSurface_iff_closedBall {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ conicSurface d ↔
      ‖p.1‖ = p.2 ∧ p.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 :=
  ⟨fun hp ↦ ⟨hp.1, mem_closedBall_zero_iff.mpr (hp.1.symm ▸ hp.2.2), hp.2⟩,
    fun hp ↦ ⟨hp.1, hp.2.2⟩⟩

instance instCompactSpaceConicSurface (d : ℕ) : CompactSpace (conicSurface d) := by
  rw [← isCompact_iff_compactSpace]
  have hclosed : IsClosed (conicSurface d) := by
    rw [show conicSurface d = (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖p.1‖ - p.2) ⁻¹' {0} ∩
        Prod.snd ⁻¹' Icc (0 : ℝ) 1 from by ext p; simp [sub_eq_zero]]
    exact (isClosed_singleton.preimage (continuous_fst.norm.sub continuous_snd)).inter
      (isClosed_Icc.preimage continuous_snd)
  exact ((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset hclosed
    fun _ hp ↦ ⟨mem_closedBall_zero_iff.mpr (hp.1.symm ▸ hp.2.2), hp.2⟩

/-- For `1 ≤ d`, `conicSurface d` is nontrivial. -/
theorem nontrivial_conicSurface {d : ℕ} (hd : 1 ≤ d) : Nontrivial (conicSurface d) :=
  ⟨⟨⟨(0, 0), ⟨by simp, by norm_num⟩⟩,
    ⟨(EuclideanSpace.single ⟨0, hd⟩ 1, 1), ⟨by rw [PiLp.norm_single]; norm_num, by norm_num⟩⟩,
    fun h ↦ by
      have h0 : (0 : ℝ) = 1 := congrArg (fun p : conicSurface d ↦ p.1.2) h; norm_num at h0⟩⟩

/-- Nonnegativity of `1 - p.2` on `conicSurface d`. -/
theorem conicSurface_one_sub_snd_nonneg {d : ℕ} (p : conicSurface d) : 0 ≤ 1 - p.1.2 :=
  sub_nonneg.mpr p.2.2.2

/-- Nonnegativity of `(p.2 * q.2 + ⟪p.1, q.1⟫) / 2` on `conicSurface d`. -/
theorem conicSurface_rad_add_nonneg {d : ℕ} (p q : conicSurface d) :
    0 ≤ (p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2 := by
  have hcs := abs_real_inner_le_norm p.1.1 q.1.1; rw [p.2.1, q.2.1] at hcs
  linarith [(abs_le.mp hcs).1]

/-- Nonnegativity of `(p.2 * q.2 - ⟪p.1, q.1⟫) / 2` on `conicSurface d`. -/
theorem conicSurface_rad_sub_nonneg {d : ℕ} (p q : conicSurface d) :
    0 ≤ (p.1.2 * q.1.2 - ⟪p.1.1, q.1.1⟫) / 2 := by
  have hcs := abs_real_inner_le_norm p.1.1 q.1.1; rw [p.2.1, q.2.1] at hcs
  linarith [(abs_le.mp hcs).2]

/-- Cosine-distance kernel on $\mathbb{V}_0^{d+1}$. -/
def conicSurfaceCosDist (d : ℕ) (p q : conicSurface d) : ℝ :=
  Real.sqrt ((p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2) +
    Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2)

theorem conicSurfaceCosDist_def (d : ℕ) (p q : conicSurface d) : conicSurfaceCosDist d p q =
    Real.sqrt ((p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2) +
      Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2) := by rfl
@[simp, grind =] theorem conicSurfaceCosDist_apply (d : ℕ) (p q : conicSurface d) :
    conicSurfaceCosDist d p q = Real.sqrt ((p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2) +
      Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2) := by rfl

/-- Geodesic distance $\mathsf{d}_{\mathbb{V}_0}$ on $\mathbb{V}_0^{d+1}$. -/
def conicSurfaceDist (d : ℕ) (p q : conicSurface d) : ℝ := Real.arccos (conicSurfaceCosDist d p q)

theorem conicSurfaceDist_def (d : ℕ) (p q : conicSurface d) :
    conicSurfaceDist d p q = Real.arccos (conicSurfaceCosDist d p q) := by rfl
@[simp, grind =] theorem conicSurfaceDist_apply (d : ℕ) (p q : conicSurface d) :
    conicSurfaceDist d p q = Real.arccos (conicSurfaceCosDist d p q) := by rfl

theorem conicSurfaceCosDist_symm (d : ℕ) (p q : conicSurface d) :
    conicSurfaceCosDist d p q = conicSurfaceCosDist d q p := by
  rw [conicSurfaceCosDist_def, conicSurfaceCosDist_def, mul_comm p.1.2 q.1.2,
    real_inner_comm, mul_comm (Real.sqrt (1 - p.1.2))]

/-- Every point of $\mathbb{V}_0^{d+1}$ has cosine-distance `1` to itself. -/
theorem conicSurfaceCosDist_self (d : ℕ) (p : conicSurface d) :
    conicSurfaceCosDist d p p = 1 := by
  rw [conicSurfaceCosDist_def, real_inner_self_eq_norm_sq, p.2.1,
    show (p.1.2 * p.1.2 + p.1.2 ^ 2) / 2 = p.1.2 ^ 2 by ring,
    Real.sqrt_sq p.2.2.1, Real.mul_self_sqrt (conicSurface_one_sub_snd_nonneg p)]; ring

theorem conicSurfaceCosDist_nonneg (d : ℕ) (p q : conicSurface d) :
    0 ≤ conicSurfaceCosDist d p q :=
  add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- On $\mathbb{V}_0^{d+1}$, `conicSurfaceCosDist d p q` always lies in `[0, 1]`. -/
theorem conicSurfaceCosDist_mem_Icc_zero_one (d : ℕ) (p q : conicSurface d) :
    conicSurfaceCosDist d p q ∈ Icc (0 : ℝ) 1 := by
  refine ⟨conicSurfaceCosDist_nonneg d p q, ?_⟩; rw [conicSurfaceCosDist_def]
  have hcs1 : ⟪p.1.1, q.1.1⟫ ≤ p.1.2 * q.1.2 := by
    have h := (abs_le.mp (abs_real_inner_le_norm p.1.1 q.1.1)).2; rwa [p.2.1, q.2.1] at h
  have hsqrt1 : Real.sqrt ((p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2) ≤
      Real.sqrt p.1.2 * Real.sqrt q.1.2 := by
    rw [← Real.sqrt_mul p.2.2.1]; exact Real.sqrt_le_sqrt (by linarith)
  have hsq2 : (Real.sqrt p.1.2 * Real.sqrt q.1.2 +
      Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2)) ^ 2 ≤ 1 := by
    have hdiff := sq_nonneg (Real.sqrt p.1.2 * Real.sqrt (1 - q.1.2) -
      Real.sqrt (1 - p.1.2) * Real.sqrt q.1.2)
    nlinarith [Real.sq_sqrt p.2.2.1, Real.sq_sqrt q.2.2.1,
      Real.sq_sqrt (conicSurface_one_sub_snd_nonneg p),
      Real.sq_sqrt (conicSurface_one_sub_snd_nonneg q)]
  nlinarith [Real.sqrt_nonneg p.1.2, Real.sqrt_nonneg q.1.2,
    Real.sqrt_nonneg (1 - p.1.2), Real.sqrt_nonneg (1 - q.1.2)]

theorem conicSurfaceCosDist_mem_Icc (d : ℕ) (p q : conicSurface d) :
    conicSurfaceCosDist d p q ∈ Icc (-1 : ℝ) 1 :=
  let h := conicSurfaceCosDist_mem_Icc_zero_one d p q; ⟨by linarith [h.1], h.2⟩

/-- Cosine of `conicSurfaceDist d p q` recovers `conicSurfaceCosDist d p q`. -/
theorem cos_conicSurfaceDist (d : ℕ) (p q : conicSurface d) :
    Real.cos (conicSurfaceDist d p q) = conicSurfaceCosDist d p q :=
  let h := conicSurfaceCosDist_mem_Icc d p q; Real.cos_arccos h.1 h.2

theorem distCosMatrix_conicSurfaceDist_eq (d : ℕ) (f : ℝ → ℝ) {N : ℕ}
    (x : Fin N → conicSurface d) :
    distCosMatrix (conicSurfaceDist d) f x =
      cosDistMatrix (conicSurfaceCosDist d) f x :=
  distCosMatrix_eq_cosDistMatrix_of_eq_arccos (conicSurfaceCosDist_mem_Icc d)
    (fun _ _ ↦ rfl) f x

end ConicSurfaceGeometry

/-! ### Section 4.4(b): Quadratic squaring map, counterexamples, and sector repairs -/

section ConicSurfaceMapAndSectors

/-- Unit-sphere norm-squared identity on $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
theorem sphere_three_norm_sq (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((ξ : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 + ((ξ : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 +
      ((ξ : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (ξ : EuclideanSpace ℝ (Fin 3))
  rw [mem_sphere_zero_iff_norm.mp ξ.2, one_pow, Fin.sum_univ_three] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

/-- Quadratic squaring projection $\mathbb{S}^2 \to \mathbb{V}_0^3$. -/
def sphereToConicSurface (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : conicSurface 2 :=
  ⟨(WithLp.toLp 2 ![((ξ : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 -
        ((ξ : EuclideanSpace ℝ (Fin 3)) 0) ^ 2,
      2 * (ξ : EuclideanSpace ℝ (Fin 3)) 0 * (ξ : EuclideanSpace ℝ (Fin 3)) 1],
    1 - ((ξ : EuclideanSpace ℝ (Fin 3)) 2) ^ 2), by
    have hs := sphere_three_norm_sq ξ
    have ht : 0 ≤ 1 - ((ξ : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 := by
      nlinarith [sq_nonneg ((ξ : EuclideanSpace ℝ (Fin 3)) 0),
        sq_nonneg ((ξ : EuclideanSpace ℝ (Fin 3)) 1)]
    refine ⟨?_, ht, by nlinarith [sq_nonneg ((ξ : EuclideanSpace ℝ (Fin 3)) 2)]⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have h01 : ((ξ : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 + ((ξ : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 =
        1 - ((ξ : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 := by linarith
    rw [show (((ξ : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 -
          ((ξ : EuclideanSpace ℝ (Fin 3)) 0) ^ 2) ^ 2 +
        (2 * (ξ : EuclideanSpace ℝ (Fin 3)) 0 * (ξ : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 =
        (((ξ : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
          ((ξ : EuclideanSpace ℝ (Fin 3)) 1) ^ 2) ^ 2 by ring, h01, Real.sqrt_sq ht]⟩

theorem sphereToConicSurface_def (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (sphereToConicSurface ξ : EuclideanSpace ℝ (Fin 2) × ℝ) = (WithLp.toLp 2
      ![((ξ : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 - ((ξ : EuclideanSpace ℝ (Fin 3)) 0) ^ 2,
        2 * (ξ : EuclideanSpace ℝ (Fin 3)) 0 * (ξ : EuclideanSpace ℝ (Fin 3)) 1],
      1 - ((ξ : EuclideanSpace ℝ (Fin 3)) 2) ^ 2) := by rfl
@[simp] theorem coe_sphereToConicSurface_fst_zero
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : (sphereToConicSurface ξ).1.1 0 =
      ((ξ : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 - ((ξ : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 := by rfl
@[simp] theorem coe_sphereToConicSurface_fst_one
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : (sphereToConicSurface ξ).1.1 1 =
      2 * (ξ : EuclideanSpace ℝ (Fin 3)) 0 * (ξ : EuclideanSpace ℝ (Fin 3)) 1 := by rfl
@[simp] theorem coe_sphereToConicSurface_snd
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (sphereToConicSurface ξ).1.2 = 1 - ((ξ : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 := by rfl

theorem continuous_sphereToConicSurface : Continuous sphereToConicSurface := by
  refine Continuous.subtype_mk (Continuous.prodMk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ ?_)) (continuous_const.sub (((PiLp.continuous_apply 2
      (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val).pow 2))) _
  fin_cases i
  · exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtype_val).pow 2).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val).pow 2)
  · exact (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp
      continuous_subtype_val)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtype_val)

/-- Nonnegativity of `p.2 - p.1 0` on `conicSurface 2`. -/
theorem conicSurface_snd_sub_nonneg (p : conicSurface 2) : 0 ≤ p.1.2 - p.1.1 0 := by
  have h1 := PiLp.norm_apply_le p.1.1 0; rw [p.2.1] at h1; linarith [(abs_le.mp h1).2]

/-- Nonnegativity of `p.2 + p.1 0` on `conicSurface 2`. -/
theorem conicSurface_snd_add_nonneg (p : conicSurface 2) : 0 ≤ p.1.2 + p.1.1 0 := by
  have h1 := PiLp.norm_apply_le p.1.1 0; rw [p.2.1] at h1; linarith [(abs_le.mp h1).1]

private lemma conicSurface_snd_sq_sub_sq (p : conicSurface 2) :
    p.1.2 ^ 2 - (p.1.1 0) ^ 2 = (p.1.1 1) ^ 2 := by
  have hnorm := EuclideanSpace.norm_sq_eq p.1.1
  rw [p.2.1, Fin.sum_univ_two] at hnorm; simp only [Real.norm_eq_abs, sq_abs] at hnorm; linarith

private lemma sqrt_half_mul_sqrt_half {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a / 2) * Real.sqrt (b / 2) = Real.sqrt (a * b) / 2 := by
  rw [← Real.sqrt_mul (div_nonneg ha (by norm_num)), show (a / 2) * (b / 2) = (a * b) / 4 by ring,
    Real.sqrt_div (mul_nonneg ha hb), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Vector lift $\mathbb{V}_0^3 \to \mathbb{R}^3$ defined using `Real.sign (x 1)`. -/
def paperConicLiftVec (p : conicSurface 2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sqrt ((p.1.2 - p.1.1 0) / 2) * Real.sign (p.1.1 1),
    Real.sqrt ((p.1.2 + p.1.1 0) / 2), Real.sqrt (1 - p.1.2)]

theorem paperConicLiftVec_def (p : conicSurface 2) : paperConicLiftVec p = WithLp.toLp 2
    ![Real.sqrt ((p.1.2 - p.1.1 0) / 2) * Real.sign (p.1.1 1),
      Real.sqrt ((p.1.2 + p.1.1 0) / 2), Real.sqrt (1 - p.1.2)] := by rfl
@[simp] theorem paperConicLiftVec_apply_zero (p : conicSurface 2) :
    paperConicLiftVec p 0 = Real.sqrt ((p.1.2 - p.1.1 0) / 2) * Real.sign (p.1.1 1) := by rfl
@[simp] theorem paperConicLiftVec_apply_one (p : conicSurface 2) :
    paperConicLiftVec p 1 = Real.sqrt ((p.1.2 + p.1.1 0) / 2) := by rfl
@[simp] theorem paperConicLiftVec_apply_two (p : conicSurface 2) :
    paperConicLiftVec p 2 = Real.sqrt (1 - p.1.2) := by rfl

/-- Nonvanishing-sign spherical lift $\mathbb{V}_0^3 \to \mathbb{S}^2_{2,+}$. -/
def conicLiftSphere (p : conicSurface 2) : sphereQuadrant 2 2 :=
  ⟨⟨WithLp.toLp 2
      ![Real.sqrt ((p.1.2 - p.1.1 0) / 2) * (if 0 ≤ p.1.1 1 then (1 : ℝ) else -1),
        Real.sqrt ((p.1.2 + p.1.1 0) / 2), Real.sqrt (1 - p.1.2)], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs, mul_pow]
    have hs : (if 0 ≤ p.1.1 1 then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    rw [hs, mul_one, Real.sq_sqrt (div_nonneg (conicSurface_snd_sub_nonneg p) (by norm_num)),
      Real.sq_sqrt (div_nonneg (conicSurface_snd_add_nonneg p) (by norm_num)),
      Real.sq_sqrt (conicSurface_one_sub_snd_nonneg p)]; ring⟩, fun i hi ↦ by
    fin_cases i
    · simp at hi
    · exact Real.sqrt_nonneg _
    · exact Real.sqrt_nonneg _⟩

theorem conicLiftSphere_def (p : conicSurface 2) : (conicLiftSphere p).1.1 = WithLp.toLp 2
    ![Real.sqrt ((p.1.2 - p.1.1 0) / 2) * (if 0 ≤ p.1.1 1 then (1 : ℝ) else -1),
      Real.sqrt ((p.1.2 + p.1.1 0) / 2), Real.sqrt (1 - p.1.2)] := by rfl
@[simp] theorem coe_conicLiftSphere_zero (p : conicSurface 2) :
    ((conicLiftSphere p).1 : EuclideanSpace ℝ (Fin 3)) 0 =
      Real.sqrt ((p.1.2 - p.1.1 0) / 2) * (if 0 ≤ p.1.1 1 then (1 : ℝ) else -1) := by rfl
@[simp] theorem coe_conicLiftSphere_one (p : conicSurface 2) :
    ((conicLiftSphere p).1 : EuclideanSpace ℝ (Fin 3)) 1 =
      Real.sqrt ((p.1.2 + p.1.1 0) / 2) := by rfl
@[simp] theorem coe_conicLiftSphere_two (p : conicSurface 2) :
    ((conicLiftSphere p).1 : EuclideanSpace ℝ (Fin 3)) 2 = Real.sqrt (1 - p.1.2) := by rfl

/-- Algebraic squaring identity on $\mathbb{V}_0^3$ with the $1/4$ prefactor. -/
theorem conicSurface_sq_identity (p q : conicSurface 2) :
    let s : ℝ → ℝ := fun u ↦ if 0 ≤ u then (1 : ℝ) else -1
    (1 / 4 : ℝ) * (Real.sqrt ((p.1.2 + p.1.1 0) * (q.1.2 + q.1.1 0)) +
        s (p.1.1 1) * s (q.1.1 1) * Real.sqrt ((p.1.2 - p.1.1 0) * (q.1.2 - q.1.1 0))) ^ 2 =
      (p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2 := by
  intro s
  have hpa := conicSurface_snd_add_nonneg p; have hqa := conicSurface_snd_add_nonneg q
  have hps := conicSurface_snd_sub_nonneg p; have hqs := conicSurface_snd_sub_nonneg q
  have hs_sq (u : ℝ) : s u ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hcross : s (p.1.1 1) * s (q.1.1 1) *
      (Real.sqrt ((p.1.2 + p.1.1 0) * (q.1.2 + q.1.1 0)) *
        Real.sqrt ((p.1.2 - p.1.1 0) * (q.1.2 - q.1.1 0))) = p.1.1 1 * q.1.1 1 := by
    rw [← Real.sqrt_mul (mul_nonneg hpa hqa)]
    have hrad : (p.1.2 + p.1.1 0) * (q.1.2 + q.1.1 0) *
        ((p.1.2 - p.1.1 0) * (q.1.2 - q.1.1 0)) = (p.1.1 1 * q.1.1 1) ^ 2 := by
      have hp := conicSurface_snd_sq_sub_sq p; have hq := conicSurface_snd_sq_sub_sq q
      linear_combination (q.1.2 ^ 2 - (q.1.1 0) ^ 2) * hp + (p.1.1 1) ^ 2 * hq
    rw [hrad, Real.sqrt_sq_eq_abs, abs_mul]
    have hs_abs (u : ℝ) : s u * |u| = u := by
      dsimp only [s]; split_ifs with h; · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    linear_combination (s (q.1.1 1) * |q.1.1 1|) * hs_abs (p.1.1 1) + p.1.1 1 * hs_abs (q.1.1 1)
  have hsq1 := Real.sq_sqrt (mul_nonneg hpa hqa); have hsq2 := Real.sq_sqrt (mul_nonneg hps hqs)
  have hin : ⟪p.1.1, q.1.1⟫ = p.1.1 0 * q.1.1 0 + p.1.1 1 * q.1.1 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hexp : (1 / 4 : ℝ) * (Real.sqrt ((p.1.2 + p.1.1 0) * (q.1.2 + q.1.1 0)) +
        s (p.1.1 1) * s (q.1.1 1) * Real.sqrt ((p.1.2 - p.1.1 0) * (q.1.2 - q.1.1 0))) ^ 2 =
      (1 / 4 : ℝ) * Real.sqrt ((p.1.2 + p.1.1 0) * (q.1.2 + q.1.1 0)) ^ 2 +
        (1 / 4 : ℝ) * s (p.1.1 1) ^ 2 * s (q.1.1 1) ^ 2 *
          Real.sqrt ((p.1.2 - p.1.1 0) * (q.1.2 - q.1.1 0)) ^ 2 +
        (1 / 2 : ℝ) * (s (p.1.1 1) * s (q.1.1 1) *
          (Real.sqrt ((p.1.2 + p.1.1 0) * (q.1.2 + q.1.1 0)) *
            Real.sqrt ((p.1.2 - p.1.1 0) * (q.1.2 - q.1.1 0)))) := by ring
  rw [hin, hexp, hsq1, hsq2, hs_sq, hs_sq, hcross]; ring

/-- Algebraic squaring identity with `Real.sign` away from the slit `x 1 = 0`. -/
theorem conicSurface_sq_identity_sign {p q : conicSurface 2} (hp : p.1.1 1 ≠ 0)
    (hq : q.1.1 1 ≠ 0) :
    (1 / 4 : ℝ) * (Real.sqrt ((p.1.2 + p.1.1 0) * (q.1.2 + q.1.1 0)) +
        Real.sign (p.1.1 1) * Real.sign (q.1.1 1) *
          Real.sqrt ((p.1.2 - p.1.1 0) * (q.1.2 - q.1.1 0))) ^ 2 =
      (p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2 := by
  have hsign (u : ℝ) (hu : u ≠ 0) : Real.sign u = if 0 ≤ u then (1 : ℝ) else -1 := by
    rcases lt_or_gt_of_ne hu with h | h
    · rw [Real.sign_of_neg h, ite_eq_right (not_le.mpr h)]
    · rw [Real.sign_of_pos h, ite_eq_left h.le]
  rw [hsign _ hp, hsign _ hq]; exact conicSurface_sq_identity p q

/-- **Counterexample 1**: at `((-1, 0), 1)`, `paperConicLiftVec` evaluates to `0 ∉ sphere 0 1`. -/
theorem paperConicLiftVec_notMem_sphere_slit :
    let p : conicSurface 2 := ⟨(WithLp.toLp 2 ![-1, 0], 1),
      ⟨by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num, by norm_num⟩⟩
    paperConicLiftVec p = 0 ∧ paperConicLiftVec p ∉ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  intro p; have hzero : paperConicLiftVec p = 0 := by ext i; fin_cases i <;> simp [p]
  refine ⟨hzero, fun hm ↦ ?_⟩; rw [hzero, mem_sphere_zero_iff_norm, norm_zero] at hm; norm_num at hm

/-- **Counterexample 2**: `sphereToConicSurface` collapses `(±1, 0, 0)` on `sphereQuadrant 2 2`
and `conicLiftSphere` misses `(-1, 0, 0)`. -/
theorem sphereToConicSurface_not_injective_on_quadrant :
    let ePlus : sphereQuadrant 2 2 := ⟨⟨WithLp.toLp 2 ![1, 0, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩,
      fun i hi ↦ by fin_cases i <;> simp at hi ⊢⟩
    let eMinus : sphereQuadrant 2 2 := ⟨⟨WithLp.toLp 2 ![-1, 0, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩,
      fun i hi ↦ by fin_cases i <;> simp at hi ⊢⟩
    ePlus ≠ eMinus ∧ sphereToConicSurface ePlus.1 = sphereToConicSurface eMinus.1 ∧
      ¬ Function.Surjective conicLiftSphere := by
  intro ePlus eMinus
  refine ⟨fun h ↦ by have h0 := congrArg (fun ξ : sphereQuadrant 2 2 ↦ (ξ.1 :
      EuclideanSpace ℝ (Fin 3)) 0) h; change (1 : ℝ) = -1 at h0; norm_num at h0,
    by apply Subtype.ext; apply Prod.ext; · ext i; fin_cases i <;> simp [ePlus, eMinus]
       · simp [ePlus, eMinus], fun hsurj ↦ ?_⟩
  obtain ⟨p, hp⟩ := hsurj eMinus
  have h0 := congrArg (fun ξ : sphereQuadrant 2 2 ↦ (ξ.1 : EuclideanSpace ℝ (Fin 3)) 0) hp
  have h1 := congrArg (fun ξ : sphereQuadrant 2 2 ↦ (ξ.1 : EuclideanSpace ℝ (Fin 3)) 1) hp
  rw [coe_conicLiftSphere_zero] at h0; rw [coe_conicLiftSphere_one] at h1
  change _ = (-1 : ℝ) at h0; change Real.sqrt ((p.1.2 + p.1.1 0) / 2) = (0 : ℝ) at h1
  have hadd0 : p.1.2 + p.1.1 0 = 0 := by
    have hsq := congrArg (· ^ 2) h1
    rw [Real.sq_sqrt (div_nonneg (conicSurface_snd_add_nonneg p) (by norm_num)),
      zero_pow (by omega)] at hsq; linarith
  have hp1_sq : (p.1.1 1) ^ 2 = 0 := by
    have hs := conicSurface_snd_sq_sub_sq p
    rw [show p.1.2 ^ 2 - (p.1.1 0) ^ 2 = (p.1.2 + p.1.1 0) * (p.1.2 - p.1.1 0) by ring,
      hadd0, zero_mul] at hs; exact hs.symm
  rw [sq_eq_zero_iff.mp hp1_sq, ite_eq_left le_rfl, mul_one] at h0
  linarith [Real.sqrt_nonneg ((p.1.2 - p.1.1 0) / 2)]

/-- **Counterexample 3**: non-isometry at `((-3/5, 4/5), 1)` and `((-3/5, -4/5), 1)`. -/
theorem conicSurface_not_isometry_counterexample :
    let p : conicSurface 2 := ⟨(WithLp.toLp 2 ![-3 / 5, 4 / 5], 1),
      ⟨by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num, by norm_num⟩⟩
    let q : conicSurface 2 := ⟨(WithLp.toLp 2 ![-3 / 5, -4 / 5], 1),
      ⟨by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num, by norm_num⟩⟩
    paperConicLiftVec p = (conicLiftSphere p).1.1 ∧
      paperConicLiftVec q = (conicLiftSphere q).1.1 ∧
      conicSurfaceCosDist 2 p q = 3 / 5 ∧ ⟪paperConicLiftVec p, paperConicLiftVec q⟫ = -3 / 5 ∧
      Real.arccos ⟪paperConicLiftVec p, paperConicLiftVec q⟫ ≠ conicSurfaceDist 2 p q := by
  intro p q
  have hvp : paperConicLiftVec p = (conicLiftSphere p).1.1 := by
    ext i; fin_cases i <;> simp [p]; norm_num [Real.sign_of_pos]
  have hvq : paperConicLiftVec q = (conicLiftSphere q).1.1 := by
    ext i; fin_cases i <;> simp [q]; norm_num [Real.sign_of_neg]
  have hcos : conicSurfaceCosDist 2 p q = 3 / 5 := by
    rw [conicSurfaceCosDist_def]
    have hin : ⟪p.1.1, q.1.1⟫ = -7 / 25 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p, q]; norm_num
    rw [hin]; dsimp only [p, q]
    rw [show (1 * 1 + -7 / 25 : ℝ) / 2 = (3 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hinner : ⟪paperConicLiftVec p, paperConicLiftVec q⟫ = -3 / 5 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [paperConicLiftVec_apply_zero, paperConicLiftVec_apply_one,
      paperConicLiftVec_apply_two, RCLike.inner_apply, conj_trivial]
    dsimp only [p, q]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 - -3 / 5 : ℝ) / 2 = 4 / 5 by norm_num,
      show (1 + -3 / 5 : ℝ) / 2 = 1 / 5 by norm_num, sub_self, Real.sqrt_zero, mul_zero, add_zero,
      Real.sign_of_pos (by norm_num : (0 : ℝ) < 4 / 5),
      Real.sign_of_neg (by norm_num : (-4 / 5 : ℝ) < 0)]
    have h4 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 5)
    have h1 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 5)
    linarith
  refine ⟨hvp, hvq, hcos, hinner, fun hne ↦ ?_⟩
  have hcos_eq := congrArg Real.cos hne
  rw [conicSurfaceDist_def, hcos, hinner, Real.cos_arccos (by norm_num) (by norm_num),
    Real.cos_arccos (by norm_num) (by norm_num)] at hcos_eq; norm_num at hcos_eq

/-- **Sharp slit bijection** between `conicSurface 2` and the slit quadrant. -/
def conicSurfaceEquivSlitQuadrant : conicSurface 2 ≃
    {ξ : sphereQuadrant 2 2 //
      ((ξ.1 : EuclideanSpace ℝ (Fin 3)) 1 = 0 → 0 ≤ (ξ.1 : EuclideanSpace ℝ (Fin 3)) 0)} where
  toFun p := ⟨conicLiftSphere p, fun h1 ↦ by
    rw [coe_conicLiftSphere_one] at h1
    have hadd : p.1.2 + p.1.1 0 = 0 := by
      have hsq := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (div_nonneg (conicSurface_snd_add_nonneg p) (by norm_num)),
        zero_pow (by omega)] at hsq; linarith
    have hp1 : p.1.1 1 = 0 := by
      have hs := conicSurface_snd_sq_sub_sq p
      rw [show p.1.2 ^ 2 - (p.1.1 0) ^ 2 = (p.1.2 + p.1.1 0) * (p.1.2 - p.1.1 0) by ring,
        hadd, zero_mul] at hs; exact sq_eq_zero_iff.mp hs.symm
    rw [coe_conicLiftSphere_zero, hp1, ite_eq_left le_rfl, mul_one]; exact Real.sqrt_nonneg _⟩
  invFun ξ := sphereToConicSurface ξ.1.1
  left_inv p := by
    apply Subtype.ext; apply Prod.ext
    · ext i; fin_cases i
      · change ((conicLiftSphere p).1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 -
            ((conicLiftSphere p).1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 = p.1.1 0
        rw [coe_conicLiftSphere_one, coe_conicLiftSphere_zero]
        have hs : (if 0 ≤ p.1.1 1 then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
        rw [mul_pow, hs, mul_one,
          Real.sq_sqrt (div_nonneg (conicSurface_snd_add_nonneg p) (by norm_num)),
          Real.sq_sqrt (div_nonneg (conicSurface_snd_sub_nonneg p) (by norm_num))]; ring
      · change 2 * ((conicLiftSphere p).1 : EuclideanSpace ℝ (Fin 3)) 0 *
            ((conicLiftSphere p).1 : EuclideanSpace ℝ (Fin 3)) 1 = p.1.1 1
        rw [coe_conicLiftSphere_zero, coe_conicLiftSphere_one, mul_assoc,
          mul_right_comm _ (if 0 ≤ p.1.1 1 then (1 : ℝ) else -1),
          ← Real.sqrt_mul (div_nonneg (conicSurface_snd_sub_nonneg p) (by norm_num)),
          show ((p.1.2 - p.1.1 0) / 2) * ((p.1.2 + p.1.1 0) / 2) = (p.1.1 1 / 2) ^ 2 by
            have hs := conicSurface_snd_sq_sub_sq p; linarith,
          Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        split_ifs with hp1
        · rw [abs_of_nonneg hp1]; ring
        · rw [abs_of_neg (lt_of_not_ge hp1)]; ring
    · change 1 - ((conicLiftSphere p).1 : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = p.1.2
      rw [coe_conicLiftSphere_two, Real.sq_sqrt (conicSurface_one_sub_snd_nonneg p)]; ring
  right_inv ξ := by
    apply Subtype.ext; apply Subtype.ext; ext i
    have h01 := sphere_three_norm_sq ξ.1.1
    have hξ1 : 0 ≤ (ξ.1.1 : EuclideanSpace ℝ (Fin 3)) 1 := ξ.1.2 1 (by simp)
    have hξ2 : 0 ≤ (ξ.1.1 : EuclideanSpace ℝ (Fin 3)) 2 := ξ.1.2 2 (by simp)
    fin_cases i
    · change Real.sqrt (((sphereToConicSurface ξ.1.1).1.2 -
          (sphereToConicSurface ξ.1.1).1.1 0) / 2) *
          (if 0 ≤ (sphereToConicSurface ξ.1.1).1.1 1 then (1 : ℝ) else -1) =
        (ξ.1.1 : EuclideanSpace ℝ (Fin 3)) 0
      rw [coe_sphereToConicSurface_snd, coe_sphereToConicSurface_fst_zero,
        coe_sphereToConicSurface_fst_one,
        show (1 - ((ξ.1.1 : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 -
          (((ξ.1.1 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 -
            ((ξ.1.1 : EuclideanSpace ℝ (Fin 3)) 0) ^ 2)) / 2 =
          ((ξ.1.1 : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      rcases eq_or_lt_of_le hξ1 with h10 | h1pos
      · rw [← h10, mul_zero, ite_eq_left le_rfl, mul_one, abs_of_nonneg (ξ.2 h10.symm)]
      · rcases le_or_gt 0 ((ξ.1.1 : EuclideanSpace ℝ (Fin 3)) 0) with h0nn | h0neg
        · rw [ite_eq_left (mul_nonneg (mul_nonneg (by norm_num) h0nn) h1pos.le), mul_one,
            abs_of_nonneg h0nn]
        · have hm : ¬ 0 ≤ 2 * (ξ.1.1 : EuclideanSpace ℝ (Fin 3)) 0 *
              (ξ.1.1 : EuclideanSpace ℝ (Fin 3)) 1 :=
            not_le.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) h0neg) h1pos)
          rw [ite_eq_right hm, abs_of_neg h0neg]; ring
    · change Real.sqrt (((sphereToConicSurface ξ.1.1).1.2 +
          (sphereToConicSurface ξ.1.1).1.1 0) / 2) = (ξ.1.1 : EuclideanSpace ℝ (Fin 3)) 1
      rw [coe_sphereToConicSurface_snd, coe_sphereToConicSurface_fst_zero,
        show (1 - ((ξ.1.1 : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 +
          (((ξ.1.1 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 -
            ((ξ.1.1 : EuclideanSpace ℝ (Fin 3)) 0) ^ 2)) / 2 =
          ((ξ.1.1 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 by linarith, Real.sqrt_sq hξ1]
    · change Real.sqrt (1 - (sphereToConicSurface ξ.1.1).1.2) =
        (ξ.1.1 : EuclideanSpace ℝ (Fin 3)) 2
      rw [coe_sphereToConicSurface_snd, sub_sub_cancel, Real.sqrt_sq hξ2]

@[simp] theorem coe_conicSurfaceEquivSlitQuadrant_apply (p : conicSurface 2) :
    ((conicSurfaceEquivSlitQuadrant p).1 : sphereQuadrant 2 2) = conicLiftSphere p := by rfl
@[simp] theorem conicSurfaceEquivSlitQuadrant_symm_apply
    (ξ : {ξ : sphereQuadrant 2 2 //
      ((ξ.1 : EuclideanSpace ℝ (Fin 3)) 1 = 0 → 0 ≤ (ξ.1 : EuclideanSpace ℝ (Fin 3)) 0)}) :
    conicSurfaceEquivSlitQuadrant.symm ξ = sphereToConicSurface ξ.1.1 := by rfl

@[simp] theorem sphereToConicSurface_conicLiftSphere (p : conicSurface 2) :
    sphereToConicSurface (conicLiftSphere p).1 = p :=
  conicSurfaceEquivSlitQuadrant.left_inv p

/-- Exact `iff` characterizing when `conicLiftSphere` preserves cosine distance on $\mathbb{V}_0^3$.
-/
theorem inner_conicLiftSphere_eq_cosDist_iff (p q : conicSurface 2) :
    ⟪((conicLiftSphere p).1 : EuclideanSpace ℝ (Fin 3)),
        ((conicLiftSphere q).1 : EuclideanSpace ℝ (Fin 3))⟫ = conicSurfaceCosDist 2 p q ↔
      0 ≤ Real.sqrt ((p.1.2 + p.1.1 0) * (q.1.2 + q.1.1 0)) +
        (if 0 ≤ p.1.1 1 then (1 : ℝ) else -1) * (if 0 ≤ q.1.1 1 then (1 : ℝ) else -1) *
          Real.sqrt ((p.1.2 - p.1.1 0) * (q.1.2 - q.1.1 0)) := by
  let s : ℝ → ℝ := fun u ↦ if 0 ≤ u then (1 : ℝ) else -1
  let T : ℝ := (Real.sqrt ((p.1.2 + p.1.1 0) * (q.1.2 + q.1.1 0)) +
      s (p.1.1 1) * s (q.1.1 1) * Real.sqrt ((p.1.2 - p.1.1 0) * (q.1.2 - q.1.1 0))) / 2
  have hT_eq : ⟪((conicLiftSphere p).1 : EuclideanSpace ℝ (Fin 3)),
        ((conicLiftSphere q).1 : EuclideanSpace ℝ (Fin 3))⟫ =
      T + Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [coe_conicLiftSphere_zero, coe_conicLiftSphere_one, coe_conicLiftSphere_two,
      RCLike.inner_apply, conj_trivial]
    have h1 := sqrt_half_mul_sqrt_half (conicSurface_snd_sub_nonneg p)
      (conicSurface_snd_sub_nonneg q)
    have h2 := sqrt_half_mul_sqrt_half (conicSurface_snd_add_nonneg p)
      (conicSurface_snd_add_nonneg q)
    dsimp only [T, s]; linear_combination (s (p.1.1 1) * s (q.1.1 1)) * h1 + h2
  have hT_sq : T ^ 2 = (p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2 := by
    have hs := conicSurface_sq_identity p q; dsimp only [T, s] at hs ⊢; linarith
  rw [hT_eq, conicSurfaceCosDist_def, add_left_inj, ← hT_sq, Real.sqrt_sq_eq_abs]
  exact (eq_comm.trans abs_eq_self).trans (by dsimp only [T]; constructor <;> intro h <;> linarith)

/-- Closed upper half-cone $\{ (x, t) \in \mathbb{V}_0^3 : 0 \le x_1 \}$. -/
@[expose] def upperHalfConicSurface : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p ∈ conicSurface 2 | 0 ≤ p.1 1}

theorem upperHalfConicSurface_def :
    upperHalfConicSurface = {p ∈ conicSurface 2 | 0 ≤ p.1 1} := rfl
@[simp, grind =] theorem mem_upperHalfConicSurface {p : EuclideanSpace ℝ (Fin 2) × ℝ} :
    p ∈ upperHalfConicSurface ↔ p ∈ conicSurface 2 ∧ 0 ≤ p.1 1 := Iff.rfl

/-- Isometric bijection between `upperHalfConicSurface` and `sphereQuadrant 2 1`. -/
def upperHalfConicSurfaceEquiv : upperHalfConicSurface ≃ sphereQuadrant 2 1 where
  toFun p := ⟨(conicLiftSphere ⟨p.1, p.2.1⟩).1, fun i _ ↦ by
    fin_cases i
    · change 0 ≤ ((conicLiftSphere ⟨p.1, p.2.1⟩).1 : EuclideanSpace ℝ (Fin 3)) 0
      rw [coe_conicLiftSphere_zero, ite_eq_left p.2.2, mul_one]; exact Real.sqrt_nonneg _
    · change 0 ≤ ((conicLiftSphere ⟨p.1, p.2.1⟩).1 : EuclideanSpace ℝ (Fin 3)) 1
      rw [coe_conicLiftSphere_one]; exact Real.sqrt_nonneg _
    · change 0 ≤ ((conicLiftSphere ⟨p.1, p.2.1⟩).1 : EuclideanSpace ℝ (Fin 3)) 2
      rw [coe_conicLiftSphere_two]; exact Real.sqrt_nonneg _⟩
  invFun ξ := ⟨(sphereToConicSurface ξ.1).1, ⟨(sphereToConicSurface ξ.1).2, by
    rw [coe_sphereToConicSurface_fst_one]
    exact mul_nonneg (mul_nonneg (by norm_num) (ξ.2 0 (by simp))) (ξ.2 1 (by simp))⟩⟩
  left_inv p := Subtype.ext (congrArg (fun x : conicSurface 2 ↦ (x : EuclideanSpace ℝ (Fin 2) × ℝ))
    (conicSurfaceEquivSlitQuadrant.left_inv ⟨p.1, p.2.1⟩))
  right_inv ξ := Subtype.ext (congrArg (fun x ↦ x.1.1)
    (conicSurfaceEquivSlitQuadrant.right_inv
      ⟨⟨ξ.1, fun i hi ↦ ξ.2 i (by omega)⟩, fun _ ↦ ξ.2 0 (by simp)⟩))

@[simp] theorem coe_upperHalfConicSurfaceEquiv_apply (p : upperHalfConicSurface) :
    (upperHalfConicSurfaceEquiv p).1 = (conicLiftSphere ⟨p.1, p.2.1⟩).1 := by rfl
@[simp] theorem coe_upperHalfConicSurfaceEquiv_symm_apply (ξ : sphereQuadrant 2 1) :
    ((upperHalfConicSurfaceEquiv.symm ξ : upperHalfConicSurface) :
      EuclideanSpace ℝ (Fin 2) × ℝ) = (sphereToConicSurface ξ.1).1 := by rfl

theorem inner_upperHalfConicSurfaceEquiv (p q : upperHalfConicSurface) :
    ⟪((upperHalfConicSurfaceEquiv p).1 : EuclideanSpace ℝ (Fin 3)),
        ((upperHalfConicSurfaceEquiv q).1 : EuclideanSpace ℝ (Fin 3))⟫ =
      conicSurfaceCosDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ := by
  rw [coe_upperHalfConicSurfaceEquiv_apply, coe_upperHalfConicSurfaceEquiv_apply,
    inner_conicLiftSphere_eq_cosDist_iff, ite_eq_left p.2.2, ite_eq_left q.2.2]; positivity

theorem dist_upperHalfConicSurfaceEquiv (p q : upperHalfConicSurface) :
    Real.arccos ⟪((upperHalfConicSurfaceEquiv p).1 : EuclideanSpace ℝ (Fin 3)),
        ((upperHalfConicSurfaceEquiv q).1 : EuclideanSpace ℝ (Fin 3))⟫ =
      conicSurfaceDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ := by
  rw [inner_upperHalfConicSurfaceEquiv, conicSurfaceDist_def]

/-- General closed half-cone sector $\{ (x, t) \in \mathbb{V}_0^3 : 0 \le \langle x, u \rangle \}$.
-/
@[expose] def conicHalfSector (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p ∈ conicSurface 2 | 0 ≤ ⟪p.1, (u : EuclideanSpace ℝ (Fin 2))⟫}

theorem conicHalfSector_def (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    conicHalfSector u = {p ∈ conicSurface 2 | 0 ≤ ⟪p.1, (u : EuclideanSpace ℝ (Fin 2))⟫} := rfl
@[simp, grind =] theorem mem_conicHalfSector {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} :
    p ∈ conicHalfSector u ↔ p ∈ conicSurface 2 ∧ 0 ≤ ⟪p.1, (u : EuclideanSpace ℝ (Fin 2))⟫ :=
  Iff.rfl

private lemma sphere_two_norm_sq (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ((u : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 + ((u : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 := by
  have hu := EuclideanSpace.norm_sq_eq (u : EuclideanSpace ℝ (Fin 2))
  rw [mem_sphere_zero_iff_norm.mp u.2, one_pow, Fin.sum_univ_two] at hu
  simpa [Real.norm_eq_abs, sq_abs] using hu.symm

/-- Orthogonal 2D rotation aligning `u ∈ 𝕊^1` with `(0, 1)`. -/
def conicRotateToUpper (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![(u : EuclideanSpace ℝ (Fin 2)) 1 * x 0 -
      (u : EuclideanSpace ℝ (Fin 2)) 0 * x 1,
    (u : EuclideanSpace ℝ (Fin 2)) 0 * x 0 + (u : EuclideanSpace ℝ (Fin 2)) 1 * x 1]
  invFun y := WithLp.toLp 2 ![(u : EuclideanSpace ℝ (Fin 2)) 1 * y 0 +
      (u : EuclideanSpace ℝ (Fin 2)) 0 * y 1,
    -(u : EuclideanSpace ℝ (Fin 2)) 0 * y 0 + (u : EuclideanSpace ℝ (Fin 2)) 1 * y 1]
  left_inv x := by
    have hu := sphere_two_norm_sq u; ext i; fin_cases i
    · change (u : EuclideanSpace ℝ (Fin 2)) 1 * ((u : EuclideanSpace ℝ (Fin 2)) 1 * x 0 -
          (u : EuclideanSpace ℝ (Fin 2)) 0 * x 1) + (u : EuclideanSpace ℝ (Fin 2)) 0 *
          ((u : EuclideanSpace ℝ (Fin 2)) 0 * x 0 + (u : EuclideanSpace ℝ (Fin 2)) 1 * x 1) = x 0
      linear_combination x 0 * hu
    · change -(u : EuclideanSpace ℝ (Fin 2)) 0 * ((u : EuclideanSpace ℝ (Fin 2)) 1 * x 0 -
          (u : EuclideanSpace ℝ (Fin 2)) 0 * x 1) + (u : EuclideanSpace ℝ (Fin 2)) 1 *
          ((u : EuclideanSpace ℝ (Fin 2)) 0 * x 0 + (u : EuclideanSpace ℝ (Fin 2)) 1 * x 1) = x 1
      linear_combination x 1 * hu
  right_inv y := by
    have hu := sphere_two_norm_sq u; ext i; fin_cases i
    · change (u : EuclideanSpace ℝ (Fin 2)) 1 * ((u : EuclideanSpace ℝ (Fin 2)) 1 * y 0 +
          (u : EuclideanSpace ℝ (Fin 2)) 0 * y 1) - (u : EuclideanSpace ℝ (Fin 2)) 0 *
          (-(u : EuclideanSpace ℝ (Fin 2)) 0 * y 0 + (u : EuclideanSpace ℝ (Fin 2)) 1 * y 1) = y 0
      linear_combination y 0 * hu
    · change (u : EuclideanSpace ℝ (Fin 2)) 0 * ((u : EuclideanSpace ℝ (Fin 2)) 1 * y 0 +
          (u : EuclideanSpace ℝ (Fin 2)) 0 * y 1) + (u : EuclideanSpace ℝ (Fin 2)) 1 *
          (-(u : EuclideanSpace ℝ (Fin 2)) 0 * y 0 + (u : EuclideanSpace ℝ (Fin 2)) 1 * y 1) = y 1
      linear_combination y 1 * hu
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  norm_map' x := by
    have hu := sphere_two_norm_sq u
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; congr 1
    change ((u : EuclideanSpace ℝ (Fin 2)) 1 * x 0 - (u : EuclideanSpace ℝ (Fin 2)) 0 * x 1) ^ 2 +
        ((u : EuclideanSpace ℝ (Fin 2)) 0 * x 0 + (u : EuclideanSpace ℝ (Fin 2)) 1 * x 1) ^ 2 =
      x 0 ^ 2 + x 1 ^ 2
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * hu

private lemma conicRotateToUpper_apply_one_eq_inner (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    conicRotateToUpper u x 1 = ⟪x, (u : EuclideanSpace ℝ (Fin 2))⟫ := by
  change (u : EuclideanSpace ℝ (Fin 2)) 0 * x 0 + (u : EuclideanSpace ℝ (Fin 2)) 1 * x 1 = _
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Isometric bijection from `conicHalfSector u` onto `sphereQuadrant 2 1`. -/
def conicHalfSectorEquiv (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    conicHalfSector u ≃ sphereQuadrant 2 1 where
  toFun p := upperHalfConicSurfaceEquiv ⟨(conicRotateToUpper u p.1.1, p.1.2), ⟨⟨by
    rw [(conicRotateToUpper u).norm_map]; exact p.2.1.1, p.2.1.2⟩, by
    rw [conicRotateToUpper_apply_one_eq_inner]; exact p.2.2⟩⟩
  invFun ξ := let q := upperHalfConicSurfaceEquiv.symm ξ
    ⟨((conicRotateToUpper u).symm q.1.1, q.1.2), ⟨⟨by
      rw [(conicRotateToUpper u).symm.norm_map]; exact q.2.1.1, q.2.1.2⟩, by
      rw [← conicRotateToUpper_apply_one_eq_inner, (conicRotateToUpper u).apply_symm_apply]
      exact q.2.2⟩⟩
  left_inv p := by ext <;> simp
  right_inv ξ := by
    dsimp only
    have h : (⟨(conicRotateToUpper u ((conicRotateToUpper u).symm
          (upperHalfConicSurfaceEquiv.symm ξ).1.1),
        (upperHalfConicSurfaceEquiv.symm ξ).1.2), by
        refine ⟨⟨by rw [(conicRotateToUpper u).norm_map, (conicRotateToUpper u).symm.norm_map]
                    exact (upperHalfConicSurfaceEquiv.symm ξ).2.1.1,
          (upperHalfConicSurfaceEquiv.symm ξ).2.1.2⟩, ?_⟩
        rw [conicRotateToUpper_apply_one_eq_inner, ← conicRotateToUpper_apply_one_eq_inner,
          (conicRotateToUpper u).apply_symm_apply]
        exact (upperHalfConicSurfaceEquiv.symm ξ).2.2⟩ : upperHalfConicSurface) =
        upperHalfConicSurfaceEquiv.symm ξ := by
      apply Subtype.ext; apply Prod.ext
      · exact (conicRotateToUpper u).apply_symm_apply _
      · rfl
    change upperHalfConicSurfaceEquiv _ = ξ
    rw [h, upperHalfConicSurfaceEquiv.apply_symm_apply]

@[simp] theorem coe_conicHalfSectorEquiv_apply (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (p : conicHalfSector u) : (conicHalfSectorEquiv u p).1 =
      (conicLiftSphere ⟨(conicRotateToUpper u p.1.1, p.1.2), ⟨by
        rw [(conicRotateToUpper u).norm_map]; exact p.2.1.1, p.2.1.2⟩⟩).1 := by rfl
@[simp] theorem coe_conicHalfSectorEquiv_symm_apply
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (ξ : sphereQuadrant 2 1) :
    ((conicHalfSectorEquiv u).symm ξ : EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((conicRotateToUpper u).symm (sphereToConicSurface ξ.1).1.1,
        (sphereToConicSurface ξ.1).1.2) := by rfl

theorem inner_conicHalfSectorEquiv (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (p q : conicHalfSector u) :
    ⟪((conicHalfSectorEquiv u p).1 : EuclideanSpace ℝ (Fin 3)),
        ((conicHalfSectorEquiv u q).1 : EuclideanSpace ℝ (Fin 3))⟫ =
      conicSurfaceCosDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ := by
  have hp1 : 0 ≤ conicRotateToUpper u p.1.1 1 :=
    (conicRotateToUpper_apply_one_eq_inner u p.1.1).symm ▸ p.2.2
  have hq1 : 0 ≤ conicRotateToUpper u q.1.1 1 :=
    (conicRotateToUpper_apply_one_eq_inner u q.1.1).symm ▸ q.2.2
  have h1 := inner_upperHalfConicSurfaceEquiv
    ⟨(conicRotateToUpper u p.1.1, p.1.2), ⟨⟨by
      rw [(conicRotateToUpper u).norm_map]; exact p.2.1.1, p.2.1.2⟩, hp1⟩⟩
    ⟨(conicRotateToUpper u q.1.1, q.1.2), ⟨⟨by
      rw [(conicRotateToUpper u).norm_map]; exact q.2.1.1, q.2.1.2⟩, hq1⟩⟩
  rw [coe_upperHalfConicSurfaceEquiv_apply, coe_upperHalfConicSurfaceEquiv_apply,
    conicSurfaceCosDist_def, (conicRotateToUpper u).inner_map_map] at h1
  rw [coe_conicHalfSectorEquiv_apply, coe_conicHalfSectorEquiv_apply, conicSurfaceCosDist_def]
  exact h1

theorem dist_conicHalfSectorEquiv (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (p q : conicHalfSector u) :
    Real.arccos ⟪((conicHalfSectorEquiv u p).1 : EuclideanSpace ℝ (Fin 3)),
        ((conicHalfSectorEquiv u q).1 : EuclideanSpace ℝ (Fin 3))⟫ =
      conicSurfaceDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ := by
  rw [inner_conicHalfSectorEquiv, conicSurfaceDist_def]

end ConicSurfaceMapAndSectors

/-! ### Section 4.4(c): Global counterexamples and sharp half-cone / rim characterizations -/

section ConicSurfacePDF

private lemma conic_half_norm (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1 / 4) :
    ((WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)), (1 / 2 : ℝ)) ∈ conicSurface 2 := by
  refine ⟨?_, by norm_num⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [h, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private def conicFourPt : Fin 4 → conicSurface 2 :=
  ![⟨(WithLp.toLp 2 ![1 / 2, 0], 1 / 2), conic_half_norm _ _ (by norm_num)⟩,
    ⟨(WithLp.toLp 2 ![0, 1 / 2], 1 / 2), conic_half_norm _ _ (by norm_num)⟩,
    ⟨(WithLp.toLp 2 ![-1 / 2, 0], 1 / 2), conic_half_norm _ _ (by norm_num)⟩,
    ⟨(WithLp.toLp 2 ![0, -1 / 2], 1 / 2), conic_half_norm _ _ (by norm_num)⟩]

private lemma conicFourPt_injective : Function.Injective conicFourPt := by
  intro i j hij
  have h0 := congrArg (fun p : conicSurface 2 ↦ p.1.1 0) hij
  have h1 := congrArg (fun p : conicSurface 2 ↦ p.1.1 1) hij
  fin_cases i <;> fin_cases j <;> simp [conicFourPt] at h0 h1 <;> first | rfl | (exfalso; linarith)

private lemma conic_half_cosDist {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : (x, (1 / 2 : ℝ)) ∈ conicSurface 2) (hy : (y, (1 / 2 : ℝ)) ∈ conicSurface 2)
    {r c : ℝ} (hin : ⟪x, y⟫ = r) (hsq : Real.sqrt ((1 / 4 + r) / 2) = c) :
    conicSurfaceCosDist 2 ⟨(x, 1 / 2), hx⟩ ⟨(y, 1 / 2), hy⟩ = c + 1 / 2 := by
  rw [conicSurfaceCosDist_def, hin]
  have hs : Real.sqrt (1 - 1 / 2) * Real.sqrt (1 - 1 / 2) = 1 / 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.mul_self_sqrt (by norm_num)]
  change Real.sqrt (((1 / 2 : ℝ) * (1 / 2) + r) / 2) +
      Real.sqrt (1 - 1 / 2) * Real.sqrt (1 - 1 / 2) = c + 1 / 2
  rw [show ((1 / 2 : ℝ) * (1 / 2) + r) / 2 = (1 / 4 + r) / 2 by ring, hsq, hs]

private lemma conicFourPt_quadForm (g : ℝ → ℝ) :
    ∑ i : Fin 4, ∑ j : Fin 4, (![1, -1, 1, -1] : Fin 4 → ℝ) i *
        g (conicSurfaceCosDist 2 (conicFourPt i) (conicFourPt j)) * ![1, -1, 1, -1] j =
      4 * g 1 + 4 * g (1 / 2) - 8 * g (Real.sqrt 2 / 4 + 1 / 2) := by
  have h8 : Real.sqrt ((1 / 4 + 0) / 2) = Real.sqrt 2 / 4 := by
    rw [show ((1 / 4 : ℝ) + 0) / 2 = 2 * (1 / 4) ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]; ring
  have h04 : Real.sqrt ((1 / 4 + (-1 / 4 : ℝ)) / 2) = 0 := by norm_num
  have h00 := conicSurfaceCosDist_self 2 (conicFourPt 0)
  have h11 := conicSurfaceCosDist_self 2 (conicFourPt 1)
  have h22 := conicSurfaceCosDist_self 2 (conicFourPt 2)
  have h33 := conicSurfaceCosDist_self 2 (conicFourPt 3)
  have h02 : conicSurfaceCosDist 2 (conicFourPt 0) (conicFourPt 2) = 1 / 2 := by
    rw [← zero_add (1 / 2 : ℝ)]
    exact conic_half_cosDist (conicFourPt 0).2 (conicFourPt 2).2
      (by rw [PiLp.inner_apply, Fin.sum_univ_two]; dsimp [conicFourPt]; norm_num) h04
  have h13 : conicSurfaceCosDist 2 (conicFourPt 1) (conicFourPt 3) = 1 / 2 := by
    rw [← zero_add (1 / 2 : ℝ)]
    exact conic_half_cosDist (conicFourPt 1).2 (conicFourPt 3).2
      (by rw [PiLp.inner_apply, Fin.sum_univ_two]; dsimp [conicFourPt]; norm_num) h04
  have h01 : conicSurfaceCosDist 2 (conicFourPt 0) (conicFourPt 1) = Real.sqrt 2 / 4 + 1 / 2 :=
    conic_half_cosDist (conicFourPt 0).2 (conicFourPt 1).2
      (by rw [PiLp.inner_apply, Fin.sum_univ_two]; dsimp [conicFourPt]; norm_num) h8
  have h03 : conicSurfaceCosDist 2 (conicFourPt 0) (conicFourPt 3) = Real.sqrt 2 / 4 + 1 / 2 :=
    conic_half_cosDist (conicFourPt 0).2 (conicFourPt 3).2
      (by rw [PiLp.inner_apply, Fin.sum_univ_two]; dsimp [conicFourPt]; norm_num) h8
  have h12 : conicSurfaceCosDist 2 (conicFourPt 1) (conicFourPt 2) = Real.sqrt 2 / 4 + 1 / 2 :=
    conic_half_cosDist (conicFourPt 1).2 (conicFourPt 2).2
      (by rw [PiLp.inner_apply, Fin.sum_univ_two]; dsimp [conicFourPt]; norm_num) h8
  have h23 : conicSurfaceCosDist 2 (conicFourPt 2) (conicFourPt 3) = Real.sqrt 2 / 4 + 1 / 2 :=
    conic_half_cosDist (conicFourPt 2).2 (conicFourPt 3).2
      (by rw [PiLp.inner_apply, Fin.sum_univ_two]; dsimp [conicFourPt]; norm_num) h8
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h00, h11, h22, h33, h02, h13, h01, h03, h12, h23,
    conicSurfaceCosDist_symm 2 (conicFourPt 2) (conicFourPt 0), h02,
    conicSurfaceCosDist_symm 2 (conicFourPt 3) (conicFourPt 1), h13,
    conicSurfaceCosDist_symm 2 (conicFourPt 1) (conicFourPt 0), h01,
    conicSurfaceCosDist_symm 2 (conicFourPt 3) (conicFourPt 0), h03,
    conicSurfaceCosDist_symm 2 (conicFourPt 2) (conicFourPt 1), h12,
    conicSurfaceCosDist_symm 2 (conicFourPt 3) (conicFourPt 2), h23]; ring

private lemma eval_gegenbauerPoly_half_two (u : ℝ) :
    (Polynomial.gegenbauerPoly ℝ (1 / 2) 2).eval u = (3 / 2 : ℝ) * u ^ 2 - 1 / 2 := by
  rw [Polynomial.gegenbauerPoly_half_two]; simp [Polynomial.eval_sub, Polynomial.eval_mul]

private lemma conicFourPt_legendre_two_val :
    4 * (Polynomial.gegenbauerPoly ℝ (1 / 2) 2).eval 1 +
      4 * (Polynomial.gegenbauerPoly ℝ (1 / 2) 2).eval (1 / 2) -
      8 * (Polynomial.gegenbauerPoly ℝ (1 / 2) 2).eval (Real.sqrt 2 / 4 + 1 / 2) =
    3 - 3 * Real.sqrt 2 := by
  simp only [eval_gegenbauerPoly_half_two]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (-3 / 4 : ℝ) * hsq2

/-- **Counterexample 1**: the degree-`2` Legendre polynomial $P_2$ is not positive semidefinite
on full $\mathbb{V}_0^3$ (the four-point quadratic form equals $3 - 3\sqrt{2} < 0$). -/
theorem not_isPosDefOnDomain_conicSurface_legendre_two :
    ¬ IsPosDefOnDomain (conicSurfaceCosDist 2)
      (fun u : ℝ ↦ (Polynomial.gegenbauerPoly ℝ (1 / 2) 2).eval u) := by
  rw [isPosDefOnDomain_iff_sum_nonneg (conicSurfaceCosDist_symm 2)]
  rintro ⟨-, hsum⟩
  have hnn := hsum 4 conicFourPt conicFourPt_injective ![1, -1, 1, -1]
  rw [conicFourPt_quadForm (fun u ↦ (Polynomial.gegenbauerPoly ℝ (1 / 2) 2).eval u),
    conicFourPt_legendre_two_val] at hnn
  linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)]

private lemma gegenbauerCoeff_cosh_two_mul_pos_half (n : ℕ) :
    0 < Polynomial.gegenbauerCoeff (1 / 2 : ℝ) Real.cosh (2 * n) := by
  have hcosh : Real.cosh = fun t ↦ (1 / 2 : ℝ) * (Real.exp t + Real.exp (-t)) := by
    ext t; rw [Real.cosh_eq]; ring
  have h1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp t * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2))
      volume (-1) 1 := by simp [Real.continuous_exp.intervalIntegrable]
  have h2 : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-t) * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2)) volume (-1) 1 := by
    simpa using (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t)).intervalIntegrable (-1) 1
  have hneg : Polynomial.gegenbauerCoeff (1 / 2 : ℝ) (fun t ↦ Real.exp (-t)) (2 * n) =
      Polynomial.gegenbauerCoeff (1 / 2 : ℝ) Real.exp (2 * n) := by
    rw [Polynomial.gegenbauerCoeff_def, Polynomial.gegenbauerCoeff_def]; congr 1
    have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun t ↦ Real.exp t * (Polynomial.gegenbauerPoly ℝ (1 / 2) (2 * n)).eval t *
        (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2))
    rw [show -(-1 : ℝ) = 1 by norm_num, show -(1 : ℝ) = -1 by norm_num] at hc
    rw [← hc]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Polynomial.gegenbauerPoly_eval_neg, (even_two_mul n).neg_one_pow, one_mul, neg_sq]
  rw [hcosh, Polynomial.gegenbauerCoeff_const_mul, Polynomial.gegenbauerCoeff_add _ h1 h2, hneg]
  linarith [Polynomial.gegenbauerCoeff_exp_pos (by norm_num : (0 : ℝ) < 1 / 2) (2 * n)]

/-- **Counterexample 2**: `P₂ + (1/10) cosh` is even, continuous on `[-1, 1]`, in
$\Phi(\mathbb{S}^2)$ with all `2n`-th coefficients strictly positive, yet fails both
`IsPosDefOnDomain` and `IsStrictlyPosDefOnDomain` on full $\mathbb{V}_0^3$. -/
theorem not_isStrictlyPosDefOnDomain_conicSurface_even_infinite :
    let f : ℝ → ℝ := fun u ↦ (Polynomial.gegenbauerPoly ℝ (1 / 2) 2).eval u +
      (1 / 10 : ℝ) * Real.cosh u
    ContinuousOn f (Icc (-1 : ℝ) 1) ∧ (∀ t ∈ Icc (-1 : ℝ) 1, f (-t) = f t) ∧
      IsPosDefOnDomain (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ⟪(ξ : EuclideanSpace ℝ (Fin 3)), (η : EuclideanSpace ℝ (Fin 3))⟫) f ∧
      (∀ n : ℕ, 0 < Polynomial.gegenbauerCoeff (1 / 2 : ℝ) f (2 * n)) ∧
      ¬ IsPosDefOnDomain (conicSurfaceCosDist 2) f ∧
      ¬ IsStrictlyPosDefOnDomain (conicSurfaceCosDist 2) f := by
  intro f
  have hcont : ContinuousOn f (Icc (-1 : ℝ) 1) := by dsimp only [f]; fun_prop
  have heven : ∀ t ∈ Icc (-1 : ℝ) 1, f (-t) = f t := fun t _ ↦ by
    dsimp only [f]; rw [Polynomial.gegenbauerPoly_eval_neg, Real.cosh_neg]; norm_num
  have h1 : IntervalIntegrable (fun t : ℝ ↦
      (Polynomial.gegenbauerPoly ℝ (1 / 2) 2).eval t * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2))
      volume (-1) 1 := by
    simpa using (Polynomial.gegenbauerPoly ℝ (1 / 2) 2).continuous.intervalIntegrable (-1) 1
  have h2 : IntervalIntegrable (fun t : ℝ ↦
      ((1 / 10 : ℝ) * Real.cosh t) * (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2)) volume (-1) 1 := by
    simpa using (by fun_prop : Continuous fun t : ℝ ↦ (1 / 10 : ℝ) * Real.cosh t).intervalIntegrable
      (-1) 1
  have hcoeff_even (n : ℕ) : 0 < Polynomial.gegenbauerCoeff (1 / 2 : ℝ) f (2 * n) := by
    dsimp only [f]
    rw [Polynomial.gegenbauerCoeff_add _ h1 h2, Polynomial.gegenbauerCoeff_gegenbauerPoly
      (by norm_num), Polynomial.gegenbauerCoeff_const_mul]
    have hc := gegenbauerCoeff_cosh_two_mul_pos_half n
    split_ifs <;> linarith
  have hnn : ∀ m : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (1 / 2 : ℝ) f m := fun m ↦ by
    rcases Nat.even_or_odd m with ⟨n, rfl⟩ | hod
    · rw [← two_mul]; exact (hcoeff_even n).le
    · exact (Polynomial.gegenbauerCoeff_eq_zero_of_even_odd (1 / 2 : ℝ) heven hod).ge
  have hsph := (isPosDefOnDomain_sphere_iff (d := 2) (by omega) f).mpr
    ⟨hcont, by simpa only [show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num] using hnn⟩
  have hnot : ¬ IsPosDefOnDomain (conicSurfaceCosDist 2) f := by
    rw [isPosDefOnDomain_iff_sum_nonneg (conicSurfaceCosDist_symm 2)]
    rintro ⟨-, hsum⟩
    have hq := hsum 4 conicFourPt conicFourPt_injective ![1, -1, 1, -1]
    have hsplit : ∑ i : Fin 4, ∑ j : Fin 4, (![1, -1, 1, -1] : Fin 4 → ℝ) i *
          f (conicSurfaceCosDist 2 (conicFourPt i) (conicFourPt j)) * ![1, -1, 1, -1] j =
        (∑ i : Fin 4, ∑ j : Fin 4, (![1, -1, 1, -1] : Fin 4 → ℝ) i *
          (Polynomial.gegenbauerPoly ℝ (1 / 2) 2).eval
            (conicSurfaceCosDist 2 (conicFourPt i) (conicFourPt j)) * ![1, -1, 1, -1] j) +
        (1 / 10 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, (![1, -1, 1, -1] : Fin 4 → ℝ) i *
          Real.cosh (conicSurfaceCosDist 2 (conicFourPt i) (conicFourPt j)) *
          ![1, -1, 1, -1] j := by
      simp only [f, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
    rw [hsplit, conicFourPt_quadForm (fun u ↦ (Polynomial.gegenbauerPoly ℝ (1 / 2) 2).eval u),
      conicFourPt_quadForm Real.cosh, conicFourPt_legendre_two_val] at hq
    have h14 : (1.4 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hq_exp : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have h34 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      rw [Real.exp_neg] at h34
      have hi := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 3 / 4) (Real.exp_pos _)).mp h34
      norm_num at hi; exact hi
    have h1exp : Real.exp 1 ≤ 256 / 81 := by
      have h := pow_le_pow_left₀ (Real.exp_pos _).le hq_exp 4
      rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg] at h12
      have hi := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) (Real.exp_pos _)).mp h12
      norm_num at hi; exact hi
    have hcosh1 : Real.cosh 1 ≤ 337 / 162 := by
      rw [Real.cosh_eq]; have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num); linarith
    have hcosh_half : Real.cosh (1 / 2 : ℝ) ≤ 3 / 2 := by
      rw [Real.cosh_eq]
      have : Real.exp (-1 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num); linarith
    have hcosh_adj : (1 : ℝ) ≤ Real.cosh (Real.sqrt 2 / 4 + 1 / 2) := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp (Real.sqrt 2 / 4 + 1 / 2),
        Real.add_one_le_exp (-(Real.sqrt 2 / 4 + 1 / 2))]
    linarith
  exact ⟨hcont, heven, hsph, hcoeff_even, hnot, fun hspd ↦ hnot hspd.isPosDefOnDomain⟩

/-- **Repaired $\Phi$ theorem on any half-cone sector** `conicHalfSector u`. -/
theorem isPosDefOnDomain_conicHalfSector_of_gegenbauerCoeff_nonneg
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (1 / 2 : ℝ) f n) :
    IsPosDefOnDomain (fun p q : conicHalfSector u ↦
      conicSurfaceCosDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f := by
  rw [isPosDefOnDomain_congr_equiv
    (cosDist₂ := fun ξ η : sphereQuadrant 2 1 ↦
      ⟪(ξ.1 : EuclideanSpace ℝ (Fin 3)), (η.1 : EuclideanSpace ℝ (Fin 3))⟫)
    (conicHalfSectorEquiv u) (inner_conicHalfSectorEquiv u)]
  exact isPosDefOnDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg (d := 2) (by omega) 1 hf
    (by simpa only [show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num] using hnn)

/-- **Repaired geodesic $\Phi$ theorem on any half-cone sector** `conicHalfSector u`. -/
theorem isPosDefOnDistDomain_conicHalfSector_of_gegenbauerCoeff_nonneg
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (1 / 2 : ℝ) f n) :
    IsPosDefOnDistDomain (fun p q : conicHalfSector u ↦
      conicSurfaceDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f :=
  (isPosDefOnDistDomain_iff_of_eq_arccos
    (cosDist := fun p q : conicHalfSector u ↦ conicSurfaceCosDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
    (fun p q ↦ conicSurfaceCosDist_mem_Icc 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
    (fun p q ↦ conicSurfaceDist_def 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f).mpr
    (isPosDefOnDomain_conicHalfSector_of_gegenbauerCoeff_nonneg u hf hnn)

private lemma even_gegenbauer_coeff_bridge {f : ℝ → ℝ} {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 ≤ a n)
    (hsum : Summable (fun n : ℕ ↦ a n * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval 1))
    (hhas : ∀ t ∈ Icc (-1 : ℝ) 1, HasSum (fun n : ℕ ↦
      a n * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval t) (f t)) :
    ContinuousOn f (Icc (-1 : ℝ) 1) ∧
      (∀ m : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (1 / 2 : ℝ) f m) ∧
      (∀ n : ℕ, Polynomial.gegenbauerCoeff (1 / 2 : ℝ) f (2 * n) = a n) ∧
      (∀ n : ℕ, Polynomial.gegenbauerCoeff (1 / 2 : ℝ) f (2 * n + 1) = 0) := by
  let b : ℕ → ℝ := fun m ↦ if Even m then a (m / 2) else 0
  have hb_nn (m : ℕ) : 0 ≤ b m := by
    dsimp only [b]; split_ifs
    · exact ha _
    · exact le_rfl
  have h2_inj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun x y h ↦ by dsimp at h; omega
  have hsum_b : Summable (fun m : ℕ ↦
      |b m| * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) m).eval 1) := by
    refine (h2_inj.summable_iff fun m hm ↦ ?_).mp (hsum.congr fun n ↦ by
      simp [b, abs_of_nonneg (ha n)])
    simp only [Set.mem_range, not_exists] at hm
    simp [b, show ¬ Even m from fun ⟨k, hk⟩ ↦ hm k (by omega)]
  have hhas_b (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      HasSum (fun m : ℕ ↦ b m * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) m).eval t) (f t) := by
    refine (h2_inj.hasSum_iff fun m hm ↦ ?_).mp ((hhas t ht).congr_fun fun n ↦ by simp [b])
    simp only [Set.mem_range, not_exists] at hm
    simp [b, show ¬ Even m from fun ⟨k, hk⟩ ↦ hm k (by omega)]
  have hser := (Polynomial.tendstoUniformlyOn_gegenbauer_series (by norm_num : (0 : ℝ) < 1 / 2)
    hsum_b).2
  have hf_eq : Set.EqOn (fun t ↦ ∑' m : ℕ, b m * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) m).eval t)
      f (Icc (-1 : ℝ) 1) := fun t ht ↦ (hhas_b t ht).tsum_eq
  have hcoeff_eq (m : ℕ) : Polynomial.gegenbauerCoeff (1 / 2 : ℝ) f m = b m := by
    have h1 := hser.2 m
    rw [Polynomial.gegenbauerCoeff_def]
    rw [Polynomial.gegenbauerCoeff_def] at h1; rw [← h1]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    rw [← hf_eq ht]
  refine ⟨hser.1.congr fun t ht ↦ (hf_eq ht).symm, fun m ↦ (hcoeff_eq m).symm ▸ hb_nn m,
    fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [hcoeff_eq]; dsimp only [b]; rw [ite_eq_left (even_two_mul n), Nat.mul_div_right n two_pos]
  · rw [hcoeff_eq]; dsimp only [b]; rw [ite_eq_right (Nat.not_even_two_mul_add_one n)]

/-- **Repaired even-series $\Phi$ theorem on any half-cone sector** `conicHalfSector u`. -/
theorem isPosDefOnDomain_conicHalfSector_of_even_hasSum
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {f : ℝ → ℝ} {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 ≤ a n)
    (hsum : Summable (fun n : ℕ ↦ a n * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval 1))
    (hhas : ∀ t ∈ Icc (-1 : ℝ) 1, HasSum (fun n : ℕ ↦
      a n * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval t) (f t)) :
    IsPosDefOnDomain (fun p q : conicHalfSector u ↦
      conicSurfaceCosDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f := by
  obtain ⟨hf, hnn, -, -⟩ := even_gegenbauer_coeff_bridge ha hsum hhas
  exact isPosDefOnDomain_conicHalfSector_of_gegenbauerCoeff_nonneg u hf hnn

/-- **Repaired $\mathrm{S}\Phi$ characterization on any half-cone sector** `conicHalfSector u`. -/
theorem isStrictlyPosDefOnDomain_conicHalfSector_iff
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (1 / 2 : ℝ) f n) :
    IsStrictlyPosDefOnDomain (fun p q : conicHalfSector u ↦
        conicSurfaceCosDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff (1 / 2 : ℝ) f n}.Infinite := by
  rw [isStrictlyPosDefOnDomain_congr_equiv
    (cosDist₂ := fun ξ η : sphereQuadrant 2 1 ↦
      ⟪(ξ.1 : EuclideanSpace ℝ (Fin 3)), (η.1 : EuclideanSpace ℝ (Fin 3))⟫)
    (conicHalfSectorEquiv u) (inner_conicHalfSectorEquiv u)]
  simpa only [show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num] using
    isStrictlyPosDefOnDomain_sphereQuadrant_one_iff (d := 2) (by omega) hf
      (by simpa only [show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num] using hnn)

/-- **Repaired geodesic $\mathrm{S}\Phi$ characterization on any half-cone sector**. -/
theorem isStrictlyPosDefOnDistDomain_conicHalfSector_iff
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (1 / 2 : ℝ) f n) :
    IsStrictlyPosDefOnDistDomain (fun p q : conicHalfSector u ↦
        conicSurfaceDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff (1 / 2 : ℝ) f n}.Infinite :=
  (isStrictlyPosDefOnDistDomain_iff_of_eq_arccos
    (cosDist := fun p q : conicHalfSector u ↦ conicSurfaceCosDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
    (fun p q ↦ conicSurfaceCosDist_mem_Icc 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
    (fun p q ↦ conicSurfaceDist_def 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f).trans
    (isStrictlyPosDefOnDomain_conicHalfSector_iff u hf hnn)

/-- **Repaired even-series $\mathrm{S}\Phi$ theorem on any half-cone sector** `conicHalfSector u`.
-/
theorem isStrictlyPosDefOnDomain_conicHalfSector_even_hasSum_iff
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {f : ℝ → ℝ} {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 ≤ a n)
    (hsum : Summable (fun n : ℕ ↦ a n * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval 1))
    (hhas : ∀ t ∈ Icc (-1 : ℝ) 1, HasSum (fun n : ℕ ↦
      a n * (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval t) (f t)) :
    IsStrictlyPosDefOnDomain (fun p q : conicHalfSector u ↦
        conicSurfaceCosDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      {n : ℕ | 0 < a n}.Infinite := by
  obtain ⟨hf, hnn, hev, hod⟩ := even_gegenbauer_coeff_bridge ha hsum hhas
  rw [isStrictlyPosDefOnDomain_conicHalfSector_iff u hf hnn]
  have hset : {m : ℕ | 0 < Polynomial.gegenbauerCoeff (1 / 2 : ℝ) f m} =
      (fun n : ℕ ↦ 2 * n) '' {n : ℕ | 0 < a n} := by
    ext m; rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · simp only [← two_mul, Set.mem_ofPred_eq, Set.mem_image, hev]
      exact ⟨fun h ↦ ⟨n, h, rfl⟩, fun ⟨k, hk, heq⟩ ↦ by rwa [show n = k by omega]⟩
    · simp only [Set.mem_ofPred_eq, hod, lt_self_iff_false, Set.mem_image, false_iff, not_exists,
        not_and]; intro k _ heq; omega
  rw [hset]; exact Set.infinite_image_iff fun x _ y _ h ↦ by omega

/-- **Positive witness on `conicHalfSector u`**: `Real.cosh` lies in $\mathrm{S}\Phi$ on every
half-cone sector. -/
theorem isStrictlyPosDefOnDomain_cosh_conicHalfSector
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    IsStrictlyPosDefOnDomain (fun p q : conicHalfSector u ↦
      conicSurfaceCosDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) Real.cosh := by
  have hnn (n : ℕ) : 0 ≤ Polynomial.gegenbauerCoeff (1 / 2 : ℝ) Real.cosh n := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hod
    · rw [← two_mul]; exact (gegenbauerCoeff_cosh_two_mul_pos_half k).le
    · exact (Polynomial.gegenbauerCoeff_eq_zero_of_even_odd (1 / 2 : ℝ)
        (fun t _ ↦ Real.cosh_neg t) hod).ge
  refine (isStrictlyPosDefOnDomain_conicHalfSector_iff u Real.continuous_cosh.continuousOn
    hnn).mpr ?_
  exact Set.infinite_coe_iff.mp (Infinite.of_injective (fun k : ℕ ↦
    ⟨2 * k, gegenbauerCoeff_cosh_two_mul_pos_half k⟩)
    fun a b h ↦ by have h' := congrArg Subtype.val h; change 2 * a = 2 * b at h'; omega)

/-- Upper rim $\{ (x, t) \in \mathbb{V}_0^3 : t = 1 \}$ of the conic surface. -/
@[expose] def conicRim : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {p ∈ conicSurface 2 | p.2 = 1}

theorem conicRim_def : conicRim = {p ∈ conicSurface 2 | p.2 = 1} := rfl
@[simp, grind =] theorem mem_conicRim {p : EuclideanSpace ℝ (Fin 2) × ℝ} :
    p ∈ conicRim ↔ p ∈ conicSurface 2 ∧ p.2 = 1 := Iff.rfl

/-- On the full rim `conicRim`, `conicSurfaceCosDist 2 p q` equals
`|⟪conicLiftSphere p, conicLiftSphere q⟫|`. -/
theorem conicSurfaceCosDist_eq_abs_inner_conicLiftSphere_on_rim (p q : conicRim) :
    conicSurfaceCosDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ =
      |⟪((conicLiftSphere ⟨p.1, p.2.1⟩).1 : EuclideanSpace ℝ (Fin 3)),
        ((conicLiftSphere ⟨q.1, q.2.1⟩).1 : EuclideanSpace ℝ (Fin 3))⟫| := by
  have hsub := sqrt_half_mul_sqrt_half (conicSurface_snd_sub_nonneg ⟨p.1, p.2.1⟩)
    (conicSurface_snd_sub_nonneg ⟨q.1, q.2.1⟩)
  have hadd := sqrt_half_mul_sqrt_half (conicSurface_snd_add_nonneg ⟨p.1, p.2.1⟩)
    (conicSurface_snd_add_nonneg ⟨q.1, q.2.1⟩)
  have hp2 : Real.sqrt (1 - (⟨p.1, p.2.1⟩ : conicSurface 2).1.2) = 0 := by
    change Real.sqrt (1 - p.1.2) = 0; rw [p.2.2, sub_self, Real.sqrt_zero]
  have hq2 : Real.sqrt (1 - (⟨q.1, q.2.1⟩ : conicSurface 2).1.2) = 0 := by
    change Real.sqrt (1 - q.1.2) = 0; rw [q.2.2, sub_self, Real.sqrt_zero]
  have hin : ⟪((conicLiftSphere ⟨p.1, p.2.1⟩).1 : EuclideanSpace ℝ (Fin 3)),
        ((conicLiftSphere ⟨q.1, q.2.1⟩).1 : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 =
      (p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [coe_conicLiftSphere_zero, coe_conicLiftSphere_one, coe_conicLiftSphere_two,
      RCLike.inner_apply, conj_trivial]
    rw [hp2, hq2, zero_mul, add_zero]
    rw [show (Real.sqrt ((q.1.2 - q.1.1 0) / 2) * (if 0 ≤ q.1.1 1 then (1 : ℝ) else -1) *
          (Real.sqrt ((p.1.2 - p.1.1 0) / 2) * (if 0 ≤ p.1.1 1 then (1 : ℝ) else -1)) +
          Real.sqrt ((q.1.2 + q.1.1 0) / 2) * Real.sqrt ((p.1.2 + p.1.1 0) / 2)) ^ 2 =
        ((Real.sqrt ((p.1.2 - p.1.1 0) / 2) * Real.sqrt ((q.1.2 - q.1.1 0) / 2)) *
          ((if 0 ≤ p.1.1 1 then (1 : ℝ) else -1) * (if 0 ≤ q.1.1 1 then (1 : ℝ) else -1)) +
          Real.sqrt ((p.1.2 + p.1.1 0) / 2) * Real.sqrt ((q.1.2 + q.1.1 0) / 2)) ^ 2 by ring,
      hsub, hadd]
    have hsq := conicSurface_sq_identity ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩
    dsimp only at hsq; rw [← hsq]; ring
  rw [conicSurfaceCosDist_def, ← hin, Real.sqrt_sq_eq_abs, hp2, zero_mul, add_zero]

/-- **Full-rim $\Phi$ theorem**: every even function in $\Phi(\mathbb{S}^2)$ belongs to
$\Phi(\mathrm{conicRim})$. -/
theorem isPosDefOnDomain_conicRim_of_even {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (heven : ∀ t ∈ Icc (-1 : ℝ) 1, f (-t) = f t)
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (1 / 2 : ℝ) f n) :
    IsPosDefOnDomain (fun p q : conicRim ↦
      conicSurfaceCosDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f := by
  have hsph := (isPosDefOnDomain_sphere_iff (d := 2) (by omega) f).mpr
    ⟨hf, by simpa only [show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num] using hnn⟩
  have hf_even_abs (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : f |t| = f t := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, heven t ht]
  rw [isPosDefOnDomain_iff_posSemidef]; refine ⟨hf, ?_⟩
  have hsub := hsph.posSemidef.submatrix (fun p : conicRim ↦ (conicLiftSphere ⟨p.1, p.2.1⟩).1)
  have heq : (fun p q : conicRim ↦ f (conicSurfaceCosDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)) =
      Matrix.submatrix (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        f ⟪(ξ : EuclideanSpace ℝ (Fin 3)), (η : EuclideanSpace ℝ (Fin 3))⟫)
        (fun p : conicRim ↦ (conicLiftSphere ⟨p.1, p.2.1⟩).1)
        (fun p : conicRim ↦ (conicLiftSphere ⟨p.1, p.2.1⟩).1) := by
    ext p q
    change f (conicSurfaceCosDist 2 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) =
      f ⟪((conicLiftSphere ⟨p.1, p.2.1⟩).1 : EuclideanSpace ℝ (Fin 3)),
        ((conicLiftSphere ⟨q.1, q.2.1⟩).1 : EuclideanSpace ℝ (Fin 3))⟫
    rw [conicSurfaceCosDist_eq_abs_inner_conicLiftSphere_on_rim]
    refine hf_even_abs _ ?_; rw [mem_Icc, ← abs_le]
    simpa only [mem_sphere_zero_iff_norm.mp (conicLiftSphere ⟨p.1, p.2.1⟩).1.2,
      mem_sphere_zero_iff_norm.mp (conicLiftSphere ⟨q.1, q.2.1⟩).1.2, mul_one] using
      abs_real_inner_le_norm ((conicLiftSphere ⟨p.1, p.2.1⟩).1 : EuclideanSpace ℝ (Fin 3))
        ((conicLiftSphere ⟨q.1, q.2.1⟩).1 : EuclideanSpace ℝ (Fin 3))
  rwa [heq]

end ConicSurfacePDF

end Papers.arxiv_2204_05696

end
