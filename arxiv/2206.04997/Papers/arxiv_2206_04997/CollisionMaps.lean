module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. D. Anderson, "Dynamics of a Rotated
   Orthogonal Gravitational Wedge Billiard", arXiv:2206.04997 (v1),
   https://arxiv.org/abs/2206.04997, DOI: https://doi.org/10.1142/S0218127423501365. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04997.Hamiltonian

/-!
# Collision Maps for the Rotated Orthogonal Wedge Billiard

Derivation of the elastic wall collision maps from parabolic free flight and specular reflection
on `Plane × Plane`, linking `reflectWallA` and `reflectWallB` to `Dynamics.reflectionMatrix` from
`PaperLib.Dynamics.Billiard.PolygonalUnfolding`. Sign-convention discrepancies are in
`Papers.arxiv_2206_04997.CounterexamplesGeometry`, and fixed-point and $\theta = \pi / 4$
self-retracing orbit results are in `Papers.arxiv_2206_04997.FixedPoints`.

## Main declarations

- `erW_ne_zero`, `eθW_ne_zero`, `reflectWallA`, `reflectWallB`,
  `reflectWallA_eq_toEuclideanLin_reflectionMatrix`,
  `reflectWallB_eq_toEuclideanLin_reflectionMatrix`: wall reflections via
  `Dynamics.reflectionMatrix`.
- `energy`, `freeFlightPos`, `freeFlightVel`: dimensionless energy and parabolic free flight.
- `mapFA`, `mapGAInward`, `mapGAStrictR`, `mapFBInward`, `mapFBStrictR`, `mapGBInward`,
  `mapGBStrictR`, `printedGB`: algebraic collision maps in inward-normal and $\mathcal{B}_R$
  coordinates, plus printed $G_B$.
- `freeFlight_mapFA`, `freeFlight_mapFB`, `freeFlight_mapGA`, `freeFlight_mapGB`,
  `freeFlight_mapFA_witness`: phase-space derivations and a non-degenerate witness on
  `Plane × Plane`.

## Source correspondence

Corresponds to `manuscript_rowb_arxiv.tex` (`arXiv:2206.04997`),
Section 2.2, eqs (2)–(5); see `Papers/arxiv_2206_04997/README.md`.
-/

@[expose] public section

open scoped Real InnerProductSpace

namespace Papers.arxiv_2206_04997

section ReflectionsAndFlight

/-- Elastic specular reflection across `wallA θ`, reversing the normal component along `eθW θ`
while preserving the tangential component along `erW θ`. -/
noncomputable def reflectWallA (θ : ℝ) (p : Plane) : Plane :=
  p - (2 * ⟪p, eθW θ⟫_ℝ) • eθW θ

/-- Elastic specular reflection across `wallB θ`, reversing the normal component along `erW θ`
while preserving the tangential component along `eθW θ`. -/
noncomputable def reflectWallB (θ : ℝ) (p : Plane) : Plane :=
  p - (2 * ⟪p, erW θ⟫_ℝ) • erW θ

lemma reflectWallA_def (θ : ℝ) (p : Plane) :
    reflectWallA θ p = p - (2 * ⟪p, eθW θ⟫_ℝ) • eθW θ := rfl
lemma reflectWallB_def (θ : ℝ) (p : Plane) :
    reflectWallB θ p = p - (2 * ⟪p, erW θ⟫_ℝ) • erW θ := rfl

private lemma basisW_repr_zero_eq_inner (θ : ℝ) (v : Plane) :
    (basisW θ).repr v 0 = ⟪v, erW θ⟫_ℝ := by
  rw [OrthonormalBasis.repr_apply_apply, basisW_zero, real_inner_comm]
private lemma basisW_repr_one_eq_inner (θ : ℝ) (v : Plane) :
    (basisW θ).repr v 1 = ⟪v, eθW θ⟫_ℝ := by
  rw [OrthonormalBasis.repr_apply_apply, basisW_one, real_inner_comm]
private lemma plane_ext_basisW {θ : ℝ} {u v : Plane}
    (h0 : (basisW θ).repr u 0 = (basisW θ).repr v 0)
    (h1 : (basisW θ).repr u 1 = (basisW θ).repr v 1) : u = v := by
  apply (basisW θ).repr.injective; ext i; fin_cases i <;> assumption

/-- The unit tangent vector `erW θ` along `wallA θ` is nonzero. -/
lemma erW_ne_zero (θ : ℝ) : erW θ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_erW]; exact one_ne_zero)

/-- The unit tangent vector `eθW θ` along `wallB θ` is nonzero. -/
lemma eθW_ne_zero (θ : ℝ) : eθW θ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_eθW]; exact one_ne_zero)

/-- Specular reflection across `wallA θ` agrees with `Dynamics.reflectionMatrix (erW θ)`. -/
theorem reflectWallA_eq_toEuclideanLin_reflectionMatrix (θ : ℝ) (p : Plane) :
    reflectWallA θ p = Matrix.toEuclideanLin (Dynamics.reflectionMatrix (erW θ)) p := by
  rw [Dynamics.toEuclideanLin_reflectionMatrix (erW_ne_zero θ), norm_erW, one_pow, div_one,
    reflectWallA_def]
  have hp := plane_eq_inner_erW_eθW θ p
  conv_lhs => lhs; rw [hp]
  conv_rhs => rhs; rw [hp]
  module

/-- Specular reflection across `wallB θ` agrees with `Dynamics.reflectionMatrix (eθW θ)`. -/
theorem reflectWallB_eq_toEuclideanLin_reflectionMatrix (θ : ℝ) (p : Plane) :
    reflectWallB θ p = Matrix.toEuclideanLin (Dynamics.reflectionMatrix (eθW θ)) p := by
  rw [Dynamics.toEuclideanLin_reflectionMatrix (eθW_ne_zero θ), norm_eθW, one_pow, div_one,
    reflectWallB_def]
  have hp := plane_eq_inner_erW_eθW θ p
  conv_lhs => lhs; rw [hp]
  conv_rhs => rhs; rw [hp]
  module

@[simp, grind =] lemma inner_reflectWallA_erW (θ : ℝ) (p : Plane) :
    ⟪reflectWallA θ p, erW θ⟫_ℝ = ⟪p, erW θ⟫_ℝ := by
  rw [reflectWallA_def, inner_sub_left, real_inner_smul_left, inner_eθW_erW]; ring
@[simp, grind =] lemma inner_reflectWallA_eθW (θ : ℝ) (p : Plane) :
    ⟪reflectWallA θ p, eθW θ⟫_ℝ = -⟪p, eθW θ⟫_ℝ := by
  rw [reflectWallA_def, inner_sub_left, real_inner_smul_left, inner_eθW_self]; ring
lemma basisW_repr_reflectWallA_zero (θ : ℝ) (p : Plane) :
    (basisW θ).repr (reflectWallA θ p) 0 = (basisW θ).repr p 0 := by
  rw [basisW_repr_zero_eq_inner, inner_reflectWallA_erW, ← basisW_repr_zero_eq_inner]
lemma basisW_repr_reflectWallA_one (θ : ℝ) (p : Plane) :
    (basisW θ).repr (reflectWallA θ p) 1 = -(basisW θ).repr p 1 := by
  rw [basisW_repr_one_eq_inner, inner_reflectWallA_eθW, ← basisW_repr_one_eq_inner]

/-- `reflectWallA θ` is an involution. -/
@[simp] lemma reflectWallA_involutive (θ : ℝ) (p : Plane) :
    reflectWallA θ (reflectWallA θ p) = p :=
  plane_ext_basisW (by rw [basisW_repr_reflectWallA_zero, basisW_repr_reflectWallA_zero])
    (by rw [basisW_repr_reflectWallA_one, basisW_repr_reflectWallA_one, neg_neg])

@[simp, grind =] lemma inner_reflectWallB_erW (θ : ℝ) (p : Plane) :
    ⟪reflectWallB θ p, erW θ⟫_ℝ = -⟪p, erW θ⟫_ℝ := by
  rw [reflectWallB_def, inner_sub_left, real_inner_smul_left, inner_erW_self]; ring
@[simp, grind =] lemma inner_reflectWallB_eθW (θ : ℝ) (p : Plane) :
    ⟪reflectWallB θ p, eθW θ⟫_ℝ = ⟪p, eθW θ⟫_ℝ := by
  rw [reflectWallB_def, inner_sub_left, real_inner_smul_left, inner_erW_eθW]; ring
lemma basisW_repr_reflectWallB_zero (θ : ℝ) (p : Plane) :
    (basisW θ).repr (reflectWallB θ p) 0 = -(basisW θ).repr p 0 := by
  rw [basisW_repr_zero_eq_inner, inner_reflectWallB_erW, ← basisW_repr_zero_eq_inner]
lemma basisW_repr_reflectWallB_one (θ : ℝ) (p : Plane) :
    (basisW θ).repr (reflectWallB θ p) 1 = (basisW θ).repr p 1 := by
  rw [basisW_repr_one_eq_inner, inner_reflectWallB_eθW, ← basisW_repr_one_eq_inner]
lemma basisBInward_repr_reflectWallB_zero (θ : ℝ) (p : Plane) :
    (basisBInward θ).repr (reflectWallB θ p) 0 = (basisBInward θ).repr p 0 := by
  rw [basisBInward_repr_zero, basisW_repr_reflectWallB_one, ← basisBInward_repr_zero]
lemma basisBInward_repr_reflectWallB_one (θ : ℝ) (p : Plane) :
    (basisBInward θ).repr (reflectWallB θ p) 1 = -(basisBInward θ).repr p 1 := by
  rw [basisBInward_repr_one, basisW_repr_reflectWallB_zero, ← basisBInward_repr_one]
lemma basisR_pi_sub_repr_reflectWallB_zero (θ : ℝ) (p : Plane) :
    (basisR (Real.pi - θ)).repr (reflectWallB θ p) 0 = (basisR (Real.pi - θ)).repr p 0 := by
  rw [basisR_pi_sub_repr_zero, basisW_repr_reflectWallB_one, ← basisR_pi_sub_repr_zero]
lemma basisR_pi_sub_repr_reflectWallB_one (θ : ℝ) (p : Plane) :
    (basisR (Real.pi - θ)).repr (reflectWallB θ p) 1 = -(basisR (Real.pi - θ)).repr p 1 := by
  rw [basisR_pi_sub_repr_one, basisW_repr_reflectWallB_zero, basisR_pi_sub_repr_one]

/-- `reflectWallB θ` is an involution. -/
@[simp] lemma reflectWallB_involutive (θ : ℝ) (p : Plane) :
    reflectWallB θ (reflectWallB θ p) = p :=
  plane_ext_basisW (by rw [basisW_repr_reflectWallB_zero, basisW_repr_reflectWallB_zero, neg_neg])
    (by rw [basisW_repr_reflectWallB_one, basisW_repr_reflectWallB_one])

/-- Composing `reflectWallA θ` and `reflectWallB θ` negates momentum. -/
@[simp] lemma reflectWallA_reflectWallB (θ : ℝ) (p : Plane) :
    reflectWallA θ (reflectWallB θ p) = -p :=
  plane_ext_basisW
    (by rw [basisW_repr_reflectWallA_zero, basisW_repr_reflectWallB_zero, map_neg, PiLp.neg_apply])
    (by rw [basisW_repr_reflectWallA_one, basisW_repr_reflectWallB_one, map_neg, PiLp.neg_apply])

/-- Composing `reflectWallB θ` and `reflectWallA θ` negates momentum. -/
@[simp] lemma reflectWallB_reflectWallA (θ : ℝ) (p : Plane) :
    reflectWallB θ (reflectWallA θ p) = -p :=
  plane_ext_basisW
    (by rw [basisW_repr_reflectWallB_zero, basisW_repr_reflectWallA_zero, map_neg, PiLp.neg_apply])
    (by rw [basisW_repr_reflectWallB_one, basisW_repr_reflectWallA_one, map_neg, PiLp.neg_apply])

/-- Squared norm of `p` expressed in $\mathcal{B}_W(\theta)$ coordinates. -/
lemma norm_sq_eq_basisW (θ : ℝ) (p : Plane) :
    ‖p‖ ^ 2 = (basisW θ).repr p 0 ^ 2 + (basisW θ).repr p 1 ^ 2 := by
  have hnorm : ‖(basisW θ).repr p‖ ^ 2 = ‖p‖ ^ 2 := by rw [(basisW θ).repr.norm_map p]
  rw [← hnorm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma norm_sq_reflectWallA (θ : ℝ) (p : Plane) : ‖reflectWallA θ p‖ ^ 2 = ‖p‖ ^ 2 := by
  rw [norm_sq_eq_basisW θ, basisW_repr_reflectWallA_zero, basisW_repr_reflectWallA_one, neg_sq,
    ← norm_sq_eq_basisW θ p]
@[simp] lemma norm_reflectWallA (θ : ℝ) (p : Plane) : ‖reflectWallA θ p‖ = ‖p‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_reflectWallA θ p)
lemma norm_sq_reflectWallB (θ : ℝ) (p : Plane) : ‖reflectWallB θ p‖ ^ 2 = ‖p‖ ^ 2 := by
  rw [norm_sq_eq_basisW θ, basisW_repr_reflectWallB_zero, basisW_repr_reflectWallB_one, neg_sq,
    ← norm_sq_eq_basisW θ p]
@[simp] lemma norm_reflectWallB (θ : ℝ) (p : Plane) : ‖reflectWallB θ p‖ = ‖p‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_reflectWallB θ p)

/-- Dimensionless Hamiltonian energy `H(q, p) = billiardH (q, p)`. -/
noncomputable def energy (q p : Plane) : ℝ := billiardH (q, p)
lemma energy_def (q p : Plane) : energy q p = ‖p‖ ^ 2 / 2 + q 1 := rfl
lemma energy_eq_billiardH (q p : Plane) : energy q p = billiardH (q, p) := rfl

/-- Energy expressed in $\mathcal{B}_W(\theta)$ coordinates. -/
lemma energy_eq_basisW (θ : ℝ) (q p : Plane) :
    energy q p = ((basisW θ).repr p 0 ^ 2 + (basisW θ).repr p 1 ^ 2) / 2 +
        ((basisW θ).repr q 0 * Real.cos θ + (basisW θ).repr q 1 * Real.sin θ) := by
  rw [energy_def, norm_sq_eq_basisW θ p, plane_coord_one_eq_wedgeCoords θ q]
  simp only [basisW_repr_zero_eq_inner, basisW_repr_one_eq_inner]

/-- Energy expressed in `basisBInward θ` coordinates. -/
lemma energy_eq_basisBInward (θ : ℝ) (q p : Plane) :
    energy q p = ((basisBInward θ).repr p 0 ^ 2 + (basisBInward θ).repr p 1 ^ 2) / 2 +
        ((basisBInward θ).repr q 0 * Real.sin θ + (basisBInward θ).repr q 1 * Real.cos θ) := by
  rw [energy_eq_basisW θ q p, basisBInward_repr_zero, basisBInward_repr_one,
    basisBInward_repr_zero, basisBInward_repr_one]; ring

@[simp] lemma energy_reflectWallA (θ : ℝ) (q p : Plane) : energy q (reflectWallA θ p) =
  energy q p :=
  by simp [energy_def]
@[simp] lemma energy_reflectWallB (θ : ℝ) (q p : Plane) : energy q (reflectWallB θ p) =
  energy q p :=
  by simp [energy_def]

/-- Parabolic position evolution `(freeFlight t q p).1` under constant downward gravity. -/
noncomputable def freeFlightPos (q p : Plane) (t : ℝ) : Plane := (freeFlight t q p).1
/-- Linear velocity evolution `(freeFlight t q p).2` under constant downward gravity. -/
noncomputable def freeFlightVel (p : Plane) (t : ℝ) : Plane := (freeFlight t 0 p).2
lemma freeFlightPos_def (q p : Plane) (t : ℝ) :
    freeFlightPos q p t = q + t • p + (t ^ 2 / 2) • gravityC := rfl
lemma freeFlightVel_def (p : Plane) (t : ℝ) : freeFlightVel p t = p + t • gravityC := rfl
lemma freeFlight_eq_pos_vel (t : ℝ) (q p : Plane) :
    freeFlight t q p = (freeFlightPos q p t, freeFlightVel p t) := rfl
@[simp] lemma freeFlightPos_zero (q p : Plane) : freeFlightPos q p 0 = q := by
  simp [freeFlightPos_def]
@[simp] lemma freeFlightVel_zero (p : Plane) : freeFlightVel p 0 = p := by simp [freeFlightVel_def]

lemma basisW_repr_freeFlightPos_zero (θ : ℝ) (q p : Plane) (t : ℝ) :
    (basisW θ).repr (freeFlightPos q p t) 0 =
      (basisW θ).repr q 0 + t * (basisW θ).repr p 0 - (t ^ 2 / 2) * Real.cos θ := by
  simp [freeFlightPos_def]; ring
lemma basisW_repr_freeFlightPos_one (θ : ℝ) (q p : Plane) (t : ℝ) :
    (basisW θ).repr (freeFlightPos q p t) 1 =
      (basisW θ).repr q 1 + t * (basisW θ).repr p 1 - (t ^ 2 / 2) * Real.sin θ := by
  simp [freeFlightPos_def]; ring
lemma basisW_repr_freeFlightVel_zero (θ : ℝ) (p : Plane) (t : ℝ) :
    (basisW θ).repr (freeFlightVel p t) 0 = (basisW θ).repr p 0 - t * Real.cos θ := by
  simp [freeFlightVel_def]; ring
lemma basisW_repr_freeFlightVel_one (θ : ℝ) (p : Plane) (t : ℝ) :
    (basisW θ).repr (freeFlightVel p t) 1 = (basisW θ).repr p 1 - t * Real.sin θ := by
  simp [freeFlightVel_def]; ring
lemma basisBInward_repr_freeFlightPos_zero (θ : ℝ) (q p : Plane) (t : ℝ) :
    (basisBInward θ).repr (freeFlightPos q p t) 0 =
      (basisBInward θ).repr q 0 + t * (basisBInward θ).repr p 0 - (t ^ 2 / 2) * Real.sin θ := by
  simp only [basisBInward_repr_zero, basisW_repr_freeFlightPos_one]
lemma basisBInward_repr_freeFlightPos_one (θ : ℝ) (q p : Plane) (t : ℝ) :
    (basisBInward θ).repr (freeFlightPos q p t) 1 =
      (basisBInward θ).repr q 1 + t * (basisBInward θ).repr p 1 - (t ^ 2 / 2) * Real.cos θ := by
  simp only [basisBInward_repr_one, basisW_repr_freeFlightPos_zero]
lemma basisBInward_repr_freeFlightVel_zero (θ : ℝ) (p : Plane) (t : ℝ) :
    (basisBInward θ).repr (freeFlightVel p t) 0 = (basisBInward θ).repr p 0 - t * Real.sin θ := by
  simp only [basisBInward_repr_zero, basisW_repr_freeFlightVel_one]
lemma basisBInward_repr_freeFlightVel_one (θ : ℝ) (p : Plane) (t : ℝ) :
    (basisBInward θ).repr (freeFlightVel p t) 1 = (basisBInward θ).repr p 1 - t * Real.cos θ := by
  simp only [basisBInward_repr_one, basisW_repr_freeFlightVel_zero]

/-- Total energy is conserved along parabolic free flight. -/
@[simp] lemma energy_freeFlight (q p : Plane) (t : ℝ) :
    energy (freeFlightPos q p t) (freeFlightVel p t) = energy q p := by
  rw [energy_def, energy_def, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp [freeFlightPos_def, freeFlightVel_def]; ring

end ReflectionsAndFlight

section AlgebraicCollisionMaps

/-- Same-wall collision map on $\partial\mathcal{Q}_A$ in $\mathcal{B}_W(\theta)$ coordinates. -/
noncomputable def mapFA (θ : ℝ) (uw : ℝ × ℝ) : ℝ × ℝ := (uw.1 - 2 * uw.2 * Real.cot θ, uw.2)

/-- Same-wall collision map on $\partial\mathcal{Q}_B$ in `basisBInward θ`. -/
noncomputable def mapGAInward (θ : ℝ) (uw : ℝ × ℝ) : ℝ × ℝ := (uw.1 - 2 * uw.2 * Real.tan θ, uw.2)

/-- Same-wall collision map on $\partial\mathcal{Q}_B$ in strict $\mathcal{B}_R(\pi - \theta)$
coordinates (matching the printed sign in the source paper). -/
noncomputable def mapGAStrictR (θ : ℝ) (uw : ℝ × ℝ) : ℝ × ℝ := (uw.1 + 2 * uw.2 * Real.tan θ, uw.2)

/-- Cross-wall collision map from $\partial\mathcal{Q}_A$ to $\partial\mathcal{Q}_B$ at energy
`E` in `basisBInward θ` coordinates on $\partial\mathcal{Q}_B$. -/
noncomputable def mapFBInward (E θ : ℝ) (uw : ℝ × ℝ) : ℝ × ℝ :=
  (uw.2 - (uw.1 + Real.sqrt (2 * E - uw.2 ^ 2)) * Real.tan θ, Real.sqrt (2 * E - uw.2 ^ 2))

/-- Cross-wall collision map from $\partial\mathcal{Q}_A$ to $\partial\mathcal{Q}_B$ at energy
`E` in strict $\mathcal{B}_R(\pi - \theta)$ coordinates on $\partial\mathcal{Q}_B$. -/
noncomputable def mapFBStrictR (E θ : ℝ) (uw : ℝ × ℝ) : ℝ × ℝ :=
  (uw.2 - (uw.1 + Real.sqrt (2 * E - uw.2 ^ 2)) * Real.tan θ, -Real.sqrt (2 * E - uw.2 ^ 2))

/-- Cross-wall collision map from $\partial\mathcal{Q}_B$ (`basisBInward θ` coordinates) to
$\partial\mathcal{Q}_A$ (`basisW θ` coordinates) at energy `E`. -/
noncomputable def mapGBInward (E θ : ℝ) (uw : ℝ × ℝ) : ℝ × ℝ :=
  (uw.2 - (uw.1 + Real.sqrt (2 * E - uw.2 ^ 2)) * Real.cot θ, Real.sqrt (2 * E - uw.2 ^ 2))

/-- Cross-wall collision map from $\partial\mathcal{Q}_B$ (strict $\mathcal{B}_R(\pi - \theta)$
coordinates) to $\partial\mathcal{Q}_A$ (`basisW θ` coordinates) at energy `E`. -/
noncomputable def mapGBStrictR (E θ : ℝ) (uw : ℝ × ℝ) : ℝ × ℝ :=
  (-uw.2 - (uw.1 + Real.sqrt (2 * E - uw.2 ^ 2)) * Real.cot θ, Real.sqrt (2 * E - uw.2 ^ 2))

/-- The printed $G_B$ formula from the source paper, recorded for exact comparison with the
physical maps `mapGBInward` and `mapGBStrictR`. -/
noncomputable def printedGB (E θ : ℝ) (uw : ℝ × ℝ) : ℝ × ℝ :=
  (-uw.2 - (uw.1 - Real.sqrt (2 * E - uw.2 ^ 2)) * Real.cot θ, Real.sqrt (2 * E - uw.2 ^ 2))

lemma mapFA_def (θ u w : ℝ) : mapFA θ (u, w) = (u - 2 * w * Real.cot θ, w) := rfl
lemma mapGAInward_def (θ u w : ℝ) : mapGAInward θ (u, w) = (u - 2 * w * Real.tan θ, w) := rfl
lemma mapGAStrictR_def (θ u w : ℝ) : mapGAStrictR θ (u, w) = (u + 2 * w * Real.tan θ, w) := rfl
lemma mapFBInward_def (E θ u w : ℝ) : mapFBInward E θ (u, w) =
    (w - (u + Real.sqrt (2 * E - w ^ 2)) * Real.tan θ, Real.sqrt (2 * E - w ^ 2)) := rfl
lemma mapFBStrictR_def (E θ u w : ℝ) : mapFBStrictR E θ (u, w) =
    (w - (u + Real.sqrt (2 * E - w ^ 2)) * Real.tan θ, -Real.sqrt (2 * E - w ^ 2)) := rfl
lemma mapGBInward_def (E θ u w : ℝ) : mapGBInward E θ (u, w) =
    (w - (u + Real.sqrt (2 * E - w ^ 2)) * Real.cot θ, Real.sqrt (2 * E - w ^ 2)) := rfl
lemma mapGBStrictR_def (E θ u w : ℝ) : mapGBStrictR E θ (u, w) =
    (-w - (u + Real.sqrt (2 * E - w ^ 2)) * Real.cot θ, Real.sqrt (2 * E - w ^ 2)) := rfl
lemma printedGB_def (E θ u w : ℝ) : printedGB E θ (u, w) =
    (-w - (u - Real.sqrt (2 * E - w ^ 2)) * Real.cot θ, Real.sqrt (2 * E - w ^ 2)) := rfl
@[simp, grind =] lemma mapFA_fst (θ : ℝ) (uw : ℝ × ℝ) :
    (mapFA θ uw).1 = uw.1 - 2 * uw.2 * Real.cot θ := rfl
@[simp, grind =] lemma mapFA_snd (θ : ℝ) (uw : ℝ × ℝ) : (mapFA θ uw).2 = uw.2 := rfl
@[simp, grind =] lemma mapGAInward_fst (θ : ℝ) (uw : ℝ × ℝ) :
    (mapGAInward θ uw).1 = uw.1 - 2 * uw.2 * Real.tan θ := rfl
@[simp, grind =] lemma mapGAInward_snd (θ : ℝ) (uw : ℝ × ℝ) : (mapGAInward θ uw).2 = uw.2 := rfl
@[simp, grind =] lemma mapGAStrictR_fst (θ : ℝ) (uw : ℝ × ℝ) :
    (mapGAStrictR θ uw).1 = uw.1 + 2 * uw.2 * Real.tan θ := rfl
@[simp, grind =] lemma mapGAStrictR_snd (θ : ℝ) (uw : ℝ × ℝ) : (mapGAStrictR θ uw).2 = uw.2 := rfl
@[simp, grind =] lemma mapFBInward_fst (E θ : ℝ) (uw : ℝ × ℝ) :
    (mapFBInward E θ uw).1 = uw.2 - (uw.1 + (mapFBInward E θ uw).2) * Real.tan θ := rfl
@[simp, grind =] lemma mapFBInward_snd (E θ : ℝ) (uw : ℝ × ℝ) :
    (mapFBInward E θ uw).2 = Real.sqrt (2 * E - uw.2 ^ 2) := rfl
@[simp, grind =] lemma mapFBStrictR_fst (E θ : ℝ) (uw : ℝ × ℝ) :
    (mapFBStrictR E θ uw).1 = uw.2 - (uw.1 - (mapFBStrictR E θ uw).2) * Real.tan θ := by
  simp [mapFBStrictR]
@[simp, grind =] lemma mapFBStrictR_snd (E θ : ℝ) (uw : ℝ × ℝ) :
    (mapFBStrictR E θ uw).2 = -Real.sqrt (2 * E - uw.2 ^ 2) := rfl
@[simp, grind =] lemma mapGBInward_fst (E θ : ℝ) (uw : ℝ × ℝ) :
    (mapGBInward E θ uw).1 = uw.2 - (uw.1 + (mapGBInward E θ uw).2) * Real.cot θ := rfl
@[simp, grind =] lemma mapGBInward_snd (E θ : ℝ) (uw : ℝ × ℝ) :
    (mapGBInward E θ uw).2 = Real.sqrt (2 * E - uw.2 ^ 2) := rfl
@[simp, grind =] lemma mapGBStrictR_fst (E θ : ℝ) (uw : ℝ × ℝ) :
    (mapGBStrictR E θ uw).1 = -uw.2 - (uw.1 + (mapGBStrictR E θ uw).2) * Real.cot θ := rfl
@[simp, grind =] lemma mapGBStrictR_snd (E θ : ℝ) (uw : ℝ × ℝ) :
    (mapGBStrictR E θ uw).2 = Real.sqrt (2 * E - uw.2 ^ 2) := rfl
@[simp, grind =] lemma printedGB_fst (E θ : ℝ) (uw : ℝ × ℝ) :
    (printedGB E θ uw).1 = -uw.2 - (uw.1 - (printedGB E θ uw).2) * Real.cot θ := rfl
@[simp, grind =] lemma printedGB_snd (E θ : ℝ) (uw : ℝ × ℝ) :
    (printedGB E θ uw).2 = Real.sqrt (2 * E - uw.2 ^ 2) := rfl
lemma mapFBInward_snd_sq (E θ : ℝ) {uw : ℝ × ℝ} (hE : uw.2 ^ 2 ≤ 2 * E) :
    (mapFBInward E θ uw).2 ^ 2 = 2 * E - uw.2 ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hE)
lemma mapGBInward_snd_sq (E θ : ℝ) {uw : ℝ × ℝ} (hE : uw.2 ^ 2 ≤ 2 * E) :
    (mapGBInward E θ uw).2 ^ 2 = 2 * E - uw.2 ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hE)
lemma mapGAStrictR_neg_snd (θ u w : ℝ) :
    mapGAStrictR θ (u, -w) = ((mapGAInward θ (u, w)).1, -(mapGAInward θ (u, w)).2) := by
  simp [mapGAStrictR, mapGAInward]; ring
lemma mapFBStrictR_eq_neg_snd_mapFBInward (E θ u w : ℝ) :
    mapFBStrictR E θ (u, w) = ((mapFBInward E θ (u, w)).1, -(mapFBInward E θ (u, w)).2) := rfl
lemma mapGBStrictR_neg_snd (E θ u w : ℝ) :
    mapGBStrictR E θ (u, -w) = mapGBInward E θ (u, w) := by simp [mapGBStrictR, mapGBInward]

end AlgebraicCollisionMaps

section PhysicalDerivations

/-- Flight time for a same-wall bounce returning to $\partial\mathcal{Q}_A$. -/
noncomputable def flightTimeFA (θ : ℝ) (p₀ : Plane) : ℝ :=
  2 * (basisW θ).repr p₀ 1 / Real.sin θ
/-- Flight time for a cross-wall hit from $\partial\mathcal{Q}_A$ to $\partial\mathcal{Q}_B$. -/
noncomputable def flightTimeFB (E θ : ℝ) (p₀ : Plane) : ℝ :=
  ((basisW θ).repr p₀ 0 + Real.sqrt (2 * E - (basisW θ).repr p₀ 1 ^ 2)) / Real.cos θ
/-- Flight time for a same-wall bounce returning to $\partial\mathcal{Q}_B$. -/
noncomputable def flightTimeGA (θ : ℝ) (p₀ : Plane) : ℝ :=
  2 * (basisBInward θ).repr p₀ 1 / Real.cos θ
/-- Flight time for a cross-wall hit from $\partial\mathcal{Q}_B$ to $\partial\mathcal{Q}_A$. -/
noncomputable def flightTimeGB (E θ : ℝ) (p₀ : Plane) : ℝ :=
  ((basisBInward θ).repr p₀ 0 + Real.sqrt (2 * E - (basisBInward θ).repr p₀ 1 ^ 2)) / Real.sin θ
lemma flightTimeFA_def (θ : ℝ) (p₀ : Plane) :
    flightTimeFA θ p₀ = 2 * (basisW θ).repr p₀ 1 / Real.sin θ := rfl
lemma flightTimeFB_def (E θ : ℝ) (p₀ : Plane) :
    flightTimeFB E θ p₀ =
      ((basisW θ).repr p₀ 0 + Real.sqrt (2 * E - (basisW θ).repr p₀ 1 ^ 2)) / Real.cos θ := rfl
lemma flightTimeGA_def (θ : ℝ) (p₀ : Plane) :
    flightTimeGA θ p₀ = 2 * (basisBInward θ).repr p₀ 1 / Real.cos θ := rfl
lemma flightTimeGB_def (E θ : ℝ) (p₀ : Plane) : flightTimeGB E θ p₀ =
    ((basisBInward θ).repr p₀ 0 + Real.sqrt (2 * E - (basisBInward θ).repr p₀ 1 ^ 2)) /
      Real.sin θ := rfl

/-- On `wallA θ`, `2 * energy q₀ p₀ - w₀ ^ 2 = u₀ ^ 2 + 2 * r₀ * cos θ`. -/
lemma two_mul_energy_sub_sq_eq_of_mem_wallA {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {q₀ : Plane} (hq₀ : q₀ ∈ wallA θ) (p₀ : Plane) :
    2 * energy q₀ p₀ - (basisW θ).repr p₀ 1 ^ 2 =
      (basisW θ).repr p₀ 0 ^ 2 + 2 * (basisW θ).repr q₀ 0 * Real.cos θ := by
  rw [mem_wallA_iff_wedgeCoords hθ] at hq₀
  have hy : (basisW θ).repr q₀ 1 = 0 := by rw [basisW_repr_one_eq_inner]; exact hq₀.2
  rw [energy_eq_basisW θ q₀ p₀, hy]; ring

/-- On `wallB θ`, `2 * energy q₀ p₀ - w₀ ^ 2 = u₀ ^ 2 + 2 * s₀ * sin θ`. -/
lemma two_mul_energy_sub_sq_eq_of_mem_wallB {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {q₀ : Plane} (hq₀ : q₀ ∈ wallB θ) (p₀ : Plane) :
    2 * energy q₀ p₀ - (basisBInward θ).repr p₀ 1 ^ 2 =
      (basisBInward θ).repr p₀ 0 ^ 2 + 2 * (basisBInward θ).repr q₀ 0 * Real.sin θ := by
  rw [mem_wallB_iff_wedgeCoords hθ] at hq₀
  rw [energy_eq_basisBInward θ q₀ p₀, show (basisBInward θ).repr q₀ 1 = 0 by
    rw [basisBInward_repr_one, basisW_repr_zero_eq_inner]; exact hq₀.1]; ring

private lemma div_nonneg_iff_of_pos_right {x y : ℝ} (hy : 0 < y) : 0 ≤ x / y ↔ 0 ≤ x :=
  ⟨fun h => by nlinarith [mul_nonneg h hy.le, mul_div_cancel₀ x hy.ne'],
   fun h => div_nonneg h hy.le⟩

private lemma flightTime_pos_iff_1d {g r u : ℝ} (hg : 0 < g) (hr : 0 ≤ r) :
    0 < (u + Real.sqrt (u ^ 2 + 2 * r * g)) / g ↔ 0 < r ∨ 0 < u := by
  rw [div_pos_iff_of_pos_right hg]
  set D := u ^ 2 + 2 * r * g
  have hD : u ^ 2 ≤ D := by dsimp [D]; nlinarith
  have hsqrt_ge : |u| ≤ Real.sqrt D := by rw [← Real.sqrt_sq_eq_abs u]; exact Real.sqrt_le_sqrt hD
  constructor
  · intro hsum; by_contra hnone; push Not at hnone
    have hD0 : D = u ^ 2 := by dsimp [D]; rw [le_antisymm hnone.1 hr]; ring
    rw [hD0, Real.sqrt_sq_eq_abs, abs_of_nonpos hnone.2] at hsum; linarith
  · rintro (hrpos | hupos)
    · have : |u| < Real.sqrt D := by
        rw [← Real.sqrt_sq_eq_abs u]; exact Real.sqrt_lt_sqrt (sq_nonneg u)
          (by dsimp [D]; nlinarith)
      linarith [neg_abs_le u]
    · have : 0 < Real.sqrt D := lt_of_lt_of_le (abs_pos.mpr hupos.ne') hsqrt_ge
      linarith

private lemma same_wall_1d {g₁ g₂ r₀ u₀ w₀ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hr₀ : 0 ≤ r₀)
    (hw₀ : 0 < w₀) (hcond : (u₀ - 2 * w₀ * (g₁ / g₂)) ^ 2 ≤ u₀ ^ 2 + 2 * r₀ * g₁) :
    let T := 2 * w₀ / g₂
    0 < T ∧ 0 ≤ r₀ + T * u₀ - T ^ 2 / 2 * g₁ ∧ 0 + T * w₀ - T ^ 2 / 2 * g₂ = 0 ∧
    (∀ t ∈ Set.Ioo 0 T,
      0 < r₀ + t * u₀ - t ^ 2 / 2 * g₁ ∧ 0 < 0 + t * w₀ - t ^ 2 / 2 * g₂) := by
  intro T
  have hTpos : 0 < T := div_pos (by linarith) hg₂
  have hxT_eq : r₀ + T * u₀ - T ^ 2 / 2 * g₁ =
      ((u₀ ^ 2 + 2 * r₀ * g₁) - (u₀ - 2 * w₀ * (g₁ / g₂)) ^ 2) / (2 * g₁) := by
    dsimp [T]; field_simp [hg₁.ne', hg₂.ne']; ring
  have hxT : 0 ≤ r₀ + T * u₀ - T ^ 2 / 2 * g₁ :=
    hxT_eq ▸ div_nonneg (sub_nonneg.mpr hcond) (by linarith)
  refine ⟨hTpos, hxT, by dsimp [T]; field_simp [hg₂.ne']; ring, fun t ht => ⟨?_, ?_⟩⟩
  · have hx_id : r₀ + t * u₀ - t ^ 2 / 2 * g₁ = (1 - t / T) * r₀ +
        (t / T) * (r₀ + T * u₀ - T ^ 2 / 2 * g₁) + (t * (T - t) / 2) * g₁ := by
      field_simp [hTpos.ne']; ring
    rw [hx_id]
    linarith [mul_nonneg (sub_nonneg.mpr ((div_le_one hTpos).mpr ht.2.le)) hr₀,
      mul_nonneg (div_nonneg ht.1.le hTpos.le) hxT,
      mul_pos (div_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) two_pos) hg₁]
  · have hw : w₀ = T * g₂ / 2 := by dsimp [T]; field_simp [hg₂.ne']
    rw [show 0 + t * w₀ - t ^ 2 / 2 * g₂ = (t * (T - t) / 2) * g₂ by rw [hw]; ring]
    exact mul_pos (div_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (by norm_num)) hg₂

private lemma cross_wall_1d {g₁ g₂ r₀ u₀ w₀ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hr₀ : 0 ≤ r₀)
    (hpos : 0 < r₀ ∨ 0 < u₀)
    (hle : (u₀ + Real.sqrt (u₀ ^ 2 + 2 * r₀ * g₁)) / g₁ ≤ 2 * w₀ / g₂) :
    let D := u₀ ^ 2 + 2 * r₀ * g₁
    let T := (u₀ + Real.sqrt D) / g₁
    0 < T ∧ r₀ + T * u₀ - T ^ 2 / 2 * g₁ = 0 ∧ 0 ≤ 0 + T * w₀ - T ^ 2 / 2 * g₂ ∧
    (∀ t ∈ Set.Ioo 0 T,
      0 < r₀ + t * u₀ - t ^ 2 / 2 * g₁ ∧ 0 < 0 + t * w₀ - t ^ 2 / 2 * g₂) := by
  intro D T
  have hTpos : 0 < T := (flightTime_pos_iff_1d hg₁ hr₀).mpr hpos
  have hD_ge : u₀ ^ 2 ≤ D := by dsimp [D]; nlinarith
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_trans (sq_nonneg _) hD_ge)
  have hxT : r₀ + T * u₀ - T ^ 2 / 2 * g₁ = 0 :=
    (mul_eq_zero.mp (by dsimp [T]; field_simp [hg₁.ne']; linear_combination -hsq :
      (2 * g₁) * (r₀ + T * u₀ - T ^ 2 / 2 * g₁) = 0)).resolve_left (by linarith)
  have h1 : T * g₂ ≤ 2 * w₀ := (le_div_iff₀ hg₂).mp hle
  have hyT : 0 ≤ 0 + T * w₀ - T ^ 2 / 2 * g₂ := by
    rw [show 0 + T * w₀ - T ^ 2 / 2 * g₂ = T * (w₀ - T / 2 * g₂) by ring]
    exact mul_nonneg hTpos.le (by linarith)
  have hsqrt_ge_u : u₀ ≤ Real.sqrt D :=
    le_trans (le_abs_self _) (by simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hD_ge)
  refine ⟨hTpos, hxT, hyT, fun t ht => ⟨?_, ?_⟩⟩
  · have hTg : T * g₁ = u₀ + Real.sqrt D := by dsimp [T]; field_simp [hg₁.ne']
    have hx_id : r₀ + t * u₀ - t ^ 2 / 2 * g₁ = (T - t) * (t * g₁ + (Real.sqrt D - u₀)) / 2 := by
      rw [show r₀ + t * u₀ - t ^ 2 / 2 * g₁ =
        (r₀ + t * u₀ - t ^ 2 / 2 * g₁) - (r₀ + T * u₀ - T ^ 2 / 2 * g₁) by rw [hxT, sub_zero]]
      linear_combination (T - t) / 2 * hTg
    exact hx_id ▸ div_pos (mul_pos (sub_pos.mpr ht.2)
      (add_pos_of_pos_of_nonneg (mul_pos ht.1 hg₁) (sub_nonneg.mpr hsqrt_ge_u))) (by norm_num)
  · have ht_g : t * g₂ < T * g₂ := mul_lt_mul_of_pos_right ht.2 hg₂
    rw [show 0 + t * w₀ - t ^ 2 / 2 * g₂ = t * (w₀ - t / 2 * g₂) by ring]
    exact mul_pos ht.1 (by linarith)

/-- On `wallA θ`, `flightTimeFB` is strictly positive iff `q₀ ≠ 0` or `0 < u₀`. -/
lemma flightTimeFB_pos_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {q₀ : Plane} (hq₀ : q₀ ∈ wallA θ) (p₀ : Plane) :
    0 < flightTimeFB (energy q₀ p₀) θ p₀ ↔
      0 < (basisW θ).repr q₀ 0 ∨ 0 < (basisW θ).repr p₀ 0 := by
  have hr : 0 ≤ (basisW θ).repr q₀ 0 := by
    rw [mem_wallA_iff_wedgeCoords hθ] at hq₀; rw [basisW_repr_zero_eq_inner]; exact hq₀.1
  rw [flightTimeFB_def, two_mul_energy_sub_sq_eq_of_mem_wallA hθ hq₀]
  exact flightTime_pos_iff_1d (cos_pos_of_mem_Ioo_pi_div_two hθ) hr

/-- On `wallB θ`, `flightTimeGB` is strictly positive iff `q₀ ≠ 0` or `0 < u₀`. -/
lemma flightTimeGB_pos_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {q₀ : Plane} (hq₀ : q₀ ∈ wallB θ) (p₀ : Plane) :
    0 < flightTimeGB (energy q₀ p₀) θ p₀ ↔
      0 < (basisBInward θ).repr q₀ 0 ∨ 0 < (basisBInward θ).repr p₀ 0 := by
  have hs0 : 0 ≤ (basisBInward θ).repr q₀ 0 := by
    rw [mem_wallB_iff_wedgeCoords hθ] at hq₀
    rw [basisBInward_repr_zero, basisW_repr_one_eq_inner]; exact hq₀.2
  rw [flightTimeGB_def, two_mul_energy_sub_sq_eq_of_mem_wallB hθ hq₀]
  exact flightTime_pos_iff_1d (sin_pos_of_mem_Ioo_pi_div_two hθ) hs0

/-- Same-wall return criterion on $\partial\mathcal{Q}_A$: the return position at
`flightTimeFA θ p₀` lies on $\partial\mathcal{Q}_A$ iff `(u₀ - 2 w₀ cot θ)² ≤ 2 E - w₀²`. -/
lemma basisW_repr_freeFlightPos_zero_at_FA_nonneg_iff {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {q₀ : Plane} (hq₀ : q₀ ∈ wallA θ) (p₀ : Plane) :
    0 ≤ (basisW θ).repr (freeFlightPos q₀ p₀ (flightTimeFA θ p₀)) 0 ↔
      ((basisW θ).repr p₀ 0 - 2 * (basisW θ).repr p₀ 1 * Real.cot θ) ^ 2 ≤
        2 * energy q₀ p₀ - (basisW θ).repr p₀ 1 ^ 2 := by
  have hs := sin_ne_zero_of_mem_Ioo_pi_div_two hθ
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  rw [basisW_repr_freeFlightPos_zero, flightTimeFA_def,
    two_mul_energy_sub_sq_eq_of_mem_wallA hθ hq₀]
  have hid : (basisW θ).repr q₀ 0 + 2 * (basisW θ).repr p₀ 1 / Real.sin θ * (basisW θ).repr p₀ 0 -
        (2 * (basisW θ).repr p₀ 1 / Real.sin θ) ^ 2 / 2 * Real.cos θ =
      (((basisW θ).repr p₀ 0 ^ 2 + 2 * (basisW θ).repr q₀ 0 * Real.cos θ) -
        ((basisW θ).repr p₀ 0 - 2 * (basisW θ).repr p₀ 1 * Real.cot θ) ^ 2) /
        (2 * Real.cos θ) := by rw [Real.cot_eq_cos_div_sin]; field_simp [hs, hc.ne']; ring
  rw [hid, div_nonneg_iff_of_pos_right (by linarith)]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Same-wall return criterion on $\partial\mathcal{Q}_B$: the return position at
`flightTimeGA θ p₀` lies on $\partial\mathcal{Q}_B$ iff `(u₀ - 2 w₀ tan θ)² ≤ 2 E - w₀²`. -/
lemma basisBInward_repr_freeFlightPos_zero_at_GA_nonneg_iff {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {q₀ : Plane} (hq₀ : q₀ ∈ wallB θ) (p₀ : Plane) :
    0 ≤ (basisBInward θ).repr (freeFlightPos q₀ p₀ (flightTimeGA θ p₀)) 0 ↔
      ((basisBInward θ).repr p₀ 0 - 2 * (basisBInward θ).repr p₀ 1 * Real.tan θ) ^ 2 ≤
        2 * energy q₀ p₀ - (basisBInward θ).repr p₀ 1 ^ 2 := by
  have hc := cos_ne_zero_of_mem_Ioo_pi_div_two hθ
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  rw [basisBInward_repr_freeFlightPos_zero, flightTimeGA_def,
    two_mul_energy_sub_sq_eq_of_mem_wallB hθ hq₀]
  have hid : (basisBInward θ).repr q₀ 0 + 2 * (basisBInward θ).repr p₀ 1 / Real.cos θ *
        (basisBInward θ).repr p₀ 0 - (2 * (basisBInward θ).repr p₀ 1 / Real.cos θ) ^ 2 / 2 *
        Real.sin θ = (((basisBInward θ).repr p₀ 0 ^ 2 + 2 * (basisBInward θ).repr q₀ 0 *
        Real.sin θ) - ((basisBInward θ).repr p₀ 0 - 2 * (basisBInward θ).repr p₀ 1 *
        Real.tan θ) ^ 2) / (2 * Real.sin θ) := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hc, hs.ne']; ring
  rw [hid, div_nonneg_iff_of_pos_right (by linarith)]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

private lemma mem_interior_of_basisW_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {q : Plane}
    (hx : 0 < (basisW θ).repr q 0) (hy : 0 < (basisW θ).repr q 1) :
    q ∈ allowedRegion θ \ wedge θ := by
  rw [Set.mem_sdiff, mem_allowedRegion_iff_wedgeCoords hθ, mem_wedge_iff_wedgeCoords hθ,
    ← basisW_repr_zero_eq_inner, ← basisW_repr_one_eq_inner]
  exact ⟨⟨hx.le, hy.le⟩, fun ⟨_, _, h⟩ => h.elim hx.ne' hy.ne'⟩

/-- Phase-space derivation of `mapFA` on $\partial\mathcal{Q}_A$: parabolic flight stays in
`allowedRegion θ \ wedge θ` on `(0, T)`, lands on `wallA θ` at `T = flightTimeFA θ p₀ > 0`, and
reflects via `reflectWallA θ` into `mapFA θ (u₀, w₀)`. -/
theorem freeFlight_mapFA {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {q₀ p₀ : Plane}
    (hq₀ : q₀ ∈ wallA θ) (hw₀ : 0 < (basisW θ).repr p₀ 1)
    (hcond : ((basisW θ).repr p₀ 0 - 2 * (basisW θ).repr p₀ 1 * Real.cot θ) ^ 2 ≤
      2 * energy q₀ p₀ - (basisW θ).repr p₀ 1 ^ 2) :
    let T := flightTimeFA θ p₀
    0 < T ∧
    (∀ t ∈ Set.Ioo 0 T, freeFlightPos q₀ p₀ t ∈ allowedRegion θ \ wedge θ) ∧
    freeFlightPos q₀ p₀ T ∈ wallA θ ∧
    ((basisW θ).repr (reflectWallA θ (freeFlightVel p₀ T)) 0,
      (basisW θ).repr (reflectWallA θ (freeFlightVel p₀ T)) 1) =
      mapFA θ ((basisW θ).repr p₀ 0, (basisW θ).repr p₀ 1) ∧
    energy (freeFlightPos q₀ p₀ T) (reflectWallA θ (freeFlightVel p₀ T)) = energy q₀ p₀ := by
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ; have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have ⟨hr₀, hy₀⟩ : 0 ≤ (basisW θ).repr q₀ 0 ∧ (basisW θ).repr q₀ 1 = 0 := by
    rw [basisW_repr_zero_eq_inner, basisW_repr_one_eq_inner]
    exact (mem_wallA_iff_wedgeCoords hθ q₀).mp hq₀
  rw [two_mul_energy_sub_sq_eq_of_mem_wallA hθ hq₀ p₀, Real.cot_eq_cos_div_sin] at hcond
  rcases same_wall_1d hc hs hr₀ hw₀ hcond with ⟨hTpos, hxT, hyT, hint⟩
  refine ⟨hTpos, fun t ht => ?_, ?_, ?_, by rw [energy_reflectWallA, energy_freeFlight]⟩
  · exact mem_interior_of_basisW_pos hθ
      (by rw [basisW_repr_freeFlightPos_zero]; exact (hint t ht).1)
      (by rw [basisW_repr_freeFlightPos_one, hy₀]; exact (hint t ht).2)
  · rw [mem_wallA_iff_wedgeCoords hθ, ← basisW_repr_zero_eq_inner, ← basisW_repr_one_eq_inner,
      basisW_repr_freeFlightPos_zero, basisW_repr_freeFlightPos_one, hy₀, flightTimeFA_def]
    exact ⟨hxT, hyT⟩
  · ext
    · rw [basisW_repr_reflectWallA_zero, basisW_repr_freeFlightVel_zero, mapFA_fst,
        flightTimeFA_def, Real.cot_eq_cos_div_sin]; field_simp [hs.ne']
    · rw [basisW_repr_reflectWallA_one, basisW_repr_freeFlightVel_one, mapFA_snd,
        flightTimeFA_def]; field_simp [hs.ne']; ring

/-- Phase-space derivation of `mapFB` from $\partial\mathcal{Q}_A$ to $\partial\mathcal{Q}_B$:
flight stays in `allowedRegion θ \ wedge θ` on `(0, T)`, hits `wallB θ` at
`T = flightTimeFB (energy q₀ p₀) θ p₀`, and reflects into `mapFBInward` and `mapFBStrictR`. -/
theorem freeFlight_mapFB {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {q₀ p₀ : Plane}
    (hq₀ : q₀ ∈ wallA θ)
    (hpos : 0 < (basisW θ).repr q₀ 0 ∨ 0 < (basisW θ).repr p₀ 0)
    (hle : flightTimeFB (energy q₀ p₀) θ p₀ ≤ flightTimeFA θ p₀) :
    let E := energy q₀ p₀
    let T := flightTimeFB E θ p₀
    0 < T ∧
    (∀ t ∈ Set.Ioo 0 T, freeFlightPos q₀ p₀ t ∈ allowedRegion θ \ wedge θ) ∧
    freeFlightPos q₀ p₀ T ∈ wallB θ ∧
    ((basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀ T)) 0,
      (basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀ T)) 1) =
      mapFBInward E θ ((basisW θ).repr p₀ 0, (basisW θ).repr p₀ 1) ∧
    ((basisR (Real.pi - θ)).repr (reflectWallB θ (freeFlightVel p₀ T)) 0,
      (basisR (Real.pi - θ)).repr (reflectWallB θ (freeFlightVel p₀ T)) 1) =
      mapFBStrictR E θ ((basisW θ).repr p₀ 0, (basisW θ).repr p₀ 1) ∧
    energy (freeFlightPos q₀ p₀ T) (reflectWallB θ (freeFlightVel p₀ T)) = E := by
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ; have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have ⟨hr₀, hy₀⟩ : 0 ≤ (basisW θ).repr q₀ 0 ∧ (basisW θ).repr q₀ 1 = 0 := by
    rw [basisW_repr_zero_eq_inner, basisW_repr_one_eq_inner]
    exact (mem_wallA_iff_wedgeCoords hθ q₀).mp hq₀
  have hrad := two_mul_energy_sub_sq_eq_of_mem_wallA hθ hq₀ p₀
  rw [flightTimeFB_def, flightTimeFA_def, hrad] at hle
  rcases cross_wall_1d hc hs hr₀ hpos hle with ⟨hTpos, hxT, hyT, hint⟩
  have hT_eq : flightTimeFB (energy q₀ p₀) θ p₀ = ((basisW θ).repr p₀ 0 +
      Real.sqrt ((basisW θ).repr p₀ 0 ^ 2 + 2 * (basisW θ).repr q₀ 0 * Real.cos θ)) /
      Real.cos θ := by rw [flightTimeFB_def, hrad]
  have hmap_in : ((basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀
        (flightTimeFB (energy q₀ p₀) θ p₀))) 0, (basisBInward θ).repr (reflectWallB θ
        (freeFlightVel p₀ (flightTimeFB (energy q₀ p₀) θ p₀))) 1) =
      mapFBInward (energy q₀ p₀) θ ((basisW θ).repr p₀ 0, (basisW θ).repr p₀ 1) := by
    ext
    · rw [basisBInward_repr_reflectWallB_zero, basisBInward_repr_freeFlightVel_zero,
        basisBInward_repr_zero, mapFBInward_fst, mapFBInward_snd, flightTimeFB_def,
        Real.tan_eq_sin_div_cos]; field_simp [hc.ne']
    · rw [basisBInward_repr_reflectWallB_one, basisBInward_repr_freeFlightVel_one,
        basisBInward_repr_one, mapFBInward_snd, flightTimeFB_def]; field_simp [hc.ne']; ring
  refine ⟨hT_eq ▸ hTpos, fun t ht => ?_, ?_, hmap_in, ?_, by rw [energy_reflectWallB,
    energy_freeFlight]⟩
  · have h1d := hint t (hT_eq ▸ ht)
    exact mem_interior_of_basisW_pos hθ (by rw [basisW_repr_freeFlightPos_zero]; exact h1d.1)
      (by rw [basisW_repr_freeFlightPos_one, hy₀]; exact h1d.2)
  · rw [mem_wallB_iff_wedgeCoords hθ, ← basisW_repr_zero_eq_inner, ← basisW_repr_one_eq_inner,
      basisW_repr_freeFlightPos_zero, basisW_repr_freeFlightPos_one, hy₀, hT_eq]
    exact ⟨hxT, hyT⟩
  · have h1 := (Prod.ext_iff.mp hmap_in).1; have h2 := (Prod.ext_iff.mp hmap_in).2
    dsimp only at h1 h2; ext
    · rw [basisR_pi_sub_repr_reflectWallB_zero, basisR_pi_sub_repr_zero, ← basisBInward_repr_zero,
        ← basisBInward_repr_reflectWallB_zero, h1]; rfl
    · rw [basisR_pi_sub_repr_reflectWallB_one, basisR_pi_sub_repr_one, ← basisBInward_repr_one,
        ← basisBInward_repr_reflectWallB_one, h2]; rfl

/-- Phase-space derivation of `mapGA` on $\partial\mathcal{Q}_B$: flight stays in
`allowedRegion θ \ wedge θ` on `(0, T)`, returns to `wallB θ` at `T = flightTimeGA θ p₀ > 0`,
and reflects into `mapGAInward` and `mapGAStrictR`. -/
theorem freeFlight_mapGA {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {q₀ p₀ : Plane}
    (hq₀ : q₀ ∈ wallB θ) (hw₀ : 0 < (basisBInward θ).repr p₀ 1)
    (hcond : ((basisBInward θ).repr p₀ 0 - 2 * (basisBInward θ).repr p₀ 1 * Real.tan θ) ^ 2 ≤
      2 * energy q₀ p₀ - (basisBInward θ).repr p₀ 1 ^ 2) :
    let T := flightTimeGA θ p₀
    0 < T ∧
    (∀ t ∈ Set.Ioo 0 T, freeFlightPos q₀ p₀ t ∈ allowedRegion θ \ wedge θ) ∧
    freeFlightPos q₀ p₀ T ∈ wallB θ ∧
    ((basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀ T)) 0,
      (basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀ T)) 1) =
      mapGAInward θ ((basisBInward θ).repr p₀ 0, (basisBInward θ).repr p₀ 1) ∧
    ((basisR (Real.pi - θ)).repr (reflectWallB θ (freeFlightVel p₀ T)) 0,
      (basisR (Real.pi - θ)).repr (reflectWallB θ (freeFlightVel p₀ T)) 1) =
      mapGAStrictR θ ((basisR (Real.pi - θ)).repr p₀ 0, (basisR (Real.pi - θ)).repr p₀ 1) ∧
    energy (freeFlightPos q₀ p₀ T) (reflectWallB θ (freeFlightVel p₀ T)) = energy q₀ p₀ := by
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ; have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have ⟨hx₀, hs₀⟩ : (basisBInward θ).repr q₀ 1 = 0 ∧ 0 ≤ (basisBInward θ).repr q₀ 0 := by
    rw [basisBInward_repr_one, basisBInward_repr_zero, basisW_repr_zero_eq_inner,
      basisW_repr_one_eq_inner]
    exact (mem_wallB_iff_wedgeCoords hθ q₀).mp hq₀
  rw [two_mul_energy_sub_sq_eq_of_mem_wallB hθ hq₀ p₀, Real.tan_eq_sin_div_cos] at hcond
  rcases same_wall_1d hs hc hs₀ hw₀ hcond with ⟨hTpos, hyT, hxT, hint⟩
  have hmap_in : ((basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀ (flightTimeGA θ p₀))) 0,
      (basisBInward θ).repr (reflectWallB θ (freeFlightVel p₀ (flightTimeGA θ p₀))) 1) =
      mapGAInward θ ((basisBInward θ).repr p₀ 0, (basisBInward θ).repr p₀ 1) := by
    ext
    · rw [basisBInward_repr_reflectWallB_zero, basisBInward_repr_freeFlightVel_zero,
        mapGAInward_fst, flightTimeGA_def, Real.tan_eq_sin_div_cos]; field_simp [hc.ne']
    · rw [basisBInward_repr_reflectWallB_one, basisBInward_repr_freeFlightVel_one,
        mapGAInward_snd, flightTimeGA_def]; field_simp [hc.ne']; ring
  refine ⟨hTpos, fun t ht => ?_, ?_, hmap_in, ?_, by rw [energy_reflectWallB, energy_freeFlight]⟩
  · exact mem_interior_of_basisW_pos hθ
      (by rw [← basisBInward_repr_one, basisBInward_repr_freeFlightPos_one,
        hx₀]; exact (hint t ht).2)
      (by rw [← basisBInward_repr_zero, basisBInward_repr_freeFlightPos_zero]; exact (hint t ht).1)
  · rw [mem_wallB_iff_wedgeCoords hθ, ← basisW_repr_zero_eq_inner, ← basisW_repr_one_eq_inner,
      ← basisBInward_repr_one, ← basisBInward_repr_zero, basisBInward_repr_freeFlightPos_one,
      basisBInward_repr_freeFlightPos_zero, hx₀, flightTimeGA_def]
    exact ⟨hxT, hyT⟩
  · have h1 := (Prod.ext_iff.mp hmap_in).1; have h2 := (Prod.ext_iff.mp hmap_in).2
    dsimp only at h1 h2; ext
    · rw [basisR_pi_sub_repr_reflectWallB_zero, basisR_pi_sub_repr_zero, ← basisBInward_repr_zero,
        ← basisBInward_repr_reflectWallB_zero, h1, mapGAInward_fst, mapGAStrictR_fst,
        basisR_pi_sub_repr_zero, basisR_pi_sub_repr_one, ← basisBInward_repr_zero,
        ← basisBInward_repr_one]; ring
    · rw [basisR_pi_sub_repr_reflectWallB_one, basisR_pi_sub_repr_one, ← basisBInward_repr_one,
        ← basisBInward_repr_reflectWallB_one, h2, mapGAInward_snd, mapGAStrictR_snd,
        basisR_pi_sub_repr_one, ← basisBInward_repr_one]

/-- Phase-space derivation of `mapGB` from $\partial\mathcal{Q}_B$ to $\partial\mathcal{Q}_A$:
flight stays in `allowedRegion θ \ wedge θ` on `(0, T)`, hits `wallA θ` at
`T = flightTimeGB (energy q₀ p₀) θ p₀`, and reflects into `mapGBInward` and `mapGBStrictR`. -/
theorem freeFlight_mapGB {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {q₀ p₀ : Plane}
    (hq₀ : q₀ ∈ wallB θ)
    (hpos : 0 < (basisBInward θ).repr q₀ 0 ∨ 0 < (basisBInward θ).repr p₀ 0)
    (hle : flightTimeGB (energy q₀ p₀) θ p₀ ≤ flightTimeGA θ p₀) :
    let E := energy q₀ p₀
    let T := flightTimeGB E θ p₀
    0 < T ∧
    (∀ t ∈ Set.Ioo 0 T, freeFlightPos q₀ p₀ t ∈ allowedRegion θ \ wedge θ) ∧
    freeFlightPos q₀ p₀ T ∈ wallA θ ∧
    ((basisW θ).repr (reflectWallA θ (freeFlightVel p₀ T)) 0,
      (basisW θ).repr (reflectWallA θ (freeFlightVel p₀ T)) 1) =
      mapGBInward E θ ((basisBInward θ).repr p₀ 0, (basisBInward θ).repr p₀ 1) ∧
    ((basisW θ).repr (reflectWallA θ (freeFlightVel p₀ T)) 0,
      (basisW θ).repr (reflectWallA θ (freeFlightVel p₀ T)) 1) =
      mapGBStrictR E θ ((basisR (Real.pi - θ)).repr p₀ 0, (basisR (Real.pi - θ)).repr p₀ 1) ∧
    energy (freeFlightPos q₀ p₀ T) (reflectWallA θ (freeFlightVel p₀ T)) = E := by
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ; have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have ⟨hx₀, hs₀⟩ : (basisBInward θ).repr q₀ 1 = 0 ∧ 0 ≤ (basisBInward θ).repr q₀ 0 := by
    rw [basisBInward_repr_one, basisBInward_repr_zero, basisW_repr_zero_eq_inner,
      basisW_repr_one_eq_inner]
    exact (mem_wallB_iff_wedgeCoords hθ q₀).mp hq₀
  have hrad := two_mul_energy_sub_sq_eq_of_mem_wallB hθ hq₀ p₀
  rw [flightTimeGB_def, flightTimeGA_def, hrad] at hle
  rcases cross_wall_1d hs hc hs₀ hpos hle with ⟨hTpos, hyT, hxT, hint⟩
  have hT_eq : flightTimeGB (energy q₀ p₀) θ p₀ = ((basisBInward θ).repr p₀ 0 +
      Real.sqrt ((basisBInward θ).repr p₀ 0 ^ 2 + 2 * (basisBInward θ).repr q₀ 0 * Real.sin θ)) /
      Real.sin θ := by rw [flightTimeGB_def, hrad]
  have hmap_in : ((basisW θ).repr (reflectWallA θ (freeFlightVel p₀
        (flightTimeGB (energy q₀ p₀) θ p₀))) 0, (basisW θ).repr (reflectWallA θ
        (freeFlightVel p₀ (flightTimeGB (energy q₀ p₀) θ p₀))) 1) =
      mapGBInward (energy q₀ p₀) θ ((basisBInward θ).repr p₀ 0, (basisBInward θ).repr p₀ 1) := by
    ext
    · rw [basisW_repr_reflectWallA_zero, basisW_repr_freeFlightVel_zero, ← basisBInward_repr_one,
        mapGBInward_fst, mapGBInward_snd, flightTimeGB_def, Real.cot_eq_cos_div_sin]
      field_simp [hs.ne']
    · rw [basisW_repr_reflectWallA_one, basisW_repr_freeFlightVel_one, ← basisBInward_repr_zero,
        mapGBInward_snd, flightTimeGB_def]; field_simp [hs.ne']; ring
  refine ⟨hT_eq ▸ hTpos, fun t ht => ?_, ?_, hmap_in, ?_, by rw [energy_reflectWallA,
    energy_freeFlight]⟩
  · have h1d := hint t (hT_eq ▸ ht)
    exact mem_interior_of_basisW_pos hθ
      (by rw [← basisBInward_repr_one, basisBInward_repr_freeFlightPos_one, hx₀]; exact h1d.2)
      (by rw [← basisBInward_repr_zero, basisBInward_repr_freeFlightPos_zero]; exact h1d.1)
  · rw [mem_wallA_iff_wedgeCoords hθ, ← basisW_repr_zero_eq_inner, ← basisW_repr_one_eq_inner,
      ← basisBInward_repr_one, ← basisBInward_repr_zero, basisBInward_repr_freeFlightPos_one,
      basisBInward_repr_freeFlightPos_zero, hx₀, hT_eq]
    exact ⟨hxT, hyT⟩
  · rw [hmap_in, basisR_pi_sub_repr_zero, basisR_pi_sub_repr_one,
      ← basisBInward_repr_zero, ← basisBInward_repr_one, mapGBStrictR_neg_snd]

/-- Non-degenerate phase-space witness on `Plane × Plane` instantiating `freeFlight_mapFA`
at `θ = π / 4`, `q₀ = 2 • erW (π / 4)`, and `p₀ = 3 • erW (π / 4) + eθW (π / 4)`. -/
theorem freeFlight_mapFA_witness :
    ∃ (θ : ℝ) (q₀ p₀ : Plane),
      θ ∈ Set.Ioo 0 (Real.pi / 2) ∧ q₀ ∈ wallA θ ∧ q₀ ≠ 0 ∧ 0 < (basisW θ).repr p₀ 1 ∧
      ((basisW θ).repr p₀ 0 - 2 * (basisW θ).repr p₀ 1 * Real.cot θ) ^ 2 ≤
        2 * energy q₀ p₀ - (basisW θ).repr p₀ 1 ^ 2 ∧
      let T := flightTimeFA θ p₀
      0 < T ∧ (∀ t ∈ Set.Ioo 0 T, freeFlightPos q₀ p₀ t ∈ allowedRegion θ \ wedge θ) ∧
      freeFlightPos q₀ p₀ T ∈ wallA θ ∧
      ((basisW θ).repr (reflectWallA θ (freeFlightVel p₀ T)) 0,
        (basisW θ).repr (reflectWallA θ (freeFlightVel p₀ T)) 1) =
        mapFA θ ((basisW θ).repr p₀ 0, (basisW θ).repr p₀ 1) ∧
      energy (freeFlightPos q₀ p₀ T) (reflectWallA θ (freeFlightVel p₀ T)) = energy q₀ p₀ := by
  let θ := Real.pi / 4; let q₀ : Plane := (2 : ℝ) • erW θ
  let p₀ : Plane := (3 : ℝ) • erW θ + (1 : ℝ) • eθW θ
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by dsimp [θ]; positivity, by dsimp [θ]; linarith [Real.pi_pos]⟩
  have hq₀ : q₀ ∈ wallA θ := by rw [mem_wallA_iff_wedgeCoords hθ]; simp [q₀, real_inner_smul_left]
  have hw₀ : 0 < (basisW θ).repr p₀ 1 := by
    rw [basisW_repr_one_eq_inner]; simp [p₀, inner_add_left, real_inner_smul_left]
  have hcot : Real.cot θ = 1 := by rw [Real.cot_eq_cos_div_sin, show θ = Real.pi / 4 from rfl,
    Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]
  have hcond : ((basisW θ).repr p₀ 0 - 2 * (basisW θ).repr p₀ 1 * Real.cot θ) ^ 2 ≤
      2 * energy q₀ p₀ - (basisW θ).repr p₀ 1 ^ 2 := by
    rw [two_mul_energy_sub_sq_eq_of_mem_wallA hθ hq₀ p₀]
    simp only [basisW_repr_zero_eq_inner, basisW_repr_one_eq_inner, p₀, q₀, inner_add_left,
      real_inner_smul_left, inner_erW_self, inner_eθW_self, inner_erW_eθW, inner_eθW_erW, hcot]
    nlinarith [(cos_pos_of_mem_Ioo_pi_div_two hθ).le]
  exact ⟨θ, q₀, p₀, hθ, hq₀, smul_ne_zero two_ne_zero (erW_ne_zero θ), hw₀, hcond,
    freeFlight_mapFA hθ hq₀ hw₀ hcond⟩

end PhysicalDerivations

end Papers.arxiv_2206_04997
