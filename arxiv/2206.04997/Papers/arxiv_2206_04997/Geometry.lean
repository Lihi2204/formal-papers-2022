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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Rotated Orthogonal Wedge Geometry

Configuration-space geometry, Cartesian frame $\mathcal{B}_C$, and orthogonal wedge regions and
walls in `EuclideanSpace ℝ (Fin 2)` (`Plane`) for the rotated orthogonal gravitational wedge
billiard. Planar rotation matrices and reference frames $\mathcal{B}_R$, $\mathcal{B}_W$, and
`basisBInward` are formalized in `Papers.arxiv_2206_04997.Frames`.

## Main declarations

- `Papers.arxiv_2206_04997.sin_pos_of_mem_Ioo_pi_div_two`,
  `Papers.arxiv_2206_04997.cos_pos_of_mem_Ioo_pi_div_two`,
  `Papers.arxiv_2206_04997.tan_pos_of_mem_Ioo_pi_div_two`,
  `Papers.arxiv_2206_04997.cot_pos_of_mem_Ioo_pi_div_two`: positivity guards for
  trigonometric values and ratios on $(0, \pi / 2)$.
- `Papers.arxiv_2206_04997.Plane`, `Papers.arxiv_2206_04997.mkPlane`,
  `Papers.arxiv_2206_04997.ex`, `Papers.arxiv_2206_04997.ey`,
  `Papers.arxiv_2206_04997.basisC`, `Papers.arxiv_2206_04997.gravityC`: the Euclidean plane
  carrier, standard Cartesian orthonormal frame $\mathcal{B}_C$, and dimensionless downward
  unit gravity vector.
- `Papers.arxiv_2206_04997.erW`, `Papers.arxiv_2206_04997.eθW`,
  `Papers.arxiv_2206_04997.inner_erW_self`, `Papers.arxiv_2206_04997.inner_eθW_self`,
  `Papers.arxiv_2206_04997.inner_erW_eθW`,
  `Papers.arxiv_2206_04997.regionQA`, `Papers.arxiv_2206_04997.regionQB`,
  `Papers.arxiv_2206_04997.regionQBClosed`, `Papers.arxiv_2206_04997.wallA`,
  `Papers.arxiv_2206_04997.wallB`, `Papers.arxiv_2206_04997.wedge`,
  `Papers.arxiv_2206_04997.allowedRegion`,
  `Papers.arxiv_2206_04997.mem_allowedRegion_iff_wedgeCoords`,
  `Papers.arxiv_2206_04997.mem_wallA_iff_wedgeCoords`,
  `Papers.arxiv_2206_04997.mem_wallB_iff_wedgeCoords`,
  `Papers.arxiv_2206_04997.wallA_inter_wallB`: repaired orthogonal wedge regions, walls,
  orthonormal wall directions, vertex intersection $\{O\}$, and equivalence with the rotated
  first quadrant in $\mathcal{B}_W$.
- Rotations and reference frames (`rotMatrix`, `rotEquiv`, `basisR`, `basisW`,
  `basisBInward`) are in `Papers.arxiv_2206_04997.Frames`.

## Source correspondence

Corresponds to `manuscript_rowb_arxiv.tex` (`arXiv:2206.04997`):

- : `Plane`, `ex`, `ey`, `basisC`, `regionQA`, `regionQB`,
  `regionQBClosed`, `wallA`, `wallB`, `wedge`, `allowedRegion`, `wallA_inter_wallB`,
  `wallA_subset_regionQA`, `wallB_subset_allowedRegion`.
- Rotations and reference frames ( `basisR`, `basisW` and Appendix A
  ): see `Papers.arxiv_2206_04997.Frames`.

## Source discrepancy notes

- Section 2.1 writes `y \geq x \tan(\theta)` for $\mathcal{Q}_B$ and
  `y = x \tan(\theta)` for $\partial\mathcal{Q}_B$ on $x < 0$ / $x \le 0$. For
  $\theta \in (0, \pi / 2)$, this has the opposite sign: `x \tan(\theta)` slopes downward into
  the third quadrant and makes an obtuse angle $\pi / 2 + 2\theta$ with $\partial\mathcal{Q}_A$,
  contradicting the orthogonal wedge construction, $\bm{\tilde{e}}_\theta = (-\cos\theta,
  \sin\theta)$, and $\varphi = \pi - \theta$ on $\partial\mathcal{Q}_B$. `regionQB`,
  `regionQBClosed`, and `wallB` use the geometrically consistent boundary `y = -x \tan(\theta)`.
- Appendix A discrepancy notes are documented in
  `Papers.arxiv_2206_04997.Frames`.
-/

@[expose] public section

open scoped Real InnerProductSpace

namespace Papers.arxiv_2206_04997

section TrigGuards

/-- Sine is strictly positive on the open interval `(0, π / 2)`. -/
lemma sin_pos_of_mem_Ioo_pi_div_two {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_trans hθ.2 (half_lt_self Real.pi_pos))

/-- Cosine is strictly positive on the open interval `(0, π / 2)`. -/
lemma cos_pos_of_mem_Ioo_pi_div_two {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩

/-- Tangent is strictly positive on the open interval `(0, π / 2)`. -/
lemma tan_pos_of_mem_Ioo_pi_div_two {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.tan θ :=
  Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2

/-- Cotangent is strictly positive on the open interval `(0, π / 2)`. -/
lemma cot_pos_of_mem_Ioo_pi_div_two {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.cot θ := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (cos_pos_of_mem_Ioo_pi_div_two hθ) (sin_pos_of_mem_Ioo_pi_div_two hθ)

/-- Sine is nonzero on `(0, π / 2)`. -/
lemma sin_ne_zero_of_mem_Ioo_pi_div_two {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sin θ ≠ 0 :=
  (sin_pos_of_mem_Ioo_pi_div_two hθ).ne'

/-- Cosine is nonzero on `(0, π / 2)`. -/
lemma cos_ne_zero_of_mem_Ioo_pi_div_two {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.cos θ ≠ 0 :=
  (cos_pos_of_mem_Ioo_pi_div_two hθ).ne'

/-- On `(0, π / 2)`, `tan θ * cot θ = 1`. -/
lemma tan_mul_cot_of_mem_Ioo_pi_div_two {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.tan θ * Real.cot θ = 1 := by
  rw [Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
  have hs : Real.sin θ ≠ 0 := sin_ne_zero_of_mem_Ioo_pi_div_two hθ
  have hc : Real.cos θ ≠ 0 := cos_ne_zero_of_mem_Ioo_pi_div_two hθ
  field_simp [hs, hc]

end TrigGuards

section CartesianPlane

/-- The two-dimensional Euclidean configuration plane with standard $L^2$ norm and inner product. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a vector in `Plane` from Cartesian coordinates `(x, y)`. -/
def mkPlane (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `mkPlane`. -/
lemma mkPlane_def (x y : ℝ) : mkPlane x y = WithLp.toLp 2 ![x, y] := rfl

/-- The $x$-coordinate of `mkPlane x y` is `x`. -/
@[simp, grind =]
lemma mkPlane_zero (x y : ℝ) : (mkPlane x y) 0 = x := rfl

/-- The $y$-coordinate of `mkPlane x y` is `y`. -/
@[simp, grind =]
lemma mkPlane_one (x y : ℝ) : (mkPlane x y) 1 = y := rfl

/-- Coordinate lookup on `mkPlane x y`. -/
lemma mkPlane_apply (x y : ℝ) (i : Fin 2) : (mkPlane x y) i = ![x, y] i := rfl

/-- Eta reconstruction of any point `q : Plane` from its two coordinates. -/
@[simp]
lemma mkPlane_eta (q : Plane) : mkPlane (q 0) (q 1) = q := by
  ext i
  fin_cases i <;> rfl

/-- `mkPlane` is injective in its pair of coordinates. -/
@[simp]
lemma mkPlane_inj {x₁ y₁ x₂ y₂ : ℝ} : mkPlane x₁ y₁ = mkPlane x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun q : Plane => q 0) h,
      by simpa using congrArg (fun q : Plane => q 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `mkPlane 0 0` is the zero vector in `Plane`. -/
@[simp]
lemma mkPlane_zero_zero : mkPlane 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise addition on `mkPlane`. -/
@[simp]
lemma mkPlane_add (x₁ y₁ x₂ y₂ : ℝ) :
    mkPlane x₁ y₁ + mkPlane x₂ y₂ = mkPlane (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise subtraction on `mkPlane`. -/
@[simp]
lemma mkPlane_sub (x₁ y₁ x₂ y₂ : ℝ) :
    mkPlane x₁ y₁ - mkPlane x₂ y₂ = mkPlane (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise negation on `mkPlane`. -/
@[simp]
lemma mkPlane_neg (x y : ℝ) : -mkPlane x y = mkPlane (-x) (-y) := by
  ext i
  fin_cases i <;> rfl

/-- Scalar multiplication on `mkPlane`. -/
@[simp]
lemma smul_mkPlane (c x y : ℝ) : c • mkPlane x y = mkPlane (c * x) (c * y) := by
  ext i
  fin_cases i <;> rfl

/-- Squared Euclidean norm of `mkPlane x y`. -/
@[simp, grind =]
lemma norm_sq_mkPlane (x y : ℝ) : ‖mkPlane x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Euclidean norm of `mkPlane x y`. -/
lemma norm_mkPlane (x y : ℝ) : ‖mkPlane x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- Inner product of two vectors in `Plane` expressed via coordinates. -/
lemma inner_plane (p q : Plane) : ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Inner product of `mkPlane x₁ y₁` and `mkPlane x₂ y₂`. -/
@[simp, grind =]
lemma inner_mkPlane (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪mkPlane x₁ y₁, mkPlane x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  simp [inner_plane]

/-- The standard horizontal unit basis vector $\bm{e}_x = [1, 0]^T$. -/
noncomputable def ex : Plane := EuclideanSpace.single 0 1

/-- The standard vertical unit basis vector $\bm{e}_y = [0, 1]^T$. -/
noncomputable def ey : Plane := EuclideanSpace.single 1 1

/-- Definitional unfolding of `ex`. -/
lemma ex_def : ex = EuclideanSpace.single 0 1 := rfl

/-- Definitional unfolding of `ey`. -/
lemma ey_def : ey = EuclideanSpace.single 1 1 := rfl

/-- `ex` in `mkPlane` coordinates. -/
lemma ex_eq_mkPlane : ex = mkPlane 1 0 := by
  ext i
  fin_cases i <;> simp [ex]

/-- `ey` in `mkPlane` coordinates. -/
lemma ey_eq_mkPlane : ey = mkPlane 0 1 := by
  ext i
  fin_cases i <;> simp [ey]

/-- First coordinate of `ex`. -/
@[simp, grind =]
lemma ex_zero : ex 0 = 1 := by simp [ex]

/-- Second coordinate of `ex`. -/
@[simp, grind =]
lemma ex_one : ex 1 = 0 := by simp [ex]

/-- First coordinate of `ey`. -/
@[simp, grind =]
lemma ey_zero : ey 0 = 0 := by simp [ey]

/-- Second coordinate of `ey`. -/
@[simp, grind =]
lemma ey_one : ey 1 = 1 := by simp [ey]

/-- Inner product with `ex` extracts the first coordinate. -/
@[simp]
lemma inner_ex_left (q : Plane) : ⟪ex, q⟫_ℝ = q 0 := by
  simp [inner_plane]

/-- Inner product with `ey` extracts the second coordinate. -/
@[simp]
lemma inner_ey_left (q : Plane) : ⟪ey, q⟫_ℝ = q 1 := by
  simp [inner_plane]

/-- Expansion of any vector in `Plane` in the standard basis `{ex, ey}`. -/
lemma plane_eq_smul_ex_add_smul_ey (q : Plane) : q = q 0 • ex + q 1 • ey := by
  ext i
  fin_cases i <;> simp

/-- The standard Cartesian orthonormal basis $\mathcal{B}_C = \{\bm{e}_x, \bm{e}_y\}$. -/
noncomputable def basisC : OrthonormalBasis (Fin 2) ℝ Plane :=
  EuclideanSpace.basisFun (Fin 2) ℝ

/-- Definitional unfolding of `basisC`. -/
lemma basisC_def : basisC = EuclideanSpace.basisFun (Fin 2) ℝ := rfl

/-- First basis vector of $\mathcal{B}_C$ is `ex`. -/
@[simp, grind =]
lemma basisC_zero : basisC 0 = ex := by
  simp [basisC, ex]

/-- Second basis vector of $\mathcal{B}_C$ is `ey`. -/
@[simp, grind =]
lemma basisC_one : basisC 1 = ey := by
  simp [basisC, ey]

/-- Coordinate representation in $\mathcal{B}_C$ is the identity on coordinates. -/
@[simp, grind =]
lemma basisC_repr_apply (q : Plane) (i : Fin 2) : basisC.repr q i = q i := rfl

/-- The dimensionless downward gravitational acceleration vector $[\bm{g}]_C = [0, -1]^T$. -/
def gravityC : Plane := mkPlane 0 (-1)

/-- Definitional unfolding of `gravityC`. -/
lemma gravityC_def : gravityC = mkPlane 0 (-1) := rfl

/-- First Cartesian component of `gravityC`. -/
@[simp, grind =]
lemma gravityC_zero : gravityC 0 = 0 := rfl

/-- Second Cartesian component of `gravityC`. -/
@[simp, grind =]
lemma gravityC_one : gravityC 1 = -1 := rfl

/-- `gravityC` equals `-ey`. -/
lemma gravityC_eq_neg_ey : gravityC = -ey := by
  rw [gravityC_def, ey_eq_mkPlane, mkPlane_neg, neg_zero]

end CartesianPlane

section WedgeRegions

/-- Unit tangent vector $\bm{\tilde{e}}_r = (\sin\theta, \cos\theta)$ along the right-hand
wall $\partial\mathcal{Q}_A$ pointing away from the origin. -/
noncomputable def erW (θ : ℝ) : Plane := mkPlane (Real.sin θ) (Real.cos θ)

/-- Unit tangent vector $\bm{\tilde{e}}_\theta = (-\cos\theta, \sin\theta)$ along the
left-hand wall $\partial\mathcal{Q}_B$ pointing away from the origin. -/
noncomputable def eθW (θ : ℝ) : Plane := mkPlane (-Real.cos θ) (Real.sin θ)

/-- Definitional unfolding of `erW`. -/
lemma erW_def (θ : ℝ) : erW θ = mkPlane (Real.sin θ) (Real.cos θ) := rfl

/-- Definitional unfolding of `eθW`. -/
lemma eθW_def (θ : ℝ) : eθW θ = mkPlane (-Real.cos θ) (Real.sin θ) := rfl

/-- First Cartesian component of `erW θ`. -/
@[simp, grind =]
lemma erW_zero (θ : ℝ) : (erW θ) 0 = Real.sin θ := rfl

/-- Second Cartesian component of `erW θ`. -/
@[simp, grind =]
lemma erW_one (θ : ℝ) : (erW θ) 1 = Real.cos θ := rfl

/-- First Cartesian component of `eθW θ`. -/
@[simp, grind =]
lemma eθW_zero (θ : ℝ) : (eθW θ) 0 = -Real.cos θ := rfl

/-- Second Cartesian component of `eθW θ`. -/
@[simp, grind =]
lemma eθW_one (θ : ℝ) : (eθW θ) 1 = Real.sin θ := rfl

/-- `erW θ` has unit Euclidean norm. -/
@[simp]
lemma norm_erW (θ : ℝ) : ‖erW θ‖ = 1 := by
  rw [erW_def, norm_mkPlane, Real.sin_sq_add_cos_sq, Real.sqrt_one]

/-- `eθW θ` has unit Euclidean norm. -/
@[simp]
lemma norm_eθW (θ : ℝ) : ‖eθW θ‖ = 1 := by
  rw [eθW_def, norm_mkPlane]
  simp [Real.cos_sq_add_sin_sq]

/-- `⟪erW θ, erW θ⟫_ℝ = 1`. -/
lemma inner_erW_self (θ : ℝ) : ⟪erW θ, erW θ⟫_ℝ = 1 := by
  simp [erW_def, Real.sin_sq_add_cos_sq]

/-- `⟪eθW θ, eθW θ⟫_ℝ = 1`. -/
lemma inner_eθW_self (θ : ℝ) : ⟪eθW θ, eθW θ⟫_ℝ = 1 := by
  simp [eθW_def, Real.cos_sq_add_sin_sq]

/-- The wall tangent vectors `erW θ` and `eθW θ` are orthogonal. -/
@[simp]
lemma inner_erW_eθW (θ : ℝ) : ⟪erW θ, eθW θ⟫_ℝ = 0 := by
  simp [erW_def, eθW_def]
  ring

/-- Symmetry of orthogonality between `eθW θ` and `erW θ`. -/
@[simp]
lemma inner_eθW_erW (θ : ℝ) : ⟪eθW θ, erW θ⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_erW_eθW]

/-- Orthonormality of the pair `(erW θ, eθW θ)` in `Plane`. -/
lemma orthonormal_wedgeDirs (θ : ℝ) :
    Orthonormal ℝ (fun i : Fin 2 => if i = 0 then erW θ else eθW θ) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- Cartesian coordinates of `q` expressed in terms of its projections along `erW θ` and
`eθW θ`. -/
lemma plane_coord_zero_eq_wedgeCoords (θ : ℝ) (q : Plane) :
    q 0 = ⟪q, erW θ⟫_ℝ * Real.sin θ - ⟪q, eθW θ⟫_ℝ * Real.cos θ := by
  simp only [inner_plane, erW_zero, erW_one, eθW_zero, eθW_one]
  linear_combination -(q 0) * Real.sin_sq_add_cos_sq θ

/-- Second Cartesian coordinate of `q` expressed via its projections along `erW θ` and `eθW θ`. -/
lemma plane_coord_one_eq_wedgeCoords (θ : ℝ) (q : Plane) :
    q 1 = ⟪q, erW θ⟫_ℝ * Real.cos θ + ⟪q, eθW θ⟫_ℝ * Real.sin θ := by
  simp only [inner_plane, erW_zero, erW_one, eθW_zero, eθW_one]
  linear_combination -(q 1) * Real.cos_sq_add_sin_sq θ

/-- Orthogonal decomposition of `q` along the orthonormal pair `{erW θ, eθW θ}`. -/
lemma plane_eq_inner_erW_eθW (θ : ℝ) (q : Plane) :
    q = ⟪q, erW θ⟫_ℝ • erW θ + ⟪q, eθW θ⟫_ℝ • eθW θ := by
  ext i
  fin_cases i
  · simpa [mul_comm, sub_eq_add_neg] using plane_coord_zero_eq_wedgeCoords θ q
  · simpa [mul_comm] using plane_coord_one_eq_wedgeCoords θ q

/-- The right-hand region of motion $\mathcal{Q}_A = \{(x, y) : x \ge 0,\; y \ge x\cot\theta\}$. -/
noncomputable def regionQA (θ : ℝ) : Set Plane :=
  {q | 0 ≤ q 0 ∧ q 0 * Real.cot θ ≤ q 1}

/-- The left-hand region of motion $\mathcal{Q}_B = \{(x, y) : x < 0,\; y \ge -x\tan\theta\}$
using the geometrically consistent orthogonal wall slope `-tan θ`. -/
noncomputable def regionQB (θ : ℝ) : Set Plane :=
  {q | q 0 < 0 ∧ -q 0 * Real.tan θ ≤ q 1}

/-- The closed left-hand region $\overline{\mathcal{Q}_B} = \{(x, y) : x \le 0,\;
y \ge -x\tan\theta\}$ including the origin on $\partial\mathcal{Q}_B$. -/
noncomputable def regionQBClosed (θ : ℝ) : Set Plane :=
  {q | q 0 ≤ 0 ∧ -q 0 * Real.tan θ ≤ q 1}

/-- The right-hand wall $\partial\mathcal{Q}_A = \{(x, y) : x \ge 0,\; y = x\cot\theta\}$. -/
noncomputable def wallA (θ : ℝ) : Set Plane :=
  {q | 0 ≤ q 0 ∧ q 1 = q 0 * Real.cot θ}

/-- The left-hand wall $\partial\mathcal{Q}_B = \{(x, y) : x \le 0,\; y = -x\tan\theta\}$
orthogonal to $\partial\mathcal{Q}_A$. -/
noncomputable def wallB (θ : ℝ) : Set Plane :=
  {q | q 0 ≤ 0 ∧ q 1 = -q 0 * Real.tan θ}

/-- The rotated orthogonal wedge boundary $\partial\mathcal{Q} = \partial\mathcal{Q}_A \cup
\partial\mathcal{Q}_B$. -/
noncomputable def wedge (θ : ℝ) : Set Plane :=
  wallA θ ∪ wallB θ

/-- The region of allowed motion $\mathcal{Q} = \mathcal{Q}_A \cup \mathcal{Q}_B$. -/
noncomputable def allowedRegion (θ : ℝ) : Set Plane :=
  regionQA θ ∪ regionQB θ

/-- Definitional unfolding of `regionQA`. -/
lemma regionQA_def (θ : ℝ) : regionQA θ = {q | 0 ≤ q 0 ∧ q 0 * Real.cot θ ≤ q 1} := rfl

/-- Definitional unfolding of `regionQB`. -/
lemma regionQB_def (θ : ℝ) : regionQB θ = {q | q 0 < 0 ∧ -q 0 * Real.tan θ ≤ q 1} := rfl

/-- Definitional unfolding of `regionQBClosed`. -/
lemma regionQBClosed_def (θ : ℝ) :
    regionQBClosed θ = {q | q 0 ≤ 0 ∧ -q 0 * Real.tan θ ≤ q 1} := rfl

/-- Definitional unfolding of `wallA`. -/
lemma wallA_def (θ : ℝ) : wallA θ = {q | 0 ≤ q 0 ∧ q 1 = q 0 * Real.cot θ} := rfl

/-- Definitional unfolding of `wallB`. -/
lemma wallB_def (θ : ℝ) : wallB θ = {q | q 0 ≤ 0 ∧ q 1 = -q 0 * Real.tan θ} := rfl

/-- Definitional unfolding of `wedge`. -/
lemma wedge_def (θ : ℝ) : wedge θ = wallA θ ∪ wallB θ := rfl

/-- Definitional unfolding of `allowedRegion`. -/
lemma allowedRegion_def (θ : ℝ) : allowedRegion θ = regionQA θ ∪ regionQB θ := rfl

/-- Membership characterization for `regionQA`. -/
@[simp, grind =]
lemma mem_regionQA_iff (θ : ℝ) (q : Plane) :
    q ∈ regionQA θ ↔ 0 ≤ q 0 ∧ q 0 * Real.cot θ ≤ q 1 := Iff.rfl

/-- Membership characterization for `regionQB`. -/
@[simp, grind =]
lemma mem_regionQB_iff (θ : ℝ) (q : Plane) :
    q ∈ regionQB θ ↔ q 0 < 0 ∧ -q 0 * Real.tan θ ≤ q 1 := Iff.rfl

/-- Membership characterization for `regionQBClosed`. -/
@[simp, grind =]
lemma mem_regionQBClosed_iff (θ : ℝ) (q : Plane) :
    q ∈ regionQBClosed θ ↔ q 0 ≤ 0 ∧ -q 0 * Real.tan θ ≤ q 1 := Iff.rfl

/-- Membership characterization for `wallA`. -/
@[simp, grind =]
lemma mem_wallA_iff (θ : ℝ) (q : Plane) :
    q ∈ wallA θ ↔ 0 ≤ q 0 ∧ q 1 = q 0 * Real.cot θ := Iff.rfl

/-- Membership characterization for `wallB`. -/
@[simp, grind =]
lemma mem_wallB_iff (θ : ℝ) (q : Plane) :
    q ∈ wallB θ ↔ q 0 ≤ 0 ∧ q 1 = -q 0 * Real.tan θ := Iff.rfl

/-- Membership characterization for `wedge`. -/
@[simp, grind =]
lemma mem_wedge_iff (θ : ℝ) (q : Plane) :
    q ∈ wedge θ ↔ q ∈ wallA θ ∨ q ∈ wallB θ := Iff.rfl

/-- Membership characterization for `allowedRegion`. -/
@[simp, grind =]
lemma mem_allowedRegion_iff (θ : ℝ) (q : Plane) :
    q ∈ allowedRegion θ ↔ q ∈ regionQA θ ∨ q ∈ regionQB θ := Iff.rfl

/-- The origin belongs to `wallA θ`. -/
lemma zero_mem_wallA (θ : ℝ) : (0 : Plane) ∈ wallA θ := by simp

/-- The origin belongs to `wallB θ`. -/
lemma zero_mem_wallB (θ : ℝ) : (0 : Plane) ∈ wallB θ := by simp

/-- The origin belongs to `regionQA θ`. -/
lemma zero_mem_regionQA (θ : ℝ) : (0 : Plane) ∈ regionQA θ := by simp

/-- The origin belongs to `regionQBClosed θ`. -/
lemma zero_mem_regionQBClosed (θ : ℝ) : (0 : Plane) ∈ regionQBClosed θ := by simp

/-- The origin belongs to `allowedRegion θ`. -/
lemma zero_mem_allowedRegion (θ : ℝ) : (0 : Plane) ∈ allowedRegion θ :=
  Or.inl (zero_mem_regionQA θ)

/-- Inclusion of the right wall `wallA θ` into `regionQA θ`. -/
lemma wallA_subset_regionQA (θ : ℝ) : wallA θ ⊆ regionQA θ := by
  rintro q ⟨hx, hy⟩
  exact ⟨hx, hy.symm.le⟩

/-- Inclusion of the left wall `wallB θ` into `regionQBClosed θ`. -/
lemma wallB_subset_regionQBClosed (θ : ℝ) : wallB θ ⊆ regionQBClosed θ := by
  rintro q ⟨hx, hy⟩
  exact ⟨hx, hy.symm.le⟩

/-- Inclusion of `regionQB θ` into `regionQBClosed θ`. -/
lemma regionQB_subset_regionQBClosed (θ : ℝ) : regionQB θ ⊆ regionQBClosed θ := by
  rintro q ⟨hx, hy⟩
  exact ⟨hx.le, hy⟩

/-- Characterization of `wallA θ` in the wedge-aligned coordinates `(⟪q, erW θ⟫, ⟪q, eθW θ⟫)`. -/
lemma mem_wallA_iff_wedgeCoords {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (q : Plane) :
    q ∈ wallA θ ↔ 0 ≤ ⟪q, erW θ⟫_ℝ ∧ ⟪q, eθW θ⟫_ℝ = 0 := by
  have hs : 0 < Real.sin θ := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hcot : 0 < Real.cot θ := cot_pos_of_mem_Ioo_pi_div_two hθ
  constructor
  · rintro ⟨hx, hy⟩
    have hy0 : 0 ≤ q 1 := by rw [hy]; exact mul_nonneg hx hcot.le
    refine ⟨?_, ?_⟩
    · rw [inner_plane, erW_zero, erW_one]
      exact add_nonneg (mul_nonneg hx hs.le) (mul_nonneg hy0 hc.le)
    · rw [inner_plane, eθW_zero, eθW_one, hy, Real.cot_eq_cos_div_sin]
      field_simp [hs.ne']
      ring
  · rintro ⟨hr, hperp⟩
    let r := ⟪q, erW θ⟫_ℝ
    have hq : q = r • erW θ := by
      conv_lhs => rw [plane_eq_inner_erW_eθW θ q]
      simp [r, hperp]
    have hx : q 0 = r * Real.sin θ := by rw [hq]; simp
    have hy : q 1 = r * Real.cos θ := by rw [hq]; simp
    refine ⟨?_, ?_⟩
    · rw [hx]; exact mul_nonneg hr hs.le
    · rw [hx, hy, Real.cot_eq_cos_div_sin]
      field_simp [hs.ne']

/-- Characterization of `wallB θ` in the wedge-aligned coordinates `(⟪q, erW θ⟫, ⟪q, eθW θ⟫)`. -/
lemma mem_wallB_iff_wedgeCoords {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (q : Plane) :
    q ∈ wallB θ ↔ ⟪q, erW θ⟫_ℝ = 0 ∧ 0 ≤ ⟪q, eθW θ⟫_ℝ := by
  have hs : 0 < Real.sin θ := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have htan : 0 < Real.tan θ := tan_pos_of_mem_Ioo_pi_div_two hθ
  constructor
  · rintro ⟨hx, hy⟩
    have hy0 : 0 ≤ q 1 := by rw [hy]; exact mul_nonneg (neg_nonneg.mpr hx) htan.le
    refine ⟨?_, ?_⟩
    · rw [inner_plane, erW_zero, erW_one, hy, Real.tan_eq_sin_div_cos]
      field_simp [hc.ne']
      ring
    · rw [inner_plane, eθW_zero, eθW_one]
      exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos hx (neg_nonpos.mpr hc.le))
        (mul_nonneg hy0 hs.le)
  · rintro ⟨hr, hperp⟩
    let s := ⟪q, eθW θ⟫_ℝ
    have hq : q = s • eθW θ := by
      conv_lhs => rw [plane_eq_inner_erW_eθW θ q]
      simp [s, hr]
    have hx : q 0 = -(s * Real.cos θ) := by rw [hq]; simp
    have hy : q 1 = s * Real.sin θ := by rw [hq]; simp
    refine ⟨?_, ?_⟩
    · rw [hx]; exact neg_nonpos.mpr (mul_nonneg hperp hc.le)
    · rw [hx, hy, Real.tan_eq_sin_div_cos]
      field_simp [hc.ne']

/-- Ray parametrization of the right wall `wallA θ`. -/
lemma mem_wallA_iff_exists_nonneg_smul {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (q : Plane) :
    q ∈ wallA θ ↔ ∃ r : ℝ, 0 ≤ r ∧ q = r • erW θ := by
  rw [mem_wallA_iff_wedgeCoords hθ]
  constructor
  · rintro ⟨hr, hperp⟩
    refine ⟨⟪q, erW θ⟫_ℝ, hr, ?_⟩
    conv_lhs => rw [plane_eq_inner_erW_eθW θ q]
    simp [hperp]
  · rintro ⟨r, hr, rfl⟩
    simp [inner_smul_left, hr]

/-- Ray parametrization of the left wall `wallB θ`. -/
lemma mem_wallB_iff_exists_nonneg_smul {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (q : Plane) :
    q ∈ wallB θ ↔ ∃ s : ℝ, 0 ≤ s ∧ q = s • eθW θ := by
  rw [mem_wallB_iff_wedgeCoords hθ]
  constructor
  · rintro ⟨hr, hperp⟩
    refine ⟨⟪q, eθW θ⟫_ℝ, hperp, ?_⟩
    conv_lhs => rw [plane_eq_inner_erW_eθW θ q]
    simp [hr]
  · rintro ⟨s, hs, rfl⟩
    simp [inner_smul_left, hs]

/-- Wedge-frame characterization of `regionQA θ`. -/
lemma mem_regionQA_iff_wedgeCoords {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (q : Plane) :
    q ∈ regionQA θ ↔ 0 ≤ q 0 ∧ 0 ≤ ⟪q, eθW θ⟫_ℝ := by
  have hs : 0 < Real.sin θ := sin_pos_of_mem_Ioo_pi_div_two hθ
  simp only [mem_regionQA_iff, Real.cot_eq_cos_div_sin, inner_plane, eθW_zero, eθW_one]
  refine and_congr_right fun _ => ?_
  rw [mul_div_assoc', div_le_iff₀ hs]
  constructor <;> intro h <;> linarith

/-- Wedge-frame characterization of `regionQB θ`. -/
lemma mem_regionQB_iff_wedgeCoords {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (q : Plane) :
    q ∈ regionQB θ ↔ q 0 < 0 ∧ 0 ≤ ⟪q, erW θ⟫_ℝ := by
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  simp only [mem_regionQB_iff, Real.tan_eq_sin_div_cos, inner_plane, erW_zero, erW_one]
  refine and_congr_right fun _ => ?_
  rw [mul_div_assoc', div_le_iff₀ hc]
  constructor <;> intro h <;> linarith

/-- Wedge-frame characterization of `regionQBClosed θ`. -/
lemma mem_regionQBClosed_iff_wedgeCoords {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (q : Plane) :
    q ∈ regionQBClosed θ ↔ q 0 ≤ 0 ∧ 0 ≤ ⟪q, erW θ⟫_ℝ := by
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  simp only [mem_regionQBClosed_iff, Real.tan_eq_sin_div_cos, inner_plane, erW_zero, erW_one]
  refine and_congr_right fun _ => ?_
  rw [mul_div_assoc', div_le_iff₀ hc]
  constructor <;> intro h <;> linarith

/-- The allowed region equals `regionQA θ ∪ regionQBClosed θ`. -/
lemma allowedRegion_eq_union_closed (θ : ℝ) :
    allowedRegion θ = regionQA θ ∪ regionQBClosed θ := by
  ext q
  simp only [Set.mem_union, mem_allowedRegion_iff, mem_regionQA_iff, mem_regionQB_iff,
    mem_regionQBClosed_iff]
  constructor
  · rintro (hA | ⟨hx, hy⟩)
    · exact Or.inl hA
    · exact Or.inr ⟨hx.le, hy⟩
  · rintro (hA | ⟨hx, hy⟩)
    · exact Or.inl hA
    · rcases lt_or_eq_of_le hx with hlt | heq
      · exact Or.inr ⟨hlt, hy⟩
      · refine Or.inl ⟨heq.symm.le, ?_⟩
        simpa [heq] using hy

/-- Fundamental equivalence between the Cartesian wedge region `allowedRegion θ` and
the rotated first quadrant `{q | 0 ≤ ⟪q, erW θ⟫_ℝ ∧ 0 ≤ ⟪q, eθW θ⟫_ℝ}` in $\mathcal{B}_W$. -/
lemma mem_allowedRegion_iff_wedgeCoords {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (q : Plane) :
    q ∈ allowedRegion θ ↔ 0 ≤ ⟪q, erW θ⟫_ℝ ∧ 0 ≤ ⟪q, eθW θ⟫_ℝ := by
  have hs : 0 < Real.sin θ := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  rw [mem_allowedRegion_iff, mem_regionQA_iff_wedgeCoords hθ, mem_regionQB_iff_wedgeCoords hθ]
  constructor
  · rintro (⟨hx, hperp⟩ | ⟨hx, hr⟩)
    · have hperp' : 0 ≤ q 0 * -Real.cos θ + q 1 * Real.sin θ := by
        simpa [inner_plane] using hperp
      have hy : 0 ≤ q 1 := nonneg_of_mul_nonneg_left (by nlinarith [mul_nonneg hx hc.le]) hs
      refine ⟨?_, hperp⟩
      rw [inner_plane, erW_zero, erW_one]
      exact add_nonneg (mul_nonneg hx hs.le) (mul_nonneg hy hc.le)
    · have hr' : 0 ≤ q 0 * Real.sin θ + q 1 * Real.cos θ := by
        simpa [inner_plane] using hr
      have hy : 0 ≤ q 1 :=
        nonneg_of_mul_nonneg_left (by nlinarith [mul_nonneg (neg_nonneg.mpr hx.le) hs.le]) hc
      refine ⟨hr, ?_⟩
      rw [inner_plane, eθW_zero, eθW_one]
      exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos hx.le (neg_nonpos.mpr hc.le))
        (mul_nonneg hy hs.le)
  · rintro ⟨hr, hperp⟩
    rcases le_or_gt 0 (q 0) with hx | hx
    · exact Or.inl ⟨hx, hperp⟩
    · exact Or.inr ⟨hx, hr⟩

/-- Wedge-frame characterization of the boundary `wedge θ`. -/
lemma mem_wedge_iff_wedgeCoords {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (q : Plane) :
    q ∈ wedge θ ↔
      0 ≤ ⟪q, erW θ⟫_ℝ ∧ 0 ≤ ⟪q, eθW θ⟫_ℝ ∧ (⟪q, erW θ⟫_ℝ = 0 ∨ ⟪q, eθW θ⟫_ℝ = 0) := by
  rw [mem_wedge_iff, mem_wallA_iff_wedgeCoords hθ, mem_wallB_iff_wedgeCoords hθ]
  grind

/-- The intersection of the two wedge walls is the vertex `{0}`. -/
lemma wallA_inter_wallB {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    wallA θ ∩ wallB θ = ({0} : Set Plane) := by
  ext q
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_wallA_iff_wedgeCoords hθ,
    mem_wallB_iff_wedgeCoords hθ]
  constructor
  · rintro ⟨⟨_, hperp⟩, ⟨hr, _⟩⟩
    conv_lhs => rw [plane_eq_inner_erW_eθW θ q]
    simp [hr, hperp]
  · rintro rfl
    simp

/-- The left wall `wallB θ` is contained in `allowedRegion θ` (since `0 ∈ regionQA θ` and
points with `x < 0` belong to `regionQB θ`). -/
lemma wallB_subset_allowedRegion {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    wallB θ ⊆ allowedRegion θ := by
  intro q hq
  rw [mem_wallB_iff_wedgeCoords hθ] at hq
  rw [mem_allowedRegion_iff_wedgeCoords hθ]
  exact ⟨hq.1.ge, hq.2⟩

/-- The full wedge boundary `wedge θ` is contained in `allowedRegion θ`. -/
lemma wedge_subset_allowedRegion {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    wedge θ ⊆ allowedRegion θ := by
  rintro q (hqA | hqB)
  · exact Or.inl (wallA_subset_regionQA θ hqA)
  · exact wallB_subset_allowedRegion hθ hqB

/-- Witness: `erW θ` lies on `wallA θ`. -/
lemma erW_mem_wallA {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) : erW θ ∈ wallA θ := by
  rw [mem_wallA_iff_wedgeCoords hθ]
  simp

/-- Witness: `eθW θ` lies on `wallB θ`. -/
lemma eθW_mem_wallB {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) : eθW θ ∈ wallB θ := by
  rw [mem_wallB_iff_wedgeCoords hθ]
  simp

/-- Witness: `(1 / 2) • erW θ + (1 / 2) • eθW θ` lies in the interior `allowedRegion θ \ wedge θ`
whenever `θ ∈ (0, π / 2)`. -/
lemma interior_witness_mem_allowedRegion_diff_wedge {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ((1 / 2 : ℝ) • erW θ + (1 / 2 : ℝ) • eθW θ) ∈ allowedRegion θ \ wedge θ := by
  rw [Set.mem_sdiff, mem_allowedRegion_iff_wedgeCoords hθ, mem_wedge_iff_wedgeCoords hθ]
  simp only [inner_add_left, inner_smul_left, inner_erW_self, inner_eθW_self, inner_erW_eθW,
    inner_eθW_erW]
  norm_num

end WedgeRegions

end Papers.arxiv_2206_04997
