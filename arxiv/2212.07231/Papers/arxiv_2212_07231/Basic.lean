module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Turner, Timo Berthold, Mathieu
   Besançon, Thorsten Koch, "Cutting Plane Selection with Analytic Centers and Multiregression",
   arXiv:2212.07231, https://arxiv.org/abs/2212.07231. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.AnalyticCenter
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.SplitCuts.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# MIP Formulation, Euclidean Geometry, and Valid Cuts

Foundational definitions and structural lemmas for the bounded mixed-integer linear programming
formulation `(P)`, its continuous LP relaxation polytope, its optimal face, globally valid cutting
planes, stacked matrix half-space presentations for analytic centers, and Euclidean $\ell^2$ norm,
distance, and orthogonal hyperplane projection in finite-dimensional coordinate space.

## Main declarations

- `eucVec`, `eucNorm`, `eucDist`, `orthProj`: Euclidean $\ell^2$ vector embedding, norm,
  distance, and orthogonal projection onto a hyperplane $\{z \mid \alpha^\top z = \beta\}$.
- `lpRelaxSet`, `mipFeasibleSet`, `lpOptimalFace`, `lpOptimalValue`, `mipOptimalValue`: the
  bounded MIP formulation `(P)`, its continuous LP relaxation, optimal face, and optimal values.
- `fullLPMatrix`, `fullLPRhs`, `optFaceMatrix`, `optFaceRhs`: explicit matrix half-space
  presentations linking `(P)` and its optimal face to `Matrix.halfspacePolyhedron` and
  `Optimization.intrinsicAnalyticCenter`.
- `IsMIPCut`, `lpOptimalValue_le_sInf_inter_validIneq`, `mipOptimalValue_eq_inter_validIneq`:
  globally valid cuts and relaxation bound monotonicity.

## Source correspondence

Corresponds to `main.tex`:

- Section 1 (`\label{eq:mip}`, lines 144–149): `lpRelaxSet`, `mipFeasibleSet`, `lpOptimalFace`,
  `lpOptimalValue`, `mipOptimalValue`, `IsMIPCut`, `lpOptimalValue_le_sInf_inter_validIneq`,
  `sInf_inter_validIneq_le_mipOptimalValue`, `mipOptimalValue_eq_inter_validIneq`.
- Section 1 & Section 3.3 (lines 176–190, 578–593): `eucVec`, `eucNorm`, `eucDist`, `orthProj`,
  `dotProduct_orthProj_eq`, `eucDist_sq_add_of_dotProduct_eq`,
  `eucDist_orthProj_le_of_dotProduct_eq`, `eucDist_orthProj_eq_iff`.
- Section 3.1 (lines 251–267): `fullLPMatrix`, `fullLPRhs`,
  `fullLPMatrix_halfspacePolyhedron`, `mem_polyhedronStrictInterior_fullLP_iff`,
  `optFaceMatrix`, `optFaceRhs`, `optFaceMatrix_halfspacePolyhedron_eq_lpOptimalFace`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter PaperLib
open scoped Matrix BigOperators

namespace Papers.arxiv_2212_07231

/-! ### Euclidean $\ell^2$ norm, distance, and orthogonal hyperplane projection -/

section EucVecBasic

variable {n : Type*}

/-- Embed a coordinate vector `x : n → ℝ` into `EuclideanSpace ℝ n` endowed with the $\ell^2$ norm
(distinguishing it from the sup norm on `n → ℝ`). -/
def eucVec (x : n → ℝ) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 x

/-- Definitional equality for `eucVec`. -/
lemma eucVec_def (x : n → ℝ) :
    eucVec x = WithLp.toLp 2 x :=
  rfl

/-- Coordinatewise application of `eucVec`. -/
@[simp, grind =]
lemma eucVec_apply (x : n → ℝ) (i : n) :
    eucVec x i = x i :=
  rfl

/-- `eucVec` maps zero to zero. -/
@[simp]
lemma eucVec_zero :
    eucVec (0 : n → ℝ) = 0 :=
  rfl

/-- `eucVec` preserves addition. -/
@[simp]
lemma eucVec_add (x y : n → ℝ) :
    eucVec (x + y) = eucVec x + eucVec y :=
  rfl

/-- `eucVec` preserves subtraction. -/
@[simp]
lemma eucVec_sub (x y : n → ℝ) :
    eucVec (x - y) = eucVec x - eucVec y :=
  rfl

/-- `eucVec` preserves scalar multiplication. -/
@[simp]
lemma eucVec_smul (r : ℝ) (x : n → ℝ) :
    eucVec (r • x) = r • eucVec x :=
  rfl

/-- `eucVec x = 0` if and only if `x = 0`. -/
@[simp]
lemma eucVec_eq_zero_iff {x : n → ℝ} :
    eucVec x = 0 ↔ x = 0 :=
  ⟨fun h ↦ funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ n ↦ v i) h,
   fun h ↦ h ▸ rfl⟩

end EucVecBasic

section EuclideanNorm

variable {n : Type*} [Fintype n]

/-- The real inner product of `eucVec x` and `eucVec y` equals the dot product `x ⬝ᵥ y`. -/
@[simp, grind =]
lemma inner_eucVec (x y : n → ℝ) :
    inner ℝ (eucVec x) (eucVec y) = x ⬝ᵥ y := by
  rw [eucVec_def, eucVec_def, EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct_comm]

/-- The Euclidean $\ell^2$ norm $\|(x_i)_i\|_2$ on `n → ℝ`. -/
noncomputable def eucNorm (x : n → ℝ) : ℝ :=
  ‖eucVec x‖

/-- Definitional equality for `eucNorm`. -/
lemma eucNorm_def (x : n → ℝ) :
    eucNorm x = ‖eucVec x‖ :=
  rfl

/-- `eucNorm x` is nonnegative. -/
lemma eucNorm_nonneg (x : n → ℝ) :
    0 ≤ eucNorm x :=
  norm_nonneg (eucVec x)

/-- `eucNorm 0 = 0`. -/
@[simp, grind =]
lemma eucNorm_zero :
    eucNorm (0 : n → ℝ) = 0 := by
  simp [eucNorm_def]

/-- `eucNorm x = 0` if and only if `x = 0`. -/
@[simp]
lemma eucNorm_eq_zero_iff {x : n → ℝ} :
    eucNorm x = 0 ↔ x = 0 := by
  simp [eucNorm_def]

/-- `0 < eucNorm x` if and only if `x ≠ 0`. -/
lemma eucNorm_pos_iff {x : n → ℝ} :
    0 < eucNorm x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_eq, eq_comm, eucNorm_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨eucNorm_nonneg x, h⟩⟩

/-- The squared Euclidean norm equals `x ⬝ᵥ x`. -/
theorem eucNorm_sq (x : n → ℝ) :
    eucNorm x ^ 2 = x ⬝ᵥ x := by
  rw [eucNorm_def, EuclideanSpace.real_norm_sq_eq]
  simp only [eucVec_apply, dotProduct, sq]

/-- `‖eucVec x‖ = √(x ⬝ᵥ x)`. -/
theorem norm_eucVec_eq_sqrt_dotProduct (x : n → ℝ) :
    ‖eucVec x‖ = Real.sqrt (x ⬝ᵥ x) := by
  rw [← eucNorm_def, ← eucNorm_sq, Real.sqrt_sq (eucNorm_nonneg x)]

/-- `eucNorm x = √(x ⬝ᵥ x)`. -/
theorem eucNorm_eq_sqrt_dotProduct (x : n → ℝ) :
    eucNorm x = Real.sqrt (x ⬝ᵥ x) :=
  norm_eucVec_eq_sqrt_dotProduct x

/-- Positive homogeneity of `eucNorm`. -/
lemma eucNorm_smul (r : ℝ) (x : n → ℝ) :
    eucNorm (r • x) = |r| * eucNorm x := by
  simp [eucNorm_def, norm_smul]

/-- Cauchy–Schwarz inequality for `dotProduct` and `eucNorm`. -/
theorem abs_dotProduct_le_eucNorm_mul (x y : n → ℝ) :
    |x ⬝ᵥ y| ≤ eucNorm x * eucNorm y := by
  rw [← inner_eucVec, eucNorm_def, eucNorm_def]
  exact abs_real_inner_le_norm (eucVec x) (eucVec y)

/-- Non-absolute Cauchy–Schwarz upper bound `x ⬝ᵥ y ≤ eucNorm x * eucNorm y`. -/
theorem dotProduct_le_eucNorm_mul (x y : n → ℝ) :
    x ⬝ᵥ y ≤ eucNorm x * eucNorm y :=
  (le_abs_self (x ⬝ᵥ y)).trans (abs_dotProduct_le_eucNorm_mul x y)

/-- Euclidean $\ell^2$ distance between two vectors in `n → ℝ`. -/
noncomputable def eucDist (x y : n → ℝ) : ℝ :=
  eucNorm (x - y)

/-- Definitional equality for `eucDist`. -/
lemma eucDist_def (x y : n → ℝ) :
    eucDist x y = eucNorm (x - y) :=
  rfl

/-- `eucDist` agrees with `dist` on `EuclideanSpace ℝ n`. -/
lemma eucDist_eq_dist (x y : n → ℝ) :
    eucDist x y = dist (eucVec x) (eucVec y) := by
  rw [eucDist_def, eucNorm_def, eucVec_sub, dist_eq_norm]

/-- `eucDist` is nonnegative. -/
lemma eucDist_nonneg (x y : n → ℝ) :
    0 ≤ eucDist x y :=
  eucNorm_nonneg (x - y)

/-- `eucDist` is symmetric. -/
lemma eucDist_comm (x y : n → ℝ) :
    eucDist x y = eucDist y x := by
  simp [eucDist_eq_dist, dist_comm]

/-- Triangle inequality for `eucDist`. -/
lemma eucDist_triangle (x y z : n → ℝ) :
    eucDist x z ≤ eucDist x y + eucDist y z := by
  simp only [eucDist_eq_dist]
  exact dist_triangle (eucVec x) (eucVec y) (eucVec z)

/-- Orthogonal projection of `x` onto the hyperplane $\{z \mid \alpha^\top z = \beta\}$:
$x - \frac{\alpha^\top x - \beta}{\alpha^\top \alpha} \alpha$. -/
noncomputable def orthProj (α : n → ℝ) (β : ℝ) (x : n → ℝ) : n → ℝ :=
  x - ((α ⬝ᵥ x - β) / (α ⬝ᵥ α)) • α

/-- Definitional equality for `orthProj`. -/
lemma orthProj_def (α : n → ℝ) (β : ℝ) (x : n → ℝ) :
    orthProj α β x = x - ((α ⬝ᵥ x - β) / (α ⬝ᵥ α)) • α :=
  rfl

/-- For `α ≠ 0`, `orthProj α β x` lies on the hyperplane `α ⬝ᵥ z = β`. -/
theorem dotProduct_orthProj_eq {α : n → ℝ} (hα : α ≠ 0) (β : ℝ) (x : n → ℝ) :
    α ⬝ᵥ orthProj α β x = β := by
  have hnorm_pos : 0 < eucNorm α := eucNorm_pos_iff.mpr hα
  have hαdot : α ⬝ᵥ α ≠ 0 := by
    rw [← eucNorm_sq]
    exact pow_ne_zero 2 hnorm_pos.ne'
  rw [orthProj_def, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    div_mul_cancel₀ _ hαdot]
  ring

/-- Pythagorean identity for orthogonal projection onto $\{z \mid \alpha^\top z = \beta\}$. -/
theorem eucDist_sq_add_of_dotProduct_eq {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {x y : n → ℝ}
    (hy : α ⬝ᵥ y = β) :
    eucDist x y ^ 2 = eucDist x (orthProj α β x) ^ 2 + eucDist (orthProj α β x) y ^ 2 := by
  let p := orthProj α β x
  have hp : α ⬝ᵥ p = β := dotProduct_orthProj_eq hα β x
  have hxp : x - p = ((α ⬝ᵥ x - β) / (α ⬝ᵥ α)) • α := by
    simp [p, orthProj_def]
  have hxy : x - y = (x - p) + (p - y) := by
    ext i
    simp
  have horth : (x - p) ⬝ᵥ (p - y) = 0 := by
    rw [hxp, smul_dotProduct, smul_eq_mul, dotProduct_sub, hp, hy, sub_self, mul_zero]
  have hcomm : (p - y) ⬝ᵥ (x - p) = 0 := by
    rw [dotProduct_comm, horth]
  simp only [eucDist_def, eucNorm_sq]
  rw [hxy, add_dotProduct, dotProduct_add, dotProduct_add, horth, hcomm]
  ring

/-- Every point on $\{z \mid \alpha^\top z = \beta\}$ has distance to `x` at least that of
`orthProj α β x`. -/
theorem eucDist_orthProj_le_of_dotProduct_eq {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {x y : n → ℝ}
    (hy : α ⬝ᵥ y = β) :
    eucDist x (orthProj α β x) ≤ eucDist x y := by
  have hpyth := eucDist_sq_add_of_dotProduct_eq hα (x := x) hy
  have hsq : eucDist x (orthProj α β x) ^ 2 ≤ eucDist x y ^ 2 := by
    nlinarith [sq_nonneg (eucDist (orthProj α β x) y)]
  exact (sq_le_sq₀ (eucDist_nonneg _ _) (eucDist_nonneg _ _)).mp hsq

/-- `orthProj α β x` is the unique point on $\{z \mid \alpha^\top z = \beta\}$ attaining the
minimum Euclidean distance from `x`. -/
theorem eucDist_orthProj_eq_iff {α : n → ℝ} (hα : α ≠ 0) {β : ℝ} {x y : n → ℝ}
    (hy : α ⬝ᵥ y = β) :
    eucDist x y = eucDist x (orthProj α β x) ↔ y = orthProj α β x := by
  constructor
  · intro heq
    have hpyth := eucDist_sq_add_of_dotProduct_eq hα (x := x) hy
    rw [heq] at hpyth
    have hsq0 : eucDist (orthProj α β x) y ^ 2 = 0 := by linarith
    have hzero : eucNorm (orthProj α β x - y) = 0 := by
      have : eucDist (orthProj α β x) y = 0 := sq_eq_zero_iff.mp hsq0
      simpa [eucDist_def] using this
    exact (sub_eq_zero.mp (eucNorm_eq_zero_iff.mp hzero)).symm
  · rintro rfl
    rfl

end EuclideanNorm

/-! ### MIP formulation `(P)`, LP relaxation, optimal face, and valid cuts -/

section RhsAndMatrixEntry

variable {m n : Type*}

/-- Stacked right-hand side `(b, u, -l)` paired with `fullLPMatrix A`. -/
def fullLPRhs (b : m → ℝ) (l u : n → ℝ) : m ⊕ n ⊕ n → ℝ :=
  Sum.elim b (Sum.elim u (-l))

/-- Evaluation of `fullLPRhs b l u` on `Sum.inl i`. -/
@[simp, grind =]
lemma fullLPRhs_inl (b : m → ℝ) (l u : n → ℝ) (i : m) :
    fullLPRhs b l u (Sum.inl i) = b i :=
  rfl

/-- Evaluation of `fullLPRhs b l u` on `Sum.inr (Sum.inl k)`. -/
@[simp, grind =]
lemma fullLPRhs_inr_inl (b : m → ℝ) (l u : n → ℝ) (k : n) :
    fullLPRhs b l u (Sum.inr (Sum.inl k)) = u k :=
  rfl

/-- Evaluation of `fullLPRhs b l u` on `Sum.inr (Sum.inr k)`. -/
@[simp, grind =]
lemma fullLPRhs_inr_inr (b : m → ℝ) (l u : n → ℝ) (k : n) :
    fullLPRhs b l u (Sum.inr (Sum.inr k)) = -l k :=
  rfl

/-- Stacked right-hand side for `optFaceMatrix A c` at objective value `vOpt`. -/
def optFaceRhs (b : m → ℝ) (l u : n → ℝ) (vOpt : ℝ) :
    (m ⊕ n ⊕ n) ⊕ Unit ⊕ Unit → ℝ :=
  Sum.elim (fullLPRhs b l u) (Sum.elim (fun _ ↦ vOpt) (fun _ ↦ -vOpt))

/-- Evaluation of `optFaceRhs` on `Sum.inl r'`. -/
@[simp, grind =]
lemma optFaceRhs_inl (b : m → ℝ) (l u : n → ℝ) (vOpt : ℝ) (r' : m ⊕ n ⊕ n) :
    optFaceRhs b l u vOpt (Sum.inl r') = fullLPRhs b l u r' :=
  rfl

/-- Evaluation of `optFaceRhs` on `Sum.inr (Sum.inl ())`. -/
@[simp, grind =]
lemma optFaceRhs_inr_inl (b : m → ℝ) (l u : n → ℝ) (vOpt : ℝ) :
    optFaceRhs b l u vOpt (Sum.inr (Sum.inl ())) = vOpt :=
  rfl

/-- Evaluation of `optFaceRhs` on `Sum.inr (Sum.inr ())`. -/
@[simp, grind =]
lemma optFaceRhs_inr_inr (b : m → ℝ) (l u : n → ℝ) (vOpt : ℝ) :
    optFaceRhs b l u vOpt (Sum.inr (Sum.inr ())) = -vOpt :=
  rfl

/-- Stacked half-space matrix `(m ⊕ n ⊕ n) × n` encoding `A x ≤ b`, `x ≤ u`, and `-x ≤ -l`. -/
noncomputable def fullLPMatrix (A : Matrix m n ℝ) : Matrix (m ⊕ n ⊕ n) n ℝ := by
  classical
  exact Matrix.of fun r j ↦
    match r with
    | Sum.inl i => A i j
    | Sum.inr (Sum.inl k) => if k = j then 1 else 0
    | Sum.inr (Sum.inr k) => if k = j then -1 else 0

/-- Entry evaluation of `fullLPMatrix A` on `Sum.inl i`. -/
@[simp, grind =]
lemma fullLPMatrix_apply_inl (A : Matrix m n ℝ) (i : m) (j : n) :
    fullLPMatrix A (Sum.inl i) j = A i j := by
  classical
  simp [fullLPMatrix]

/-- Entry evaluation of `fullLPMatrix A` on `Sum.inr (Sum.inl k)`. -/
@[simp, grind =]
lemma fullLPMatrix_apply_inr_inl [DecidableEq n] (A : Matrix m n ℝ) (k j : n) :
    fullLPMatrix A (Sum.inr (Sum.inl k)) j = if k = j then 1 else 0 := by
  classical
  simp only [fullLPMatrix, Matrix.of_apply]
  split_ifs <;> rfl

/-- Entry evaluation of `fullLPMatrix A` on `Sum.inr (Sum.inr k)`. -/
@[simp, grind =]
lemma fullLPMatrix_apply_inr_inr [DecidableEq n] (A : Matrix m n ℝ) (k j : n) :
    fullLPMatrix A (Sum.inr (Sum.inr k)) j = if k = j then -1 else 0 := by
  classical
  simp only [fullLPMatrix, Matrix.of_apply]
  split_ifs <;> rfl

end RhsAndMatrixEntry

section MIPFormulation

variable {m n : Type*} [Fintype n]

/-- Continuous LP relaxation polytope $\{x \in \mathbb{R}^n \mid A x \le b,\; l \le x \le u\}$
of problem `(P)`. -/
def lpRelaxSet (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → ℝ) : Set (n → ℝ) :=
  A.halfspacePolyhedron b ∩ Set.Icc l u

/-- Definitional equality for `lpRelaxSet`. -/
lemma lpRelaxSet_def (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → ℝ) :
    lpRelaxSet A b l u = A.halfspacePolyhedron b ∩ Set.Icc l u :=
  rfl

/-- Membership characterization for `lpRelaxSet`. -/
@[simp, grind =]
lemma mem_lpRelaxSet_iff {A : Matrix m n ℝ} {b : m → ℝ} {l u x : n → ℝ} :
    x ∈ lpRelaxSet A b l u ↔ A *ᵥ x ≤ b ∧ l ≤ x ∧ x ≤ u := by
  simp [lpRelaxSet_def, Set.mem_Icc]

/-- The continuous LP relaxation `lpRelaxSet A b l u` is convex. -/
theorem convex_lpRelaxSet (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → ℝ) :
    Convex ℝ (lpRelaxSet A b l u) :=
  (A.convex_halfspacePolyhedron b).inter (convex_Icc l u)

/-- The continuous LP relaxation `lpRelaxSet A b l u` is closed in `n → ℝ`. -/
theorem isClosed_lpRelaxSet (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → ℝ) :
    IsClosed (lpRelaxSet A b l u) :=
  (A.isClosed_halfspacePolyhedron b).inter isClosed_Icc

/-- The continuous LP relaxation `lpRelaxSet A b l u` is bounded because variable bounds `l ≤ x ≤ u`
confine every coordinate. -/
theorem isBounded_lpRelaxSet (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → ℝ) :
    Bornology.IsBounded (lpRelaxSet A b l u) := by
  let R : ℝ := ∑ j : n, (|l j| + |u j|)
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ by positivity
  refine (Metric.isBounded_iff_subset_closedBall (c := (0 : n → ℝ))).mpr ⟨R, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  intro j
  have hx' := mem_lpRelaxSet_iff.mp hx
  have hxj_lo : -(|l j| + |u j|) ≤ x j := by
    linarith [neg_abs_le (l j), abs_nonneg (u j), hx'.2.1 j]
  have hxj_hi : x j ≤ |l j| + |u j| := by
    linarith [le_abs_self (u j), abs_nonneg (l j), hx'.2.2 j]
  have hj_le : |x j| ≤ |l j| + |u j| := abs_le.mpr ⟨hxj_lo, hxj_hi⟩
  have hsingle : |l j| + |u j| ≤ R :=
    Finset.single_le_sum (f := fun k ↦ |l k| + |u k|) (fun k _ ↦ by positivity) (Finset.mem_univ j)
  rw [Real.norm_eq_abs]
  exact hj_le.trans hsingle

/-- The continuous LP relaxation `lpRelaxSet A b l u` is compact. -/
theorem isCompact_lpRelaxSet (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → ℝ) :
    IsCompact (lpRelaxSet A b l u) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_lpRelaxSet A b l u) (isBounded_lpRelaxSet A b l u)

/-- Mixed-integer feasible set of `(P)`: points in `lpRelaxSet A b l u` taking integer values on
coordinates `J : Set n`. -/
def mipFeasibleSet (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → ℝ) (J : Set n) : Set (n → ℝ) :=
  lpRelaxSet A b l u ∩ mixedIntPoints J

/-- Definitional equality for `mipFeasibleSet`. -/
lemma mipFeasibleSet_def (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → ℝ) (J : Set n) :
    mipFeasibleSet A b l u J = lpRelaxSet A b l u ∩ mixedIntPoints J :=
  rfl

/-- Membership characterization for `mipFeasibleSet`. -/
@[simp, grind =]
lemma mem_mipFeasibleSet_iff {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → ℝ} {J : Set n}
    {x : n → ℝ} :
    x ∈ mipFeasibleSet A b l u J ↔
      A *ᵥ x ≤ b ∧ l ≤ x ∧ x ≤ u ∧ ∀ j ∈ J, ∃ z : ℤ, (z : ℝ) = x j := by
  simp [mipFeasibleSet_def, and_assoc]

/-- `mipFeasibleSet` is contained in `lpRelaxSet`. -/
lemma mipFeasibleSet_subset_lpRelaxSet (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → ℝ) (J : Set n) :
    mipFeasibleSet A b l u J ⊆ lpRelaxSet A b l u :=
  Set.inter_subset_left

/-- The convex hull of `mipFeasibleSet` is contained in `lpRelaxSet`. -/
theorem convexHull_mipFeasibleSet_subset_lpRelaxSet
    (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → ℝ) (J : Set n) :
    convexHull ℝ (mipFeasibleSet A b l u J) ⊆ lpRelaxSet A b l u :=
  convexHull_min (mipFeasibleSet_subset_lpRelaxSet A b l u J) (convex_lpRelaxSet A b l u)

/-- Evaluation of `fullLPMatrix A *ᵥ x` on constraint rows `Sum.inl i`. -/
@[simp, grind =]
lemma fullLPMatrix_mulVec_inl (A : Matrix m n ℝ) (x : n → ℝ) (i : m) :
    (fullLPMatrix A *ᵥ x) (Sum.inl i) = (A *ᵥ x) i :=
  rfl

/-- Evaluation of `fullLPMatrix A *ᵥ x` on upper-bound rows `Sum.inr (Sum.inl k)`. -/
@[simp, grind =]
lemma fullLPMatrix_mulVec_inr_inl (A : Matrix m n ℝ) (x : n → ℝ) (k : n) :
    (fullLPMatrix A *ᵥ x) (Sum.inr (Sum.inl k)) = x k := by
  classical
  simp only [fullLPMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Evaluation of `fullLPMatrix A *ᵥ x` on lower-bound rows `Sum.inr (Sum.inr k)`. -/
@[simp, grind =]
lemma fullLPMatrix_mulVec_inr_inr (A : Matrix m n ℝ) (x : n → ℝ) (k : n) :
    (fullLPMatrix A *ᵥ x) (Sum.inr (Sum.inr k)) = -x k := by
  classical
  simp only [fullLPMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The stacked matrix half-space polyhedron
`(fullLPMatrix A).halfspacePolyhedron (fullLPRhs b l u)` equals `lpRelaxSet A b l u`. -/
theorem fullLPMatrix_halfspacePolyhedron (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → ℝ) :
    (fullLPMatrix A).halfspacePolyhedron (fullLPRhs b l u) = lpRelaxSet A b l u := by
  ext x
  rw [Matrix.mem_halfspacePolyhedron_iff, mem_lpRelaxSet_iff]
  simp only [Pi.le_def, Sum.forall, fullLPMatrix_mulVec_inl, fullLPMatrix_mulVec_inr_inl,
    fullLPMatrix_mulVec_inr_inr, fullLPRhs_inl, fullLPRhs_inr_inl, fullLPRhs_inr_inr,
    neg_le_neg_iff]
  tauto

/-- Characterization of `Optimization.polyhedronStrictInterior (fullLPMatrix A) (fullLPRhs b l u)`
in terms of strict inequality constraints and strict variable bounds. -/
theorem mem_polyhedronStrictInterior_fullLP_iff {A : Matrix m n ℝ} {b : m → ℝ} {l u x : n → ℝ} :
    x ∈ Optimization.polyhedronStrictInterior (fullLPMatrix A) (fullLPRhs b l u) ↔
      (∀ i, (A *ᵥ x) i < b i) ∧ (∀ j, l j < x j ∧ x j < u j) := by
  rw [Optimization.mem_polyhedronStrictInterior_iff]
  simp only [Sum.forall, fullLPMatrix_mulVec_inl, fullLPMatrix_mulVec_inr_inl,
    fullLPMatrix_mulVec_inr_inr, fullLPRhs_inl, fullLPRhs_inr_inl, fullLPRhs_inr_inr,
    neg_lt_neg_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun j ↦ ⟨h3 j, h2 j⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ (h2 j).2, fun j ↦ (h2 j).1⟩⟩

/-- Optimal face of the LP relaxation minimizing `c ⬝ᵥ x` over `lpRelaxSet A b l u`. -/
def lpOptimalFace (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) : Set (n → ℝ) :=
  {x ∈ lpRelaxSet A b l u | ∀ y ∈ lpRelaxSet A b l u, c ⬝ᵥ x ≤ c ⬝ᵥ y}

/-- Definitional equality for `lpOptimalFace`. -/
lemma lpOptimalFace_def (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) :
    lpOptimalFace A b c l u =
      {x ∈ lpRelaxSet A b l u | ∀ y ∈ lpRelaxSet A b l u, c ⬝ᵥ x ≤ c ⬝ᵥ y} :=
  rfl

/-- Membership characterization for `lpOptimalFace`. -/
@[simp, grind =]
lemma mem_lpOptimalFace_iff {A : Matrix m n ℝ} {b : m → ℝ} {c l u x : n → ℝ} :
    x ∈ lpOptimalFace A b c l u ↔
      x ∈ lpRelaxSet A b l u ∧ ∀ y ∈ lpRelaxSet A b l u, c ⬝ᵥ x ≤ c ⬝ᵥ y :=
  Iff.rfl

/-- The LP optimal face is contained in `lpRelaxSet`. -/
lemma lpOptimalFace_subset_lpRelaxSet (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) :
    lpOptimalFace A b c l u ⊆ lpRelaxSet A b l u :=
  fun _ hx ↦ hx.1

/-- The LP optimal face is convex. -/
theorem convex_lpOptimalFace (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) :
    Convex ℝ (lpOptimalFace A b c l u) := by
  intro x hx y hy a b₀ ha hb hab
  refine ⟨convex_lpRelaxSet A b l u hx.1 hy.1 ha hb hab, fun z hz ↦ ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hx.2 z hz) ha
  have h2 := mul_le_mul_of_nonneg_left (hy.2 z hz) hb
  linarith [show a * (c ⬝ᵥ z) + b₀ * (c ⬝ᵥ z) = c ⬝ᵥ z by linear_combination (c ⬝ᵥ z) * hab]

/-- Helper linear map for `c ⬝ᵥ ·` as a continuous functional on `n → ℝ`. -/
private lemma continuous_dotProduct_left (c : n → ℝ) :
    Continuous fun x : n → ℝ ↦ c ⬝ᵥ x := by
  let ℓ : (n → ℝ) →L[ℝ] ℝ := ∑ j : n, c j • ContinuousLinearMap.proj j
  have hℓ : (fun x : n → ℝ ↦ c ⬝ᵥ x) = ℓ := by
    ext x
    simp [ℓ, dotProduct]
  exact hℓ ▸ ℓ.continuous

/-- Every nonempty LP relaxation admits at least one point in `lpOptimalFace`. -/
theorem exists_mem_lpOptimalFace {A : Matrix m n ℝ} {b : m → ℝ} {c l u : n → ℝ}
    (hne : (lpRelaxSet A b l u).Nonempty) :
    (lpOptimalFace A b c l u).Nonempty := by
  obtain ⟨x, hx, hmin⟩ :=
    (isCompact_lpRelaxSet A b l u).exists_isMinOn hne (continuous_dotProduct_left c).continuousOn
  exact ⟨x, hx, fun y hy ↦ hmin hy⟩

/-- The LP optimal face is closed in `n → ℝ`. -/
theorem isClosed_lpOptimalFace (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) :
    IsClosed (lpOptimalFace A b c l u) := by
  have heq : lpOptimalFace A b c l u =
      lpRelaxSet A b l u ∩ ⋂ y ∈ lpRelaxSet A b l u, {x : n → ℝ | c ⬝ᵥ x ≤ c ⬝ᵥ y} := by
    ext x
    simp
  rw [heq]
  refine (isClosed_lpRelaxSet A b l u).inter (isClosed_biInter fun _ _ ↦ ?_)
  exact isClosed_le (continuous_dotProduct_left c) continuous_const

/-- The LP optimal face is bounded. -/
theorem isBounded_lpOptimalFace (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) :
    Bornology.IsBounded (lpOptimalFace A b c l u) :=
  (isBounded_lpRelaxSet A b l u).subset (lpOptimalFace_subset_lpRelaxSet A b c l u)

/-- The LP optimal face is compact. -/
theorem isCompact_lpOptimalFace (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) :
    IsCompact (lpOptimalFace A b c l u) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_lpOptimalFace A b c l u) (isBounded_lpOptimalFace A b c l u)

/-- Optimal value of the LP relaxation of `(P)`, defined via `sInf`. -/
noncomputable def lpOptimalValue (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) : ℝ :=
  sInf ((fun x ↦ c ⬝ᵥ x) '' lpRelaxSet A b l u)

/-- Definitional equality for `lpOptimalValue`. -/
lemma lpOptimalValue_def (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) :
    lpOptimalValue A b c l u = sInf ((fun x ↦ c ⬝ᵥ x) '' lpRelaxSet A b l u) :=
  rfl

/-- Optimal value of the MIP `(P)`, defined via `sInf`. -/
noncomputable def mipOptimalValue (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ)
    (J : Set n) : ℝ :=
  sInf ((fun x ↦ c ⬝ᵥ x) '' mipFeasibleSet A b l u J)

/-- Definitional equality for `mipOptimalValue`. -/
lemma mipOptimalValue_def (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) (J : Set n) :
    mipOptimalValue A b c l u J = sInf ((fun x ↦ c ⬝ᵥ x) '' mipFeasibleSet A b l u J) :=
  rfl

/-- The objective image of `lpRelaxSet A b l u` is bounded below because `lpRelaxSet` is compact. -/
theorem bddBelow_image_lpRelaxSet (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) :
    BddBelow ((fun x ↦ c ⬝ᵥ x) '' lpRelaxSet A b l u) := by
  by_cases hne : (lpRelaxSet A b l u).Nonempty
  · obtain ⟨x₀, hx₀⟩ := exists_mem_lpOptimalFace (c := c) hne
    exact ⟨c ⬝ᵥ x₀, fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hx₀.2 y hy⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]
    exact bddBelow_empty

/-- Every point on `lpOptimalFace A b c l u` achieves `lpOptimalValue A b c l u`. -/
theorem dotProduct_eq_lpOptimalValue_of_mem_lpOptimalFace {A : Matrix m n ℝ} {b : m → ℝ}
    {c l u x : n → ℝ} (hx : x ∈ lpOptimalFace A b c l u) :
    c ⬝ᵥ x = lpOptimalValue A b c l u := by
  rw [lpOptimalValue_def]
  apply le_antisymm
  · exact le_csInf ⟨c ⬝ᵥ x, x, hx.1, rfl⟩ fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hx.2 y hy
  · exact csInf_le (bddBelow_image_lpRelaxSet A b c l u) ⟨x, hx.1, rfl⟩

/-- `lpOptimalValue A b c l u` is at most `c ⬝ᵥ y` for every `y ∈ lpRelaxSet A b l u`. -/
theorem lpOptimalValue_le_of_mem_lpRelaxSet {A : Matrix m n ℝ} {b : m → ℝ} {c l u y : n → ℝ}
    (hy : y ∈ lpRelaxSet A b l u) :
    lpOptimalValue A b c l u ≤ c ⬝ᵥ y :=
  csInf_le (bddBelow_image_lpRelaxSet A b c l u) ⟨y, hy, rfl⟩

/-- Characterization of `lpOptimalFace` via `lpOptimalValue`: `x ∈ lpRelaxSet` is optimal if and
only if `c ⬝ᵥ x = lpOptimalValue A b c l u`. -/
theorem mem_lpOptimalFace_iff_eq_lpOptimalValue {A : Matrix m n ℝ} {b : m → ℝ} {c l u x : n → ℝ}
    (hx : x ∈ lpRelaxSet A b l u) :
    x ∈ lpOptimalFace A b c l u ↔ c ⬝ᵥ x = lpOptimalValue A b c l u :=
  ⟨dotProduct_eq_lpOptimalValue_of_mem_lpOptimalFace,
   fun heq ↦ ⟨hx, fun _ hy ↦ heq ▸ lpOptimalValue_le_of_mem_lpRelaxSet hy⟩⟩

/-- Whenever `(P)` is feasible, its LP relaxation optimal value is at most its MIP optimal value. -/
theorem lpOptimalValue_le_mipOptimalValue {A : Matrix m n ℝ} {b : m → ℝ} {c l u : n → ℝ}
    {J : Set n} (hne : (mipFeasibleSet A b l u J).Nonempty) :
    lpOptimalValue A b c l u ≤ mipOptimalValue A b c l u J :=
  csInf_le_csInf (bddBelow_image_lpRelaxSet A b c l u) (hne.image _)
    (Set.image_mono (mipFeasibleSet_subset_lpRelaxSet A b l u J))

/-- Stacked half-space matrix for the optimal face, appending `cᵀ x ≤ vOpt` and `-cᵀ x ≤ -vOpt`
to `fullLPMatrix A`. -/
noncomputable def optFaceMatrix (A : Matrix m n ℝ) (c : n → ℝ) :
    Matrix ((m ⊕ n ⊕ n) ⊕ Unit ⊕ Unit) n ℝ :=
  Matrix.of fun r j ↦
    match r with
    | Sum.inl r' => fullLPMatrix A r' j
    | Sum.inr (Sum.inl ()) => c j
    | Sum.inr (Sum.inr ()) => -c j

/-- Evaluation of `optFaceMatrix A c *ᵥ x` on `Sum.inl r'`. -/
@[simp, grind =]
lemma optFaceMatrix_mulVec_inl (A : Matrix m n ℝ) (c x : n → ℝ) (r' : m ⊕ n ⊕ n) :
    (optFaceMatrix A c *ᵥ x) (Sum.inl r') = (fullLPMatrix A *ᵥ x) r' :=
  rfl

/-- Evaluation of `optFaceMatrix A c *ᵥ x` on `Sum.inr (Sum.inl ())`. -/
@[simp, grind =]
lemma optFaceMatrix_mulVec_inr_inl (A : Matrix m n ℝ) (c x : n → ℝ) :
    (optFaceMatrix A c *ᵥ x) (Sum.inr (Sum.inl ())) = c ⬝ᵥ x :=
  rfl

/-- Evaluation of `optFaceMatrix A c *ᵥ x` on `Sum.inr (Sum.inr ())`. -/
@[simp, grind =]
lemma optFaceMatrix_mulVec_inr_inr (A : Matrix m n ℝ) (c x : n → ℝ) :
    (optFaceMatrix A c *ᵥ x) (Sum.inr (Sum.inr ())) = -(c ⬝ᵥ x) := by
  simp [optFaceMatrix, Matrix.mulVec, dotProduct]

/-- `(optFaceMatrix A c).halfspacePolyhedron (optFaceRhs b l u vOpt)` cuts out the level set
`{x ∈ lpRelaxSet A b l u | c ⬝ᵥ x = vOpt}`. -/
theorem optFaceMatrix_halfspacePolyhedron_eq (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ)
    (vOpt : ℝ) :
    (optFaceMatrix A c).halfspacePolyhedron (optFaceRhs b l u vOpt) =
      lpRelaxSet A b l u ∩ {x | c ⬝ᵥ x = vOpt} := by
  ext x
  rw [Matrix.mem_halfspacePolyhedron_iff, ← fullLPMatrix_halfspacePolyhedron A b l u,
    Set.mem_inter_iff, Matrix.mem_halfspacePolyhedron_iff, Set.mem_ofPred_eq]
  simp only [Pi.le_def, Sum.forall, optFaceMatrix_mulVec_inl, optFaceRhs_inl]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, le_antisymm ?_ ?_⟩,
    fun ⟨h1, heq⟩ ↦ ⟨h1, fun ⟨⟩ ↦ ?_, fun ⟨⟩ ↦ ?_⟩⟩
  · simpa only [optFaceMatrix_mulVec_inr_inl, optFaceRhs_inr_inl] using h2 ()
  · have h3' := h3 ()
    simp only [optFaceMatrix_mulVec_inr_inr, optFaceRhs_inr_inr, neg_le_neg_iff] at h3'
    exact h3'
  · simp only [optFaceMatrix_mulVec_inr_inl, optFaceRhs_inr_inl]
    exact heq.le
  · simp only [optFaceMatrix_mulVec_inr_inr, optFaceRhs_inr_inr, neg_le_neg_iff]
    exact heq.ge

/-- When `vOpt` is an attained LP minimum value, `(optFaceMatrix A c).halfspacePolyhedron
(optFaceRhs b l u vOpt)` equals `lpOptimalFace A b c l u`. -/
theorem optFaceMatrix_halfspacePolyhedron_eq_lpOptimalFace_of_attained
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u : n → ℝ} {vOpt : ℝ}
    (hmin : ∀ y ∈ lpRelaxSet A b l u, vOpt ≤ c ⬝ᵥ y)
    (hatt : ∃ x ∈ lpRelaxSet A b l u, c ⬝ᵥ x = vOpt) :
    (optFaceMatrix A c).halfspacePolyhedron (optFaceRhs b l u vOpt) =
      lpOptimalFace A b c l u := by
  rw [optFaceMatrix_halfspacePolyhedron_eq]
  ext x
  refine ⟨fun ⟨hx, hcx⟩ ↦ ⟨hx, fun y hy ↦ hcx ▸ hmin y hy⟩, fun hx ↦ ⟨hx.1, ?_⟩⟩
  obtain ⟨x₀, hx₀, hx₀v⟩ := hatt
  exact le_antisymm (hx₀v ▸ hx.2 x₀ hx₀) (hx₀v ▸ hmin x hx.1)

/-- At `vOpt = lpOptimalValue A b c l u`, `(optFaceMatrix A c).halfspacePolyhedron
(optFaceRhs b l u (lpOptimalValue A b c l u))` equals `lpOptimalFace A b c l u` (both when
`lpRelaxSet` is nonempty and when it is empty). -/
theorem optFaceMatrix_halfspacePolyhedron_eq_lpOptimalFace (A : Matrix m n ℝ) (b : m → ℝ)
    (c l u : n → ℝ) :
    (optFaceMatrix A c).halfspacePolyhedron (optFaceRhs b l u (lpOptimalValue A b c l u)) =
      lpOptimalFace A b c l u := by
  by_cases hne : (lpRelaxSet A b l u).Nonempty
  · obtain ⟨x₀, hx₀⟩ := exists_mem_lpOptimalFace (c := c) hne
    exact optFaceMatrix_halfspacePolyhedron_eq_lpOptimalFace_of_attained
      (fun y hy ↦ lpOptimalValue_le_of_mem_lpRelaxSet hy)
      ⟨x₀, hx₀.1, dotProduct_eq_lpOptimalValue_of_mem_lpOptimalFace hx₀⟩
  · rw [optFaceMatrix_halfspacePolyhedron_eq]
    ext x
    constructor
    · rintro ⟨hx, _⟩; exact False.elim (hne ⟨x, hx⟩)
    · rintro ⟨hx, _⟩; exact False.elim (hne ⟨x, hx⟩)

/-- A globally valid cutting plane for `(P)`: `α ⬝ᵥ x ≤ β` is valid for `mipFeasibleSet A b l u J`
and strictly violated by at least one point of `lpRelaxSet A b l u`. -/
def IsMIPCut (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → ℝ) (J : Set n) (α : n → ℝ)
    (β : ℝ) : Prop :=
  Optimization.SplitCuts.ValidHalfspaceIneq (mipFeasibleSet A b l u J) α β ∧
    ∃ x ∈ lpRelaxSet A b l u, β < α ⬝ᵥ x

/-- Definitional equality for `IsMIPCut`. -/
lemma isMIPCut_def (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → ℝ) (J : Set n) (α : n → ℝ)
    (β : ℝ) :
    IsMIPCut A b l u J α β =
      (Optimization.SplitCuts.ValidHalfspaceIneq (mipFeasibleSet A b l u J) α β ∧
        ∃ x ∈ lpRelaxSet A b l u, β < α ⬝ᵥ x) :=
  rfl

/-- Unfolding equivalence for `IsMIPCut`. -/
@[simp, grind =]
lemma isMIPCut_iff {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → ℝ} {J : Set n} {α : n → ℝ}
    {β : ℝ} :
    IsMIPCut A b l u J α β ↔
      Optimization.SplitCuts.ValidHalfspaceIneq (mipFeasibleSet A b l u J) α β ∧
        ∃ x ∈ lpRelaxSet A b l u, β < α ⬝ᵥ x :=
  Iff.rfl

/-- `IsMIPCut` holds if and only if there exists an LP-feasible point separated by `(α, β)`
in the sense of `Optimization.SplitCuts.IsCut`. -/
theorem isMIPCut_iff_exists_isCut {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → ℝ} {J : Set n}
    {α : n → ℝ} {β : ℝ} :
    IsMIPCut A b l u J α β ↔
      ∃ x ∈ lpRelaxSet A b l u,
        Optimization.SplitCuts.IsCut (mipFeasibleSet A b l u J) x α β := by
  simp only [isMIPCut_iff, Optimization.SplitCuts.isCut_iff]
  exact ⟨fun ⟨hv, x, hx, hlt⟩ ↦ ⟨x, hx, hv, hlt⟩, fun ⟨x, hx, hv, hlt⟩ ↦ ⟨hv, x, hx, hlt⟩⟩

/-- Adding valid inequalities `G *ᵥ x ≤ h` to `lpRelaxSet A b l u` yields a monotonically
non-decreasing LP lower bound whenever `(P)` is feasible. -/
theorem lpOptimalValue_le_sInf_inter_validIneq {k : Type*} {A : Matrix m n ℝ} {b : m → ℝ}
    {c l u : n → ℝ} {J : Set n} (hne : (mipFeasibleSet A b l u J).Nonempty)
    (G : Matrix k n ℝ) (h : k → ℝ)
    (hvalid : ∀ i,
      Optimization.SplitCuts.ValidHalfspaceIneq (mipFeasibleSet A b l u J) (G i) (h i)) :
    lpOptimalValue A b c l u ≤
      sInf ((fun x ↦ c ⬝ᵥ x) '' (lpRelaxSet A b l u ∩ {x | G *ᵥ x ≤ h})) :=
  Optimization.SplitCuts.sInf_le_sInf_inter_validIneq
    (mipFeasibleSet_subset_lpRelaxSet A b l u J) hne c
    (bddBelow_image_lpRelaxSet A b c l u) G h hvalid

/-- Tightening `lpRelaxSet A b l u` with valid inequalities still gives a valid lower bound on the
MIP optimal value `mipOptimalValue A b c l u J`. -/
theorem sInf_inter_validIneq_le_mipOptimalValue {k : Type*} {A : Matrix m n ℝ} {b : m → ℝ}
    {c l u : n → ℝ} {J : Set n} (hne : (mipFeasibleSet A b l u J).Nonempty)
    (G : Matrix k n ℝ) (h : k → ℝ)
    (hvalid : ∀ i,
      Optimization.SplitCuts.ValidHalfspaceIneq (mipFeasibleSet A b l u J) (G i) (h i)) :
    sInf ((fun x ↦ c ⬝ᵥ x) '' (lpRelaxSet A b l u ∩ {x | G *ᵥ x ≤ h})) ≤
      mipOptimalValue A b c l u J :=
  Optimization.SplitCuts.sInf_inter_validIneq_le_sInf
    (mipFeasibleSet_subset_lpRelaxSet A b l u J) hne c
    (bddBelow_image_lpRelaxSet A b c l u) G h hvalid

/-- Adding a valid inequality `(α, β)` leaves `mipFeasibleSet` (and hence the MIP optimal value)
unchanged. -/
theorem mipFeasibleSet_inter_validIneq_eq {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → ℝ}
    {J : Set n} {α : n → ℝ} {β : ℝ}
    (hvalid : Optimization.SplitCuts.ValidHalfspaceIneq (mipFeasibleSet A b l u J) α β) :
    mipFeasibleSet A b l u J ∩ {x | α ⬝ᵥ x ≤ β} = mipFeasibleSet A b l u J := by
  ext x
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hvalid.dotProduct_le x hx⟩⟩

/-- Adding a valid inequality `(α, β)` does not change `mipOptimalValue`. -/
theorem mipOptimalValue_eq_inter_validIneq {A : Matrix m n ℝ} {b : m → ℝ} {c l u : n → ℝ}
    {J : Set n} {α : n → ℝ} {β : ℝ}
    (hvalid : Optimization.SplitCuts.ValidHalfspaceIneq (mipFeasibleSet A b l u J) α β) :
    sInf ((fun x ↦ c ⬝ᵥ x) '' (mipFeasibleSet A b l u J ∩ {x | α ⬝ᵥ x ≤ β})) =
      mipOptimalValue A b c l u J := by
  rw [mipFeasibleSet_inter_validIneq_eq hvalid, mipOptimalValue_def]

end MIPFormulation

end Papers.arxiv_2212_07231
