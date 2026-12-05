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
# Unit Simplex Geometry and Positive Definite Functions on $\mathbb{T}^d$

Formalizes Section 4.5 (first part) of Buhmann and Xu, *Positive definite functions on a regular
domain* (`arXiv:2204.05696v3`, `main.tex`), under
standard Lean axioms: the solid unit simplex $\mathbb{T}^d$, its equivalence with
`Convexity.StdSimplex ℝ (Fin (d + 1))`, geodesic distance and orthant bijection
$\mathbb{T}^d \simeq \mathbb{S}^d_{1,+}$, and the repaired $\Phi(\mathbb{T}^d)$ and
$\mathrm{S}\Phi(\mathbb{T}^d)$ characterizations for $d \ge 2$ together with the $d = 1$
parameter-zero counterexample.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2204.05696»`:

* `unitSimplex`, `openUnitSimplex`, `measurableSet_unitSimplex`, `unitSimplexEquivStdSimplex`,
  `simplexSqrtVec`, `unitSimplexCosDist`, `unitSimplexDist`, `sphereToUnitSimplex`,
  `one_sub_sum_sq_sphere`, `unitSimplexEquivSphereQuadrant`,
  `openUnitSimplexEquivOpenSphereQuadrant`, `distCosMatrix_unitSimplexDist_eq`.
* `isPosDefOnDomain_unitSimplex_iff_sphereQuadrant`,
  `isStrictlyPosDefOnDomain_unitSimplex_iff_sphereQuadrant`,
  `not_isStrictlyPosDefOnDomain_unitSimplex_one_param_zero`,
  `isPosDefOnDomain_unitSimplex_of_gegenbauerCoeff_nonneg`,
  `isPosDefOnDistDomain_unitSimplex_of_gegenbauerCoeff_nonneg`,
  `isPosDefOnDomain_unitSimplex_of_even_hasSum`,
  `isStrictlyPosDefOnDomain_unitSimplex_iff`,
  `isStrictlyPosDefOnDistDomain_unitSimplex_iff`,
  `isStrictlyPosDefOnDomain_unitSimplex_even_hasSum_iff`,
  `isStrictlyPosDefOnDistDomain_unitSimplex_even_hasSum_iff`,
  `isStrictlyPosDefOnDomain_cosh_unitSimplex`.

## Source correspondence

* `main.tex` (`arXiv:2204.05696v3`), Section 4.5, Theorem 4.6 (the display for $f[\Xi_N]$ omits
  the outer $f(\cdot)$ around the cosine-distance entries, formalized via
  `distCosMatrix_unitSimplexDist_eq`; see `README.md` for formalization notes on Theorem 4.6).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix MvPolynomial Nat Polynomial RealInnerProductSpace Topology

namespace Papers.arxiv_2204_05696

open InnerProductSpace Matrix MeasureTheory

/-! ### Section 4.5(a): Simplex geometry, `Convexity.StdSimplex`, distance, and orthant map -/

section SimplexGeometry

/-- The closed solid unit simplex
$\mathbb{T}^d = \{x \in \mathbb{R}^d : x_i \ge 0,\ \sum_i x_i \le 1\}$. -/
@[expose] def unitSimplex (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i : Fin d, 0 ≤ x i) ∧ ∑ i : Fin d, x i ≤ 1}

theorem unitSimplex_def (d : ℕ) :
    unitSimplex d = {x : EuclideanSpace ℝ (Fin d) | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := rfl

@[simp, grind =]
theorem mem_unitSimplex {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitSimplex d ↔ (∀ i : Fin d, 0 ≤ x i) ∧ ∑ i : Fin d, x i ≤ 1 := Iff.rfl

/-- The open solid unit simplex
$\mathring{\mathbb{T}}^d = \{x \in \mathbb{R}^d : x_i > 0,\ \sum_i x_i < 1\}$. -/
@[expose] def openUnitSimplex (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i : Fin d, 0 < x i) ∧ ∑ i : Fin d, x i < 1}

theorem openUnitSimplex_def (d : ℕ) :
    openUnitSimplex d = {x : EuclideanSpace ℝ (Fin d) | (∀ i, 0 < x i) ∧ ∑ i, x i < 1} := rfl

@[simp, grind =]
theorem mem_openUnitSimplex {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openUnitSimplex d ↔ (∀ i : Fin d, 0 < x i) ∧ ∑ i : Fin d, x i < 1 := Iff.rfl

/-- The open unit simplex is contained in the closed unit simplex. -/
theorem openUnitSimplex_subset_unitSimplex (d : ℕ) : openUnitSimplex d ⊆ unitSimplex d :=
  fun _ hx ↦ ⟨fun i ↦ (hx.1 i).le, hx.2.le⟩

/-- The closed unit simplex `unitSimplex d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_unitSimplex (d : ℕ) : IsClosed (unitSimplex d) := by
  have hEq : unitSimplex d = (⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x i}) ∩
      {x : EuclideanSpace ℝ (Fin d) | ∑ i : Fin d, x i ≤ 1} := by ext x; simp
  rw [hEq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- The closed unit simplex `unitSimplex d` is measurable in `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_unitSimplex (d : ℕ) : MeasurableSet (unitSimplex d) :=
  (isClosed_unitSimplex d).measurableSet

/-- The closed unit simplex `unitSimplex d` is compact. -/
theorem isCompact_unitSimplex (d : ℕ) : IsCompact (unitSimplex d) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).of_isClosed_subset
    (isClosed_unitSimplex d) fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one]
  exact (Finset.sum_le_sum fun i _ ↦ by
    rw [Real.norm_eq_abs, sq_abs, sq]
    exact mul_le_of_le_one_left (hx.1 i)
      ((Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2)).trans hx.2

/-- The closed unit simplex `unitSimplex d` is compact as a subtype. -/
instance instCompactSpaceUnitSimplex (d : ℕ) : CompactSpace (unitSimplex d) :=
  isCompact_iff_compactSpace.1 (isCompact_unitSimplex d)

/-- For `1 ≤ d`, `unitSimplex d` has at least two distinct points. -/
theorem nontrivial_unitSimplex {d : ℕ} (hd : 1 ≤ d) : Nontrivial (unitSimplex d) := by
  refine ⟨⟨⟨0, fun _ ↦ le_rfl, by simp⟩,
    ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ),
      fun i ↦ by simp only [PiLp.single_apply]; split_ifs <;> norm_num, by simp⟩, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun x : unitSimplex d ↦ x.1 ⟨0, hd⟩) h; simp at h0

/-- `unitSimplex d` is nontrivial whenever `NeZero d`. -/
instance instNontrivialUnitSimplex {d : ℕ} [NeZero d] : Nontrivial (unitSimplex d) :=
  nontrivial_unitSimplex (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))

/-- Canonical bijection between `unitSimplex d` and `Convexity.StdSimplex ℝ (Fin (d + 1))`. -/
def unitSimplexEquivStdSimplex (d : ℕ) :
    unitSimplex d ≃ Convexity.StdSimplex ℝ (Fin (d + 1)) where
  toFun x :=
    { weights := Finsupp.equivFunOnFinite.symm (Fin.snoc (α := fun _ : Fin (d + 1) ↦ ℝ)
        (fun i : Fin d ↦ x.1 i) (1 - ∑ i : Fin d, x.1 i))
      nonneg := fun j ↦ by
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_equivFunOnFinite_symm]
        exact Fin.lastCases (by rw [Fin.snoc_last]; exact sub_nonneg.mpr x.2.2)
          (fun i ↦ by rw [Fin.snoc_castSucc]; exact x.2.1 i) j
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_castSucc]
        simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.snoc_castSucc, Fin.snoc_last]; ring }
  invFun s :=
    ⟨WithLp.toLp 2 (fun i : Fin d ↦ s.weights (Fin.castSucc i)),
      ⟨fun i ↦ s.weights_nonneg (Fin.castSucc i), by
        have hsum := s.total_of_fintype; rw [Fin.sum_univ_castSucc] at hsum
        linarith [s.weights_nonneg (Fin.last d)]⟩⟩
  left_inv x := Subtype.ext (by ext i; simp [Fin.snoc_castSucc])
  right_inv s := by
    apply Convexity.StdSimplex.ext; ext j; simp only [Finsupp.coe_equivFunOnFinite_symm]
    refine Fin.lastCases ?_ (fun i ↦ by rw [Fin.snoc_castSucc]) j
    rw [Fin.snoc_last]; have hsum := s.total_of_fintype; rw [Fin.sum_univ_castSucc] at hsum
    change 1 - ∑ i : Fin d, s.weights (Fin.castSucc i) = s.weights (Fin.last d); linarith

@[simp]
theorem unitSimplexEquivStdSimplex_apply (d : ℕ) (x : unitSimplex d) (j : Fin (d + 1)) :
    (unitSimplexEquivStdSimplex d x).weights j = Fin.snoc (α := fun _ : Fin (d + 1) ↦ ℝ)
      (fun i : Fin d ↦ x.1 i) (1 - ∑ i : Fin d, x.1 i) j := by rfl

@[simp]
theorem unitSimplexEquivStdSimplex_symm_apply (d : ℕ)
    (s : Convexity.StdSimplex ℝ (Fin (d + 1))) :
    ((unitSimplexEquivStdSimplex d).symm s : EuclideanSpace ℝ (Fin d)) =
      WithLp.toLp 2 (fun i : Fin d ↦ s.weights (Fin.castSucc i)) := by rfl

/-- Coordinatewise square-root vector $\sqrt{x} = (\sqrt{x_0}, \dots, \sqrt{x_{d-1}})$. -/
def simplexSqrtVec (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ Real.sqrt (x i)

theorem simplexSqrtVec_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexSqrtVec d x = WithLp.toLp 2 fun i : Fin d ↦ Real.sqrt (x i) := by rfl

@[simp, grind =]
theorem simplexSqrtVec_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    simplexSqrtVec d x i = Real.sqrt (x i) := by rfl

/-- Cosine-distance kernel
$\langle \sqrt{x}, \sqrt{y} \rangle + \sqrt{1 - |x|}\sqrt{1 - |y|}$ on `unitSimplex d`. -/
def unitSimplexCosDist (d : ℕ) (x y : unitSimplex d) : ℝ :=
  ⟪simplexSqrtVec d x.1, simplexSqrtVec d y.1⟫ +
    Real.sqrt (1 - ∑ i : Fin d, x.1 i) * Real.sqrt (1 - ∑ i : Fin d, y.1 i)

/-- Unfolding formula for `unitSimplexCosDist`. -/
theorem unitSimplexCosDist_def (d : ℕ) (x y : unitSimplex d) :
    unitSimplexCosDist d x y = ⟪simplexSqrtVec d x.1, simplexSqrtVec d y.1⟫ +
      Real.sqrt (1 - ∑ i : Fin d, x.1 i) * Real.sqrt (1 - ∑ i : Fin d, y.1 i) := by rfl

@[simp, grind =]
theorem unitSimplexCosDist_apply (d : ℕ) (x y : unitSimplex d) :
    unitSimplexCosDist d x y = ⟪simplexSqrtVec d x.1, simplexSqrtVec d y.1⟫ +
      Real.sqrt (1 - ∑ i : Fin d, x.1 i) * Real.sqrt (1 - ∑ i : Fin d, y.1 i) := by rfl

/-- Geodesic distance $\mathsf{d}_{\mathbb{T}}(x, y) = \arccos(\dots)$ on `unitSimplex d`. -/
def unitSimplexDist (d : ℕ) (x y : unitSimplex d) : ℝ := Real.arccos (unitSimplexCosDist d x y)

theorem unitSimplexDist_def (d : ℕ) (x y : unitSimplex d) :
    unitSimplexDist d x y = Real.arccos (unitSimplexCosDist d x y) := by rfl

@[simp, grind =]
theorem unitSimplexDist_apply (d : ℕ) (x y : unitSimplex d) :
    unitSimplexDist d x y = Real.arccos (unitSimplexCosDist d x y) := by rfl

/-- Symmetry of `unitSimplexCosDist`. -/
theorem unitSimplexCosDist_symm (d : ℕ) (x y : unitSimplex d) :
    unitSimplexCosDist d x y = unitSimplexCosDist d y x := by
  rw [unitSimplexCosDist_def, unitSimplexCosDist_def, real_inner_comm, mul_comm]

/-- Every point of `unitSimplex d` has cosine-distance `1` to itself. -/
theorem unitSimplexCosDist_self (d : ℕ) (x : unitSimplex d) : unitSimplexCosDist d x x = 1 := by
  rw [unitSimplexCosDist_def, PiLp.inner_apply]
  have hsum : ∑ i : Fin d, inner ℝ (simplexSqrtVec d x.1 i) (simplexSqrtVec d x.1 i) =
      ∑ i : Fin d, x.1 i :=
    Finset.sum_congr rfl fun i _ ↦ by simp [simplexSqrtVec_apply, Real.sq_sqrt (x.2.1 i)]
  rw [hsum, Real.mul_self_sqrt (sub_nonneg.mpr x.2.2)]; ring

/-- Projection $\mathbb{S}^d \to \mathbb{T}^d$, $\xi \mapsto (\xi_0^2, \dots, \xi_{d-1}^2)$. -/
def sphereToUnitSimplex (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    unitSimplex d :=
  ⟨WithLp.toLp 2 fun i : Fin d ↦ ((ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc i)) ^ 2,
    ⟨fun _ ↦ sq_nonneg _, by
      have hnorm := EuclideanSpace.norm_sq_eq (ξ : EuclideanSpace ℝ (Fin (d + 1)))
      rw [mem_sphere_zero_iff_norm.mp ξ.2, one_pow, Fin.sum_univ_castSucc] at hnorm
      simp only [Real.norm_eq_abs, sq_abs] at hnorm
      change ∑ i : Fin d, ((ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc i)) ^ 2 ≤ 1
      linarith [sq_nonneg ((ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d))]⟩⟩

/-- Unfolding formula for `sphereToUnitSimplex`. -/
theorem sphereToUnitSimplex_def (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (sphereToUnitSimplex d ξ : EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 fun i : Fin d ↦
      ((ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc i)) ^ 2 := by rfl

@[simp, grind =]
theorem coe_sphereToUnitSimplex_apply (d : ℕ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (i : Fin d) :
    (sphereToUnitSimplex d ξ : EuclideanSpace ℝ (Fin d)) i =
      ((ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc i)) ^ 2 := by rfl

/-- Continuity of `sphereToUnitSimplex`. -/
theorem continuous_sphereToUnitSimplex (d : ℕ) : Continuous (sphereToUnitSimplex d) :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.castSucc i)).comp
      continuous_subtype_val).pow 2)) _

/-- On the unit sphere $\mathbb{S}^d$, subtracting the first $d$ squared coordinates from $1$
recovers $\xi_d^2$. -/
theorem one_sub_sum_sq_sphere {d : ℕ}
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    1 - ∑ i : Fin d, ((ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc i)) ^ 2 =
      ((ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)) ^ 2 := by
  have hnorm := EuclideanSpace.norm_sq_eq (ξ : EuclideanSpace ℝ (Fin (d + 1)))
  rw [mem_sphere_zero_iff_norm.mp ξ.2, one_pow, Fin.sum_univ_castSucc] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm; linarith

/-- Distance-preserving orthant bijection $\mathbb{T}^d \simeq \mathbb{S}^d_{1,+}$,
$T(x) = (\sqrt{x_0}, \dots, \sqrt{x_{d-1}}, \sqrt{1 - |x|})$. -/
def unitSimplexEquivSphereQuadrant (d : ℕ) : unitSimplex d ≃ sphereQuadrant d 1 where
  toFun x :=
    ⟨⟨WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (d + 1) ↦ ℝ)
        (fun i : Fin d ↦ Real.sqrt (x.1 i)) (Real.sqrt (1 - ∑ i : Fin d, x.1 i))), by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs]
      simp_rw [fun i : Fin d ↦ Real.sq_sqrt (x.2.1 i), Real.sq_sqrt (sub_nonneg.mpr x.2.2)]
      ring⟩, by
      intro i _
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · dsimp; rw [Fin.snoc_last]; exact Real.sqrt_nonneg _
      · dsimp; rw [Fin.snoc_castSucc]; exact Real.sqrt_nonneg _⟩
  invFun ξ := sphereToUnitSimplex d ξ.1
  left_inv x := Subtype.ext (by
    ext i
    rw [coe_sphereToUnitSimplex_apply]; dsimp
    rw [Fin.snoc_castSucc, Real.sq_sqrt (x.2.1 i)])
  right_inv ξ := Subtype.ext (Subtype.ext (by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · dsimp; rw [Fin.snoc_last]
      simp_rw [coe_sphereToUnitSimplex_apply]
      rw [one_sub_sum_sq_sphere, Real.sqrt_sq (ξ.2 (Fin.last d) (by simp))]
    · dsimp; rw [Fin.snoc_castSucc, coe_sphereToUnitSimplex_apply,
        Real.sqrt_sq (ξ.2 (Fin.castSucc i) (by simp))]))

@[simp]
theorem coe_unitSimplexEquivSphereQuadrant_apply_castSucc (d : ℕ) (x : unitSimplex d)
    (i : Fin d) :
    ((unitSimplexEquivSphereQuadrant d x).1 : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc i) =
      Real.sqrt (x.1 i) := by
  exact Fin.snoc_castSucc (α := fun _ : Fin (d + 1) ↦ ℝ) (Real.sqrt (1 - ∑ k : Fin d, x.1 k))
    (fun k : Fin d ↦ Real.sqrt (x.1 k)) i

@[simp]
theorem coe_unitSimplexEquivSphereQuadrant_apply_last (d : ℕ) (x : unitSimplex d) :
    ((unitSimplexEquivSphereQuadrant d x).1 : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) =
      Real.sqrt (1 - ∑ i : Fin d, x.1 i) := by
  exact Fin.snoc_last (α := fun _ : Fin (d + 1) ↦ ℝ) (Real.sqrt (1 - ∑ k : Fin d, x.1 k))
    (fun k : Fin d ↦ Real.sqrt (x.1 k))

@[simp]
theorem unitSimplexEquivSphereQuadrant_symm_apply (d : ℕ) (ξ : sphereQuadrant d 1) :
    (unitSimplexEquivSphereQuadrant d).symm ξ = sphereToUnitSimplex d ξ.1 := by rfl

/-- Open-simplex orthant bijection $\mathring{\mathbb{T}}^d \simeq \mathring{\mathbb{S}}^d_{1,+}$.
-/
def openUnitSimplexEquivOpenSphereQuadrant (d : ℕ) :
    openUnitSimplex d ≃ openSphereQuadrant d 1 where
  toFun x :=
    ⟨(unitSimplexEquivSphereQuadrant d ⟨x.1, openUnitSimplex_subset_unitSimplex d x.2⟩).1, by
      intro j _
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [coe_unitSimplexEquivSphereQuadrant_apply_last]
        exact Real.sqrt_pos.mpr (sub_pos.mpr x.2.2)
      · rw [coe_unitSimplexEquivSphereQuadrant_apply_castSucc]
        exact Real.sqrt_pos.mpr (x.2.1 i)⟩
  invFun ξ :=
    ⟨(sphereToUnitSimplex d ξ.1).1,
      ⟨fun i ↦ by rw [coe_sphereToUnitSimplex_apply]
                  exact sq_pos_of_pos (ξ.2 (Fin.castSucc i) (by simp)),
        by have h := one_sub_sum_sq_sphere ξ.1
           have hpos : 0 < ((ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)) ^ 2 :=
             sq_pos_of_pos (ξ.2 (Fin.last d) (by simp))
           simp only [coe_sphereToUnitSimplex_apply]; linarith⟩⟩
  left_inv x := Subtype.ext (by
    ext i; dsimp
    rw [coe_sphereToUnitSimplex_apply, coe_unitSimplexEquivSphereQuadrant_apply_castSucc,
      Real.sq_sqrt (x.2.1 i).le])
  right_inv ξ := Subtype.ext (Subtype.ext (by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · dsimp
      rw [coe_unitSimplexEquivSphereQuadrant_apply_last]
      simp_rw [coe_sphereToUnitSimplex_apply]
      rw [one_sub_sum_sq_sphere, Real.sqrt_sq (ξ.2 (Fin.last d) (by simp)).le]
    · dsimp; rw [coe_unitSimplexEquivSphereQuadrant_apply_castSucc, coe_sphereToUnitSimplex_apply,
        Real.sqrt_sq (ξ.2 (Fin.castSucc i) (by simp)).le]))

@[simp]
theorem coe_openUnitSimplexEquivOpenSphereQuadrant_apply (d : ℕ) (x : openUnitSimplex d) :
    (openUnitSimplexEquivOpenSphereQuadrant d x).1 =
      (unitSimplexEquivSphereQuadrant d
        ⟨x.1, openUnitSimplex_subset_unitSimplex d x.2⟩).1 := by rfl

@[simp]
theorem coe_openUnitSimplexEquivOpenSphereQuadrant_symm_apply (d : ℕ)
    (ξ : openSphereQuadrant d 1) :
    ((openUnitSimplexEquivOpenSphereQuadrant d).symm ξ : EuclideanSpace ℝ (Fin d)) =
      (sphereToUnitSimplex d ξ.1 : EuclideanSpace ℝ (Fin d)) := by rfl

/-- `unitSimplexEquivSphereQuadrant` preserves the cosine-distance kernel. -/
theorem inner_unitSimplexEquivSphereQuadrant (d : ℕ) (x y : unitSimplex d) :
    ⟪((unitSimplexEquivSphereQuadrant d x).1 : EuclideanSpace ℝ (Fin (d + 1))),
        ((unitSimplexEquivSphereQuadrant d y).1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      unitSimplexCosDist d x y := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, unitSimplexCosDist_def, PiLp.inner_apply]
  simp only [coe_unitSimplexEquivSphereQuadrant_apply_castSucc,
    coe_unitSimplexEquivSphereQuadrant_apply_last, simplexSqrtVec_apply, RCLike.inner_apply,
    conj_trivial]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring) (mul_comm _ _)

/-- `unitSimplexEquivSphereQuadrant` preserves geodesic distance. -/
theorem dist_unitSimplexEquivSphereQuadrant (d : ℕ) (x y : unitSimplex d) :
    Real.arccos ⟪((unitSimplexEquivSphereQuadrant d x).1 : EuclideanSpace ℝ (Fin (d + 1))),
        ((unitSimplexEquivSphereQuadrant d y).1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      unitSimplexDist d x y := by rw [inner_unitSimplexEquivSphereQuadrant, unitSimplexDist_def]

/-- Every cosine-distance entry on `unitSimplex d` lies in `[0, 1]`. -/
theorem unitSimplexCosDist_mem_Icc_zero_one (d : ℕ) (x y : unitSimplex d) :
    unitSimplexCosDist d x y ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [unitSimplexCosDist_def, PiLp.inner_apply]
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    simp only [RCLike.inner_apply, conj_trivial, simplexSqrtVec_apply]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · rw [← inner_unitSimplexEquivSphereQuadrant]
    have h := abs_real_inner_le_norm
      ((unitSimplexEquivSphereQuadrant d x).1 : EuclideanSpace ℝ (Fin (d + 1)))
      ((unitSimplexEquivSphereQuadrant d y).1 : EuclideanSpace ℝ (Fin (d + 1)))
    rw [mem_sphere_zero_iff_norm.mp (unitSimplexEquivSphereQuadrant d x).1.2,
      mem_sphere_zero_iff_norm.mp (unitSimplexEquivSphereQuadrant d y).1.2, mul_one] at h
    exact (abs_le.mp h).2

/-- Every cosine-distance entry on `unitSimplex d` lies in `[-1, 1]`. -/
theorem unitSimplexCosDist_mem_Icc (d : ℕ) (x y : unitSimplex d) :
    unitSimplexCosDist d x y ∈ Icc (-1 : ℝ) 1 :=
  let h := unitSimplexCosDist_mem_Icc_zero_one d x y; ⟨by linarith [h.1], h.2⟩

/-- Cosine of `unitSimplexDist d x y` recovers `unitSimplexCosDist d x y`. -/
theorem cos_unitSimplexDist (d : ℕ) (x y : unitSimplex d) :
    Real.cos (unitSimplexDist d x y) = unitSimplexCosDist d x y :=
  let h := unitSimplexCosDist_mem_Icc d x y
  (unitSimplexDist_def d x y).symm ▸ Real.cos_arccos h.1 h.2

/-- Nodal matrix agreement `(f (cos (d_T(x_i, x_j)))) = (f (unitSimplexCosDist d (x_i) (x_j)))`.
-/
theorem distCosMatrix_unitSimplexDist_eq (d : ℕ) (f : ℝ → ℝ) {N : ℕ}
    (x : Fin N → unitSimplex d) :
    distCosMatrix (unitSimplexDist d) f x =
      cosDistMatrix (unitSimplexCosDist d) f x :=
  distCosMatrix_eq_cosDistMatrix_of_eq_arccos (unitSimplexCosDist_mem_Icc d)
    (fun _ _ ↦ rfl) f x

end SimplexGeometry

/-! ### Section 4.5(b): `d = 1` degeneracy and $\Phi(\mathbb{T}^d)$ / $\mathrm{S}\Phi(\mathbb{T}^d)$
-/

section SimplexPDF

/-- Equivalence $\Phi(\mathbb{T}^d) \leftrightarrow \Phi(\mathbb{S}^d_{1,+})$. -/
theorem isPosDefOnDomain_unitSimplex_iff_sphereQuadrant (d : ℕ) (f : ℝ → ℝ) :
    IsPosDefOnDomain (unitSimplexCosDist d) f ↔
      IsPosDefOnDomain (fun ξ η : sphereQuadrant d 1 ↦
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) f :=
  isPosDefOnDomain_congr_equiv (unitSimplexEquivSphereQuadrant d)
    (inner_unitSimplexEquivSphereQuadrant d) f

/-- Strict equivalence
$\mathrm{S}\Phi(\mathbb{T}^d) \leftrightarrow \mathrm{S}\Phi(\mathbb{S}^d_{1,+})$. -/
theorem isStrictlyPosDefOnDomain_unitSimplex_iff_sphereQuadrant (d : ℕ) (f : ℝ → ℝ) :
    IsStrictlyPosDefOnDomain (unitSimplexCosDist d) f ↔
      IsStrictlyPosDefOnDomain (fun ξ η : sphereQuadrant d 1 ↦
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) f :=
  isStrictlyPosDefOnDomain_congr_equiv (unitSimplexEquivSphereQuadrant d)
    (inner_unitSimplexEquivSphereQuadrant d) f

/-- **Counterexample at `d = 1` (omitted `2 ≤ d` guard)**: when `d = 1`, `(d - 1) / 2 = 0` so
`C_{2n}^0` vanishes identically for `n ≥ 1`; `∑' n, (1/2)^n C_{2n}^0(u)` equals the even constant
`1` with infinitely many positive coefficients yet fails strict PD on `unitSimplex 1`. -/
theorem not_isStrictlyPosDefOnDomain_unitSimplex_one_param_zero :
    let f : ℝ → ℝ := fun u ↦ ∑' n : ℕ,
      (1 / 2 : ℝ) ^ n * (Polynomial.gegenbauerPoly ℝ (((1 : ℝ) - 1) / 2) (2 * n)).eval u
    (∀ n : ℕ, 0 < (1 / 2 : ℝ) ^ n) ∧ (∀ u : ℝ, f u = 1) ∧ (∀ u : ℝ, f (-u) = f u) ∧
      ¬ IsStrictlyPosDefOnDomain (unitSimplexCosDist 1) f := by
  intro f
  have hfeq : ∀ u : ℝ, f u = 1 := fun u ↦ by
    dsimp only [f]; rw [show (((1 : ℝ) - 1) / 2) = 0 by norm_num, tsum_eq_single 0]
    · simp
    · intro n hn
      rw [show 2 * n = (2 * n - 1) + 1 by omega, Polynomial.gegenbauerPoly_zero_param_succ,
        Polynomial.eval_zero, mul_zero]
  refine ⟨fun n ↦ by positivity, hfeq, fun u ↦ by rw [hfeq (-u), hfeq u], ?_⟩
  rw [funext hfeq]; exact not_isStrictlyPosDefOnDomain_const (unitSimplexCosDist 1) 1

/-- **Sufficiency for $\Phi(\mathbb{T}^d)$ (`2 ≤ d`)**: nonnegative Fourier--Gegenbauer
coefficients of parameter `(d - 1) / 2` yield a positive definite function on `unitSimplex d`. -/
theorem isPosDefOnDomain_unitSimplex_of_gegenbauerCoeff_nonneg {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsPosDefOnDomain (unitSimplexCosDist d) f :=
  (isPosDefOnDomain_unitSimplex_iff_sphereQuadrant d f).mpr
    (isPosDefOnDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg hd 1 hf hnn)

/-- **Geodesic-distance sufficiency for $\Phi(\mathbb{T}^d)$ (`2 ≤ d`)**. -/
theorem isPosDefOnDistDomain_unitSimplex_of_gegenbauerCoeff_nonneg {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsPosDefOnDistDomain (unitSimplexDist d) f := by
  rw [isPosDefOnDistDomain_iff_of_eq_arccos (unitSimplexCosDist_mem_Icc d)
    (fun _ _ ↦ unitSimplexDist_def _ _ _)]
  exact isPosDefOnDomain_unitSimplex_of_gegenbauerCoeff_nonneg hd hf hnn

private lemma even_gegenbauer_hasSum_data {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 ≤ a n)
    (hsum : Summable (fun n : ℕ ↦ a n * (Polynomial.gegenbauerPoly ℝ lam (2 * n)).eval 1))
    (hhas : ∀ t ∈ Icc (-1 : ℝ) 1,
      HasSum (fun n : ℕ ↦ a n * (Polynomial.gegenbauerPoly ℝ lam (2 * n)).eval t) (f t)) :
    ContinuousOn f (Icc (-1 : ℝ) 1) ∧ (∀ t ∈ Icc (-1 : ℝ) 1, f (-t) = f t) ∧
      (∀ m : ℕ, Polynomial.gegenbauerCoeff lam f m = if Even m then a (m / 2) else 0) ∧
      (∀ m : ℕ, 0 ≤ Polynomial.gegenbauerCoeff lam f m) := by
  let b : ℕ → ℝ := fun m ↦ if Even m then a (m / 2) else 0
  have hb_nn (m : ℕ) : 0 ≤ b m := by dsimp only [b]; split_ifs <;> [exact ha _; exact le_rfl]
  have hphi_inj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun x y h ↦ by dsimp at h; omega
  have hzero_odd (g : ℕ → ℝ) (hg : ∀ m : ℕ, Odd m → g m = 0) (m : ℕ)
      (hm : m ∉ Set.range (fun n : ℕ ↦ 2 * n)) : g m = 0 := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | hod
    · exact False.elim (hm ⟨k, by dsimp; omega⟩)
    · exact hg m hod
  have habs : Summable (fun m : ℕ ↦ |b m| * (Polynomial.gegenbauerPoly ℝ lam m).eval 1) := by
    refine (hphi_inj.summable_iff (hzero_odd _ fun m hm ↦ ?_)).mp ?_
    · dsimp only [b]; rw [ite_eq_right (Nat.not_even_iff_odd.mpr hm), abs_zero, zero_mul]
    · exact hsum.congr fun n ↦ by
        dsimp only [Function.comp_apply, b]
        rw [ite_eq_left (even_two_mul n), Nat.mul_div_right n two_pos, abs_of_nonneg (ha n)]
  have hunif := Polynomial.tendstoUniformlyOn_gegenbauer_series hlam habs
  have hfeq : ∀ t ∈ Icc (-1 : ℝ) 1,
      f t = ∑' m : ℕ, b m * (Polynomial.gegenbauerPoly ℝ lam m).eval t := fun t ht ↦ by
    refine ((hphi_inj.hasSum_iff (hzero_odd _ fun m hm ↦ ?_)).mp ?_).tsum_eq.symm
    · dsimp only [b]; rw [ite_eq_right (Nat.not_even_iff_odd.mpr hm), zero_mul]
    · exact (hhas t ht).congr_fun fun n ↦ by
        dsimp only [Function.comp_apply, b]
        rw [ite_eq_left (even_two_mul n), Nat.mul_div_right n two_pos]
  have hf_even : ∀ t ∈ Icc (-1 : ℝ) 1, f (-t) = f t := fun t ht ↦
    ((hhas (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).congr_fun fun n ↦ by
      rw [Polynomial.gegenbauerPoly_eval_neg, (even_two_mul n).neg_one_pow, one_mul]).unique
      (hhas t ht)
  have hcoeff (m : ℕ) : Polynomial.gegenbauerCoeff lam f m = b m := by
    rw [show Polynomial.gegenbauerCoeff lam f m = Polynomial.gegenbauerCoeff lam
        (fun t ↦ ∑' n : ℕ, b n * (Polynomial.gegenbauerPoly ℝ lam n).eval t) m from by
      simp only [Polynomial.gegenbauerCoeff_def]; congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht; rw [hfeq t ht], hunif.2.2 m]
  exact ⟨hunif.2.1.congr hfeq, hf_even, hcoeff, fun m ↦ (hcoeff m).symm ▸ hb_nn m⟩

/-- **Even-series sufficiency on $\mathbb{T}^d$ (`2 ≤ d`)**: any uniformly convergent nonnegative
even Gegenbauer series of parameter `(d - 1) / 2` is even on `[-1, 1]` and lies in both
$\Phi(\mathbb{T}^d)$ and geodesic `IsPosDefOnDistDomain (unitSimplexDist d)`. -/
theorem isPosDefOnDomain_unitSimplex_of_even_hasSum {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 ≤ a n)
    (hsum : Summable (fun n : ℕ ↦
      a n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval 1))
    (hhas : ∀ t ∈ Icc (-1 : ℝ) 1,
      HasSum (fun n : ℕ ↦
        a n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval t) (f t)) :
    (∀ t ∈ Icc (-1 : ℝ) 1, f (-t) = f t) ∧
      IsPosDefOnDomain (unitSimplexCosDist d) f ∧
      IsPosDefOnDistDomain (unitSimplexDist d) f := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hf_cont, hf_even, _, hnn⟩ := even_gegenbauer_hasSum_data (by linarith) ha hsum hhas
  exact ⟨hf_even, isPosDefOnDomain_unitSimplex_of_gegenbauerCoeff_nonneg hd hf_cont hnn,
    isPosDefOnDistDomain_unitSimplex_of_gegenbauerCoeff_nonneg hd hf_cont hnn⟩

/-- **Strict positive definiteness on the closed simplex $\mathbb{T}^d$ (`2 ≤ d`)**:
for `f ∈ Φ(𝕊^d)` (`hf`, `hnn`), `f ∈ SΦ(𝕋^d)` iff
`{n : ℕ | 0 < gegenbauerCoeff ((d - 1) / 2) f n}` is infinite. -/
theorem isStrictlyPosDefOnDomain_unitSimplex_iff {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDomain (unitSimplexCosDist d) f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  rw [isStrictlyPosDefOnDomain_unitSimplex_iff_sphereQuadrant,
    isStrictlyPosDefOnDomain_sphereQuadrant_one_iff hd hf hnn]

/-- **Geodesic-distance strict positive definiteness on $\mathbb{T}^d$ (`2 ≤ d`)**. -/
theorem isStrictlyPosDefOnDistDomain_unitSimplex_iff {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDistDomain (unitSimplexDist d) f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  rw [isStrictlyPosDefOnDistDomain_iff_of_eq_arccos (unitSimplexCosDist_mem_Icc d)
    (fun _ _ ↦ unitSimplexDist_def _ _ _)]
  exact isStrictlyPosDefOnDomain_unitSimplex_iff hd hf hnn

/-- **Even-series characterization of $\mathrm{S}\Phi(\mathbb{T}^d)$ (`2 ≤ d`)**: for `f` given by
a summable nonnegative even Gegenbauer series `∑' n, a n * C_{2n}^{(d-1)/2}`, `f ∈ SΦ(𝕋^d)` iff
`{n : ℕ | 0 < a n}` is infinite. -/
theorem isStrictlyPosDefOnDomain_unitSimplex_even_hasSum_iff {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 ≤ a n)
    (hsum : Summable (fun n : ℕ ↦
      a n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval 1))
    (hhas : ∀ t ∈ Icc (-1 : ℝ) 1,
      HasSum (fun n : ℕ ↦
        a n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval t) (f t)) :
    IsStrictlyPosDefOnDomain (unitSimplexCosDist d) f ↔
      {n : ℕ | 0 < a n}.Infinite := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hf_cont, _, hcoeff, hnn⟩ := even_gegenbauer_hasSum_data (by linarith) ha hsum hhas
  rw [isStrictlyPosDefOnDomain_unitSimplex_iff hd hf_cont hnn]
  have himg : {m : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f m} =
      (fun n : ℕ ↦ 2 * n) '' {n : ℕ | 0 < a n} := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_image, hcoeff m]
    constructor
    · intro hm; by_cases hev : Even m
      · rw [ite_eq_left hev] at hm; obtain ⟨n, rfl⟩ := hev
        exact ⟨n, by rwa [show n + n = 2 * n by omega, Nat.mul_div_right _ two_pos] at hm,
          by omega⟩
      · rw [ite_eq_right hev] at hm; linarith
    · rintro ⟨n, hn, rfl⟩; rw [ite_eq_left (even_two_mul n), Nat.mul_div_right _ two_pos]; exact hn
  rw [himg]; exact Set.infinite_image_iff (fun x _ y _ h ↦ by omega)

/-- **Geodesic-distance even-series characterization of $\mathrm{S}\Phi(\mathbb{T}^d)$ (`2 ≤ d`)**.
-/
theorem isStrictlyPosDefOnDistDomain_unitSimplex_even_hasSum_iff {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 ≤ a n)
    (hsum : Summable (fun n : ℕ ↦
      a n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval 1))
    (hhas : ∀ t ∈ Icc (-1 : ℝ) 1,
      HasSum (fun n : ℕ ↦
        a n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (2 * n)).eval t) (f t)) :
    IsStrictlyPosDefOnDistDomain (unitSimplexDist d) f ↔ {n : ℕ | 0 < a n}.Infinite := by
  rw [isStrictlyPosDefOnDistDomain_iff_of_eq_arccos (unitSimplexCosDist_mem_Icc d)
    (fun _ _ ↦ unitSimplexDist_def _ _ _)]
  exact isStrictlyPosDefOnDomain_unitSimplex_even_hasSum_iff hd ha hsum hhas

/-- **Positive closed-domain witness**: `Real.cosh` is strictly positive definite on the closed
simplex `unitSimplex d` for every `2 ≤ d`. -/
theorem isStrictlyPosDefOnDomain_cosh_unitSimplex {d : ℕ} (hd : 2 ≤ d) :
    IsStrictlyPosDefOnDomain (unitSimplexCosDist d) Real.cosh :=
  (isStrictlyPosDefOnDomain_unitSimplex_iff_sphereQuadrant d Real.cosh).mpr
    (isStrictlyPosDefOnDomain_cosh_sphereQuadrant_one hd)

end SimplexPDF

end Papers.arxiv_2204_05696

end
