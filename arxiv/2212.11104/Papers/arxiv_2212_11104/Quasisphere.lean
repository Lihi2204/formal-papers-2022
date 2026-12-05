module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiammetta Battaglia, Elisa Prato,
   "Generalized Laurent monomials in nonrational toric geometry", arXiv:2212.11104,
   https://arxiv.org/abs/2212.11104, DOI: https://doi.org/10.1090/conm/794/15927. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11104.CanonicalAtlas
public import Papers.arxiv_2212_11104.HRepPolytope

/-!
# The Complex Quasisphere

Formalization of the complex quasisphere `X_a` attached to the unit interval `[0, 1]` and the
quasilattice `ℤ + a ℤ ⊂ ℝ` (`a > 0`, irrational for the non-lattice case):

- **Unit interval polytope**: V-representation (`{0, 1}`), H-representation with inward facet
  normals `X₁ = a`, `X₂ = -1` and bounds `0, -1`, strict interior point `1/2`, tight facet
  points, and vertex linear independence.
- **Quasilattice `ℤ + a ℤ` and fundamental triple**: quasilattice verification, ray generation
  `ℤ + a ℤ = span_ℤ {a, -1}`, non-discreteness when `a` is irrational, and the fundamental triple
  `quasisphereTriple a ha` via `fundamentalTripleOfHRep`.
- **Quotient presentation**: `U_Σ = ℂ² \ {0}`, `N_ℂ = {(e^{2πir}, e^{2πiar}) | r ∈ ℂ}`, and the
  continuous action of the complex quasicircle `ℂ / (ℤ + a ℤ)`.
- **Canonical 2-chart atlas**: the two maximal cones `σ₁` (at vertex `0`) and `σ₂` (at vertex
  `1`), fixed points `[0 : 1]` and `[1 : 0]`, explicit local cone groups
  `Γ₁ = {e^{2πi h/a} | h ∈ ℤ}` and `Γ₂ = {e^{2πi a h} | h ∈ ℤ}`, chart domains `V₁`, `V₂`, chart
  maps `[z] ↦ [z : 1]` and `[w] ↦ [1 : w]`, and the generalized Laurent transition maps
  `[z] ↦ [z^{-a}]` and `[w] ↦ [w^{-1/a}]`.

## Main declarations

- `Papers.arxiv_2212_11104.unitIntervalPolytope`, `unitIntervalVerts`, `quasisphereRays`,
  `quasisphereBounds`, `unitIntervalPolytope_eq_convexHull`, `unitIntervalPolytope_eq_hrep`.
- `Papers.arxiv_2212_11104.quasisphereQuasilattice`, `isQuasilattice_quasisphereQuasilattice`,
  `quasisphereQuasilattice_eq_span_rays`, `not_discrete_quasisphereQuasilattice`.
- `Papers.arxiv_2212_11104.quasisphereTriple`, `Quasisphere`, `quasisphereCone₁`,
  `quasisphereCone₂`, `quasisphereTriple_maximalCones`, `quasisphereTriple_openFanSet`,
  `quasisphereTriple_complexKernel`, `quasisphere_complexQuasitorus_action`.
- `Papers.arxiv_2212_11104.quasisphereEquiv₁`, `quasisphereEquiv₂`, `quasisphere_fixedPoint₁`,
  `quasisphere_fixedPoint₂`, `quasisphere_mem_reindexLocalConeGroup₁`,
  `quasisphere_mem_reindexLocalConeGroup₂`, `quasisphere_chartMap₁_mk`,
  `quasisphere_chartMap₂_mk`, `quasisphere_chartTransition₁₂`,
  `quasisphere_chartTransition₁₂_chosenLog`, `quasisphere_chartTransition₂₁`,
  `quasisphere_chartTransition₂₁_chosenLog`.

## Source correspondence

Compiled source: `laurent.tex` (`arXiv:2212.11104`).
- Section 3.1 (lines 626–676): the quasisphere `X_a`, its quotient presentation, quasicircle
  action, canonical two-chart atlas, and transition map `[z] ↦ [z^{-a}]`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_11104

open Convex Convex.PolyhedralFan
open scoped InnerProductSpace

/-! ### 1. The Unit Interval Polytope `[0, 1]` -/

section UnitIntervalPolytope

/-- The unit interval `[0, 1]` as a subset of `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalPolytope : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1}

/-- Definitional unfolding of `unitIntervalPolytope`. -/
theorem unitIntervalPolytope_def :
    unitIntervalPolytope = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1} := by rfl

/-- Membership characterization for `unitIntervalPolytope`. -/
@[simp]
theorem mem_unitIntervalPolytope_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ unitIntervalPolytope ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by rfl

/-- Vertices `0` and `1` of the unit interval in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def unitIntervalVerts : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]

/-- First vertex of the unit interval is `(0)`. -/
@[simp]
theorem unitIntervalVerts_zero :
    unitIntervalVerts 0 = (WithLp.toLp 2 ![(0 : ℝ)] : EuclideanSpace ℝ (Fin 1)) := by rfl

/-- Second vertex of the unit interval is `(1)`. -/
@[simp]
theorem unitIntervalVerts_one :
    unitIntervalVerts 1 = (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) := by rfl

/-- Inward facet normals `X₁ = (a)` and `X₂ = (-1)` of `[0, 1]` for `a > 0`. -/
noncomputable def quasisphereRays (a : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![a], WithLp.toLp 2 ![-1]]

/-- First ray generator is `(a)`. -/
@[simp]
theorem quasisphereRays_zero (a : ℝ) :
    quasisphereRays a 0 = (WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1)) := by rfl

/-- Second ray generator is `(-1)`. -/
@[simp]
theorem quasisphereRays_one (a : ℝ) :
    quasisphereRays a 1 = (WithLp.toLp 2 ![(-1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) := by rfl

/-- Half-space lower bounds `0` and `-1` for the H-representation of `[0, 1]`. -/
def quasisphereBounds : Fin 2 → ℝ :=
  ![0, -1]

/-- First half-space lower bound is `0`. -/
@[simp]
theorem quasisphereBounds_zero : quasisphereBounds 0 = 0 := by rfl

/-- Second half-space lower bound is `-1`. -/
@[simp]
theorem quasisphereBounds_one : quasisphereBounds 1 = -1 := by rfl

/-- Inner product in `EuclideanSpace ℝ (Fin 1)` is multiplication of the `0`-th coordinates. -/
private lemma inner_fin1 (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- V-representation of the unit interval: `[0, 1] = convexHull ℝ {0, 1}`. -/
theorem unitIntervalPolytope_eq_convexHull :
    unitIntervalPolytope = convexHull ℝ (Set.range unitIntervalVerts) := by
  have hrange :
      Set.range unitIntervalVerts =
        ({unitIntervalVerts 0, unitIntervalVerts 1} : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hrange, convexHull_pair]
  ext x
  rw [mem_unitIntervalPolytope_iff, segment_eq_image]
  constructor
  · rintro ⟨hx0, hx1⟩
    refine ⟨x 0, ⟨hx0, hx1⟩, ?_⟩
    ext i
    fin_cases i
    simp
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp [ht0, ht1]

/-- H-representation of the unit interval using inward normals `X₁ = a`, `X₂ = -1`. -/
theorem unitIntervalPolytope_eq_hrep {a : ℝ} (ha : 0 < a) :
    unitIntervalPolytope =
      {x : EuclideanSpace ℝ (Fin 1) |
        ∀ j : Fin 2, quasisphereBounds j ≤ ⟪x, quasisphereRays a j⟫_ℝ} := by
  ext x
  simp only [mem_unitIntervalPolytope_iff, Set.mem_ofPred_eq, Fin.forall_fin_two,
    quasisphereBounds_zero, quasisphereBounds_one, inner_fin1, quasisphereRays_zero,
    quasisphereRays_one, Matrix.cons_val_zero]
  constructor
  · rintro ⟨hx0, hx1⟩
    exact ⟨mul_nonneg hx0 ha.le, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨nonneg_of_mul_nonneg_left h0 ha, by linarith⟩

/-- Strict interior feasibility of `[0, 1]` at the midpoint `1 / 2`. -/
theorem unitIntervalPolytope_strict_interior {a : ℝ} (ha : 0 < a) :
    ∃ x₀ : EuclideanSpace ℝ (Fin 1),
      ∀ j : Fin 2, quasisphereBounds j < ⟪x₀, quasisphereRays a j⟫_ℝ := by
  refine ⟨WithLp.toLp 2 ![(1 / 2 : ℝ)], fun j ↦ ?_⟩
  fin_cases j
  · simp only [Fin.zero_eta, quasisphereBounds_zero, inner_fin1, quasisphereRays_zero,
      Matrix.cons_val_zero]
    positivity
  · simp only [Fin.mk_one, quasisphereBounds_one, inner_fin1, quasisphereRays_one,
      Matrix.cons_val_zero]
    norm_num

/-- Every facet inequality of `[0, 1]` is uniquely tight at the corresponding endpoint. -/
theorem unitIntervalPolytope_tight {a : ℝ} (ha : 0 < a) :
    ∀ j : Fin 2, ∃ p ∈ unitIntervalPolytope,
      ⟪p, quasisphereRays a j⟫_ℝ = quasisphereBounds j ∧
        ∀ k ≠ j, quasisphereBounds k < ⟪p, quasisphereRays a k⟫_ℝ := by
  intro j
  fin_cases j
  · refine ⟨unitIntervalVerts 0, by simp [mem_unitIntervalPolytope_iff], ?_, fun k hk ↦ ?_⟩
    · simp [inner_fin1]
    · fin_cases k
      · exact (hk rfl).elim
      · simp [inner_fin1]
  · refine ⟨unitIntervalVerts 1, by simp [mem_unitIntervalPolytope_iff], ?_, fun k hk ↦ ?_⟩
    · simp [inner_fin1]
    · fin_cases k
      · simp [inner_fin1, ha]
      · exact (hk rfl).elim

/-- The tight facet indices at vertex `0` form the singleton `{0}`. -/
private lemma filter_tight_zero {a : ℝ} :
    Finset.univ.filter (fun j : Fin 2 ↦
      ⟪unitIntervalVerts 0, quasisphereRays a j⟫_ℝ = quasisphereBounds j) = {0} := by
  ext j
  fin_cases j <;> simp [inner_fin1]

/-- The tight facet indices at vertex `1` form the singleton `{1}`. -/
private lemma filter_tight_one {a : ℝ} (ha : 0 < a) :
    Finset.univ.filter (fun j : Fin 2 ↦
      ⟪unitIntervalVerts 1, quasisphereRays a j⟫_ℝ = quasisphereBounds j) = {1} := by
  ext j
  fin_cases j
  · simp [inner_fin1, ha.ne']
  · simp [inner_fin1]

/-- Each vertex of `[0, 1]` has exactly one tight facet inequality, with linearly independent
inward normal. -/
theorem unitIntervalPolytope_vertex_indep {a : ℝ} (ha : 0 < a) :
    ∀ i : Fin 2,
      let I := Finset.univ.filter (fun j : Fin 2 ↦
        ⟪unitIntervalVerts i, quasisphereRays a j⟫_ℝ = quasisphereBounds j)
      I.card = 1 ∧ LinearIndependent ℝ (fun j : I ↦ quasisphereRays a j.1) := by
  intro i
  fin_cases i
  · dsimp only
    rw [Fin.zero_eta, filter_tight_zero]
    refine ⟨Finset.card_singleton 0, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hj : j = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext (Finset.mem_singleton.mp j.2)
    subst hj
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hg
    have hsum : ∑ i : ↥({0} : Finset (Fin 2)), g i • quasisphereRays a i.1 =
        g ⟨0, Finset.mem_singleton_self 0⟩ • quasisphereRays a 0 := by
      rw [Finset.sum_eq_single ⟨0, Finset.mem_singleton_self 0⟩]
      · intro i _ hi
        exact (hi (Subtype.ext (Finset.mem_singleton.mp i.2))).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum] at h0
    simp only [PiLp.smul_apply, smul_eq_mul, quasisphereRays_zero, Matrix.cons_val_zero,
      PiLp.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right ha.ne'
  · dsimp only
    rw [Fin.mk_one, filter_tight_one ha]
    refine ⟨Finset.card_singleton 1, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hj : j = ⟨1, Finset.mem_singleton_self 1⟩ := Subtype.ext (Finset.mem_singleton.mp j.2)
    subst hj
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hg
    have hsum : ∑ i : ↥({1} : Finset (Fin 2)), g i • quasisphereRays a i.1 =
        g ⟨1, Finset.mem_singleton_self 1⟩ • quasisphereRays a 1 := by
      rw [Finset.sum_eq_single ⟨1, Finset.mem_singleton_self 1⟩]
      · intro i _ hi
        exact (hi (Subtype.ext (Finset.mem_singleton.mp i.2))).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum] at h0
    simp only [PiLp.smul_apply, smul_eq_mul, quasisphereRays_one, Matrix.cons_val_zero,
      PiLp.zero_apply] at h0
    linarith

end UnitIntervalPolytope

/-! ### 2. Quasilattice `ℤ + a ℤ` and Fundamental Triple -/

section QuasilatticeAndTriple

/-- The one-dimensional quasilattice `Q = ℤ + a ℤ ⊂ ℝ`. -/
noncomputable def quasisphereQuasilattice (a : ℝ) : Submodule ℤ (EuclideanSpace ℝ (Fin 1)) :=
  Submodule.span ℤ {WithLp.toLp 2 ![1], WithLp.toLp 2 ![a]}

/-- Definitional unfolding of `quasisphereQuasilattice`. -/
theorem quasisphereQuasilattice_def (a : ℝ) :
    quasisphereQuasilattice a = Submodule.span ℤ {WithLp.toLp 2 ![1], WithLp.toLp 2 ![a]} := by rfl

/-- Coordinate characterization of membership in `ℤ + a ℤ`. -/
theorem mem_quasisphereQuasilattice_iff {a : ℝ} {v : EuclideanSpace ℝ (Fin 1)} :
    v ∈ quasisphereQuasilattice a ↔ ∃ k h : ℤ, v 0 = (k : ℝ) + (h : ℝ) * a := by
  rw [quasisphereQuasilattice_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨k, h, hkh⟩
    refine ⟨k, h, ?_⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hkh
    simpa [zsmul_eq_mul] using h0.symm
  · rintro ⟨k, h, hv⟩
    refine ⟨k, h, ?_⟩
    ext i
    fin_cases i
    simpa [zsmul_eq_mul] using hv.symm

/-- `ℤ + a ℤ` is a quasilattice in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isQuasilattice_quasisphereQuasilattice (a : ℝ) :
    IsQuasilattice (quasisphereQuasilattice a) := by
  classical
  rw [isQuasilattice_iff_exists_finset_span]
  refine ⟨{WithLp.toLp 2 ![1], WithLp.toLp 2 ![a]}, ?_, ?_⟩
  · refine top_unique fun x _ ↦ ?_
    have hmem :
        (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈
          Submodule.span ℝ
            (({WithLp.toLp 2 ![1], WithLp.toLp 2 ![a]} :
              Finset (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1))) :=
      Submodule.subset_span (by simp)
    have hscale := Submodule.smul_mem _ (x 0) hmem
    have hxeq : (x 0) • (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) = x := by
      ext i
      fin_cases i
      simp
    rwa [hxeq] at hscale
  · rw [quasisphereQuasilattice_def]
    simp

/-- Both ray generators `X₁ = a` and `X₂ = -1` lie in `ℤ + a ℤ`. -/
theorem quasisphereRays_mem_quasilattice (a : ℝ) (j : Fin 2) :
    quasisphereRays a j ∈ quasisphereQuasilattice a := by
  rw [mem_quasisphereQuasilattice_iff]
  fin_cases j
  · exact ⟨0, 1, by simp⟩
  · exact ⟨-1, 0, by simp⟩

/-- The quasilattice `ℤ + a ℤ` is generated over `ℤ` by the two rays `{a, -1}`. -/
theorem quasisphereQuasilattice_eq_span_rays (a : ℝ) :
    quasisphereQuasilattice a = Submodule.span ℤ (Set.range (quasisphereRays a)) := by
  refine le_antisymm ?_ ?_
  · rw [quasisphereQuasilattice_def, Submodule.span_le]
    rintro x (rfl | rfl)
    · have hneg :
          (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) = -(quasisphereRays a 1) := by
        ext i
        fin_cases i
        simp
      rw [hneg]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.subset_span ⟨0, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact quasisphereRays_mem_quasilattice a j

/-- When `a` is irrational, `ℤ + a ℤ` is not discrete (the associated quasicircle is the
complexification of an irrational torus). -/
theorem not_discrete_quasisphereQuasilattice {a : ℝ} (ha : Irrational a) :
    ¬ DiscreteTopology (quasisphereQuasilattice a) := by
  intro hdisc
  obtain ⟨b, hb⟩ :=
    (isQuasilattice_discrete_iff_exists_basis (isQuasilattice_quasisphereQuasilattice a)).mp hdisc
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) := ⟨0, by omega⟩
  have hrange : Set.range b = {b i₀} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      congr 1
      ext
      have hj := j.isLt
      omega
    · rintro rfl
      exact ⟨i₀, rfl⟩
  rw [hrange] at hb
  have h1mem : (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈ Submodule.span ℤ {b i₀} := by
    rw [← hb, quasisphereQuasilattice_def]
    exact Submodule.subset_span (by simp)
  have hamem : (WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1)) ∈ Submodule.span ℤ {b i₀} := by
    rw [← hb, quasisphereQuasilattice_def]
    exact Submodule.subset_span (by simp)
  obtain ⟨k₁, hk₁⟩ := Submodule.mem_span_singleton.mp h1mem
  obtain ⟨k₂, hk₂⟩ := Submodule.mem_span_singleton.mp hamem
  have h1 : (k₁ : ℝ) * b i₀ 0 = 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hk₁
    simpa [zsmul_eq_mul] using this
  have h2 : (k₂ : ℝ) * b i₀ 0 = a := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hk₂
    simpa [zsmul_eq_mul] using this
  have hk₁_ne : (k₁ : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    norm_num at h1
  have hrat : ((((k₂ : ℚ) / (k₁ : ℚ) : ℚ) : ℝ)) = a := by
    push_cast
    rw [← h2, div_eq_iff hk₁_ne]
    linear_combination -(k₂ : ℝ) * h1
  exact ha ⟨(k₂ : ℚ) / (k₁ : ℚ), hrat⟩

/-- Fundamental triple `(Σ_{[0,1]}, ℤ + a ℤ, {a, -1})` of the complex quasisphere `X_a`. -/
noncomputable def quasisphereTriple (a : ℝ) (ha : 0 < a) : FundamentalTriple 1 2 :=
  fundamentalTripleOfHRep
    unitIntervalPolytope_eq_convexHull
    (unitIntervalPolytope_eq_hrep ha)
    (unitIntervalPolytope_strict_interior ha)
    (unitIntervalPolytope_tight ha)
    (unitIntervalPolytope_vertex_indep ha)
    (quasisphereQuasilattice a)
    (isQuasilattice_quasisphereQuasilattice a)
    (quasisphereRays_mem_quasilattice a)

/-- The fan of `quasisphereTriple a ha` is the inward normal fan of `[0, 1]`. -/
@[simp]
theorem quasisphereTriple_fan (a : ℝ) (ha : 0 < a) :
    (quasisphereTriple a ha).fan =
      inwardNormalFan (isPolytope_of_eq_convexHull_range unitIntervalPolytope_eq_convexHull)
        (interior_nonempty_of_strict_ineq (unitIntervalPolytope_eq_hrep ha)
          (unitIntervalPolytope_strict_interior ha)) :=
  fundamentalTripleOfHRep_fan ..

/-- The quasilattice of `quasisphereTriple a ha` is `ℤ + a ℤ`. -/
@[simp]
theorem quasisphereTriple_quasilattice (a : ℝ) (ha : 0 < a) :
    (quasisphereTriple a ha).quasilattice = quasisphereQuasilattice a :=
  fundamentalTripleOfHRep_quasilattice ..

/-- The ray generators of `quasisphereTriple a ha` are `quasisphereRays a`. -/
@[simp]
theorem quasisphereTriple_rays (a : ℝ) (ha : 0 < a) :
    (quasisphereTriple a ha).rays = quasisphereRays a :=
  fundamentalTripleOfHRep_rays ..

/-- The unit interval `[0, 1]` is quasirational with respect to `ℤ + a ℤ`. -/
theorem quasisphereTriple_isQuasirationalPolytope (a : ℝ) (ha : 0 < a) :
    IsQuasirationalPolytope
      (isPolytope_of_eq_convexHull_range unitIntervalPolytope_eq_convexHull)
      (interior_nonempty_of_strict_ineq (unitIntervalPolytope_eq_hrep ha)
        (unitIntervalPolytope_strict_interior ha))
      (quasisphereQuasilattice a) :=
  fundamentalTripleOfHRep_isQuasirationalPolytope
    unitIntervalPolytope_eq_convexHull
    (unitIntervalPolytope_eq_hrep ha)
    (unitIntervalPolytope_strict_interior ha)
    (unitIntervalPolytope_tight ha)
    (unitIntervalPolytope_vertex_indep ha)
    (quasisphereQuasilattice a)
    (isQuasilattice_quasisphereQuasilattice a)
    (quasisphereRays_mem_quasilattice a)

/-- The complex quasisphere `X_a` attached to `a > 0`. -/
abbrev Quasisphere (a : ℝ) (ha : 0 < a) :=
  ToricQuasifold (quasisphereTriple a ha)

end QuasilatticeAndTriple

/-! ### 3. Maximal Cones, `U_Σ`, `N_ℂ`, and the Quasicircle Action -/

section QuotientPresentation

/-- First maximal cone `σ₁` of `Σ_{[0,1]}`, the inward normal cone at vertex `0`. -/
noncomputable def quasisphereCone₁ : PointedCone ℝ (EuclideanSpace ℝ (Fin 1)) :=
  inwardNormalPointedCone unitIntervalPolytope {unitIntervalVerts 0}
    (Set.singleton_subset_iff.mpr (by simp [mem_unitIntervalPolytope_iff]))

/-- Second maximal cone `σ₂` of `Σ_{[0,1]}`, the inward normal cone at vertex `1`. -/
noncomputable def quasisphereCone₂ : PointedCone ℝ (EuclideanSpace ℝ (Fin 1)) :=
  inwardNormalPointedCone unitIntervalPolytope {unitIntervalVerts 1}
    (Set.singleton_subset_iff.mpr (by simp [mem_unitIntervalPolytope_iff]))

/-- `σ₁` is a maximal cone of `quasisphereTriple a ha`. -/
theorem quasisphereCone₁_mem_maximalCones (a : ℝ) (ha : 0 < a) :
    quasisphereCone₁ ∈ maximalCones (quasisphereTriple a ha).fan :=
  (fundamentalTripleOfHRep_mem_maximalCones_iff ..).mpr ⟨0, rfl⟩

/-- `σ₂` is a maximal cone of `quasisphereTriple a ha`. -/
theorem quasisphereCone₂_mem_maximalCones (a : ℝ) (ha : 0 < a) :
    quasisphereCone₂ ∈ maximalCones (quasisphereTriple a ha).fan :=
  (fundamentalTripleOfHRep_mem_maximalCones_iff ..).mpr ⟨1, rfl⟩

/-- Index set of `σ₁` is `{0}` (corresponding to `X₁ = a`). -/
@[simp]
theorem quasisphereTriple_indexSet_cone₁ (a : ℝ) (ha : 0 < a) :
    (quasisphereTriple a ha).indexSet quasisphereCone₁ = {0} := by
  rw [quasisphereTriple, quasisphereCone₁, fundamentalTripleOfHRep_indexSet_vertex ..]
  exact filter_tight_zero

/-- Index set of `σ₂` is `{1}` (corresponding to `X₂ = -1`). -/
@[simp]
theorem quasisphereTriple_indexSet_cone₂ (a : ℝ) (ha : 0 < a) :
    (quasisphereTriple a ha).indexSet quasisphereCone₂ = {1} := by
  rw [quasisphereTriple, quasisphereCone₂, fundamentalTripleOfHRep_indexSet_vertex ..]
  exact filter_tight_one ha

/-- The two maximal cones `σ₁` and `σ₂` are distinct. -/
theorem quasisphereCone₁_ne_cone₂ : quasisphereCone₁ ≠ quasisphereCone₂ := by
  intro heq
  have h1 := quasisphereTriple_indexSet_cone₁ 1 zero_lt_one
  have h2 := quasisphereTriple_indexSet_cone₂ 1 zero_lt_one
  rw [heq, h2] at h1
  have hmem : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := h1 ▸ Finset.mem_singleton_self 1
  simp at hmem

/-- The fan of the quasisphere has exactly two maximal cones, `σ₁` and `σ₂`. -/
theorem quasisphereTriple_maximalCones (a : ℝ) (ha : 0 < a) :
    maximalCones (quasisphereTriple a ha).fan = {quasisphereCone₁, quasisphereCone₂} := by
  ext σ
  rw [quasisphereTriple, fundamentalTripleOfHRep_mem_maximalCones_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- The open fan subset `U_Σ` of the quasisphere is `ℂ² \ {0}`. -/
theorem quasisphereTriple_openFanSet (a : ℝ) (ha : 0 < a) :
    (quasisphereTriple a ha).openFanSet = {z : Fin 2 → ℂ | z ≠ 0} := by
  ext z
  rw [FundamentalTriple.mem_openFanSet_iff, quasisphereTriple_maximalCones a ha]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    FundamentalTriple.mem_openConeSet_iff, quasisphereTriple_indexSet_cone₁,
    quasisphereTriple_indexSet_cone₂, Finset.mem_singleton, Set.mem_ofPred_eq]
  constructor
  · rintro (h1 | h2) hz
    · exact h1 1 (by decide) (congrFun hz 1)
    · exact h2 0 (by decide) (congrFun hz 0)
  · intro hz
    by_cases h1 : z 1 = 0
    · right
      intro j hj
      fin_cases j
      · intro h0
        apply hz
        ext k
        fin_cases k <;> assumption
      · exact (hj rfl).elim
    · left
      intro j hj
      fin_cases j
      · exact (hj rfl).elim
      · exact h1

/-- Explicit characterization of the complex kernel
`N_ℂ = {(e^{2πir}, e^{2πiar}) | r ∈ ℂ}`. -/
theorem quasisphereTriple_complexKernel (a : ℝ) (ha : 0 < a) {u : (Fin 2 → ℂ)ˣ} :
    u ∈ (quasisphereTriple a ha).complexKernel ↔
      ∃ r : ℂ, u = torusExp ![r, (a : ℂ) * r] := by
  have hspan :
      (quasisphereTriple a ha).quasilattice =
        Submodule.span ℤ (Set.range (quasisphereTriple a ha).rays) := by
    rw [quasisphereTriple_quasilattice, quasisphereTriple_rays]
    exact quasisphereQuasilattice_eq_span_rays a
  rw [FundamentalTriple.complexKernel_eq_expComplexLieAlg_of_span_rays _ hspan,
    FundamentalTriple.mem_expComplexLieAlg_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [FundamentalTriple.mem_complexLieAlg_iff] at hz
    have h0 := congrFun hz 0
    rw [FundamentalTriple.rayLinearMapComplex_apply] at h0
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofRealVec_apply,
      quasisphereTriple_rays, quasisphereRays_zero, quasisphereRays_one, Matrix.cons_val_zero,
      Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, Pi.zero_apply] at h0
    have hz1 : z 1 = (a : ℂ) * z 0 := by linear_combination -h0
    refine ⟨z 0, ?_⟩
    congr 1
    ext j
    fin_cases j
    · simp
    · simpa using hz1
  · rintro ⟨r, rfl⟩
    refine ⟨![r, (a : ℂ) * r], ?_, rfl⟩
    rw [FundamentalTriple.mem_complexLieAlg_iff]
    ext i
    fin_cases i
    rw [FundamentalTriple.rayLinearMapComplex_apply]
    simp only [Fin.zero_eta, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ofRealVec_apply, quasisphereTriple_rays, quasisphereRays_zero, quasisphereRays_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg, Complex.ofReal_one,
      Pi.zero_apply]
    ring

/-- The complex quasicircle `ℂ / (ℤ + a ℤ)` acts continuously on the quasisphere `X_a`. -/
theorem quasisphere_complexQuasitorus_action (a : ℝ) (ha : 0 < a) :
    ∃ _ : MulAction (Multiplicative (ComplexQuasitorus (quasisphereQuasilattice a)))
        (Quasisphere a ha),
      ContinuousConstSMul (Multiplicative (ComplexQuasitorus (quasisphereQuasilattice a)))
        (Quasisphere a ha) := by
  rw [← quasisphereTriple_quasilattice a ha]
  exact ⟨inferInstance, inferInstance⟩

end QuotientPresentation

/-! ### 4. Canonical 2-Chart Atlas and Transition Map -/

section CanonicalTwoChartAtlas

/-- Index bijection `Fin 1 ≃ I_{σ₁}` sending `0 ↦ 0`. -/
noncomputable def quasisphereEquiv₁ (a : ℝ) (ha : 0 < a) :
    Fin 1 ≃ (quasisphereTriple a ha).indexSet quasisphereCone₁ where
  toFun _ := ⟨0, by rw [quasisphereTriple_indexSet_cone₁]; exact Finset.mem_singleton_self 0⟩
  invFun _ := 0
  left_inv k := by fin_cases k; rfl
  right_inv i := by
    apply Subtype.ext
    have hi : i.1 ∈ ({0} : Finset (Fin 2)) := by
      simpa [quasisphereTriple_indexSet_cone₁ a ha] using i.2
    exact (Finset.mem_singleton.mp hi).symm

/-- Index bijection `Fin 1 ≃ I_{σ₂}` sending `0 ↦ 1`. -/
noncomputable def quasisphereEquiv₂ (a : ℝ) (ha : 0 < a) :
    Fin 1 ≃ (quasisphereTriple a ha).indexSet quasisphereCone₂ where
  toFun _ := ⟨1, by rw [quasisphereTriple_indexSet_cone₂]; exact Finset.mem_singleton_self 1⟩
  invFun _ := 0
  left_inv k := by fin_cases k; rfl
  right_inv i := by
    apply Subtype.ext
    have hi : i.1 ∈ ({1} : Finset (Fin 2)) := by
      simpa [quasisphereTriple_indexSet_cone₂ a ha] using i.2
    exact (Finset.mem_singleton.mp hi).symm

/-- Value of `quasisphereEquiv₁` at `0`. -/
@[simp]
theorem quasisphereEquiv₁_apply_val (a : ℝ) (ha : 0 < a) (k : Fin 1) :
    (quasisphereEquiv₁ a ha k).1 = 0 := by rfl

/-- Value of `quasisphereEquiv₂` at `0`. -/
@[simp]
theorem quasisphereEquiv₂_apply_val (a : ℝ) (ha : 0 < a) (k : Fin 1) :
    (quasisphereEquiv₂ a ha k).1 = 1 := by rfl

/-- Any vector `![z, 1]` lies in `U_Σ`. -/
theorem quasisphere_pair_left_mem_openFanSet (a : ℝ) (ha : 0 < a) (z : ℂ) :
    (![z, 1] : Fin 2 → ℂ) ∈ (quasisphereTriple a ha).openFanSet := by
  rw [quasisphereTriple_openFanSet]
  intro h
  have h1 := congrFun h 1
  simp at h1

/-- Any vector `![1, w]` lies in `U_Σ`. -/
theorem quasisphere_pair_right_mem_openFanSet (a : ℝ) (ha : 0 < a) (w : ℂ) :
    (![1, w] : Fin 2 → ℂ) ∈ (quasisphereTriple a ha).openFanSet := by
  rw [quasisphereTriple_openFanSet]
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- The fixed point associated to `σ₁` is `[0 : 1]`. -/
theorem quasisphere_fixedPoint₁ (a : ℝ) (ha : 0 < a) :
    (quasisphereTriple a ha).fixedPoint (quasisphereCone₁_mem_maximalCones a ha) =
      (quasisphereTriple a ha).toricMk
        ⟨![0, 1], quasisphere_pair_left_mem_openFanSet a ha 0⟩ := by
  rw [FundamentalTriple.fixedPoint_def]
  congr 1
  ext j
  fin_cases j <;> simp [quasisphereTriple_indexSet_cone₁]

/-- The fixed point associated to `σ₂` is `[1 : 0]`. -/
theorem quasisphere_fixedPoint₂ (a : ℝ) (ha : 0 < a) :
    (quasisphereTriple a ha).fixedPoint (quasisphereCone₂_mem_maximalCones a ha) =
      (quasisphereTriple a ha).toricMk
        ⟨![1, 0], quasisphere_pair_right_mem_openFanSet a ha 0⟩ := by
  rw [FundamentalTriple.fixedPoint_def]
  congr 1
  ext j
  fin_cases j <;> simp [quasisphereTriple_indexSet_cone₂]

/-- Explicit local cone group at `σ₁`: `Γ₁ = {e^{2πi h/a} | h ∈ ℤ}`. -/
theorem quasisphere_mem_reindexLocalConeGroup₁ (a : ℝ) (ha : 0 < a) {u : (Fin 1 → ℂ)ˣ} :
    u ∈ (quasisphereTriple a ha).reindexLocalConeGroup
        (quasisphereCone₁_mem_maximalCones a ha) (quasisphereEquiv₁ a ha) ↔
      ∃ h : ℤ, u = realTorusExp ![((h : ℝ) / a)] := by
  rw [FundamentalTriple.mem_reindexLocalConeGroup_iff]
  constructor
  · rintro ⟨x, hxq, rfl⟩
    rw [FundamentalTriple.piRestricted_apply, quasisphereTriple_quasilattice,
      mem_quasisphereQuasilattice_iff] at hxq
    have hsum :
        (∑ i : (quasisphereTriple a ha).indexSet quasisphereCone₁,
          (x ∘ (quasisphereEquiv₁ a ha).symm) i • (quasisphereTriple a ha).rays i.1) 0 =
          x 0 * a := by
      rw [← Equiv.sum_comp (quasisphereEquiv₁ a ha)]
      simp only [Fin.sum_univ_one, Function.comp_apply, Equiv.symm_apply_apply,
        quasisphereEquiv₁_apply_val, quasisphereTriple_rays, quasisphereRays_zero,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    rw [hsum] at hxq
    obtain ⟨h, k, hhk⟩ := hxq
    have hx0 : x 0 = (h : ℝ) / a + (k : ℝ) := by
      field_simp [ha.ne']
      linarith
    refine ⟨h, ?_⟩
    have hx_eq : x = ![((h : ℝ) / a)] + ![(k : ℝ)] := by
      ext j
      fin_cases j
      simpa using hx0
    rw [hx_eq, realTorusExp_add]
    have hk1 : realTorusExp ![(k : ℝ)] = 1 :=
      realTorusExp_eq_one_iff.mpr fun j ↦ by
        fin_cases j
        exact ⟨k, rfl⟩
    rw [hk1, mul_one]
  · rintro ⟨h, rfl⟩
    refine ⟨![((h : ℝ) / a)], ?_, rfl⟩
    rw [FundamentalTriple.piRestricted_apply, quasisphereTriple_quasilattice,
      mem_quasisphereQuasilattice_iff]
    refine ⟨h, 0, ?_⟩
    rw [← Equiv.sum_comp (quasisphereEquiv₁ a ha)]
    simp only [Fin.sum_univ_one, Function.comp_apply, Equiv.symm_apply_apply,
      quasisphereEquiv₁_apply_val, quasisphereTriple_rays, quasisphereRays_zero,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Int.cast_zero, zero_mul, add_zero]
    exact div_mul_cancel₀ (h : ℝ) ha.ne'

/-- Explicit local cone group at `σ₂`: `Γ₂ = {e^{2πi a h} | h ∈ ℤ}`. -/
theorem quasisphere_mem_reindexLocalConeGroup₂ (a : ℝ) (ha : 0 < a) {u : (Fin 1 → ℂ)ˣ} :
    u ∈ (quasisphereTriple a ha).reindexLocalConeGroup
        (quasisphereCone₂_mem_maximalCones a ha) (quasisphereEquiv₂ a ha) ↔
      ∃ h : ℤ, u = realTorusExp ![a * (h : ℝ)] := by
  rw [FundamentalTriple.mem_reindexLocalConeGroup_iff]
  constructor
  · rintro ⟨x, hxq, rfl⟩
    rw [FundamentalTriple.piRestricted_apply, quasisphereTriple_quasilattice,
      mem_quasisphereQuasilattice_iff] at hxq
    have hsum :
        (∑ i : (quasisphereTriple a ha).indexSet quasisphereCone₂,
          (x ∘ (quasisphereEquiv₂ a ha).symm) i • (quasisphereTriple a ha).rays i.1) 0 =
          -(x 0) := by
      rw [← Equiv.sum_comp (quasisphereEquiv₂ a ha)]
      simp only [Fin.sum_univ_one, Function.comp_apply, Equiv.symm_apply_apply,
        quasisphereEquiv₂_apply_val, quasisphereTriple_rays, quasisphereRays_one,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_neg, mul_one]
    rw [hsum] at hxq
    obtain ⟨k, h, hkh⟩ := hxq
    have hx0 : x 0 = a * ((-h : ℤ) : ℝ) + ((-k : ℤ) : ℝ) := by
      push_cast
      linarith
    refine ⟨-h, ?_⟩
    have hx_eq : x = ![a * ((-h : ℤ) : ℝ)] + ![((-k : ℤ) : ℝ)] := by
      ext j
      fin_cases j
      simpa using hx0
    rw [hx_eq, realTorusExp_add]
    have hk1 : realTorusExp ![((-k : ℤ) : ℝ)] = 1 :=
      realTorusExp_eq_one_iff.mpr fun j ↦ by
        fin_cases j
        exact ⟨-k, rfl⟩
    rw [hk1, mul_one]
  · rintro ⟨h, rfl⟩
    refine ⟨![a * (h : ℝ)], ?_, rfl⟩
    rw [FundamentalTriple.piRestricted_apply, quasisphereTriple_quasilattice,
      mem_quasisphereQuasilattice_iff]
    refine ⟨0, -h, ?_⟩
    rw [← Equiv.sum_comp (quasisphereEquiv₂ a ha)]
    simp only [Fin.sum_univ_one, Function.comp_apply, Equiv.symm_apply_apply,
      quasisphereEquiv₂_apply_val, quasisphereTriple_rays, quasisphereRays_one,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Int.cast_zero, Int.cast_neg, zero_add]
    ring

/-- Membership in the first chart domain `V₁ = {[z₁ : z₂] ∈ X_a | z₂ ≠ 0}`. -/
theorem quasisphere_toricMk_mem_chartDomain₁ (a : ℝ) (ha : 0 < a)
    (z : (quasisphereTriple a ha).openFanSet) :
    (quasisphereTriple a ha).toricMk z ∈
        (quasisphereTriple a ha).chartDomain (quasisphereCone₁_mem_maximalCones a ha) ↔
      (z : Fin 2 → ℂ) 1 ≠ 0 := by
  rw [FundamentalTriple.toricMk_mem_chartDomain_iff, FundamentalTriple.mem_openConeSet_iff,
    quasisphereTriple_indexSet_cone₁]
  constructor
  · intro h
    exact h 1 (by decide)
  · intro h1 j hj
    fin_cases j
    · exact (hj (Finset.mem_singleton_self 0)).elim
    · exact h1

/-- Explicit set description `V₁ = {[z₁ : z₂] ∈ X_a | z₂ ≠ 0}`. -/
theorem quasisphere_chartDomain₁_eq (a : ℝ) (ha : 0 < a) :
    (quasisphereTriple a ha).chartDomain (quasisphereCone₁_mem_maximalCones a ha) =
      {x | ∃ z : (quasisphereTriple a ha).openFanSet,
        (z : Fin 2 → ℂ) 1 ≠ 0 ∧ (quasisphereTriple a ha).toricMk z = x} := by
  ext x
  obtain ⟨z, rfl⟩ := (quasisphereTriple a ha).toricMk_surjective x
  constructor
  · intro hx
    exact ⟨z, (quasisphere_toricMk_mem_chartDomain₁ a ha z).mp hx, rfl⟩
  · rintro ⟨w, hw, hwx⟩
    rw [← hwx]
    exact (quasisphere_toricMk_mem_chartDomain₁ a ha w).mpr hw

/-- Membership in the second chart domain `V₂ = {[w₁ : w₂] ∈ X_a | w₁ ≠ 0}`. -/
theorem quasisphere_toricMk_mem_chartDomain₂ (a : ℝ) (ha : 0 < a)
    (z : (quasisphereTriple a ha).openFanSet) :
    (quasisphereTriple a ha).toricMk z ∈
        (quasisphereTriple a ha).chartDomain (quasisphereCone₂_mem_maximalCones a ha) ↔
      (z : Fin 2 → ℂ) 0 ≠ 0 := by
  rw [FundamentalTriple.toricMk_mem_chartDomain_iff, FundamentalTriple.mem_openConeSet_iff,
    quasisphereTriple_indexSet_cone₂]
  constructor
  · intro h
    exact h 0 (by decide)
  · intro h0 j hj
    fin_cases j
    · exact h0
    · exact (hj (Finset.mem_singleton_self 1)).elim

/-- Explicit set description `V₂ = {[w₁ : w₂] ∈ X_a | w₁ ≠ 0}`. -/
theorem quasisphere_chartDomain₂_eq (a : ℝ) (ha : 0 < a) :
    (quasisphereTriple a ha).chartDomain (quasisphereCone₂_mem_maximalCones a ha) =
      {x | ∃ z : (quasisphereTriple a ha).openFanSet,
        (z : Fin 2 → ℂ) 0 ≠ 0 ∧ (quasisphereTriple a ha).toricMk z = x} := by
  ext x
  obtain ⟨z, rfl⟩ := (quasisphereTriple a ha).toricMk_surjective x
  constructor
  · intro hx
    exact ⟨z, (quasisphere_toricMk_mem_chartDomain₂ a ha z).mp hx, rfl⟩
  · rintro ⟨w, hw, hwx⟩
    rw [← hwx]
    exact (quasisphere_toricMk_mem_chartDomain₂ a ha w).mpr hw

/-- The first chart map `η₁ : ℂ / Γ₁ → V₁` sends `[z]` to `[z : 1]`. -/
theorem quasisphere_chartMap₁_mk (a : ℝ) (ha : 0 < a) (z : ℂ) :
    (quasisphereTriple a ha).chartMap
        (quasisphereCone₁_mem_maximalCones a ha) (quasisphereEquiv₁ a ha)
        (localQuasifoldMk _ ![z]) =
      (quasisphereTriple a ha).toricMk
        ⟨![z, 1], quasisphere_pair_left_mem_openFanSet a ha z⟩ := by
  rw [FundamentalTriple.chartMap_mk]
  congr 1
  ext j
  fin_cases j
  · simp only [Fin.zero_eta]
    have hmem : (0 : Fin 2) ∈ (quasisphereTriple a ha).indexSet quasisphereCone₁ := by
      rw [quasisphereTriple_indexSet_cone₁]
      exact Finset.mem_singleton_self 0
    rw [FundamentalTriple.chartLift_coe_of_mem _ _ _ _ hmem]
    rfl
  · simp only [Fin.mk_one]
    have hnot : (1 : Fin 2) ∉ (quasisphereTriple a ha).indexSet quasisphereCone₁ := by
      rw [quasisphereTriple_indexSet_cone₁]
      decide
    rw [FundamentalTriple.chartLift_coe_of_notMem _ _ _ _ hnot]
    rfl

/-- The second chart map `η₂ : ℂ / Γ₂ → V₂` sends `[w]` to `[1 : w]`. -/
theorem quasisphere_chartMap₂_mk (a : ℝ) (ha : 0 < a) (w : ℂ) :
    (quasisphereTriple a ha).chartMap
        (quasisphereCone₂_mem_maximalCones a ha) (quasisphereEquiv₂ a ha)
        (localQuasifoldMk _ ![w]) =
      (quasisphereTriple a ha).toricMk
        ⟨![1, w], quasisphere_pair_right_mem_openFanSet a ha w⟩ := by
  rw [FundamentalTriple.chartMap_mk]
  congr 1
  ext j
  fin_cases j
  · simp only [Fin.zero_eta]
    have hnot : (0 : Fin 2) ∉ (quasisphereTriple a ha).indexSet quasisphereCone₂ := by
      rw [quasisphereTriple_indexSet_cone₂]
      decide
    rw [FundamentalTriple.chartLift_coe_of_notMem _ _ _ _ hnot]
    rfl
  · simp only [Fin.mk_one]
    have hmem : (1 : Fin 2) ∈ (quasisphereTriple a ha).indexSet quasisphereCone₂ := by
      rw [quasisphereTriple_indexSet_cone₂]
      exact Finset.mem_singleton_self 1
    rw [FundamentalTriple.chartLift_coe_of_mem _ _ _ _ hmem]
    rfl

/-- Ray exponent for expressing `X₁ = a` in the `σ₂`-basis `{X₂ = -1}`: `a¹₂ = -a`. -/
theorem quasisphere_rayExponents₂_zero_one (a : ℝ) (ha : 0 < a) :
    (quasisphereTriple a ha).rayExponents (quasisphereCone₂_mem_maximalCones a ha) 0 1 = -a := by
  have hlin := (quasisphereTriple a ha).rayLinearMap_rayExponents
    (quasisphereCone₂_mem_maximalCones a ha) 0
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hlin
  rw [FundamentalTriple.rayLinearMap_apply] at h0
  have hnot : (0 : Fin 2) ∉ (quasisphereTriple a ha).indexSet quasisphereCone₂ := by
    rw [quasisphereTriple_indexSet_cone₂]
    decide
  have hzero := (quasisphereTriple a ha).rayExponents_apply_of_notMem
    (quasisphereCone₂_mem_maximalCones a ha) 0 hnot
  simp only [Fin.sum_univ_two, hzero, zero_smul, zero_add, PiLp.smul_apply, smul_eq_mul,
    quasisphereTriple_rays, quasisphereRays_zero, quasisphereRays_one, Matrix.cons_val_zero] at h0
  linarith

/-- Ray exponent for expressing `X₂ = -1` in the `σ₁`-basis `{X₁ = a}`: `a²₁ = -1 / a`. -/
theorem quasisphere_rayExponents₁_one_zero (a : ℝ) (ha : 0 < a) :
    (quasisphereTriple a ha).rayExponents
        (quasisphereCone₁_mem_maximalCones a ha) 1 0 = -(1 / a) := by
  have hlin := (quasisphereTriple a ha).rayLinearMap_rayExponents
    (quasisphereCone₁_mem_maximalCones a ha) 1
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hlin
  rw [FundamentalTriple.rayLinearMap_apply] at h0
  have hnot : (1 : Fin 2) ∉ (quasisphereTriple a ha).indexSet quasisphereCone₁ := by
    rw [quasisphereTriple_indexSet_cone₁]
    decide
  have hzero := (quasisphereTriple a ha).rayExponents_apply_of_notMem
    (quasisphereCone₁_mem_maximalCones a ha) 1 hnot
  simp only [Fin.sum_univ_two, hzero, zero_smul, add_zero, PiLp.smul_apply, smul_eq_mul,
    quasisphereTriple_rays, quasisphereRays_zero, quasisphereRays_one, Matrix.cons_val_zero] at h0
  field_simp [ha.ne']
  linarith

/-- Membership in the chart overlap `η₁⁻¹(V₁ ∩ V₂)` is `z ≠ 0`. -/
@[simp]
theorem quasisphere_mem_chartOverlap₁₂ (a : ℝ) (ha : 0 < a) {z : ℂ} :
    localQuasifoldMk _ ![z] ∈
        (quasisphereTriple a ha).chartOverlap
          (quasisphereCone₁_mem_maximalCones a ha) (quasisphereEquiv₁ a ha)
          (quasisphereCone₂_mem_maximalCones a ha) ↔
      z ≠ 0 := by
  rw [FundamentalTriple.mem_chartOverlap_iff]
  simp only [Fin.forall_fin_one, quasisphereEquiv₁_apply_val, quasisphereTriple_indexSet_cone₂,
    Finset.mem_singleton, Matrix.cons_val_zero]
  constructor
  · intro h
    exact h (by decide)
  · intro hz _
    exact hz

/-- Membership in the chart overlap `η₂⁻¹(V₁ ∩ V₂)` is `w ≠ 0`. -/
@[simp]
theorem quasisphere_mem_chartOverlap₂₁ (a : ℝ) (ha : 0 < a) {w : ℂ} :
    localQuasifoldMk _ ![w] ∈
        (quasisphereTriple a ha).chartOverlap
          (quasisphereCone₂_mem_maximalCones a ha) (quasisphereEquiv₂ a ha)
          (quasisphereCone₁_mem_maximalCones a ha) ↔
      w ≠ 0 := by
  rw [FundamentalTriple.mem_chartOverlap_iff]
  simp only [Fin.forall_fin_one, quasisphereEquiv₂_apply_val, quasisphereTriple_indexSet_cone₁,
    Finset.mem_singleton, Matrix.cons_val_zero]
  constructor
  · intro h
    exact h (by decide)
  · intro hw _
    exact hw

/-- **Chart transition `η₂⁻¹ ∘ η₁` of the quasisphere**: for any `z ≠ 0` and any logarithm branch
`w` with `e^{2πiw} = z`, `[z] ↦ [z^{-a}]`. -/
theorem quasisphere_chartTransition₁₂ (a : ℝ) (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) (w : ℂ)
    (hw : Complex.exp (2 * ↑Real.pi * Complex.I * w) = z) :
    ((quasisphereTriple a ha).chartTransition
        (quasisphereCone₁_mem_maximalCones a ha) (quasisphereEquiv₁ a ha)
        (quasisphereCone₂_mem_maximalCones a ha) (quasisphereEquiv₂ a ha)
        ⟨localQuasifoldMk _ ![z], (quasisphere_mem_chartOverlap₁₂ a ha).mpr hz⟩).1 =
      localQuasifoldMk _ ![expRealPower (-a) w] := by
  have hz' :
      ∀ l : Fin 1,
        (quasisphereEquiv₁ a ha l).1 ∉ (quasisphereTriple a ha).indexSet quasisphereCone₂ →
          (![z] : Fin 1 → ℂ) l ≠ 0 := by
    intro l _
    fin_cases l
    exact hz
  have htr := (quasisphereTriple a ha).chartTransition_eq_laurent
    (quasisphereCone₁_mem_maximalCones a ha) (quasisphereEquiv₁ a ha)
    (quasisphereCone₂_mem_maximalCones a ha) (quasisphereEquiv₂ a ha)
    hz' (fun _ ↦ w) (fun l ↦ by
      have hl : l.1 = 0 := Subsingleton.elim l.1 0
      simpa [hl] using hw)
  rw [htr]
  congr 1
  ext k
  fin_cases k
  simp only [Fin.zero_eta]
  have hnot :
      (quasisphereEquiv₂ a ha 0).1 ∉ (quasisphereTriple a ha).indexSet quasisphereCone₁ := by
    rw [quasisphereEquiv₂_apply_val, quasisphereTriple_indexSet_cone₁]
    decide
  rw [FundamentalTriple.transitionLift_apply_of_notMem _ _ _ _ _ _ _ hnot]
  have h0not :
      (quasisphereEquiv₁ a ha 0).1 ∉ (quasisphereTriple a ha).indexSet quasisphereCone₂ := by
    rw [quasisphereEquiv₁_apply_val, quasisphereTriple_indexSet_cone₂]
    decide
  let l₀ : {l : Fin 1 //
      (quasisphereEquiv₁ a ha l).1 ∉ (quasisphereTriple a ha).indexSet quasisphereCone₂} :=
    ⟨0, h0not⟩
  have huniv :
      (Finset.univ : Finset {l : Fin 1 //
        (quasisphereEquiv₁ a ha l).1 ∉ (quasisphereTriple a ha).indexSet quasisphereCone₂}) =
      {l₀} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Subsingleton.elim l.1 0)
  rw [huniv, Finset.prod_singleton]
  simp only [l₀, quasisphereEquiv₁_apply_val, quasisphereEquiv₂_apply_val,
    quasisphere_rayExponents₂_zero_one a ha, Matrix.cons_val_zero]

/-- Principal-logarithm version of the chart transition `η₂⁻¹ ∘ η₁`: `[z] ↦ [z^{-a}]`. -/
theorem quasisphere_chartTransition₁₂_chosenLog (a : ℝ) (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) :
    ((quasisphereTriple a ha).chartTransition
        (quasisphereCone₁_mem_maximalCones a ha) (quasisphereEquiv₁ a ha)
        (quasisphereCone₂_mem_maximalCones a ha) (quasisphereEquiv₂ a ha)
        ⟨localQuasifoldMk _ ![z], (quasisphere_mem_chartOverlap₁₂ a ha).mpr hz⟩).1 =
      localQuasifoldMk _ ![expRealPower (-a) (chosenLog z)] :=
  quasisphere_chartTransition₁₂ a ha hz (chosenLog z) (exp_chosenLog hz)

/-- **Inverse chart transition `η₁⁻¹ ∘ η₂` of the quasisphere**: for any `w ≠ 0` and any logarithm
branch `u` with `e^{2πiu} = w`, `[w] ↦ [w^{-1/a}]`. -/
theorem quasisphere_chartTransition₂₁ (a : ℝ) (ha : 0 < a) {w : ℂ} (hw : w ≠ 0) (u : ℂ)
    (hu : Complex.exp (2 * ↑Real.pi * Complex.I * u) = w) :
    ((quasisphereTriple a ha).chartTransition
        (quasisphereCone₂_mem_maximalCones a ha) (quasisphereEquiv₂ a ha)
        (quasisphereCone₁_mem_maximalCones a ha) (quasisphereEquiv₁ a ha)
        ⟨localQuasifoldMk _ ![w], (quasisphere_mem_chartOverlap₂₁ a ha).mpr hw⟩).1 =
      localQuasifoldMk _ ![expRealPower (-(1 / a)) u] := by
  have hw' :
      ∀ l : Fin 1,
        (quasisphereEquiv₂ a ha l).1 ∉ (quasisphereTriple a ha).indexSet quasisphereCone₁ →
          (![w] : Fin 1 → ℂ) l ≠ 0 := by
    intro l _
    fin_cases l
    exact hw
  have htr := (quasisphereTriple a ha).chartTransition_eq_laurent
    (quasisphereCone₂_mem_maximalCones a ha) (quasisphereEquiv₂ a ha)
    (quasisphereCone₁_mem_maximalCones a ha) (quasisphereEquiv₁ a ha)
    hw' (fun _ ↦ u) (fun l ↦ by
      have hl : l.1 = 0 := Subsingleton.elim l.1 0
      simpa [hl] using hu)
  rw [htr]
  congr 1
  ext k
  fin_cases k
  simp only [Fin.zero_eta]
  have hnot :
      (quasisphereEquiv₁ a ha 0).1 ∉ (quasisphereTriple a ha).indexSet quasisphereCone₂ := by
    rw [quasisphereEquiv₁_apply_val, quasisphereTriple_indexSet_cone₂]
    decide
  rw [FundamentalTriple.transitionLift_apply_of_notMem _ _ _ _ _ _ _ hnot]
  have h0not :
      (quasisphereEquiv₂ a ha 0).1 ∉ (quasisphereTriple a ha).indexSet quasisphereCone₁ := by
    rw [quasisphereEquiv₂_apply_val, quasisphereTriple_indexSet_cone₁]
    decide
  let l₀ : {l : Fin 1 //
      (quasisphereEquiv₂ a ha l).1 ∉ (quasisphereTriple a ha).indexSet quasisphereCone₁} :=
    ⟨0, h0not⟩
  have huniv :
      (Finset.univ : Finset {l : Fin 1 //
        (quasisphereEquiv₂ a ha l).1 ∉ (quasisphereTriple a ha).indexSet quasisphereCone₁}) =
      {l₀} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Subsingleton.elim l.1 0)
  rw [huniv, Finset.prod_singleton]
  simp only [l₀, quasisphereEquiv₁_apply_val, quasisphereEquiv₂_apply_val,
    quasisphere_rayExponents₁_one_zero a ha, Matrix.cons_val_zero]

/-- Principal-logarithm version of the inverse chart transition `η₁⁻¹ ∘ η₂`: `[w] ↦ [w^{-1/a}]`. -/
theorem quasisphere_chartTransition₂₁_chosenLog (a : ℝ) (ha : 0 < a) {w : ℂ} (hw : w ≠ 0) :
    ((quasisphereTriple a ha).chartTransition
        (quasisphereCone₂_mem_maximalCones a ha) (quasisphereEquiv₂ a ha)
        (quasisphereCone₁_mem_maximalCones a ha) (quasisphereEquiv₁ a ha)
        ⟨localQuasifoldMk _ ![w], (quasisphere_mem_chartOverlap₂₁ a ha).mpr hw⟩).1 =
      localQuasifoldMk _ ![expRealPower (-(1 / a)) (chosenLog w)] :=
  quasisphere_chartTransition₂₁ a ha hw (chosenLog w) (exp_chosenLog hw)

end CanonicalTwoChartAtlas

end Papers.arxiv_2212_11104
