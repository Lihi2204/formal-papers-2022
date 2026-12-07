module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Gotlib, Tali Kaufman, "List Agreement
   Expansion from Coboundary Expansion", arXiv:2210.15714, https://arxiv.org/abs/2210.15714.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15714.Defs
public import TauCeti.Combinatorics.CoboundaryExpansion.Cochain.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Group

/-!
# Group-Valued Cochains, Weighted Norms, and Coboundary Expansion

Formalizes the group-valued cochain operators, weighted norms, coboundary expansion constants,
connectedness of expanding links, and isomorphism invariance of coboundary expansion from
Section 2.1 and Section 2.3 of Gotlib and Kaufman,
*List Agreement Expansion from Coboundary Expansion* (`arXiv:2210.15714`).

## Main definitions

* `PureComplex.d0`, `PureComplex.IsZeroCoboundary`, `PureComplex.IsZeroCocycle`,
  `PureComplex.IsOneCoboundary`, `PureComplex.IsOneCocycle`: group-valued cochain operators and
  coboundary/cocycle predicates bridging to `TauCeti.Cochain`.
* `PureComplex.cochain0Norm`, `PureComplex.cochain0Dist`, `PureComplex.cochain1Norm`,
  `PureComplex.cochain1Dist`, `PureComplex.cochain2NormD1`: weighted norms and distances.
* `PureComplex.cheeger0`, `PureComplex.cheeger1`, `PureComplex.ExpandsDim0`,
  `PureComplex.ExpandsDim1`, `PureComplex.IsCoboundaryExpander`: coboundary expansion.
* `PureComplex.IsConnectedOneSkeleton`: connectedness of the 1-skeleton.

## Main results

* `PureComplex.isZeroCocycle_of_isZeroCoboundary` and
  `PureComplex.isOneCocycle_of_isOneCoboundary`: `Bⁱ ⊆ Zⁱ` (Section 2.1, Fact).
* `PureComplex.cochain1Dist_triangle`, `PureComplex.cochain1Dist_eq_zero_iff`: metric properties.
* `PureComplex.expandsDim1_iff_le_cheeger1`: equivalence with the ratio Cheeger constant.
* `PureComplex.isConnectedOneSkeleton_of_expandsDim0`: 0-expansion implies 1-skeleton connectivity.
* `PureComplex.expandsDim0_of_simplicialIso` and `PureComplex.expandsDim1_of_simplicialIso`:
  simplicial isomorphism invariance of coboundary expansion.
-/

public section

open Finset

namespace Papers.arxiv_2210_15714

namespace PureComplex

variable {V W : Type*} {d : ℕ}

section Cochains

variable {G : Type*} [Group G]

/-- The coboundary operator `d₀ : C⁰(K; G) → C¹(K; G)` defined by `(d₀ f)(u, v) = f(u) f(v)⁻¹`
on edges of `K` (Definition in Section 2.1, `main.tex:546-549`). -/
noncomputable def d0 (K : PureComplex V d) (f : V → G) : TauCeti.Cochain K.toTwoComplex G :=
  TauCeti.Cochain.ofFn K.toTwoComplex (fun u v => f u * (f v)⁻¹) fun _ _ _ => by group

open TauCeti (Cochain) in
@[simp]
theorem d0_apply_of_adj (K : PureComplex V d) (f : V → G) {u v : V}
    (huv : K.toTwoComplex.Adj u v) : d0 K f u v = f u * (f v)⁻¹ :=
  Cochain.ofFn_apply_of_adj (X := K.toTwoComplex) _ huv

/-- A `0`-cochain `f : V → G` is a `0`-coboundary (`B⁰(K; G)`) if it is constant on the vertices
of `K` (`f = d_{-1} c`). -/
def IsZeroCoboundary (K : PureComplex V d) (f : V → G) : Prop :=
  ∃ g : G, ∀ v : V, ({v} : Finset V) ∈ K.toComplex → f v = g

/-- A `0`-cochain `f : V → G` is a `0`-cocycle (`Z⁰(K; G)`) if `d₀ f = 1`. -/
def IsZeroCocycle (K : PureComplex V d) (f : V → G) : Prop :=
  d0 K f = 1

/-- A `1`-cochain `α` is a `1`-coboundary (`B¹(K; G)`) iff `α = d₀ f` for some `0`-cochain `f`.
Bridges directly to `TauCeti.Cochain.IsCoboundary`. -/
abbrev IsOneCoboundary (K : PureComplex V d) (α : TauCeti.Cochain K.toTwoComplex G) : Prop :=
  α.IsCoboundary

theorem isOneCoboundary_iff_exists_d0 (K : PureComplex V d)
    (α : TauCeti.Cochain K.toTwoComplex G) :
    IsOneCoboundary K α ↔ ∃ f : V → G, α = d0 K f := by
  rw [IsOneCoboundary, TauCeti.Cochain.isCoboundary_def]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    ext u v huv
    rw [d0_apply_of_adj K f huv]
    exact hf u v huv
  · rintro ⟨f, rfl⟩
    exact ⟨f, fun u v huv => d0_apply_of_adj K f huv⟩

/-- A `1`-cochain `α` is a `1`-cocycle (`Z¹(K; G)`) iff `d₁ α = 1` on every triangle of `K`. -/
def IsOneCocycle (K : PureComplex V d) (α : TauCeti.Cochain K.toTwoComplex G) : Prop :=
  ∀ t ∈ K.facesOfDim 2, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t, α.holonomy u v w = 1

/-- Unfolding lemma for `IsOneCocycle`. -/
theorem isOneCocycle_iff (K : PureComplex V d) (α : TauCeti.Cochain K.toTwoComplex G) :
    IsOneCocycle K α ↔
      ∀ t ∈ K.facesOfDim 2, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t, α.holonomy u v w = 1 :=
  by rfl

/-- Fact (Section 2.1, `main.tex:575-577`): `B⁰(K; G) ⊆ Z⁰(K; G)`. -/
theorem isZeroCocycle_of_isZeroCoboundary (K : PureComplex V d) {f : V → G}
    (hf : IsZeroCoboundary K f) : IsZeroCocycle K f := by
  obtain ⟨g, hg⟩ := hf
  ext u v huv
  obtain ⟨e, he, hu, hv⟩ := huv.exists_mem_edges
  rw [K.toTwoComplex_edges] at he
  have heK := ((K.mem_facesOfDim 1).mp he).1
  rw [d0_apply_of_adj K f huv, TauCeti.Cochain.one_apply,
    hg u (PreAbstractSimplicialComplex.singleton_mem_of_mem heK hu),
    hg v (PreAbstractSimplicialComplex.singleton_mem_of_mem heK hv), mul_inv_cancel]

/-- Fact (Section 2.1, `main.tex:575-577`): `B¹(K; G) ⊆ Z¹(K; G)`. -/
theorem isOneCocycle_of_isOneCoboundary (K : PureComplex V d)
    {α : TauCeti.Cochain K.toTwoComplex G} (hα : IsOneCoboundary K α) :
    IsOneCocycle K α := by
  intro t ht u hu v hv w hw
  by_cases huv : u = v
  · subst huv; exact α.holonomy_self_left u w
  by_cases hvw : v = w
  · subst hvw; exact α.holonomy_self_right u v
  by_cases hwu : w = u
  · subst hwu; exact α.holonomy_self_left_right w v
  rw [← K.toTwoComplex_triangles] at ht
  exact hα.holonomy_eq_one
    (K.toTwoComplex.adj_of_mem_triangles ht hu hv huv)
    (K.toTwoComplex.adj_of_mem_triangles ht hv hw hvw)
    (K.toTwoComplex.adj_of_mem_triangles ht hw hu hwu)

open TauCeti (Cochain) in
/-- The trivial `1`-cochain `1` is a `1`-cocycle. -/
theorem isOneCocycle_one (K : PureComplex V d) :
    IsOneCocycle K (1 : TauCeti.Cochain K.toTwoComplex G) :=
  isOneCocycle_of_isOneCoboundary K Cochain.isCoboundary_one

/-- Pointwise norm `‖f‖_K` of a `0`-cochain `f : V → G` (Definition in Section 2.1). -/
noncomputable def cochain0Norm (K : PureComplex V d) (f : V → G) : ℝ := by
  classical
  exact K.faceNorm ((K.facesOfDim 0).filter (fun s => ∃ v ∈ s, f v ≠ 1))

omit [Group G] in
/-- Pointwise distance `dist_K(f₁, f₂)` between two `0`-cochains. -/
noncomputable def cochain0Dist (K : PureComplex V d) (f₁ f₂ : V → G) : ℝ := by
  classical
  exact K.faceNorm ((K.facesOfDim 0).filter (fun s => ∃ v ∈ s, f₁ v ≠ f₂ v))

/-- Pointwise norm `‖α‖_K` of a `1`-cochain `α` (Definition in Section 2.1). -/
noncomputable def cochain1Norm (K : PureComplex V d)
    (α : TauCeti.Cochain K.toTwoComplex G) : ℝ := by
  classical
  exact K.faceNorm ((K.facesOfDim 1).filter (fun e => ∃ u ∈ e, ∃ v ∈ e, α u v ≠ 1))

/-- Pointwise distance `dist_K(α, β)` between two `1`-cochains (Definition in Section 2.1). -/
noncomputable def cochain1Dist (K : PureComplex V d)
    (α β : TauCeti.Cochain K.toTwoComplex G) : ℝ := by
  classical
  exact K.faceNorm ((K.facesOfDim 1).filter (fun e => ∃ u ∈ e, ∃ v ∈ e, α u v ≠ β u v))

/-- Weighted norm `‖d₁ α‖_K` of the `2`-cochain `d₁ α` (triangle holonomy defect). -/
noncomputable def cochain2NormD1 (K : PureComplex V d)
    (α : TauCeti.Cochain K.toTwoComplex G) : ℝ := by
  classical
  exact K.faceNorm ((K.facesOfDim 2).filter
    (fun t => ∃ u ∈ t, ∃ v ∈ t, ∃ w ∈ t, α.holonomy u v w ≠ 1))

omit [Group G] in
/-- Express `cochain0Dist` with any `DecidablePred` instance. -/
theorem cochain0Dist_eq (K : PureComplex V d) (f₁ f₂ : V → G)
    [DecidablePred (fun s : Finset V => ∃ v ∈ s, f₁ v ≠ f₂ v)] :
    cochain0Dist K f₁ f₂ =
      K.faceNorm ((K.facesOfDim 0).filter (fun s => ∃ v ∈ s, f₁ v ≠ f₂ v)) := by
  unfold cochain0Dist
  refine congrArg K.faceNorm ?_
  ext s
  simp

/-- Express `cochain1Norm` with any `DecidablePred` instance. -/
theorem cochain1Norm_eq (K : PureComplex V d) (α : TauCeti.Cochain K.toTwoComplex G)
    [DecidablePred (fun e : Finset V => ∃ u ∈ e, ∃ v ∈ e, α u v ≠ 1)] :
    cochain1Norm K α =
      K.faceNorm ((K.facesOfDim 1).filter (fun e => ∃ u ∈ e, ∃ v ∈ e, α u v ≠ 1)) := by
  unfold cochain1Norm
  refine congrArg K.faceNorm ?_
  ext e
  simp

/-- Express `cochain1Dist` with any `DecidablePred` instance. -/
theorem cochain1Dist_eq (K : PureComplex V d) (α β : TauCeti.Cochain K.toTwoComplex G)
    [DecidablePred (fun e : Finset V => ∃ u ∈ e, ∃ v ∈ e, α u v ≠ β u v)] :
    cochain1Dist K α β =
      K.faceNorm ((K.facesOfDim 1).filter (fun e => ∃ u ∈ e, ∃ v ∈ e, α u v ≠ β u v)) := by
  unfold cochain1Dist
  refine congrArg K.faceNorm ?_
  ext e
  simp

/-- Express `cochain2NormD1` with any `DecidablePred` instance. -/
theorem cochain2NormD1_eq (K : PureComplex V d) (α : TauCeti.Cochain K.toTwoComplex G)
    [DecidablePred (fun t : Finset V => ∃ u ∈ t, ∃ v ∈ t, ∃ w ∈ t, α.holonomy u v w ≠ 1)] :
    cochain2NormD1 K α =
      K.faceNorm ((K.facesOfDim 2).filter
        (fun t => ∃ u ∈ t, ∃ v ∈ t, ∃ w ∈ t, α.holonomy u v w ≠ 1)) := by
  unfold cochain2NormD1
  refine congrArg K.faceNorm ?_
  ext t
  simp

/-- For a pair `{u, v}`, `∃ x ∈ {u, v}, ∃ y ∈ {u, v}, α x y ≠ β x y` is equivalent to
`α u v ≠ β u v`. -/
theorem exists_mem_pair_cochain_ne_iff [DecidableEq V] {K : PureComplex V d}
    {α β : TauCeti.Cochain K.toTwoComplex G} {u v : V} :
    (∃ x ∈ ({u, v} : Finset V), ∃ y ∈ ({u, v} : Finset V), α x y ≠ β x y) ↔ α u v ≠ β u v := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd (by simp) hxy
    · exact hxy
    · intro heq
      apply hxy
      rw [α.apply_swap, β.apply_swap, heq]
    · exact absurd (by simp) hxy
  · intro h
    exact ⟨u, by simp, v, by simp, h⟩

/-- For a triangle `{u, v, w}`, non-triviality of holonomy is independent of vertex ordering. -/
theorem exists_mem_triple_holonomy_ne_one_iff [DecidableEq V] {K : PureComplex V d}
    {α : TauCeti.Cochain K.toTwoComplex G} {u v w : V} :
    (∃ a ∈ ({u, v, w} : Finset V), ∃ b ∈ ({u, v, w} : Finset V),
      ∃ c ∈ ({u, v, w} : Finset V), α.holonomy a b c ≠ 1) ↔ α.holonomy u v w ≠ 1 := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hne⟩ h1
    simp only [mem_insert, mem_singleton] at ha hb hc
    have hrot1 : α.holonomy v w u = 1 := (α.holonomy_rotate_eq_one_iff u v w).mpr h1
    have hrot2 : α.holonomy w u v = 1 := (α.holonomy_rotate_eq_one_iff v w u).mpr hrot1
    have hsw1 : α.holonomy v u w = 1 := (α.holonomy_swap_eq_one_iff u v w).mpr h1
    have hsw2 : α.holonomy w v u = 1 := (α.holonomy_swap_eq_one_iff v w u).mpr hrot1
    have hsw3 : α.holonomy u w v = 1 := (α.holonomy_swap_eq_one_iff w u v).mpr hrot2
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc <;>
      rw [ha, hb, hc] at hne
    all_goals first
      | exact hne (α.holonomy_self_left _ _)
      | exact hne (α.holonomy_self_right _ _)
      | exact hne (α.holonomy_self_left_right _ _)
      | exact hne h1
      | exact hne hrot1
      | exact hne hrot2
      | exact hne hsw1
      | exact hne hsw2
      | exact hne hsw3
  · intro h
    exact ⟨u, by simp, v, by simp, w, by simp, h⟩

theorem cochain0Norm_nonneg (K : PureComplex V d) (f : V → G) : 0 ≤ cochain0Norm K f :=
  K.faceNorm_nonneg _

omit [Group G] in
theorem cochain0Dist_nonneg (K : PureComplex V d) (f₁ f₂ : V → G) : 0 ≤ cochain0Dist K f₁ f₂ :=
  K.faceNorm_nonneg _

theorem cochain1Norm_nonneg (K : PureComplex V d) (α : TauCeti.Cochain K.toTwoComplex G) :
    0 ≤ cochain1Norm K α :=
  K.faceNorm_nonneg _

theorem cochain1Dist_nonneg (K : PureComplex V d) (α β : TauCeti.Cochain K.toTwoComplex G) :
    0 ≤ cochain1Dist K α β :=
  K.faceNorm_nonneg _

theorem cochain2NormD1_nonneg (K : PureComplex V d) (α : TauCeti.Cochain K.toTwoComplex G) :
    0 ≤ cochain2NormD1 K α :=
  K.faceNorm_nonneg _

@[simp]
theorem cochain1Dist_self (K : PureComplex V d) (α : TauCeti.Cochain K.toTwoComplex G) :
    cochain1Dist K α α = 0 := by
  classical
  simp [cochain1Dist, K.faceNorm_empty]

theorem cochain1Dist_comm (K : PureComplex V d) (α β : TauCeti.Cochain K.toTwoComplex G) :
    cochain1Dist K α β = cochain1Dist K β α := by
  classical
  unfold cochain1Dist
  refine congrArg K.faceNorm ?_
  ext e
  simp only [mem_filter, ne_comm]

/-- Triangle inequality for `1`-cochain distance. -/
theorem cochain1Dist_triangle (K : PureComplex V d) (α β γ : TauCeti.Cochain K.toTwoComplex G) :
    cochain1Dist K α γ ≤ cochain1Dist K α β + cochain1Dist K β γ := by
  classical
  have hsub :
      (K.facesOfDim 1).filter (fun e => ∃ u ∈ e, ∃ v ∈ e, α u v ≠ γ u v) ⊆
        (K.facesOfDim 1).filter (fun e => ∃ u ∈ e, ∃ v ∈ e, α u v ≠ β u v) ∪
          (K.facesOfDim 1).filter (fun e => ∃ u ∈ e, ∃ v ∈ e, β u v ≠ γ u v) := by
    intro e he
    obtain ⟨he1, u, hu, v, hv, huv⟩ := mem_filter.mp he
    by_cases hab : α u v = β u v
    · exact mem_union_right _ (mem_filter.mpr ⟨he1, u, hu, v, hv, by rwa [← hab]⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨he1, u, hu, v, hv, hab⟩)
  exact (K.faceNorm_mono hsub).trans (K.faceNorm_union_le _ _)

/-- Distance between two `1`-cochains vanishes iff they are equal. -/
theorem cochain1Dist_eq_zero_iff (K : PureComplex V d)
    {α β : TauCeti.Cochain K.toTwoComplex G} :
    cochain1Dist K α β = 0 ↔ α = β := by
  classical
  constructor
  · intro h
    unfold cochain1Dist at h
    rw [faceNorm_eq_sum] at h
    rw [Finset.sum_eq_zero_iff_of_nonneg fun e _ => K.weight_nonneg e] at h
    ext u v huv
    obtain ⟨e, he, hu, hv⟩ := huv.exists_mem_edges
    rw [K.toTwoComplex_edges] at he
    by_contra hne
    have hmem : e ∈ (K.facesOfDim 1).filter (fun e => ∃ x ∈ e, ∃ y ∈ e, α x y ≠ β x y) :=
      mem_filter.mpr ⟨he, u, hu, v, hv, hne⟩
    exact (K.weight_pos_of_mem ((K.mem_facesOfDim 1).mp he).1).ne' (h e hmem)
  · rintro rfl
    exact cochain1Dist_self K α

/-- `‖d₁ α‖_K = 0` iff `α` is a `1`-cocycle. -/
theorem cochain2NormD1_eq_zero_iff (K : PureComplex V d)
    {α : TauCeti.Cochain K.toTwoComplex G} :
    cochain2NormD1 K α = 0 ↔ IsOneCocycle K α := by
  classical
  constructor
  · intro h t ht u hu v hv w hw
    unfold cochain2NormD1 at h
    rw [faceNorm_eq_sum] at h
    rw [Finset.sum_eq_zero_iff_of_nonneg fun e _ => K.weight_nonneg e] at h
    by_contra hne
    have hmem : t ∈ (K.facesOfDim 2).filter
        (fun t => ∃ u ∈ t, ∃ v ∈ t, ∃ w ∈ t, α.holonomy u v w ≠ 1) :=
      mem_filter.mpr ⟨ht, u, hu, v, hv, w, hw, hne⟩
    exact (K.weight_pos_of_mem ((K.mem_facesOfDim 2).mp ht).1).ne' (h t hmem)
  · intro h
    unfold cochain2NormD1
    rw [faceNorm_eq_sum]
    refine Finset.sum_eq_zero fun t ht => ?_
    obtain ⟨ht2, u, hu, v, hv, w, hw, hne⟩ := mem_filter.mp ht
    exact absurd (h t ht2 u hu v hv w hw) hne

/-- `‖d₀ f‖_K = 0` iff `f` is a `0`-cocycle. -/
theorem cochain1Norm_d0_eq_zero_iff (K : PureComplex V d) {f : V → G} :
    cochain1Norm K (d0 K f) = 0 ↔ IsZeroCocycle K f := by
  have h1 : cochain1Norm K (d0 K f) = cochain1Dist K (d0 K f) 1 := by
    classical
    simp [cochain1Norm, cochain1Dist]
  rw [h1, cochain1Dist_eq_zero_iff, IsZeroCocycle]

/-- Distance from a `0`-cochain `f` to the `0`-coboundaries `B⁰(K; G)`. -/
noncomputable def cochain0DistToCoboundary (K : PureComplex V d) (f : V → G) : ℝ :=
  sInf {r : ℝ | ∃ c : G, r = cochain0Dist K f (fun _ => c)}

/-- Distance from a `1`-cochain `α` to the `1`-cocycles `Z¹(K; G)`. -/
noncomputable def cochain1DistToCocycle (K : PureComplex V d)
    (α : TauCeti.Cochain K.toTwoComplex G) : ℝ :=
  sInf {r : ℝ | ∃ z : TauCeti.Cochain K.toTwoComplex G,
    IsOneCocycle K z ∧ r = cochain1Dist K α z}

/-- Distance from a `1`-cochain `α` to the `1`-coboundaries `B¹(K; G)`. -/
noncomputable def cochain1DistToCoboundary (K : PureComplex V d)
    (α : TauCeti.Cochain K.toTwoComplex G) : ℝ :=
  sInf {r : ℝ | ∃ φ : TauCeti.Cochain K.toTwoComplex G,
    IsOneCoboundary K φ ∧ r = cochain1Dist K α φ}

omit [Group G] in
theorem bddBelow_cochain0DistToCoboundary (K : PureComplex V d) (f : V → G) :
    BddBelow {r : ℝ | ∃ c : G, r = cochain0Dist K f (fun _ => c)} :=
  ⟨0, by rintro _ ⟨c, rfl⟩; exact cochain0Dist_nonneg K f _⟩

theorem bddBelow_cochain1DistToCocycle (K : PureComplex V d)
    (α : TauCeti.Cochain K.toTwoComplex G) :
    BddBelow {r : ℝ | ∃ z : TauCeti.Cochain K.toTwoComplex G,
      IsOneCocycle K z ∧ r = cochain1Dist K α z} :=
  ⟨0, by rintro _ ⟨z, _, rfl⟩; exact cochain1Dist_nonneg K α z⟩

theorem bddBelow_cochain1DistToCoboundary (K : PureComplex V d)
    (α : TauCeti.Cochain K.toTwoComplex G) :
    BddBelow {r : ℝ | ∃ φ : TauCeti.Cochain K.toTwoComplex G,
      IsOneCoboundary K φ ∧ r = cochain1Dist K α φ} :=
  ⟨0, by rintro _ ⟨φ, _, rfl⟩; exact cochain1Dist_nonneg K α φ⟩

omit [Group G] in
theorem cochain0DistToCoboundary_nonneg (K : PureComplex V d) (f : V → G) :
    0 ≤ cochain0DistToCoboundary K f :=
  Real.sInf_nonneg fun _ ⟨_, hr⟩ => hr ▸ cochain0Dist_nonneg K f _

theorem cochain1DistToCocycle_nonneg (K : PureComplex V d)
    (α : TauCeti.Cochain K.toTwoComplex G) :
    0 ≤ cochain1DistToCocycle K α :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ => hr ▸ cochain1Dist_nonneg K α _

theorem cochain1DistToCoboundary_nonneg (K : PureComplex V d)
    (α : TauCeti.Cochain K.toTwoComplex G) :
    0 ≤ cochain1DistToCoboundary K α :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ => hr ▸ cochain1Dist_nonneg K α _

omit [Group G] in
theorem cochain0DistToCoboundary_le (K : PureComplex V d) (f : V → G) (c : G) :
    cochain0DistToCoboundary K f ≤ cochain0Dist K f (fun _ => c) :=
  csInf_le (bddBelow_cochain0DistToCoboundary K f) ⟨c, rfl⟩

theorem cochain1DistToCocycle_le (K : PureComplex V d)
    (α z : TauCeti.Cochain K.toTwoComplex G) (hz : IsOneCocycle K z) :
    cochain1DistToCocycle K α ≤ cochain1Dist K α z :=
  csInf_le (bddBelow_cochain1DistToCocycle K α) ⟨z, hz, rfl⟩

theorem cochain1DistToCoboundary_le (K : PureComplex V d)
    (α φ : TauCeti.Cochain K.toTwoComplex G) (hφ : IsOneCoboundary K φ) :
    cochain1DistToCoboundary K α ≤ cochain1Dist K α φ :=
  csInf_le (bddBelow_cochain1DistToCoboundary K α) ⟨φ, hφ, rfl⟩

open TauCeti (Cochain) in
/-- Since `B¹ ⊆ Z¹`, the distance to `Z¹` is at most the distance to `B¹`. -/
theorem cochain1DistToCocycle_le_distToCoboundary (K : PureComplex V d)
    (α : TauCeti.Cochain K.toTwoComplex G) :
    cochain1DistToCocycle K α ≤ cochain1DistToCoboundary K α := by
  refine le_csInf ⟨cochain1Dist K α 1, 1, Cochain.isCoboundary_one, rfl⟩ ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact cochain1DistToCocycle_le K α φ (isOneCocycle_of_isOneCoboundary K hφ)

/-- For finite `G`, the infimum defining `cochain1DistToCocycle` is attained. -/
theorem exists_cochain1Dist_eq_distToCocycle [Finite G] (K : PureComplex V d)
    (α : TauCeti.Cochain K.toTwoComplex G) :
    ∃ z : TauCeti.Cochain K.toTwoComplex G,
      IsOneCocycle K z ∧ cochain1Dist K α z = cochain1DistToCocycle K α := by
  let S := {r : ℝ | ∃ z : TauCeti.Cochain K.toTwoComplex G,
    IsOneCocycle K z ∧ r = cochain1Dist K α z}
  have hne : S.Nonempty := ⟨cochain1Dist K α 1, 1, isOneCocycle_one K, rfl⟩
  have hfin : S.Finite :=
    (Set.finite_range (fun z : TauCeti.Cochain K.toTwoComplex G => cochain1Dist K α z)).subset
      fun _ ⟨z, _, hr⟩ => ⟨z, hr.symm⟩
  obtain ⟨z, hz, hmem⟩ := hne.csInf_mem hfin
  exact ⟨z, hz, hmem.symm⟩

/-- For finite `G`, the infimum defining `cochain1DistToCoboundary` is attained. -/
theorem exists_cochain1Dist_eq_distToCoboundary [Finite G] (K : PureComplex V d)
    (α : TauCeti.Cochain K.toTwoComplex G) :
    ∃ φ : TauCeti.Cochain K.toTwoComplex G,
      IsOneCoboundary K φ ∧ cochain1Dist K α φ = cochain1DistToCoboundary K α := by
  let S := {r : ℝ | ∃ φ : TauCeti.Cochain K.toTwoComplex G,
    IsOneCoboundary K φ ∧ r = cochain1Dist K α φ}
  have hne : S.Nonempty := ⟨cochain1Dist K α 1, 1, TauCeti.Cochain.isCoboundary_one, rfl⟩
  have hfin : S.Finite :=
    (Set.finite_range (fun φ : TauCeti.Cochain K.toTwoComplex G => cochain1Dist K α φ)).subset
      fun _ ⟨φ, _, hr⟩ => ⟨φ, hr.symm⟩
  obtain ⟨φ, hφ, hmem⟩ := hne.csInf_mem hfin
  exact ⟨φ, hφ, hmem.symm⟩

/-- For finite `G`, the infimum defining `cochain0DistToCoboundary` is attained. -/
theorem exists_cochain0Dist_eq_distToCoboundary [Finite G] (K : PureComplex V d) (f : V → G) :
    ∃ c : G, cochain0Dist K f (fun _ => c) = cochain0DistToCoboundary K f := by
  let S := {r : ℝ | ∃ c : G, r = cochain0Dist K f (fun _ => c)}
  have hne : S.Nonempty := ⟨cochain0Dist K f (fun _ => 1), 1, rfl⟩
  have hfin : S.Finite :=
    (Set.finite_range (fun c : G => cochain0Dist K f (fun _ => c))).subset
      fun _ ⟨c, hr⟩ => ⟨c, hr.symm⟩
  obtain ⟨c, hmem⟩ := hne.csInf_mem hfin
  exact ⟨c, hmem.symm⟩

/-- For finite `G`, `cochain1DistToCoboundary K α = 0` iff `α` is a coboundary. -/
theorem cochain1DistToCoboundary_eq_zero_iff [Finite G] (K : PureComplex V d)
    {α : TauCeti.Cochain K.toTwoComplex G} :
    cochain1DistToCoboundary K α = 0 ↔ IsOneCoboundary K α := by
  constructor
  · intro h
    obtain ⟨φ, hφ, hdist⟩ := exists_cochain1Dist_eq_distToCoboundary K α
    rw [h] at hdist
    rwa [(cochain1Dist_eq_zero_iff K).mp hdist]
  · intro hα
    exact le_antisymm
      ((cochain1DistToCoboundary_le K α α hα).trans_eq (cochain1Dist_self K α))
      (cochain1DistToCoboundary_nonneg K α)

/-- For finite `G`, `cochain0DistToCoboundary K f = 0` iff `f` is a `0`-coboundary. -/
theorem cochain0DistToCoboundary_eq_zero_iff [Finite G] (K : PureComplex V d) {f : V → G} :
    cochain0DistToCoboundary K f = 0 ↔ IsZeroCoboundary K f := by
  classical
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_cochain0Dist_eq_distToCoboundary K f
    rw [h] at hc
    refine ⟨c, fun v hv => ?_⟩
    unfold cochain0Dist at hc
    rw [faceNorm_eq_sum] at hc
    rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ => K.weight_nonneg s] at hc
    by_contra hne
    have hmem : ({v} : Finset V) ∈ (K.facesOfDim 0).filter (fun s => ∃ u ∈ s, f u ≠ c) :=
      mem_filter.mpr ⟨(K.mem_facesOfDim 0).mpr ⟨hv, card_singleton v⟩, v, mem_singleton_self v, hne⟩
    exact (K.weight_pos_of_mem hv).ne' (hc {v} hmem)
  · rintro ⟨c, hc⟩
    refine le_antisymm ?_ (cochain0DistToCoboundary_nonneg K f)
    refine (cochain0DistToCoboundary_le K f c).trans_eq ?_
    unfold cochain0Dist
    rw [faceNorm_eq_sum]
    refine Finset.sum_eq_zero fun s hs => ?_
    obtain ⟨hs0, v, hv, hne⟩ := mem_filter.mp hs
    have hsK := ((K.mem_facesOfDim 0).mp hs0).1
    exact absurd (hc v (PreAbstractSimplicialComplex.singleton_mem_of_mem hsK hv)) hne

end Cochains

/-- The `0`-dimensional coboundary Cheeger constant `h₀(K; G)` (Definition in Section 2.3). -/
noncomputable def cheeger0 (K : PureComplex V d) (G : Type*) [Group G] : ℝ :=
  sInf {r : ℝ | ∃ f : V → G, ¬ IsZeroCoboundary K f ∧
    r = cochain1Norm K (d0 K f) / cochain0DistToCoboundary K f}

/-- The `1`-dimensional coboundary Cheeger constant `h₁(K; G)` (Definition in Section 2.3). -/
noncomputable def cheeger1 (K : PureComplex V d) (G : Type*) [Group G] : ℝ :=
  sInf {r : ℝ | ∃ α : TauCeti.Cochain K.toTwoComplex G, ¬ IsOneCoboundary K α ∧
    r = cochain2NormD1 K α / cochain1DistToCoboundary K α}

/-- `K` `γ`-expands in dimension `0` with `G`-coefficients:
`γ * dist(f, B⁰(K; G)) ≤ ‖d₀ f‖_K` for every `0`-cochain `f`. -/
def ExpandsDim0 (K : PureComplex V d) (G : Type*) [Group G] (γ : ℝ) : Prop :=
  ∀ f : V → G, γ * cochain0DistToCoboundary K f ≤ cochain1Norm K (d0 K f)

/-- Unfolding lemma for `ExpandsDim0`. -/
theorem expandsDim0_iff (K : PureComplex V d) (G : Type*) [Group G] (γ : ℝ) :
    ExpandsDim0 K G γ ↔
      ∀ f : V → G, γ * cochain0DistToCoboundary K f ≤ cochain1Norm K (d0 K f) :=
  by rfl

/-- `K` `γ`-expands in dimension `1` with `G`-coefficients:
`γ * dist(α, B¹(K; G)) ≤ ‖d₁ α‖_K` for every `1`-cochain `α`. -/
def ExpandsDim1 (K : PureComplex V d) (G : Type*) [Group G] (γ : ℝ) : Prop :=
  ∀ α : TauCeti.Cochain K.toTwoComplex G,
    γ * cochain1DistToCoboundary K α ≤ cochain2NormD1 K α

/-- Unfolding lemma for `ExpandsDim1`. -/
theorem expandsDim1_iff (K : PureComplex V d) (G : Type*) [Group G] (γ : ℝ) :
    ExpandsDim1 K G γ ↔
      ∀ α : TauCeti.Cochain K.toTwoComplex G,
        γ * cochain1DistToCoboundary K α ≤ cochain2NormD1 K α :=
  by rfl

/-- Equivalence between `ExpandsDim1` and `γ ≤ cheeger1 K G` when `G` is finite and a
non-coboundary exists. -/
theorem expandsDim1_iff_le_cheeger1 {G : Type*} [Group G] [Finite G] (K : PureComplex V d) {γ : ℝ}
    (hne : ∃ α : TauCeti.Cochain K.toTwoComplex G, ¬ IsOneCoboundary K α) :
    ExpandsDim1 K G γ ↔ γ ≤ cheeger1 K G := by
  obtain ⟨α₀, hα₀⟩ := hne
  have hS_ne : {r : ℝ | ∃ α : TauCeti.Cochain K.toTwoComplex G, ¬ IsOneCoboundary K α ∧
      r = cochain2NormD1 K α / cochain1DistToCoboundary K α}.Nonempty :=
    ⟨_, α₀, hα₀, rfl⟩
  have hS_bdd : BddBelow {r : ℝ | ∃ α : TauCeti.Cochain K.toTwoComplex G, ¬ IsOneCoboundary K α ∧
      r = cochain2NormD1 K α / cochain1DistToCoboundary K α} :=
    ⟨0, by
      rintro _ ⟨α, _, rfl⟩
      exact div_nonneg (cochain2NormD1_nonneg K α) (cochain1DistToCoboundary_nonneg K α)⟩
  rw [cheeger1, le_csInf_iff hS_bdd hS_ne]
  constructor
  · rintro h _ ⟨α, hα, rfl⟩
    have hpos : 0 < cochain1DistToCoboundary K α :=
      lt_of_le_of_ne (cochain1DistToCoboundary_nonneg K α)
        (Ne.symm (mt (cochain1DistToCoboundary_eq_zero_iff K).mp hα))
    exact (le_div_iff₀ hpos).mpr (h α)
  · intro h α
    by_cases hα : IsOneCoboundary K α
    · rw [(cochain1DistToCoboundary_eq_zero_iff K).mpr hα, mul_zero]
      exact cochain2NormD1_nonneg K α
    · have hpos : 0 < cochain1DistToCoboundary K α :=
        lt_of_le_of_ne (cochain1DistToCoboundary_nonneg K α)
          (Ne.symm (mt (cochain1DistToCoboundary_eq_zero_iff K).mp hα))
      exact (le_div_iff₀ hpos).mp (h _ ⟨α, hα, rfl⟩)

/-- A `d`-dimensional pure simplicial complex `K` is a `γ`-coboundary expander with coefficients
in `G` (Definition in Section 2.3, `main.tex:784-787`) if `0 < γ` and every link `K_σ` with
`dim(σ) < d - 2` (including `σ = ∅`, i.e., `σ.card + 2 ≤ d`) `γ`-expands in dimensions `0` and `1`.
-/
def IsCoboundaryExpander [DecidableEq V] (K : PureComplex V d) (G : Type*) [Group G]
    (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ (σ : Finset V) (hσ : σ = ∅ ∨ σ ∈ K.toComplex) (hcard : σ.card + 2 ≤ d),
    ExpandsDim0 (K.link σ hσ (by omega)) G γ ∧ ExpandsDim1 (K.link σ hσ (by omega)) G γ

/-- Unfolding lemma for `IsCoboundaryExpander`. -/
theorem isCoboundaryExpander_iff [DecidableEq V] (K : PureComplex V d) (G : Type*) [Group G]
    (γ : ℝ) :
    IsCoboundaryExpander K G γ ↔
      0 < γ ∧ ∀ (σ : Finset V) (hσ : σ = ∅ ∨ σ ∈ K.toComplex) (hcard : σ.card + 2 ≤ d),
        ExpandsDim0 (K.link σ hσ (by omega)) G γ ∧ ExpandsDim1 (K.link σ hσ (by omega)) G γ :=
  by rfl

section Cochains

variable {G : Type*} [Group G]

/-- If `K` expands in dimension `1` with `γ > 0` and `G` is finite, every `1`-cocycle is a
`1`-coboundary. -/
theorem isOneCoboundary_of_isOneCocycle_of_expandsDim1 [Finite G] {K : PureComplex V d} {γ : ℝ}
    (hγ : 0 < γ) (hexp : ExpandsDim1 K G γ) {α : TauCeti.Cochain K.toTwoComplex G}
    (hα : IsOneCocycle K α) : IsOneCoboundary K α := by
  have h0 : cochain2NormD1 K α = 0 := (cochain2NormD1_eq_zero_iff K).mpr hα
  have hle := hexp α
  rw [h0] at hle
  have hdist0 : cochain1DistToCoboundary K α = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hγ) (cochain1DistToCoboundary_nonneg K α)
  exact (cochain1DistToCoboundary_eq_zero_iff K).mp hdist0

/-- A path in the 1-skeleton of `K` between two vertices `u` and `v`. -/
def ReachableInOneSkeleton (K : PureComplex V d) (u v : V) : Prop :=
  Relation.ReflTransGen K.toTwoComplex.Adj u v

/-- Unfolding lemma for `ReachableInOneSkeleton`. -/
theorem reachableInOneSkeleton_iff (K : PureComplex V d) (u v : V) :
    ReachableInOneSkeleton K u v ↔ Relation.ReflTransGen K.toTwoComplex.Adj u v :=
  by rfl

/-- Connectedness of the 1-skeleton `(K(0), K(1))` of `K`. -/
def IsConnectedOneSkeleton (K : PureComplex V d) : Prop :=
  ∀ u v : V, ({u} : Finset V) ∈ K.toComplex → ({v} : Finset V) ∈ K.toComplex →
    ReachableInOneSkeleton K u v

/-- Unfolding lemma for `IsConnectedOneSkeleton`. -/
theorem isConnectedOneSkeleton_iff (K : PureComplex V d) :
    IsConnectedOneSkeleton K ↔
      ∀ u v : V, ({u} : Finset V) ∈ K.toComplex → ({v} : Finset V) ∈ K.toComplex →
        ReachableInOneSkeleton K u v :=
  by rfl

/-- If `K` expands in dimension `0` with `γ > 0` over a finite nontrivial group `G`, then the
1-skeleton of `K` is connected (used in Appendix A, Footnote `main.tex:2241`). -/
theorem isConnectedOneSkeleton_of_expandsDim0 [Finite G] [Nontrivial G] {K : PureComplex V d}
    {γ : ℝ} (hγ : 0 < γ) (hexp : ExpandsDim0 K G γ) : IsConnectedOneSkeleton K := by
  classical
  intro u v hu hv
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let f : V → G := fun x => if ReachableInOneSkeleton K u x then g else 1
  have hd0 : d0 K f = 1 := by
    ext x y hxy
    rw [d0_apply_of_adj K f hxy, TauCeti.Cochain.one_apply]
    have hiff : ReachableInOneSkeleton K u x ↔ ReachableInOneSkeleton K u y :=
      ⟨fun h => h.tail hxy, fun h => h.tail hxy.symm⟩
    by_cases hx : ReachableInOneSkeleton K u x
    · have hy : ReachableInOneSkeleton K u y := hiff.mp hx
      simp [f, hx, hy]
    · have hy : ¬ ReachableInOneSkeleton K u y := mt hiff.mpr hx
      simp [f, hx, hy]
  have hnorm : cochain1Norm K (d0 K f) = 0 := (cochain1Norm_d0_eq_zero_iff K).mpr hd0
  have hle := hexp f
  rw [hnorm] at hle
  have hdist0 : cochain0DistToCoboundary K f = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hγ) (cochain0DistToCoboundary_nonneg K f)
  obtain ⟨c, hc⟩ := (cochain0DistToCoboundary_eq_zero_iff K).mp hdist0
  have hfu : f u = c := hc u hu
  have hfv : f v = c := hc v hv
  have hfu' : f u = g := by
    have hrefl : ReachableInOneSkeleton K u u := Relation.ReflTransGen.refl
    simp [f, hrefl]
  have hfv' : f v = g := hfv.trans (hfu.symm.trans hfu')
  by_contra hnot
  have : f v = 1 := by simp [f, hnot]
  exact hg (hfv'.symm.trans this)

/-! ### Isomorphism Invariance of Coboundary Expansion -/

private theorem exists_vertex_image_of_simplicialIso
    {K : PureComplex V d} {L : PureComplex W d}
    (e : SimplicialIso K.toComplex L.toComplex)
    (v : {v : V // ({v} : Finset V) ∈ K.toComplex}) :
    ∃ w : {w : W // ({w} : Finset W) ∈ L.toComplex}, (e ⟨{v.1}, v.2⟩).1 = {w.1} := by
  have hcard : (e ⟨{v.1}, v.2⟩).1.card = 1 := by
    have := simplicialIso_card_eq e ⟨{v.1}, v.2⟩
    simpa using this
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  exact ⟨⟨w, hw ▸ (e ⟨{v.1}, v.2⟩).2⟩, hw⟩

/-- Extract the induced vertex bijection `{v // {v} ∈ K} ≃ {w // {w} ∈ L}` from a
`SimplicialIso K L`. -/
noncomputable def vertexEquivOfSimplicialIso
    {K : PureComplex V d} {L : PureComplex W d}
    (e : SimplicialIso K.toComplex L.toComplex) :
    {v : V // ({v} : Finset V) ∈ K.toComplex} ≃ {w : W // ({w} : Finset W) ∈ L.toComplex} where
  toFun v := (exists_vertex_image_of_simplicialIso e v).choose
  invFun w := (exists_vertex_image_of_simplicialIso e.symm w).choose
  left_inv v := by
    apply Subtype.ext
    have h1 := (exists_vertex_image_of_simplicialIso e v).choose_spec
    have h2 := (exists_vertex_image_of_simplicialIso e.symm
      (exists_vertex_image_of_simplicialIso e v).choose).choose_spec
    have hsub :
        (⟨{(exists_vertex_image_of_simplicialIso e v).choose.1},
          (exists_vertex_image_of_simplicialIso e v).choose.2⟩ :
          TauCeti.SetLike.Face L.toComplex) = e ⟨{v.1}, v.2⟩ := Subtype.ext h1.symm
    have h3 : (e.symm ⟨{(exists_vertex_image_of_simplicialIso e v).choose.1},
        (exists_vertex_image_of_simplicialIso e v).choose.2⟩).1 = {v.1} := by
      rw [hsub, e.symm_apply_apply]
    exact Finset.singleton_injective (h2.symm.trans h3)
  right_inv w := by
    apply Subtype.ext
    have h1 := (exists_vertex_image_of_simplicialIso e.symm w).choose_spec
    have h2 := (exists_vertex_image_of_simplicialIso e
      (exists_vertex_image_of_simplicialIso e.symm w).choose).choose_spec
    have hsub :
        (⟨{(exists_vertex_image_of_simplicialIso e.symm w).choose.1},
          (exists_vertex_image_of_simplicialIso e.symm w).choose.2⟩ :
          TauCeti.SetLike.Face K.toComplex) = e.symm ⟨{w.1}, w.2⟩ := Subtype.ext h1.symm
    have h3 : (e ⟨{(exists_vertex_image_of_simplicialIso e.symm w).choose.1},
        (exists_vertex_image_of_simplicialIso e.symm w).choose.2⟩).1 = {w.1} := by
      rw [hsub, e.apply_symm_apply]
    exact Finset.singleton_injective (h2.symm.trans h3)

/-- The image of a singleton face under `e` is the singleton of the image vertex. -/
theorem simplicialIso_singleton_eq {K : PureComplex V d} {L : PureComplex W d}
    (e : SimplicialIso K.toComplex L.toComplex)
    (v : {v : V // ({v} : Finset V) ∈ K.toComplex}) :
    (e ⟨{v.1}, v.2⟩).1 = {(vertexEquivOfSimplicialIso e v).1} :=
  (exists_vertex_image_of_simplicialIso e v).choose_spec

/-- A simplicial isomorphism `e : SimplicialIso K L` acts on faces by mapping vertices via
`vertexEquivOfSimplicialIso e`. -/
theorem simplicialIso_face_mem_iff {K : PureComplex V d} {L : PureComplex W d}
    (e : SimplicialIso K.toComplex L.toComplex)
    (σ : TauCeti.SetLike.Face K.toComplex)
    (w : {w : W // ({w} : Finset W) ∈ L.toComplex}) :
    w.1 ∈ (e σ).1 ↔ ((vertexEquivOfSimplicialIso e).symm w).1 ∈ σ.1 := by
  set v := (vertexEquivOfSimplicialIso e).symm w
  have hv_eq : (e ⟨{v.1}, v.2⟩).1 = {w.1} := by
    have h := simplicialIso_singleton_eq e v
    rwa [(vertexEquivOfSimplicialIso e).apply_symm_apply w] at h
  have h1 : w.1 ∈ (e σ).1 ↔ (⟨{w.1}, w.2⟩ : TauCeti.SetLike.Face L.toComplex) ≤ e σ :=
    Finset.singleton_subset_iff.symm
  have h2 : (⟨{w.1}, w.2⟩ : TauCeti.SetLike.Face L.toComplex) = e ⟨{v.1}, v.2⟩ :=
    Subtype.ext hv_eq.symm
  rw [h1, h2, e.le_iff_le]
  exact Finset.singleton_subset_iff

/-- Simplicial isomorphism preserves `ExpandsDim0`. -/
theorem expandsDim0_of_simplicialIso {K : PureComplex V d} {L : PureComplex W d}
    (e : SimplicialIso K.toComplex L.toComplex) {γ : ℝ}
    (hK : ExpandsDim0 K G γ) : ExpandsDim0 L G γ := by
  classical
  let ve := vertexEquivOfSimplicialIso e
  intro f
  let fK : V → G := fun v => if hv : ({v} : Finset V) ∈ K.toComplex then f (ve ⟨v, hv⟩).1 else 1
  have hdist : ∀ c : G, cochain0Dist L f (fun _ => c) = cochain0Dist K fK (fun _ => c) := by
    intro c
    unfold cochain0Dist
    rw [faceNorm_eq_sum, faceNorm_eq_sum]
    refine Finset.sum_bij (fun s hs => (e.symm ⟨s, ((L.mem_facesOfDim 0).mp
        (mem_filter.mp hs).1).1⟩).1) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hs0, w, hw, hne⟩ := mem_filter.mp hs
      have hsL := ((L.mem_facesOfDim 0).mp hs0).1
      have hsc := ((L.mem_facesOfDim 0).mp hs0).2
      obtain ⟨w₀, rfl⟩ := Finset.card_eq_one.mp hsc
      rw [mem_singleton.mp hw] at hne
      have hsymm_eq : (e.symm ⟨{w₀}, hsL⟩).1 = {(ve.symm ⟨w₀, hsL⟩).1} := by
        have h := simplicialIso_face_mem_iff e (e.symm ⟨{w₀}, hsL⟩) ⟨w₀, hsL⟩
        rw [e.apply_symm_apply] at h
        have hmem := h.mp (mem_singleton_self w₀)
        have hcard : (e.symm ⟨{w₀}, hsL⟩).1.card = 1 := by
          simpa using simplicialIso_card_eq e.symm ⟨{w₀}, hsL⟩
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
        rw [hu] at hmem ⊢
        rw [mem_singleton.mp hmem]
      refine mem_filter.mpr ⟨(K.mem_facesOfDim 0).mpr ⟨(e.symm ⟨{w₀}, hsL⟩).2,
        by rw [hsymm_eq, card_singleton]⟩, (ve.symm ⟨w₀, hsL⟩).1,
        by rw [hsymm_eq]; exact mem_singleton_self _, ?_⟩
      simp only [fK, (ve.symm ⟨w₀, hsL⟩).2, dite_true, ve.apply_symm_apply]
      exact hne
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := ((L.mem_facesOfDim 0).mp (mem_filter.mp hs₁).1).1
      have h2 := ((L.mem_facesOfDim 0).mp (mem_filter.mp hs₂).1).1
      exact congrArg Subtype.val (e.symm.injective (Subtype.ext heq))
    · intro s hs
      obtain ⟨hs0, v, hv, hne⟩ := mem_filter.mp hs
      have hsK := ((K.mem_facesOfDim 0).mp hs0).1
      have hsc := ((K.mem_facesOfDim 0).mp hs0).2
      obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hsc
      rw [mem_singleton.mp hv] at hne
      have hfv : fK v₀ = f (ve ⟨v₀, hsK⟩).1 := by simp [fK, hsK]
      rw [hfv] at hne
      have hfwd_eq : (e ⟨{v₀}, hsK⟩).1 = {(ve ⟨v₀, hsK⟩).1} :=
        simplicialIso_singleton_eq e ⟨v₀, hsK⟩
      refine ⟨(e ⟨{v₀}, hsK⟩).1, mem_filter.mpr ⟨(L.mem_facesOfDim 0).mpr ⟨(e ⟨{v₀}, hsK⟩).2,
        by rw [hfwd_eq, card_singleton]⟩, (ve ⟨v₀, hsK⟩).1,
        by rw [hfwd_eq]; exact mem_singleton_self _, hne⟩,
        congrArg Subtype.val (e.symm_apply_apply ⟨{v₀}, hsK⟩)⟩
    · intro s hs
      have hsL := ((L.mem_facesOfDim 0).mp (mem_filter.mp hs).1).1
      simpa using weight_simplicialIso e (e.symm ⟨s, hsL⟩)
  have hdist_inf : cochain0DistToCoboundary L f = cochain0DistToCoboundary K fK := by
    simp only [cochain0DistToCoboundary, hdist]
  have hnorm : cochain1Norm L (d0 L f) = cochain1Norm K (d0 K fK) := by
    unfold cochain1Norm
    rw [faceNorm_eq_sum, faceNorm_eq_sum]
    refine Finset.sum_bij (fun eL heL => (e.symm ⟨eL, ((L.mem_facesOfDim 1).mp
        (mem_filter.mp heL).1).1⟩).1) ?_ ?_ ?_ ?_
    · intro eL heL
      obtain ⟨heL1, w₁, hw₁, w₂, hw₂, hne⟩ := mem_filter.mp heL
      have heLK := ((L.mem_facesOfDim 1).mp heL1).1
      have heLc := ((L.mem_facesOfDim 1).mp heL1).2
      have hne_w : w₁ ≠ w₂ := by rintro rfl; exact hne (TauCeti.Cochain.apply_self _ _)
      have hadjL : L.toTwoComplex.Adj w₁ w₂ :=
        L.toTwoComplex.adj_of_mem_edges (L.toTwoComplex_edges ▸ heL1) hw₁ hw₂ hne_w
      rw [d0_apply_of_adj L f hadjL] at hne
      have hw₁L := PreAbstractSimplicialComplex.singleton_mem_of_mem heLK hw₁
      have hw₂L := PreAbstractSimplicialComplex.singleton_mem_of_mem heLK hw₂
      let v₁ := ve.symm ⟨w₁, hw₁L⟩
      let v₂ := ve.symm ⟨w₂, hw₂L⟩
      have hv₁_mem : v₁.1 ∈ (e.symm ⟨eL, heLK⟩).1 := by
        have h := simplicialIso_face_mem_iff e (e.symm ⟨eL, heLK⟩) ⟨w₁, hw₁L⟩
        rw [e.apply_symm_apply] at h; exact h.mp hw₁
      have hv₂_mem : v₂.1 ∈ (e.symm ⟨eL, heLK⟩).1 := by
        have h := simplicialIso_face_mem_iff e (e.symm ⟨eL, heLK⟩) ⟨w₂, hw₂L⟩
        rw [e.apply_symm_apply] at h; exact h.mp hw₂
      have hv_ne : v₁.1 ≠ v₂.1 := fun h => hne_w (congrArg Subtype.val
        (ve.symm.injective (Subtype.ext h)))
      have heK1 : (e.symm ⟨eL, heLK⟩).1 ∈ K.facesOfDim 1 :=
        (K.mem_facesOfDim 1).mpr ⟨(e.symm ⟨eL, heLK⟩).2,
          (simplicialIso_card_eq e.symm ⟨eL, heLK⟩).trans heLc⟩
      have hadjK : K.toTwoComplex.Adj v₁.1 v₂.1 :=
        K.toTwoComplex.adj_of_mem_edges (K.toTwoComplex_edges ▸ heK1) hv₁_mem hv₂_mem hv_ne
      refine mem_filter.mpr ⟨heK1, v₁.1, hv₁_mem, v₂.1, hv₂_mem, ?_⟩
      rw [d0_apply_of_adj K fK hadjK]
      have hf1 : fK v₁.1 = f w₁ := by
        simp only [fK, v₁.2, dite_true, v₁, ve.apply_symm_apply]
      have hf2 : fK v₂.1 = f w₂ := by
        simp only [fK, v₂.2, dite_true, v₂, ve.apply_symm_apply]
      rwa [hf1, hf2]
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := ((L.mem_facesOfDim 1).mp (mem_filter.mp he₁).1).1
      have h2 := ((L.mem_facesOfDim 1).mp (mem_filter.mp he₂).1).1
      exact congrArg Subtype.val (e.symm.injective (Subtype.ext heq))
    · intro eK heK
      obtain ⟨heK1, v₁, hv₁, v₂, hv₂, hne⟩ := mem_filter.mp heK
      have heKK := ((K.mem_facesOfDim 1).mp heK1).1
      have heKc := ((K.mem_facesOfDim 1).mp heK1).2
      have hne_v : v₁ ≠ v₂ := by rintro rfl; exact hne (TauCeti.Cochain.apply_self _ _)
      have hadjK : K.toTwoComplex.Adj v₁ v₂ :=
        K.toTwoComplex.adj_of_mem_edges (K.toTwoComplex_edges ▸ heK1) hv₁ hv₂ hne_v
      rw [d0_apply_of_adj K fK hadjK] at hne
      have hv₁K := PreAbstractSimplicialComplex.singleton_mem_of_mem heKK hv₁
      have hv₂K := PreAbstractSimplicialComplex.singleton_mem_of_mem heKK hv₂
      let w₁ := ve ⟨v₁, hv₁K⟩
      let w₂ := ve ⟨v₂, hv₂K⟩
      have hw₁_mem : w₁.1 ∈ (e ⟨eK, heKK⟩).1 := by
        have h := simplicialIso_face_mem_iff e ⟨eK, heKK⟩ w₁
        rw [ve.symm_apply_apply] at h; exact h.mpr hv₁
      have hw₂_mem : w₂.1 ∈ (e ⟨eK, heKK⟩).1 := by
        have h := simplicialIso_face_mem_iff e ⟨eK, heKK⟩ w₂
        rw [ve.symm_apply_apply] at h; exact h.mpr hv₂
      have hw_ne : w₁.1 ≠ w₂.1 :=
        fun h => hne_v (congrArg Subtype.val (ve.injective (Subtype.ext h)))
      have heL1 : (e ⟨eK, heKK⟩).1 ∈ L.facesOfDim 1 :=
        (L.mem_facesOfDim 1).mpr ⟨(e ⟨eK, heKK⟩).2,
          (simplicialIso_card_eq e ⟨eK, heKK⟩).trans heKc⟩
      have hadjL : L.toTwoComplex.Adj w₁.1 w₂.1 :=
        L.toTwoComplex.adj_of_mem_edges (L.toTwoComplex_edges ▸ heL1) hw₁_mem hw₂_mem hw_ne
      refine ⟨(e ⟨eK, heKK⟩).1, mem_filter.mpr ⟨heL1, w₁.1, hw₁_mem, w₂.1, hw₂_mem, ?_⟩,
        congrArg Subtype.val (e.symm_apply_apply ⟨eK, heKK⟩)⟩
      rw [d0_apply_of_adj L f hadjL]
      have hf1 : fK v₁ = f w₁.1 := by simp only [fK, hv₁K, dite_true, w₁]
      have hf2 : fK v₂ = f w₂.1 := by simp only [fK, hv₂K, dite_true, w₂]
      rwa [hf1, hf2] at hne
    · intro eL heL
      have heLK := ((L.mem_facesOfDim 1).mp (mem_filter.mp heL).1).1
      simpa using weight_simplicialIso e (e.symm ⟨eL, heLK⟩)
  rw [hdist_inf, hnorm]
  exact hK fK

/-- Simplicial isomorphism preserves `ExpandsDim1`. -/
theorem expandsDim1_of_simplicialIso {K : PureComplex V d} {L : PureComplex W d}
    (e : SimplicialIso K.toComplex L.toComplex) {γ : ℝ}
    (hK : ExpandsDim1 K G γ) : ExpandsDim1 L G γ := by
  classical
  let ve := vertexEquivOfSimplicialIso e
  let pullback : TauCeti.Cochain L.toTwoComplex G → TauCeti.Cochain K.toTwoComplex G := fun α =>
    TauCeti.Cochain.ofFn K.toTwoComplex
      (fun v₁ v₂ =>
        if h₁ : ({v₁} : Finset V) ∈ K.toComplex then
          if h₂ : ({v₂} : Finset V) ∈ K.toComplex then
            α (ve ⟨v₁, h₁⟩).1 (ve ⟨v₂, h₂⟩).1
          else 1
        else 1)
      (fun v₁ v₂ huv => by
        obtain ⟨eK, heK, hv₁, hv₂⟩ := huv.exists_mem_edges
        rw [K.toTwoComplex_edges] at heK
        have heKK := ((K.mem_facesOfDim 1).mp heK).1
        have h₁ := PreAbstractSimplicialComplex.singleton_mem_of_mem heKK hv₁
        have h₂ := PreAbstractSimplicialComplex.singleton_mem_of_mem heKK hv₂
        simp only [h₁, h₂, dite_true]
        exact α.apply_swap _ _)
  let pushfwd : TauCeti.Cochain K.toTwoComplex G → TauCeti.Cochain L.toTwoComplex G := fun β =>
    TauCeti.Cochain.ofFn L.toTwoComplex
      (fun w₁ w₂ =>
        if h₁ : ({w₁} : Finset W) ∈ L.toComplex then
          if h₂ : ({w₂} : Finset W) ∈ L.toComplex then
            β (ve.symm ⟨w₁, h₁⟩).1 (ve.symm ⟨w₂, h₂⟩).1
          else 1
        else 1)
      (fun w₁ w₂ huw => by
        obtain ⟨eL, heL, hw₁, hw₂⟩ := huw.exists_mem_edges
        rw [L.toTwoComplex_edges] at heL
        have heLK := ((L.mem_facesOfDim 1).mp heL).1
        have h₁ := PreAbstractSimplicialComplex.singleton_mem_of_mem heLK hw₁
        have h₂ := PreAbstractSimplicialComplex.singleton_mem_of_mem heLK hw₂
        simp only [h₁, h₂, dite_true]
        exact β.apply_swap _ _)
  have hpush_cob : ∀ β : TauCeti.Cochain K.toTwoComplex G,
      IsOneCoboundary K β → IsOneCoboundary L (pushfwd β) := by
    intro β hβ
    rw [IsOneCoboundary, TauCeti.Cochain.isCoboundary_def] at hβ ⊢
    obtain ⟨g, hg⟩ := hβ
    refine ⟨fun w => if hw : ({w} : Finset W) ∈ L.toComplex then g (ve.symm ⟨w, hw⟩).1 else 1, ?_⟩
    intro w₁ w₂ hw
    obtain ⟨eL, heL, hw₁, hw₂⟩ := hw.exists_mem_edges
    rw [L.toTwoComplex_edges] at heL
    have heLK := ((L.mem_facesOfDim 1).mp heL).1
    have heLc := ((L.mem_facesOfDim 1).mp heL).2
    have h₁ := PreAbstractSimplicialComplex.singleton_mem_of_mem heLK hw₁
    have h₂ := PreAbstractSimplicialComplex.singleton_mem_of_mem heLK hw₂
    have hv₁_mem : (ve.symm ⟨w₁, h₁⟩).1 ∈ (e.symm ⟨eL, heLK⟩).1 := by
      have h := simplicialIso_face_mem_iff e (e.symm ⟨eL, heLK⟩) ⟨w₁, h₁⟩
      rw [e.apply_symm_apply] at h; exact h.mp hw₁
    have hv₂_mem : (ve.symm ⟨w₂, h₂⟩).1 ∈ (e.symm ⟨eL, heLK⟩).1 := by
      have h := simplicialIso_face_mem_iff e (e.symm ⟨eL, heLK⟩) ⟨w₂, h₂⟩
      rw [e.apply_symm_apply] at h; exact h.mp hw₂
    have hv_ne : (ve.symm ⟨w₁, h₁⟩).1 ≠ (ve.symm ⟨w₂, h₂⟩).1 :=
      fun h => hw.ne (congrArg Subtype.val (ve.symm.injective (Subtype.ext h)))
    have heK1 : (e.symm ⟨eL, heLK⟩).1 ∈ K.facesOfDim 1 :=
      (K.mem_facesOfDim 1).mpr ⟨(e.symm ⟨eL, heLK⟩).2,
        (simplicialIso_card_eq e.symm ⟨eL, heLK⟩).trans heLc⟩
    have hadjK := K.toTwoComplex.adj_of_mem_edges (K.toTwoComplex_edges ▸ heK1)
      hv₁_mem hv₂_mem hv_ne
    simp only [pushfwd, TauCeti.Cochain.ofFn_apply_of_adj _ hw, h₁, h₂, dite_true]
    exact hg _ _ hadjK
  have hdist_eq : ∀ (α : TauCeti.Cochain L.toTwoComplex G) (β : TauCeti.Cochain K.toTwoComplex G),
      cochain1Dist L α (pushfwd β) = cochain1Dist K (pullback α) β := by
    intro α β
    unfold cochain1Dist
    rw [faceNorm_eq_sum, faceNorm_eq_sum]
    refine Finset.sum_bij (fun eL heL => (e.symm ⟨eL, ((L.mem_facesOfDim 1).mp
        (mem_filter.mp heL).1).1⟩).1) ?_ ?_ ?_ ?_
    · intro eL heL
      obtain ⟨heL1, w₁, hw₁, w₂, hw₂, hne⟩ := mem_filter.mp heL
      have heLK := ((L.mem_facesOfDim 1).mp heL1).1
      have heLc := ((L.mem_facesOfDim 1).mp heL1).2
      have hne_w : w₁ ≠ w₂ := by rintro rfl; exact hne (by simp)
      have hadjL := L.toTwoComplex.adj_of_mem_edges (L.toTwoComplex_edges ▸ heL1) hw₁ hw₂ hne_w
      have h₁ := PreAbstractSimplicialComplex.singleton_mem_of_mem heLK hw₁
      have h₂ := PreAbstractSimplicialComplex.singleton_mem_of_mem heLK hw₂
      let v₁ := ve.symm ⟨w₁, h₁⟩
      let v₂ := ve.symm ⟨w₂, h₂⟩
      have hv₁_mem : v₁.1 ∈ (e.symm ⟨eL, heLK⟩).1 := by
        have h := simplicialIso_face_mem_iff e (e.symm ⟨eL, heLK⟩) ⟨w₁, h₁⟩
        rw [e.apply_symm_apply] at h; exact h.mp hw₁
      have hv₂_mem : v₂.1 ∈ (e.symm ⟨eL, heLK⟩).1 := by
        have h := simplicialIso_face_mem_iff e (e.symm ⟨eL, heLK⟩) ⟨w₂, h₂⟩
        rw [e.apply_symm_apply] at h; exact h.mp hw₂
      have hv_ne : v₁.1 ≠ v₂.1 := fun h => hne_w (congrArg Subtype.val
        (ve.symm.injective (Subtype.ext h)))
      have heK1 : (e.symm ⟨eL, heLK⟩).1 ∈ K.facesOfDim 1 :=
        (K.mem_facesOfDim 1).mpr ⟨(e.symm ⟨eL, heLK⟩).2,
          (simplicialIso_card_eq e.symm ⟨eL, heLK⟩).trans heLc⟩
      have hadjK := K.toTwoComplex.adj_of_mem_edges (K.toTwoComplex_edges ▸ heK1)
        hv₁_mem hv₂_mem hv_ne
      refine mem_filter.mpr ⟨heK1, v₁.1, hv₁_mem, v₂.1, hv₂_mem, ?_⟩
      simp only [pushfwd, TauCeti.Cochain.ofFn_apply_of_adj _ hadjL, h₁, h₂, dite_true] at hne
      simp only [pullback, TauCeti.Cochain.ofFn_apply_of_adj _ hadjK, v₁.2, v₂.2, dite_true]
      simpa [v₁, v₂] using hne
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := ((L.mem_facesOfDim 1).mp (mem_filter.mp he₁).1).1
      have h2 := ((L.mem_facesOfDim 1).mp (mem_filter.mp he₂).1).1
      exact congrArg Subtype.val (e.symm.injective (Subtype.ext heq))
    · intro eK heK
      obtain ⟨heK1, v₁, hv₁, v₂, hv₂, hne⟩ := mem_filter.mp heK
      have heKK := ((K.mem_facesOfDim 1).mp heK1).1
      have heKc := ((K.mem_facesOfDim 1).mp heK1).2
      have hne_v : v₁ ≠ v₂ := by rintro rfl; exact hne (by simp)
      have hadjK := K.toTwoComplex.adj_of_mem_edges (K.toTwoComplex_edges ▸ heK1) hv₁ hv₂ hne_v
      have h₁ := PreAbstractSimplicialComplex.singleton_mem_of_mem heKK hv₁
      have h₂ := PreAbstractSimplicialComplex.singleton_mem_of_mem heKK hv₂
      let w₁ := ve ⟨v₁, h₁⟩
      let w₂ := ve ⟨v₂, h₂⟩
      have hw₁_mem : w₁.1 ∈ (e ⟨eK, heKK⟩).1 := by
        have h := simplicialIso_face_mem_iff e ⟨eK, heKK⟩ w₁
        rw [ve.symm_apply_apply] at h; exact h.mpr hv₁
      have hw₂_mem : w₂.1 ∈ (e ⟨eK, heKK⟩).1 := by
        have h := simplicialIso_face_mem_iff e ⟨eK, heKK⟩ w₂
        rw [ve.symm_apply_apply] at h; exact h.mpr hv₂
      have hw_ne : w₁.1 ≠ w₂.1 :=
        fun h => hne_v (congrArg Subtype.val (ve.injective (Subtype.ext h)))
      have heL1 : (e ⟨eK, heKK⟩).1 ∈ L.facesOfDim 1 :=
        (L.mem_facesOfDim 1).mpr ⟨(e ⟨eK, heKK⟩).2,
          (simplicialIso_card_eq e ⟨eK, heKK⟩).trans heKc⟩
      have hadjL := L.toTwoComplex.adj_of_mem_edges (L.toTwoComplex_edges ▸ heL1)
        hw₁_mem hw₂_mem hw_ne
      refine ⟨(e ⟨eK, heKK⟩).1, mem_filter.mpr ⟨heL1, w₁.1, hw₁_mem, w₂.1, hw₂_mem, ?_⟩,
        congrArg Subtype.val (e.symm_apply_apply ⟨eK, heKK⟩)⟩
      simp only [pullback, TauCeti.Cochain.ofFn_apply_of_adj _ hadjK, h₁, h₂, dite_true] at hne
      simp only [pushfwd, TauCeti.Cochain.ofFn_apply_of_adj _ hadjL, w₁.2, w₂.2, dite_true]
      simpa [w₁, w₂] using hne
    · intro eL heL
      have heLK := ((L.mem_facesOfDim 1).mp (mem_filter.mp heL).1).1
      simpa using weight_simplicialIso e (e.symm ⟨eL, heLK⟩)
  intro α
  have hdist_le : cochain1DistToCoboundary L α ≤ cochain1DistToCoboundary K (pullback α) := by
    refine le_csInf ⟨cochain1Dist K (pullback α) 1, 1, TauCeti.Cochain.isCoboundary_one, rfl⟩ ?_
    rintro _ ⟨β, hβ, rfl⟩
    rw [← hdist_eq α β]
    exact cochain1DistToCoboundary_le L α (pushfwd β) (hpush_cob β hβ)
  have hd1_eq : cochain2NormD1 L α = cochain2NormD1 K (pullback α) := by
    unfold cochain2NormD1
    rw [faceNorm_eq_sum, faceNorm_eq_sum]
    refine Finset.sum_bij (fun tL htL => (e.symm ⟨tL, ((L.mem_facesOfDim 2).mp
        (mem_filter.mp htL).1).1⟩).1) ?_ ?_ ?_ ?_
    · intro tL htL
      obtain ⟨htL2, w₁, hw₁, w₂, hw₂, w₃, hw₃, hne⟩ := mem_filter.mp htL
      have htLK := ((L.mem_facesOfDim 2).mp htL2).1
      have htLc := ((L.mem_facesOfDim 2).mp htL2).2
      have h12 : w₁ ≠ w₂ := by rintro rfl; exact hne (α.holonomy_self_left _ _)
      have h23 : w₂ ≠ w₃ := by rintro rfl; exact hne (α.holonomy_self_right _ _)
      have h31 : w₃ ≠ w₁ := by rintro rfl; exact hne (α.holonomy_self_left_right _ _)
      have h₁ := PreAbstractSimplicialComplex.singleton_mem_of_mem htLK hw₁
      have h₂ := PreAbstractSimplicialComplex.singleton_mem_of_mem htLK hw₂
      have h₃ := PreAbstractSimplicialComplex.singleton_mem_of_mem htLK hw₃
      let v₁ := ve.symm ⟨w₁, h₁⟩
      let v₂ := ve.symm ⟨w₂, h₂⟩
      let v₃ := ve.symm ⟨w₃, h₃⟩
      have hv₁ : v₁.1 ∈ (e.symm ⟨tL, htLK⟩).1 := by
        have h := simplicialIso_face_mem_iff e (e.symm ⟨tL, htLK⟩) ⟨w₁, h₁⟩
        rw [e.apply_symm_apply] at h; exact h.mp hw₁
      have hv₂ : v₂.1 ∈ (e.symm ⟨tL, htLK⟩).1 := by
        have h := simplicialIso_face_mem_iff e (e.symm ⟨tL, htLK⟩) ⟨w₂, h₂⟩
        rw [e.apply_symm_apply] at h; exact h.mp hw₂
      have hv₃ : v₃.1 ∈ (e.symm ⟨tL, htLK⟩).1 := by
        have h := simplicialIso_face_mem_iff e (e.symm ⟨tL, htLK⟩) ⟨w₃, h₃⟩
        rw [e.apply_symm_apply] at h; exact h.mp hw₃
      have htK2 : (e.symm ⟨tL, htLK⟩).1 ∈ K.facesOfDim 2 :=
        (K.mem_facesOfDim 2).mpr ⟨(e.symm ⟨tL, htLK⟩).2,
          (simplicialIso_card_eq e.symm ⟨tL, htLK⟩).trans htLc⟩
      have hadj12 := K.toTwoComplex.adj_of_mem_triangles (K.toTwoComplex_triangles ▸ htK2) hv₁ hv₂
        (fun h => h12 (congrArg Subtype.val (ve.symm.injective (Subtype.ext h))))
      have hadj23 := K.toTwoComplex.adj_of_mem_triangles (K.toTwoComplex_triangles ▸ htK2) hv₂ hv₃
        (fun h => h23 (congrArg Subtype.val (ve.symm.injective (Subtype.ext h))))
      have hadj31 := K.toTwoComplex.adj_of_mem_triangles (K.toTwoComplex_triangles ▸ htK2) hv₃ hv₁
        (fun h => h31 (congrArg Subtype.val (ve.symm.injective (Subtype.ext h))))
      refine mem_filter.mpr ⟨htK2, v₁.1, hv₁, v₂.1, hv₂, v₃.1, hv₃, ?_⟩
      simp only [TauCeti.Cochain.holonomy_def, pullback,
        TauCeti.Cochain.ofFn_apply_of_adj _ hadj12,
        TauCeti.Cochain.ofFn_apply_of_adj _ hadj23,
        TauCeti.Cochain.ofFn_apply_of_adj _ hadj31,
        v₁.2, v₂.2, v₃.2, dite_true]
      simpa [TauCeti.Cochain.holonomy_def, v₁, v₂, v₃] using hne
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := ((L.mem_facesOfDim 2).mp (mem_filter.mp ht₁).1).1
      have h2 := ((L.mem_facesOfDim 2).mp (mem_filter.mp ht₂).1).1
      exact congrArg Subtype.val (e.symm.injective (Subtype.ext heq))
    · intro tK htK
      obtain ⟨htK2, v₁, hv₁, v₂, hv₂, v₃, hv₃, hne⟩ := mem_filter.mp htK
      have htKK := ((K.mem_facesOfDim 2).mp htK2).1
      have htKc := ((K.mem_facesOfDim 2).mp htK2).2
      have h12 : v₁ ≠ v₂ := by rintro rfl; exact hne ((pullback α).holonomy_self_left _ _)
      have h23 : v₂ ≠ v₃ := by rintro rfl; exact hne ((pullback α).holonomy_self_right _ _)
      have h31 : v₃ ≠ v₁ := by rintro rfl; exact hne ((pullback α).holonomy_self_left_right _ _)
      have hadj12 := K.toTwoComplex.adj_of_mem_triangles (K.toTwoComplex_triangles ▸ htK2)
        hv₁ hv₂ h12
      have hadj23 := K.toTwoComplex.adj_of_mem_triangles (K.toTwoComplex_triangles ▸ htK2)
        hv₂ hv₃ h23
      have hadj31 := K.toTwoComplex.adj_of_mem_triangles (K.toTwoComplex_triangles ▸ htK2)
        hv₃ hv₁ h31
      have h₁ := PreAbstractSimplicialComplex.singleton_mem_of_mem htKK hv₁
      have h₂ := PreAbstractSimplicialComplex.singleton_mem_of_mem htKK hv₂
      have h₃ := PreAbstractSimplicialComplex.singleton_mem_of_mem htKK hv₃
      let w₁ := ve ⟨v₁, h₁⟩
      let w₂ := ve ⟨v₂, h₂⟩
      let w₃ := ve ⟨v₃, h₃⟩
      have hw₁ : w₁.1 ∈ (e ⟨tK, htKK⟩).1 := by
        have h := simplicialIso_face_mem_iff e ⟨tK, htKK⟩ w₁
        rw [ve.symm_apply_apply] at h; exact h.mpr hv₁
      have hw₂ : w₂.1 ∈ (e ⟨tK, htKK⟩).1 := by
        have h := simplicialIso_face_mem_iff e ⟨tK, htKK⟩ w₂
        rw [ve.symm_apply_apply] at h; exact h.mpr hv₂
      have hw₃ : w₃.1 ∈ (e ⟨tK, htKK⟩).1 := by
        have h := simplicialIso_face_mem_iff e ⟨tK, htKK⟩ w₃
        rw [ve.symm_apply_apply] at h; exact h.mpr hv₃
      have htL2 : (e ⟨tK, htKK⟩).1 ∈ L.facesOfDim 2 :=
        (L.mem_facesOfDim 2).mpr ⟨(e ⟨tK, htKK⟩).2,
          (simplicialIso_card_eq e ⟨tK, htKK⟩).trans htKc⟩
      refine ⟨(e ⟨tK, htKK⟩).1, mem_filter.mpr ⟨htL2, w₁.1, hw₁, w₂.1, hw₂, w₃.1, hw₃, ?_⟩,
        congrArg Subtype.val (e.symm_apply_apply ⟨tK, htKK⟩)⟩
      simp only [TauCeti.Cochain.holonomy_def, pullback,
        TauCeti.Cochain.ofFn_apply_of_adj _ hadj12,
        TauCeti.Cochain.ofFn_apply_of_adj _ hadj23,
        TauCeti.Cochain.ofFn_apply_of_adj _ hadj31,
        h₁, h₂, h₃, dite_true] at hne
      simpa [TauCeti.Cochain.holonomy_def, w₁, w₂, w₃] using hne
    · intro tL htL
      have htLK := ((L.mem_facesOfDim 2).mp (mem_filter.mp htL).1).1
      simpa using weight_simplicialIso e (e.symm ⟨tL, htLK⟩)
  by_cases hγ : 0 ≤ γ
  · exact (mul_le_mul_of_nonneg_left hdist_le hγ).trans (hd1_eq ▸ hK (pullback α))
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hγ)
      (cochain1DistToCoboundary_nonneg L α)).trans (cochain2NormD1_nonneg L α)

end Cochains

end PureComplex

end Papers.arxiv_2210_15714
