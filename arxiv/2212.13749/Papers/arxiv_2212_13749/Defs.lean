module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksey Bolotnikov, "On a matching
   arrangement of a graph and LP-orientations of a matching polyhedron", arXiv:2212.13749,
   https://arxiv.org/abs/2212.13749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HyperplaneArrangement.Zaslavsky
public import PaperLib.Optimization.Combinatorial.MatchingPolytopeAdjacency

/-!
# Definitions for Matching Arrangements and LP-Orientations

This module formalizes the definitions in Section 2 and the setup of Section 3 of A. I. Bolotnikov,
*"On a matching arrangement of a graph and LP-orientations of a matching polyhedron"*
(`arXiv:2212.13749v1`), on canonical `PaperLib` carriers for hyperplane arrangements
(`HyperplaneArrangement.AffineHyperplane`, `HyperplaneArrangement.IsRegion`,
`HyperplaneArrangement.Region`), polytope 1-skeletons (`Convex.IsAdjacentVertex`,
`Convex.polytopeSkeleton`), and matching polytopes (`SimpleGraph.matchingPolytope`,
`SimpleGraph.IsSimpleEdgePath`, `SimpleGraph.IsSimpleEvenEdgeCycle`).

## Main Definitions

* `IsCentralArrangement`: Definition 2 (`main.tex:47`) — a hyperplane arrangement whose hyperplanes
  all contain a common point.
* `alternatingFunctional`, `alternatingHyperplane`, `matchingArrangement`,
  `matchingArrangementEnum`: Definition 5 (`main.tex:58-60`) — the matching arrangement `MA(G)`
  (intrinsically in `G.edgeSet → ℝ`) and `MA(G, N)` (in `Fin n → ℝ` via an edge enumeration
  `N : G.edgeSet ≃ Fin n`).
* `matchingIndicatorEnum`, `matchingIndicatorSetEnum`, `matchingPolytopeEnum`: Definition 6 and
  the matching vertex set `D` (`main.tex:61-69`) transported to `Fin n → ℝ` along `N`.
* `linearFunctionalOfVec`: the linear functional `f_α(x) = ∑ i, α i * x i` (`main.tex:82`).
* `IsAdmissibleLinearFunctional`, `inducedOrientation`, `IsLPOrientation`, `LPOrientation`:
  LP-orientations of the 1-skeleton of a polyhedron (`main.tex:74-76`).
* `lpOrientationRegionMap`, `lpOrientationRegionMapEnum`: the map `F(O)` sending an LP-orientation
  `O` of `P(G)` to the set of coefficient vectors `α` whose linear functional `f_α` induces `O`
  (`main.tex:82`).
-/

namespace Papers.arxiv_2212_13749

open HyperplaneArrangement Convex SimpleGraph

public section

/-! ### Central Hyperplane Arrangements (Definition 2) -/

/-- A hyperplane arrangement is *central* if all of its hyperplanes share a common point
(Definition 2 of `main.tex:47`). -/
def IsCentralArrangement {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : Finset (AffineHyperplane ℝ V)) : Prop :=
  ∃ p : V, ∀ H ∈ A, p ∈ H

/-- Definitional unfolding of `IsCentralArrangement`. -/
theorem isCentralArrangement_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : Finset (AffineHyperplane ℝ V)) :
    IsCentralArrangement A = (∃ p : V, ∀ H ∈ A, p ∈ H) := by
  rfl

/-- Characterization of `IsCentralArrangement`. -/
@[simp]
theorem isCentralArrangement_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Finset (AffineHyperplane ℝ V)} :
    IsCentralArrangement A ↔ ∃ p : V, ∀ H ∈ A, p ∈ H := by
  rfl

/-! ### Coordinate Linear Functionals `f_α` -/

/-- The coordinate linear functional `f_α(x) = ∑ i, α i * x i` associated to a coefficient vector
`α : ι → ℝ` (`main.tex:82`). -/
def linearFunctionalOfVec {ι : Type*} [Fintype ι] (α : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : ι, α i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Definitional unfolding of `linearFunctionalOfVec`. -/
theorem linearFunctionalOfVec_def {ι : Type*} [Fintype ι] (α : ι → ℝ) (x : ι → ℝ) :
    linearFunctionalOfVec α x = ∑ i : ι, α i * x i := by
  rfl

/-- Evaluation formula for `linearFunctionalOfVec`. -/
@[simp]
theorem linearFunctionalOfVec_apply {ι : Type*} [Fintype ι] (α : ι → ℝ) (x : ι → ℝ) :
    linearFunctionalOfVec α x = ∑ i : ι, α i * x i := by
  rfl

/-- Every linear functional `φ : (ι → ℝ) →ₗ[ℝ] ℝ` on a finite-dimensional coordinate space is
`linearFunctionalOfVec (fun i ↦ φ (Pi.single i 1))`. -/
theorem linearFunctionalOfVec_basis_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : (ι → ℝ) →ₗ[ℝ] ℝ) :
    linearFunctionalOfVec (fun i ↦ φ (Pi.single i 1)) = φ := by
  ext i
  simp [linearFunctionalOfVec_apply, Pi.single_apply]

/-- `linearFunctionalOfVec` is injective on `ι → ℝ`. -/
theorem linearFunctionalOfVec_injective {ι : Type*} [Fintype ι] :
    Function.Injective (linearFunctionalOfVec (ι := ι)) := by
  classical
  intro α β h
  ext i
  have hi := congrArg (fun f ↦ f (Pi.single i 1)) h
  simpa [linearFunctionalOfVec_apply, Pi.single_apply] using hi

/-! ### Matching Hyperplanes and Matching Arrangement `MA(G)` (Definition 5) -/

section MatchingArrangement

variable {V : Type*}

/-- The alternating linear functional `x ↦ ∑ i, (-1)^i * x (r i)` on `G.edgeSet → ℝ` associated to
a simple edge path or simple even edge cycle `r : Fin k → Sym2 V` in `G` (Definition 5 of
`main.tex:58-60`). -/
def alternatingFunctional (G : SimpleGraph V) {k : ℕ} {r : Fin k → Sym2 V}
    (hr : G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r) :
    (G.edgeSet → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin k, (-1 : ℝ) ^ i.1 * x ⟨r i, hr.elim (·.mem_edgeSet i) (·.mem_edgeSet i)⟩
  map_add' x y := by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Evaluation formula for `alternatingFunctional`. -/
@[simp]
theorem alternatingFunctional_apply (G : SimpleGraph V) {k : ℕ} {r : Fin k → Sym2 V}
    (hr : G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r) (x : G.edgeSet → ℝ) :
    alternatingFunctional G hr x =
      ∑ i : Fin k, (-1 : ℝ) ^ i.1 * x ⟨r i, hr.elim (·.mem_edgeSet i) (·.mem_edgeSet i)⟩ := by
  rfl

/-- The alternating functional of any simple edge path or simple even edge cycle is nonzero. -/
theorem alternatingFunctional_ne_zero (G : SimpleGraph V) {k : ℕ} {r : Fin k → Sym2 V}
    (hr : G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r) :
    alternatingFunctional G hr ≠ 0 := by
  classical
  have hk_pos : 0 < k := by
    rcases hr with hp | hc
    · exact (isSimpleEdgePath_iff.mp hp).1
    · have := (isSimpleEvenEdgeCycle_iff.mp hc).1; omega
  have hinj : Function.Injective r := hr.elim (·.injective) (·.injective)
  let i₀ : Fin k := ⟨0, hk_pos⟩
  let e₀ : G.edgeSet := ⟨r i₀, hr.elim (·.mem_edgeSet i₀) (·.mem_edgeSet i₀)⟩
  let x₀ : G.edgeSet → ℝ := Pi.single e₀ (1 : ℝ)
  intro hzero
  have heval : alternatingFunctional G hr x₀ = 0 := by
    rw [hzero]; rfl
  rw [alternatingFunctional_apply] at heval
  have hsingle :
      ∑ i : Fin k, (-1 : ℝ) ^ i.1 *
          x₀ ⟨r i, hr.elim (·.mem_edgeSet i) (·.mem_edgeSet i)⟩ =
        (-1 : ℝ) ^ i₀.1 * 1 := by
    rw [Finset.sum_eq_single i₀]
    · simp [x₀, e₀]
    · intro i _ hne
      have hne' : (⟨r i, hr.elim (·.mem_edgeSet i) (·.mem_edgeSet i)⟩ : G.edgeSet) ≠ e₀ :=
        fun h ↦ hne (hinj (congrArg Subtype.val h))
      simp [x₀, hne']
    · intro h; exact False.elim (h (Finset.mem_univ i₀))
  rw [hsingle] at heval
  simp [i₀] at heval

/-- The linear hyperplane `{x | ∑ i, (-1)^i * x (r i) = 0}` in `G.edgeSet → ℝ` corresponding to a
simple edge path or simple even edge cycle `r` in `G` (Definition 5 of `main.tex:58-60`). -/
noncomputable def alternatingHyperplane (G : SimpleGraph V) {k : ℕ} {r : Fin k → Sym2 V}
    (hr : G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r) :
    AffineHyperplane ℝ (G.edgeSet → ℝ) :=
  AffineHyperplane.mkOfDual (alternatingFunctional_ne_zero G hr) 0

/-- Definitional unfolding of `alternatingHyperplane`. -/
theorem alternatingHyperplane_def (G : SimpleGraph V) {k : ℕ} {r : Fin k → Sym2 V}
    (hr : G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r) :
    alternatingHyperplane G hr =
      AffineHyperplane.mkOfDual (alternatingFunctional_ne_zero G hr) 0 := by
  rfl

/-- Membership in `alternatingHyperplane G hr`. -/
@[simp]
theorem mem_alternatingHyperplane_iff (G : SimpleGraph V) {k : ℕ} {r : Fin k → Sym2 V}
    (hr : G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r) (x : G.edgeSet → ℝ) :
    x ∈ alternatingHyperplane G hr ↔ alternatingFunctional G hr x = 0 := by
  simp [alternatingHyperplane]

/-- Every `alternatingHyperplane` passes through the origin `0`. -/
theorem zero_mem_alternatingHyperplane (G : SimpleGraph V) {k : ℕ} {r : Fin k → Sym2 V}
    (hr : G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r) :
    (0 : G.edgeSet → ℝ) ∈ alternatingHyperplane G hr := by
  rw [mem_alternatingHyperplane_iff, map_zero]

/-- The set of all matching hyperplanes of `G` in `G.edgeSet → ℝ`. -/
def matchingArrangementSet (G : SimpleGraph V) : Set (AffineHyperplane ℝ (G.edgeSet → ℝ)) :=
  {H | ∃ (k : ℕ) (r : Fin k → Sym2 V) (hr : G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r),
    H = alternatingHyperplane G hr}

/-- The set of matching hyperplanes of a finite graph `G` is finite. -/
theorem matchingArrangementSet_finite [Finite V] (G : SimpleGraph V) :
    (matchingArrangementSet G).Finite := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let N := Fintype.card G.edgeSet
  let idxType :=
    {p : Σ k : Fin (N + 1), (Fin k.1 → Sym2 V) //
      G.IsSimpleEdgePath p.2 ∨ G.IsSimpleEvenEdgeCycle p.2}
  have hfin : Finite idxType := Subtype.finite
  refine (Set.finite_range fun p : idxType ↦ alternatingHyperplane G p.2).subset ?_
  rintro H ⟨k, r, hr, rfl⟩
  have hinj : Function.Injective r := hr.elim (·.injective) (·.injective)
  have hmem : ∀ i : Fin k, r i ∈ G.edgeSet := hr.elim (·.mem_edgeSet) (·.mem_edgeSet)
  let rE : Fin k → G.edgeSet := fun i ↦ ⟨r i, hmem i⟩
  have hrE_inj : Function.Injective rE := fun i j h ↦ hinj (congrArg Subtype.val h)
  have hk_le : k ≤ N := by
    simpa [N] using Fintype.card_le_of_injective rE hrE_inj
  exact ⟨⟨⟨⟨k, Nat.lt_succ_of_le hk_le⟩, r⟩, hr⟩, rfl⟩

/-- The intrinsic *matching arrangement* `MA(G)` in `G.edgeSet → ℝ`: the finite set of all
hyperplanes corresponding to simple edge paths and simple even edge cycles in `G` (Definition 5 of
`main.tex:58-60`). -/
noncomputable def matchingArrangement [Finite V] (G : SimpleGraph V) :
    Finset (AffineHyperplane ℝ (G.edgeSet → ℝ)) :=
  (matchingArrangementSet_finite G).toFinset

/-- Membership characterization of `matchingArrangement G`. -/
@[simp]
theorem mem_matchingArrangement_iff [Finite V] (G : SimpleGraph V)
    {H : AffineHyperplane ℝ (G.edgeSet → ℝ)} :
    H ∈ matchingArrangement G ↔
      ∃ (k : ℕ) (r : Fin k → Sym2 V) (hr : G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r),
        H = alternatingHyperplane G hr := by
  simp [matchingArrangement, matchingArrangementSet]

/-! ### Edge Enumeration `N : G.edgeSet ≃ Fin n` and `ℝ^n` Coordinates (Definitions 5–6) -/

/-- The coordinate permutation linear equivalence `(G.edgeSet → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)` induced by an
edge enumeration `N : G.edgeSet ≃ Fin n`. -/
def edgeCoordEquiv (G : SimpleGraph V) {n : ℕ} (N : G.edgeSet ≃ Fin n) :
    (G.edgeSet → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := x (N.symm i)
  invFun y e := y (N e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext e; simp
  right_inv y := by ext i; simp

/-- Forward evaluation of `edgeCoordEquiv`. -/
@[simp]
theorem edgeCoordEquiv_apply (G : SimpleGraph V) {n : ℕ} (N : G.edgeSet ≃ Fin n)
    (x : G.edgeSet → ℝ) (i : Fin n) :
    edgeCoordEquiv G N x i = x (N.symm i) := by
  rfl

/-- Inverse evaluation of `edgeCoordEquiv`. -/
@[simp]
theorem edgeCoordEquiv_symm_apply (G : SimpleGraph V) {n : ℕ} (N : G.edgeSet ≃ Fin n)
    (y : Fin n → ℝ) (e : G.edgeSet) :
    (edgeCoordEquiv G N).symm y e = y (N e) := by
  rfl

/-- The affine equivalence `(G.edgeSet → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)` induced by an edge enumeration
`N : G.edgeSet ≃ Fin n`. -/
def edgeCoordAffineEquiv (G : SimpleGraph V) {n : ℕ} (N : G.edgeSet ≃ Fin n) :
    (G.edgeSet → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) :=
  (edgeCoordEquiv G N).toAffineEquiv

/-- Forward evaluation of `edgeCoordAffineEquiv`. -/
@[simp]
theorem edgeCoordAffineEquiv_apply (G : SimpleGraph V) {n : ℕ} (N : G.edgeSet ≃ Fin n)
    (x : G.edgeSet → ℝ) :
    edgeCoordAffineEquiv G N x = edgeCoordEquiv G N x := by
  rfl

/-- Inverse evaluation of `edgeCoordAffineEquiv`. -/
@[simp]
theorem edgeCoordAffineEquiv_symm_apply (G : SimpleGraph V) {n : ℕ} (N : G.edgeSet ≃ Fin n)
    (y : Fin n → ℝ) :
    (edgeCoordAffineEquiv G N).symm y = (edgeCoordEquiv G N).symm y := by
  rfl

/-- `edgeCoordEquiv G N` preserves the coordinate inner product `linearFunctionalOfVec`. -/
theorem linearFunctionalOfVec_edgeCoordEquiv [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (N : G.edgeSet ≃ Fin n) (α x : G.edgeSet → ℝ) :
    linearFunctionalOfVec (edgeCoordEquiv G N α) (edgeCoordEquiv G N x) =
      linearFunctionalOfVec α x := by
  simp only [linearFunctionalOfVec_apply, edgeCoordEquiv_apply]
  exact Fintype.sum_equiv N.symm _ _ fun _ ↦ rfl

/-- The matching arrangement `MA(G, N)` in `Fin n → ℝ` induced by an edge enumeration
`N : G.edgeSet ≃ Fin n` (Definition 5 of `main.tex:58-60`). -/
noncomputable def matchingArrangementEnum [Finite V] (G : SimpleGraph V) {n : ℕ}
    (N : G.edgeSet ≃ Fin n) : Finset (AffineHyperplane ℝ (Fin n → ℝ)) :=
  HyperplaneArrangement.mapAffine (edgeCoordAffineEquiv G N) (matchingArrangement G)

/-- Definitional unfolding of `matchingArrangementEnum`. -/
theorem matchingArrangementEnum_def [Finite V] (G : SimpleGraph V) {n : ℕ}
    (N : G.edgeSet ≃ Fin n) :
    matchingArrangementEnum G N =
      HyperplaneArrangement.mapAffine (edgeCoordAffineEquiv G N) (matchingArrangement G) := by
  rfl

/-- Membership in a hyperplane of `MA(G, N)` is given by the alternating coordinate equation
`∑ i, (-1)^i * y (N (r i)) = 0` (`main.tex:59`). -/
theorem mem_alternatingHyperplane_map_iff (G : SimpleGraph V) {n : ℕ} (N : G.edgeSet ≃ Fin n)
    {k : ℕ} {r : Fin k → Sym2 V} (hr : G.IsSimpleEdgePath r ∨ G.IsSimpleEvenEdgeCycle r)
    (y : Fin n → ℝ) :
    y ∈ (alternatingHyperplane G hr).map (edgeCoordAffineEquiv G N) ↔
      ∑ i : Fin k, (-1 : ℝ) ^ i.1 *
        y (N ⟨r i, hr.elim (·.mem_edgeSet i) (·.mem_edgeSet i)⟩) = 0 := by
  rw [AffineHyperplane.mem_map_iff, edgeCoordAffineEquiv_symm_apply, mem_alternatingHyperplane_iff,
    alternatingFunctional_apply]
  rfl

/-- Indicator vector of a matching `M` in `Fin n → ℝ` under an edge enumeration `N`
(`main.tex:68-69`). -/
def matchingIndicatorEnum [DecidableEq V] (G : SimpleGraph V) {n : ℕ} (N : G.edgeSet ≃ Fin n)
    (M : Finset (Sym2 V)) : Fin n → ℝ :=
  edgeCoordEquiv G N (G.matchingIndicator M)

/-- Definitional unfolding of `matchingIndicatorEnum`. -/
theorem matchingIndicatorEnum_def [DecidableEq V] (G : SimpleGraph V) {n : ℕ}
    (N : G.edgeSet ≃ Fin n) (M : Finset (Sym2 V)) :
    matchingIndicatorEnum G N M = edgeCoordEquiv G N (G.matchingIndicator M) := by
  rfl

/-- Coordinate evaluation of `matchingIndicatorEnum`. -/
@[simp]
theorem matchingIndicatorEnum_apply [DecidableEq V] (G : SimpleGraph V) {n : ℕ}
    (N : G.edgeSet ≃ Fin n) (M : Finset (Sym2 V)) (i : Fin n) :
    matchingIndicatorEnum G N M i = if (N.symm i).1 ∈ M then 1 else 0 := by
  simp [matchingIndicatorEnum, SimpleGraph.matchingIndicator_apply]

/-- The set `D` of matching indicator vectors in `Fin n → ℝ` (`main.tex:68-69`). -/
noncomputable def matchingIndicatorSetEnum [Fintype V] [DecidableEq V] (G : SimpleGraph V) {n : ℕ}
    (N : G.edgeSet ≃ Fin n) : Set (Fin n → ℝ) :=
  edgeCoordEquiv G N '' G.matchingIndicatorSet

/-- Definitional unfolding of `matchingIndicatorSetEnum`. -/
theorem matchingIndicatorSetEnum_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) {n : ℕ}
    (N : G.edgeSet ≃ Fin n) :
    matchingIndicatorSetEnum G N = edgeCoordEquiv G N '' G.matchingIndicatorSet := by
  rfl

/-- Membership characterization of `matchingIndicatorSetEnum`. -/
@[simp]
theorem mem_matchingIndicatorSetEnum_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) {n : ℕ}
    (N : G.edgeSet ≃ Fin n) {y : Fin n → ℝ} :
    y ∈ matchingIndicatorSetEnum G N ↔
      ∃ M ∈ G.matchingFinsets, matchingIndicatorEnum G N M = y := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨M, hM, rfl⟩ := G.mem_matchingIndicatorSet_iff.mp hx
    exact ⟨M, hM, rfl⟩
  · rintro ⟨M, hM, rfl⟩
    exact ⟨G.matchingIndicator M, G.mem_matchingIndicatorSet_iff.mpr ⟨M, hM, rfl⟩, rfl⟩

/-- The matching polyhedron `P(G)` in `Fin n → ℝ` under an edge enumeration `N : G.edgeSet ≃ Fin n`
(Definition 6 of `main.tex:61-67`). -/
def matchingPolytopeEnum [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (N : G.edgeSet ≃ Fin n) : Set (Fin n → ℝ) :=
  edgeCoordEquiv G N '' G.matchingPolytope

/-- Definitional unfolding of `matchingPolytopeEnum`. -/
theorem matchingPolytopeEnum_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (N : G.edgeSet ≃ Fin n) :
    matchingPolytopeEnum G N = edgeCoordEquiv G N '' G.matchingPolytope := by
  rfl

/-- Membership in `matchingPolytopeEnum G N` is equivalent to the three Edmonds inequality families
on `Fin n → ℝ` (Definition 6 of `main.tex:61-67`). -/
theorem mem_matchingPolytopeEnum_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (N : G.edgeSet ≃ Fin n) {y : Fin n → ℝ} :
    y ∈ matchingPolytopeEnum G N ↔
      (∀ i : Fin n, 0 ≤ y i) ∧
      (∀ v : V, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ v ∈ (N.symm i).1), y i ≤ 1) ∧
      (∀ S : Finset V, Odd S.card →
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ∀ v ∈ (N.symm i).1, v ∈ S), y i ≤
          ((S.card - 1) / 2 : ℕ)) := by
  have hmem : y ∈ matchingPolytopeEnum G N ↔ (edgeCoordEquiv G N).symm y ∈ G.matchingPolytope := by
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hx; exact ⟨(edgeCoordEquiv G N).symm y, hx, by simp⟩
  rw [hmem, G.mem_matchingPolytope_iff]
  have h1 : (∀ e : G.edgeSet, 0 ≤ (edgeCoordEquiv G N).symm y e) ↔ ∀ i : Fin n, 0 ≤ y i := by
    constructor
    · intro h i; simpa using h (N.symm i)
    · intro h e; exact h (N e)
  have h2 : ∀ v : V,
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ e.1), (edgeCoordEquiv G N).symm y e =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ v ∈ (N.symm i).1), y i := by
    intro v
    refine Finset.sum_bij (fun e _ ↦ N e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ N.injective h)
      (fun i hi ↦ ⟨N.symm i, by simpa using hi, by simp⟩) (fun _ _ ↦ rfl)
    simpa using he
  have h3 : ∀ S : Finset V,
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ∀ v ∈ e.1, v ∈ S),
          (edgeCoordEquiv G N).symm y e =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ∀ v ∈ (N.symm i).1, v ∈ S), y i := by
    intro S
    refine Finset.sum_bij (fun e _ ↦ N e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ N.injective h)
      (fun i hi ↦ ⟨N.symm i, by simpa using hi, by simp⟩) (fun _ _ ↦ rfl)
    simpa using he
  simp only [h1, h2, h3]

end MatchingArrangement

/-! ### LP-Orientations and the Region Mapping `F` (`main.tex:74-82`) -/

section LPOrientations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear functional `φ : E →ₗ[ℝ] ℝ` is *admissible* for a polyhedron `P ⊆ E` if it takes
distinct values on every pair of adjacent vertices of `P` (`main.tex:74-75`). -/
def IsAdmissibleLinearFunctional (P : Set E) (φ : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ ⦃u v : E⦄, Convex.IsAdjacentVertex P u v → φ u ≠ φ v

/-- Definitional unfolding of `IsAdmissibleLinearFunctional`. -/
theorem isAdmissibleLinearFunctional_def (P : Set E) (φ : E →ₗ[ℝ] ℝ) :
    IsAdmissibleLinearFunctional P φ =
      (∀ ⦃u v : E⦄, Convex.IsAdjacentVertex P u v → φ u ≠ φ v) := by
  rfl

/-- Characterization of `IsAdmissibleLinearFunctional`. -/
@[simp]
theorem isAdmissibleLinearFunctional_iff {P : Set E} {φ : E →ₗ[ℝ] ℝ} :
    IsAdmissibleLinearFunctional P φ ↔
      ∀ ⦃u v : E⦄, Convex.IsAdjacentVertex P u v → φ u ≠ φ v := by
  rfl

/-- The orientation of the 1-skeleton of `P` induced by a linear functional `φ : E →ₗ[ℝ] ℝ`: an edge
between adjacent vertices `u` and `v` is directed from `u` to `v` iff `φ u < φ v`
(`main.tex:75-76`). -/
def inducedOrientation (P : Set E) (φ : E →ₗ[ℝ] ℝ) :
    P.extremePoints ℝ → P.extremePoints ℝ → Prop :=
  fun u v ↦ Convex.IsAdjacentVertex P u.1 v.1 ∧ φ u.1 < φ v.1

/-- Evaluation of `inducedOrientation`. -/
@[simp]
theorem inducedOrientation_apply (P : Set E) (φ : E →ₗ[ℝ] ℝ) (u v : P.extremePoints ℝ) :
    inducedOrientation P φ u v ↔ Convex.IsAdjacentVertex P u.1 v.1 ∧ φ u.1 < φ v.1 := by
  rfl

/-- An orientation of the 1-skeleton of `P` is an *LP-orientation* if it is induced by some
admissible linear functional `φ : E →ₗ[ℝ] ℝ` (`main.tex:76`). -/
def IsLPOrientation (P : Set E) (O : P.extremePoints ℝ → P.extremePoints ℝ → Prop) : Prop :=
  ∃ φ : E →ₗ[ℝ] ℝ, IsAdmissibleLinearFunctional P φ ∧ inducedOrientation P φ = O

/-- Definitional unfolding of `IsLPOrientation`. -/
theorem isLPOrientation_def (P : Set E) (O : P.extremePoints ℝ → P.extremePoints ℝ → Prop) :
    IsLPOrientation P O =
      (∃ φ : E →ₗ[ℝ] ℝ, IsAdmissibleLinearFunctional P φ ∧ inducedOrientation P φ = O) := by
  rfl

/-- Characterization of `IsLPOrientation`. -/
@[simp]
theorem isLPOrientation_iff {P : Set E} {O : P.extremePoints ℝ → P.extremePoints ℝ → Prop} :
    IsLPOrientation P O ↔
      ∃ φ : E →ₗ[ℝ] ℝ, IsAdmissibleLinearFunctional P φ ∧ inducedOrientation P φ = O := by
  rfl

/-- The type `L(P)` of all LP-orientations of the 1-skeleton of `P` (`main.tex:76, 81`). -/
abbrev LPOrientation (P : Set E) : Type _ :=
  {O : P.extremePoints ℝ → P.extremePoints ℝ → Prop // IsLPOrientation P O}

/-- Every LP-orientation directs only edges of the polytope 1-skeleton, does so asymmetrically,
and directs every edge of `Convex.polytopeSkeleton P` in one of the two directions. -/
theorem isOrientation_of_isLPOrientation {P : Set E}
    {O : P.extremePoints ℝ → P.extremePoints ℝ → Prop} (hO : IsLPOrientation P O) :
    (∀ u v, O u v → (Convex.polytopeSkeleton P).Adj u v) ∧
    (∀ u v, O u v → ¬ O v u) ∧
    (∀ u v, (Convex.polytopeSkeleton P).Adj u v → O u v ∨ O v u) := by
  obtain ⟨φ, hadm, rfl⟩ := hO
  refine ⟨fun u v h ↦ (Convex.polytopeSkeleton_adj).mpr h.1,
    fun u v h1 h2 ↦ lt_asymm h1.2 h2.2, fun u v hadj ↦ ?_⟩
  have hadj' : Convex.IsAdjacentVertex P u.1 v.1 := (Convex.polytopeSkeleton_adj).mp hadj
  rcases lt_or_gt_of_ne (hadm hadj') with hlt | hgt
  · exact Or.inl ⟨hadj', hlt⟩
  · exact Or.inr ⟨hadj'.symm, hgt⟩

end LPOrientations

section RegionMap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The intrinsic mapping `F : L(P(G)) → Set (G.edgeSet → ℝ)` sending each LP-orientation `O` of
`G.matchingPolytope` to the set of weight vectors `α` whose linear functional `f_α` is admissible
and induces `O` (`main.tex:82`). -/
def lpOrientationRegionMap (G : SimpleGraph V) [DecidableRel G.Adj]
    (O : LPOrientation G.matchingPolytope) : Set (G.edgeSet → ℝ) :=
  {α : G.edgeSet → ℝ |
    IsAdmissibleLinearFunctional G.matchingPolytope (linearFunctionalOfVec α) ∧
    inducedOrientation G.matchingPolytope (linearFunctionalOfVec α) = O.1}

/-- Membership characterization of `lpOrientationRegionMap`. -/
@[simp]
theorem mem_lpOrientationRegionMap_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {O : LPOrientation G.matchingPolytope} {α : G.edgeSet → ℝ} :
    α ∈ lpOrientationRegionMap G O ↔
      IsAdmissibleLinearFunctional G.matchingPolytope (linearFunctionalOfVec α) ∧
      inducedOrientation G.matchingPolytope (linearFunctionalOfVec α) = O.1 := by
  rfl

/-- The enumerated mapping `F : L(P(G)) → Set (Fin n → ℝ)` in `ℝ^n` under `N : G.edgeSet ≃ Fin n`
(`main.tex:82`). -/
def lpOrientationRegionMapEnum (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (N : G.edgeSet ≃ Fin n) (O : LPOrientation (matchingPolytopeEnum G N)) :
    Set (Fin n → ℝ) :=
  {α : Fin n → ℝ |
    IsAdmissibleLinearFunctional (matchingPolytopeEnum G N) (linearFunctionalOfVec α) ∧
    inducedOrientation (matchingPolytopeEnum G N) (linearFunctionalOfVec α) = O.1}

/-- Membership characterization of `lpOrientationRegionMapEnum`. -/
@[simp]
theorem mem_lpOrientationRegionMapEnum_iff (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (N : G.edgeSet ≃ Fin n) {O : LPOrientation (matchingPolytopeEnum G N)} {α : Fin n → ℝ} :
    α ∈ lpOrientationRegionMapEnum G N O ↔
      IsAdmissibleLinearFunctional (matchingPolytopeEnum G N) (linearFunctionalOfVec α) ∧
      inducedOrientation (matchingPolytopeEnum G N) (linearFunctionalOfVec α) = O.1 := by
  rfl

end RegionMap

end

end Papers.arxiv_2212_13749
