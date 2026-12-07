module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Dumitrescu, "The
   Dirac–Goodman–Pollack Conjecture", arXiv:2204.06101v3, https://arxiv.org/abs/2204.06101v3, DOI:
   https://doi.org/10.1007/s00454-023-00487-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Incidence
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean Pseudoline Arrangements and Incidence Bounds

This module formalizes Section 2 and Observation 1 of
Adrian Dumitrescu, *"The Dirac–Goodman–Pollack Conjecture"* (`arXiv:2204.06101v3`, *Discrete &
Computational Geometry*, 2023), connecting Euclidean $x$-monotone pseudoline arrangements in
$\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) to the general incidence-theoretic framework
`LineArrangement` (`LineArrangement.IsLineArrangement`, `LineArrangement.vertices`,
`LineArrangement.multiplicity`, `LineArrangement.IsPencil`, `LineArrangement.IsSimple`).

## Main definitions and results

- `Papers.arxiv_2204_06101.pseudolineGraph`, `Papers.arxiv_2204_06101.pseudolineFamily`:
  the graph $\{(x, y) \in \mathbb{R}^2 : y = f(x)\}$ of a function $f : \mathbb{R} \to \mathbb{R}$
  and the subset family indexed by `Fin n`.
- `Papers.arxiv_2204_06101.IsEuclideanPseudolineArrangement`: continuous $x$-monotone curves
  indexed by `Fin n` in which every distinct pair crosses at a unique $x$-coordinate with strict
  sign change.
- `Papers.arxiv_2204_06101.IsNontrivialEuclideanArrangement`: Euclidean pseudoline arrangements
  that are not concurrent pencils (`¬ LineArrangement.IsPencil (pseudolineFamily f)`).
- `Papers.arxiv_2204_06101.IsEuclideanPseudolineArrangement.injective_pseudolineGraph`,
  `Papers.arxiv_2204_06101.IsEuclideanPseudolineArrangement.ncard_pseudolineFamily`,
  `Papers.arxiv_2204_06101.IsEuclideanPseudolineArrangement.isLineArrangement`:
  injectivity of the curve map, family cardinality `n`, and the incidence line-arrangement axiom.
- `Papers.arxiv_2204_06101.IsNontrivialEuclideanArrangement.three_le`,
  `Papers.arxiv_2204_06101.IsNontrivialEuclideanArrangement.two_le_ncard_vertices_inter`,
  `Papers.arxiv_2204_06101.IsNontrivialEuclideanArrangement.exists_notMem_pseudolineGraph`,
  `Papers.arxiv_2204_06101.IsNontrivialEuclideanArrangement.multiplicity_add_one_le`,
  `Papers.arxiv_2204_06101.IsNontrivialEuclideanArrangement.ncard_le_ncard_vertices`:
  non-pencil structural bounds (`3 ≤ n`, at least two vertices per pseudoline, existence of an
  off-pseudoline vertex, multiplicity bound, and dual De Bruijn–Erdős inequality).
- `Papers.arxiv_2204_06101.IsEuclideanPseudolineArrangement.ncard_vertices_inter_le`,
  `Papers.arxiv_2204_06101.IsEuclideanPseudolineArrangement.multiplicity_le_ncard_vertices_inter`:
  upper bound `≤ n - 1` on vertices along each pseudoline and Observation 1,
  showing that a pseudoline avoiding a crossing $\xi$ meets every pseudoline through $\xi$ at a
  distinct vertex.
- `Papers.arxiv_2204_06101.exists_isNontrivialEuclideanArrangement_three`,
  `Papers.arxiv_2204_06101.exists_isPencil_euclideanArrangement_three`,
  `Papers.arxiv_2204_06101.exists_not_isEuclideanPseudolineArrangement_two`:
  explicit non-vacuity and separation witnesses in $\mathbb{R}^2$.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_06101

section EuclideanCurves

/-- Construct the point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def mkPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- First coordinate of `mkPoint x y`. -/
@[simp, grind =]
lemma mkPoint_zero (x y : ℝ) : mkPoint x y 0 = x := by simp [mkPoint]

/-- Second coordinate of `mkPoint x y`. -/
@[simp, grind =]
lemma mkPoint_one (x y : ℝ) : mkPoint x y 1 = y := by simp [mkPoint]

/-- Every point of `EuclideanSpace ℝ (Fin 2)` decomposes into `mkPoint (p 0) (p 1)`. -/
lemma euclideanSpace_fin2_eq_mkPoint (p : EuclideanSpace ℝ (Fin 2)) :
    p = mkPoint (p 0) (p 1) := by
  ext i
  fin_cases i <;> rfl

/-- Equality characterization for `mkPoint`. -/
@[simp]
lemma mkPoint_inj {x₁ y₁ x₂ y₂ : ℝ} :
    mkPoint x₁ y₁ = mkPoint x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  exact ⟨congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h,
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h⟩

/-- The graph `{(x, y) ∈ ℝ² | y = f x}` of a function `f : ℝ → ℝ` in the Euclidean plane. -/
@[expose] def pseudolineGraph (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 = f (p 0)}

/-- Definitional unfolding of `pseudolineGraph`. -/
lemma pseudolineGraph_def (f : ℝ → ℝ) :
    pseudolineGraph f = {p | p 1 = f (p 0)} := by rfl

/-- Membership characterization for `pseudolineGraph`. -/
@[simp, grind =]
lemma mem_pseudolineGraph_iff {f : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ pseudolineGraph f ↔ p 1 = f (p 0) := Iff.rfl

/-- Membership characterization of `mkPoint x y` in `pseudolineGraph f`. -/
lemma mkPoint_mem_pseudolineGraph_iff {f : ℝ → ℝ} {x y : ℝ} :
    mkPoint x y ∈ pseudolineGraph f ↔ y = f x := by
  simp [pseudolineGraph]

/-- The family of plane curves `{pseudolineGraph (f i) | i : Fin n}` determined by `f`. -/
@[expose] def pseudolineFamily {n : ℕ} (f : Fin n → ℝ → ℝ) : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  Set.range (fun i ↦ pseudolineGraph (f i))

/-- Definitional unfolding of `pseudolineFamily`. -/
lemma pseudolineFamily_def {n : ℕ} (f : Fin n → ℝ → ℝ) :
    pseudolineFamily f = Set.range (fun i ↦ pseudolineGraph (f i)) := by rfl

/-- Membership characterization for `pseudolineFamily`. -/
@[simp, grind =]
lemma mem_pseudolineFamily_iff {n : ℕ} {f : Fin n → ℝ → ℝ}
    {L : Set (EuclideanSpace ℝ (Fin 2))} :
    L ∈ pseudolineFamily f ↔ ∃ i : Fin n, pseudolineGraph (f i) = L := Iff.rfl

/-- Every curve `pseudolineGraph (f i)` belongs to `pseudolineFamily f`. -/
lemma pseudolineGraph_mem_pseudolineFamily {n : ℕ} (f : Fin n → ℝ → ℝ) (i : Fin n) :
    pseudolineGraph (f i) ∈ pseudolineFamily f :=
  ⟨i, rfl⟩

/-- Any `Fin n`-indexed pseudoline family is finite. -/
lemma finite_pseudolineFamily {n : ℕ} (f : Fin n → ℝ → ℝ) :
    (pseudolineFamily f).Finite :=
  Set.finite_range _

end EuclideanCurves

section EuclideanArrangementDefs

/-- A family `f : Fin n → ℝ → ℝ` forms a Euclidean arrangement of $x$-monotone pseudolines if
each `f i` is continuous and every pair `i ≠ j` crosses at a unique $x$-coordinate `x₀` with
strict sign change of `f i - f j` across `x₀`. -/
@[expose] def IsEuclideanPseudolineArrangement {n : ℕ} (f : Fin n → ℝ → ℝ) : Prop :=
  (∀ i, Continuous (f i)) ∧
    ∀ i j, i ≠ j → ∃! x₀ : ℝ, f i x₀ = f j x₀ ∧
      ∀ x, x ≠ x₀ → (f i x - f j x) * (x - x₀) * (f i (x₀ + 1) - f j (x₀ + 1)) > 0

/-- Definitional unfolding of `IsEuclideanPseudolineArrangement`. -/
lemma isEuclideanPseudolineArrangement_def {n : ℕ} (f : Fin n → ℝ → ℝ) :
    IsEuclideanPseudolineArrangement f =
      ((∀ i, Continuous (f i)) ∧
        ∀ i j, i ≠ j → ∃! x₀ : ℝ, f i x₀ = f j x₀ ∧
          ∀ x, x ≠ x₀ → (f i x - f j x) * (x - x₀) * (f i (x₀ + 1) - f j (x₀ + 1)) > 0) := by
  rfl

/-- Logical characterization of `IsEuclideanPseudolineArrangement`. -/
@[grind =]
lemma isEuclideanPseudolineArrangement_iff {n : ℕ} {f : Fin n → ℝ → ℝ} :
    IsEuclideanPseudolineArrangement f ↔
      (∀ i, Continuous (f i)) ∧
        ∀ i j, i ≠ j → ∃! x₀ : ℝ, f i x₀ = f j x₀ ∧
          ∀ x, x ≠ x₀ → (f i x - f j x) * (x - x₀) * (f i (x₀ + 1) - f j (x₀ + 1)) > 0 :=
  Iff.rfl

/-- A Euclidean pseudoline arrangement is *nontrivial* if not all pseudolines pass through a
single point (`¬ LineArrangement.IsPencil (pseudolineFamily f)`). -/
@[expose] def IsNontrivialEuclideanArrangement {n : ℕ} (f : Fin n → ℝ → ℝ) : Prop :=
  IsEuclideanPseudolineArrangement f ∧ ¬ LineArrangement.IsPencil (pseudolineFamily f)

/-- Definitional unfolding of `IsNontrivialEuclideanArrangement`. -/
lemma isNontrivialEuclideanArrangement_def {n : ℕ} (f : Fin n → ℝ → ℝ) :
    IsNontrivialEuclideanArrangement f =
      (IsEuclideanPseudolineArrangement f ∧ ¬ LineArrangement.IsPencil (pseudolineFamily f)) := by
  rfl

/-- Logical characterization of `IsNontrivialEuclideanArrangement`. -/
@[grind =]
lemma isNontrivialEuclideanArrangement_iff {n : ℕ} {f : Fin n → ℝ → ℝ} :
    IsNontrivialEuclideanArrangement f ↔
      IsEuclideanPseudolineArrangement f ∧ ¬ LineArrangement.IsPencil (pseudolineFamily f) :=
  Iff.rfl

/-- Extract the underlying Euclidean pseudoline arrangement property from a nontrivial one. -/
lemma IsNontrivialEuclideanArrangement.isEuclideanPseudolineArrangement
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsNontrivialEuclideanArrangement f) :
    IsEuclideanPseudolineArrangement f :=
  hf.1

/-- Extract non-pencilness from a nontrivial Euclidean pseudoline arrangement. -/
lemma IsNontrivialEuclideanArrangement.not_isPencil
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsNontrivialEuclideanArrangement f) :
    ¬ LineArrangement.IsPencil (pseudolineFamily f) :=
  hf.2

/-- Every curve in a Euclidean pseudoline arrangement is continuous. -/
lemma IsEuclideanPseudolineArrangement.continuous
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f) (i : Fin n) :
    Continuous (f i) :=
  hf.1 i

/-- Every distinct pair `i ≠ j` in a Euclidean pseudoline arrangement has a unique proper-crossing
$x$-coordinate. -/
lemma IsEuclideanPseudolineArrangement.existsUnique_crossing
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {i j : Fin n} (hij : i ≠ j) :
    ∃! x₀ : ℝ, f i x₀ = f j x₀ ∧
      ∀ x, x ≠ x₀ → (f i x - f j x) * (x - x₀) * (f i (x₀ + 1) - f j (x₀ + 1)) > 0 :=
  hf.2 i j hij

/-- The unique $x$-coordinate where `f i` and `f j` cross (`i ≠ j`). -/
@[expose] noncomputable def IsEuclideanPseudolineArrangement.crossingX
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {i j : Fin n} (hij : i ≠ j) : ℝ :=
  (hf.existsUnique_crossing hij).choose

/-- At `crossingX hf hij`, the two curves `f i` and `f j` agree and strictly cross. -/
lemma IsEuclideanPseudolineArrangement.crossingX_spec
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {i j : Fin n} (hij : i ≠ j) :
    f i (hf.crossingX hij) = f j (hf.crossingX hij) ∧
      ∀ x, x ≠ hf.crossingX hij →
        (f i x - f j x) * (x - hf.crossingX hij) *
          (f i (hf.crossingX hij + 1) - f j (hf.crossingX hij + 1)) > 0 :=
  (hf.existsUnique_crossing hij).choose_spec.1

/-- Evaluation equality `f i (crossingX hf hij) = f j (crossingX hf hij)`. -/
lemma IsEuclideanPseudolineArrangement.apply_crossingX_eq
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {i j : Fin n} (hij : i ≠ j) :
    f i (hf.crossingX hij) = f j (hf.crossingX hij) :=
  (hf.crossingX_spec hij).1

/-- Any $x$-coordinate where `f i x = f j x` (`i ≠ j`) must equal `crossingX hf hij`. -/
lemma IsEuclideanPseudolineArrangement.eq_crossingX_of_apply_eq
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {i j : Fin n} (hij : i ≠ j) {x : ℝ} (hx : f i x = f j x) :
    x = hf.crossingX hij := by
  by_contra hne
  have hpos := (hf.crossingX_spec hij).2 x hne
  rw [hx, sub_self, zero_mul, zero_mul] at hpos
  exact lt_irrefl 0 hpos

/-- For `i ≠ j`, `f i x = f j x` holds at a unique $x$-coordinate. -/
theorem IsEuclideanPseudolineArrangement.existsUnique_eq
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {i j : Fin n} (hij : i ≠ j) :
    ∃! x₀ : ℝ, f i x₀ = f j x₀ :=
  ⟨hf.crossingX hij, hf.apply_crossingX_eq hij,
    fun _ hx ↦ hf.eq_crossingX_of_apply_eq hij hx⟩

/-- Symmetry of `crossingX` in `i` and `j`. -/
lemma IsEuclideanPseudolineArrangement.crossingX_symm
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {i j : Fin n} (hij : i ≠ j) :
    hf.crossingX hij.symm = hf.crossingX hij :=
  hf.eq_crossingX_of_apply_eq hij (hf.apply_crossingX_eq hij.symm).symm

/-- Away from `crossingX hf hij`, the values `f i x` and `f j x` are distinct. -/
lemma IsEuclideanPseudolineArrangement.apply_ne_of_ne_crossingX
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {i j : Fin n} (hij : i ≠ j) {x : ℝ} (hx : x ≠ hf.crossingX hij) :
    f i x ≠ f j x :=
  fun heq ↦ hx (hf.eq_crossingX_of_apply_eq hij heq)

/-- Distinct indices `i ≠ j` yield distinct functions `f i ≠ f j`. -/
lemma IsEuclideanPseudolineArrangement.ne_of_ne
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {i j : Fin n} (hij : i ≠ j) :
    f i ≠ f j := by
  intro heq
  have hne := hf.apply_ne_of_ne_crossingX hij (x := hf.crossingX hij + 1) (by linarith)
  exact hne (congrFun heq _)

/-- The unique planar intersection point of the `i`-th and `j`-th pseudolines (`i ≠ j`). -/
@[expose] noncomputable def IsEuclideanPseudolineArrangement.crossingPoint
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {i j : Fin n} (hij : i ≠ j) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint (hf.crossingX hij) (f i (hf.crossingX hij))

/-- `crossingPoint hf hij` lies on `pseudolineGraph (f i)`. -/
lemma IsEuclideanPseudolineArrangement.crossingPoint_mem_left
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {i j : Fin n} (hij : i ≠ j) :
    hf.crossingPoint hij ∈ pseudolineGraph (f i) := by
  simp [crossingPoint]

/-- `crossingPoint hf hij` lies on `pseudolineGraph (f j)`. -/
lemma IsEuclideanPseudolineArrangement.crossingPoint_mem_right
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {i j : Fin n} (hij : i ≠ j) :
    hf.crossingPoint hij ∈ pseudolineGraph (f j) := by
  simp only [crossingPoint, mkPoint_mem_pseudolineGraph_iff]
  exact hf.apply_crossingX_eq hij

/-- Any common point of `pseudolineGraph (f i)` and `pseudolineGraph (f j)` (`i ≠ j`) equals
`crossingPoint hf hij`. -/
lemma IsEuclideanPseudolineArrangement.eq_crossingPoint_of_mem
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {i j : Fin n} (hij : i ≠ j) {p : EuclideanSpace ℝ (Fin 2)}
    (hpi : p ∈ pseudolineGraph (f i)) (hpj : p ∈ pseudolineGraph (f j)) :
    p = hf.crossingPoint hij := by
  have hx : p 0 = hf.crossingX hij :=
    hf.eq_crossingX_of_apply_eq hij (hpi.symm.trans hpj)
  rw [euclideanSpace_fin2_eq_mkPoint p, crossingPoint, mkPoint_inj]
  exact ⟨hx, by rw [hpi, hx]⟩

/-- Symmetry of `crossingPoint` in `i` and `j`. -/
lemma IsEuclideanPseudolineArrangement.crossingPoint_symm
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {i j : Fin n} (hij : i ≠ j) :
    hf.crossingPoint hij.symm = hf.crossingPoint hij :=
  hf.eq_crossingPoint_of_mem hij
    (hf.crossingPoint_mem_right hij.symm)
    (hf.crossingPoint_mem_left hij.symm)

end EuclideanArrangementDefs

section IncidenceProperties

/-- The curve map `i ↦ pseudolineGraph (f i)` is injective for every Euclidean pseudoline
arrangement `f`. -/
theorem IsEuclideanPseudolineArrangement.injective_pseudolineGraph
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f) :
    Function.Injective (fun i ↦ pseudolineGraph (f i)) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  have hxne := hf.apply_ne_of_ne_crossingX hne (x := hf.crossingX hne + 1) (by linarith)
  have hmem : mkPoint (hf.crossingX hne + 1) (f i (hf.crossingX hne + 1)) ∈ pseudolineGraph (f j) :=
    hij ▸ (mkPoint_mem_pseudolineGraph_iff.mpr rfl)
  exact hxne (mkPoint_mem_pseudolineGraph_iff.mp hmem)

/-- Two curves in a Euclidean pseudoline arrangement coincide as subsets of `ℝ²` if and only if
their indices coincide. -/
@[simp]
lemma IsEuclideanPseudolineArrangement.pseudolineGraph_eq_iff
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f) (i j : Fin n) :
    pseudolineGraph (f i) = pseudolineGraph (f j) ↔ i = j :=
  hf.injective_pseudolineGraph.eq_iff

/-- A Euclidean pseudoline arrangement indexed by `Fin n` consists of `n` distinct curves. -/
theorem IsEuclideanPseudolineArrangement.ncard_pseudolineFamily
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f) :
    (pseudolineFamily f).ncard = n := by
  rw [pseudolineFamily_def, Set.ncard_range_of_injective hf.injective_pseudolineGraph,
    Nat.card_fin]

/-- Every Euclidean pseudoline arrangement satisfies the projective/incidence line arrangement
axiom `LineArrangement.IsLineArrangement (pseudolineFamily f)`. -/
theorem IsEuclideanPseudolineArrangement.isLineArrangement
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f) :
    LineArrangement.IsLineArrangement (pseudolineFamily f) := by
  rw [LineArrangement.isLineArrangement_iff]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  have hij : i ≠ j := fun h ↦ hne (congrArg (fun k ↦ pseudolineGraph (f k)) h)
  exact ⟨hf.crossingPoint hij,
    ⟨hf.crossingPoint_mem_left hij, hf.crossingPoint_mem_right hij⟩,
    fun p ⟨hpi, hpj⟩ ↦ hf.eq_crossingPoint_of_mem hij hpi hpj⟩

/-- Every crossing point `crossingPoint hf hij` belongs to `LineArrangement.vertices`. -/
lemma IsEuclideanPseudolineArrangement.crossingPoint_mem_vertices
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {i j : Fin n} (hij : i ≠ j) :
    hf.crossingPoint hij ∈ LineArrangement.vertices (pseudolineFamily f) := by
  rw [LineArrangement.mem_vertices_iff]
  exact ⟨pseudolineGraph (f i), pseudolineGraph_mem_pseudolineFamily f i,
    pseudolineGraph (f j), pseudolineGraph_mem_pseudolineFamily f j,
    hf.injective_pseudolineGraph.ne hij,
    hf.crossingPoint_mem_left hij, hf.crossingPoint_mem_right hij⟩

/-- The vertex set of any Euclidean pseudoline arrangement is finite. -/
theorem IsEuclideanPseudolineArrangement.finite_vertices
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f) :
    (LineArrangement.vertices (pseudolineFamily f)).Finite :=
  LineArrangement.finite_vertices (finite_pseudolineFamily f) hf.isLineArrangement

/-- Any Euclidean pseudoline arrangement of `n` curves has at most `n.choose 2` crossing
vertices. -/
theorem IsEuclideanPseudolineArrangement.ncard_vertices_le_choose_two
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f) :
    (LineArrangement.vertices (pseudolineFamily f)).ncard ≤ n.choose 2 := by
  simpa only [hf.ncard_pseudolineFamily] using
    LineArrangement.ncard_vertices_le_choose_two (finite_pseudolineFamily f) hf.isLineArrangement

/-- Each pseudoline `pseudolineGraph (f i)` in a Euclidean pseudoline arrangement of `n` curves
contains at most `n - 1` crossing vertices. -/
theorem IsEuclideanPseudolineArrangement.ncard_vertices_inter_le
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f) (i : Fin n) :
    (LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard ≤ n - 1 := by
  let 𝒜 := pseudolineFamily f
  let L₀ := pseudolineGraph (f i)
  have h𝒜 : 𝒜.Finite := finite_pseudolineFamily f
  have harr : LineArrangement.IsLineArrangement 𝒜 := hf.isLineArrangement
  have hL₀ : L₀ ∈ 𝒜 := pseudolineGraph_mem_pseudolineFamily f i
  have hT : (LineArrangement.vertices 𝒜 ∩ L₀).Finite :=
    (LineArrangement.finite_vertices h𝒜 harr).inter_of_left L₀
  have hid := LineArrangement.ncard_sub_one_eq_finsum_multiplicity_sub_one h𝒜 harr hL₀
  rw [hf.ncard_pseudolineFamily, finsum_mem_eq_finite_toFinset_sum _ hT] at hid
  have hcard : (LineArrangement.vertices 𝒜 ∩ L₀).ncard = ∑ _ ∈ hT.toFinset, 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hT]
  rw [hcard, hid]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hpV : p ∈ LineArrangement.vertices 𝒜 := (hT.mem_toFinset.mp hp).1
  have h2 : 2 ≤ LineArrangement.multiplicity 𝒜 p :=
    (LineArrangement.mem_vertices_iff_two_le_multiplicity h𝒜).mp hpV
  omega

/-- **Observation 1:** If `ξ` is a vertex of the Euclidean pseudoline
arrangement `f` and `i : Fin n` avoids `ξ` (`ξ ∉ pseudolineGraph (f i)`), then
`pseudolineGraph (f i)` meets every pseudoline passing through `ξ` at a distinct vertex;
consequently, the multiplicity of `ξ` is at most the number of vertices on
`pseudolineGraph (f i)`. -/
theorem IsEuclideanPseudolineArrangement.multiplicity_le_ncard_vertices_inter
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ LineArrangement.vertices (pseudolineFamily f))
    {i : Fin n} (hi : ξ ∉ pseudolineGraph (f i)) :
    LineArrangement.multiplicity (pseudolineFamily f) ξ ≤
      (LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard := by
  let 𝒜 := pseudolineFamily f
  let L₀ := pseudolineGraph (f i)
  have h𝒜 : 𝒜.Finite := finite_pseudolineFamily f
  have harr := LineArrangement.isLineArrangement_iff.mp hf.isLineArrangement
  have hL₀ : L₀ ∈ 𝒜 := pseudolineGraph_mem_pseudolineFamily f i
  have hi₀ : ξ ∉ L₀ := hi
  let S : Set (Set (EuclideanSpace ℝ (Fin 2))) := {L ∈ 𝒜 | ξ ∈ L}
  have hS : S.Finite := h𝒜.subset (Set.sep_subset _ _)
  have h2ξ : 2 ≤ LineArrangement.multiplicity 𝒜 ξ :=
    (LineArrangement.mem_vertices_iff_two_le_multiplicity h𝒜).mp hξ
  have hS_ne : S.Nonempty := by
    refine (Set.ncard_pos hS).mp ?_
    rw [← LineArrangement.multiplicity_def]
    omega
  have hT : (LineArrangement.vertices 𝒜 ∩ L₀).Finite :=
    (LineArrangement.finite_vertices h𝒜 hf.isLineArrangement).inter_of_left L₀
  have hne₀ : ∀ u : ↥S, u.1 ≠ L₀ := fun u h ↦ hi₀ (h ▸ u.2.2)
  let φ : ↥S → EuclideanSpace ℝ (Fin 2) := fun u ↦
    (harr u.1 u.2.1 L₀ hL₀ (hne₀ u)).choose
  have hφ_spec : ∀ u : ↥S, φ u ∈ u.1 ∧ φ u ∈ L₀ := fun u ↦
    (harr u.1 u.2.1 L₀ hL₀ (hne₀ u)).choose_spec.1
  have hφ_mem : ∀ u : ↥S, φ u ∈ LineArrangement.vertices 𝒜 ∩ L₀ := by
    intro u
    refine ⟨?_, (hφ_spec u).2⟩
    rw [LineArrangement.mem_vertices_iff]
    exact ⟨u.1, u.2.1, L₀, hL₀, hne₀ u, (hφ_spec u).1, (hφ_spec u).2⟩
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ heq
    apply Subtype.ext
    by_contra hne
    have huniq := (harr u₁.1 u₁.2.1 u₂.1 u₂.2.1 hne).choose_spec.2
    have hφ_eq_ξ : φ u₁ = ξ := by
      have h1 := huniq (φ u₁) ⟨(hφ_spec u₁).1, heq ▸ (hφ_spec u₂).1⟩
      have h2 := huniq ξ ⟨u₁.2.2, u₂.2.2⟩
      exact h1.trans h2.symm
    exact hi₀ (hφ_eq_ξ ▸ (hφ_spec u₁).2)
  rw [LineArrangement.multiplicity_def]
  change S.ncard ≤ (LineArrangement.vertices 𝒜 ∩ L₀).ncard
  have hrange_sub : Set.range φ ⊆ LineArrangement.vertices 𝒜 ∩ L₀ := by
    rintro _ ⟨u, rfl⟩
    exact hφ_mem u
  have hScard : S.ncard = (Set.range φ).ncard := by
    have : Nonempty ↥S := hS_ne.to_subtype
    rw [Set.ncard_range_of_injective hφ_inj, Nat.card_coe_set_eq]
  rw [hScard]
  exact Set.ncard_le_ncard hrange_sub hT

end IncidenceProperties

section NontrivialAndSimple

/-- Every nontrivial Euclidean pseudoline arrangement has at least `3` pseudolines (`3 ≤ n`). -/
theorem IsNontrivialEuclideanArrangement.three_le
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsNontrivialEuclideanArrangement f) :
    3 ≤ n := by
  have hcard : 2 ≤ (pseudolineFamily f).ncard := by
    rw [hf.1.ncard_pseudolineFamily]
    by_contra hlt
    have hle1 : n ≤ 1 := by omega
    apply hf.2
    rw [LineArrangement.isPencil_iff]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · refine ⟨mkPoint 0 0, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact Fin.elim0 i
    · have hn1 : n = 1 := by omega
      subst hn1
      refine ⟨mkPoint 0 (f 0 0), ?_⟩
      rintro _ ⟨i, rfl⟩
      rw [Fin.eq_zero i]
      rfl
  have h3 := LineArrangement.three_le_ncard_of_not_isPencil
    hf.1.isLineArrangement hcard hf.2
  rwa [hf.1.ncard_pseudolineFamily] at h3

/-- In a nontrivial Euclidean pseudoline arrangement, every pseudoline contains at least `2`
distinct vertices. -/
theorem IsNontrivialEuclideanArrangement.two_le_ncard_vertices_inter
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsNontrivialEuclideanArrangement f) (i : Fin n) :
    2 ≤ (LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard := by
  have h3 := hf.three_le
  have hcard : 2 ≤ (pseudolineFamily f).ncard := by
    rw [hf.1.ncard_pseudolineFamily]
    omega
  exact LineArrangement.two_le_ncard_vertices_inter_of_not_isPencil
    (finite_pseudolineFamily f) hf.1.isLineArrangement hcard hf.2
    (pseudolineGraph_mem_pseudolineFamily f i)

/-- In a nontrivial Euclidean pseudoline arrangement, for every `i : Fin n` there exists a vertex
`ξ ∈ LineArrangement.vertices (pseudolineFamily f)` not lying on `pseudolineGraph (f i)`. -/
theorem IsNontrivialEuclideanArrangement.exists_notMem_pseudolineGraph
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsNontrivialEuclideanArrangement f) (i : Fin n) :
    ∃ ξ ∈ LineArrangement.vertices (pseudolineFamily f), ξ ∉ pseudolineGraph (f i) := by
  have h3 := hf.three_le
  have hcard : 2 ≤ (pseudolineFamily f).ncard := by
    rw [hf.1.ncard_pseudolineFamily]
    omega
  exact LineArrangement.exists_mem_vertices_notMem_of_not_isPencil
    hf.1.isLineArrangement hcard hf.2 (pseudolineGraph_mem_pseudolineFamily f i)

/-- In a nontrivial Euclidean pseudoline arrangement, every point `p` has multiplicity at most
`n - 1` (`multiplicity + 1 ≤ n`). -/
theorem IsNontrivialEuclideanArrangement.multiplicity_add_one_le
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsNontrivialEuclideanArrangement f)
    (p : EuclideanSpace ℝ (Fin 2)) :
    LineArrangement.multiplicity (pseudolineFamily f) p + 1 ≤ n := by
  simpa only [hf.1.ncard_pseudolineFamily] using
    LineArrangement.multiplicity_add_one_le_ncard_of_not_isPencil
      (finite_pseudolineFamily f) hf.2 p

/-- Dual De Bruijn–Erdős bound: every nontrivial Euclidean pseudoline arrangement of `n` curves
determines at least `n` vertices. -/
theorem IsNontrivialEuclideanArrangement.ncard_le_ncard_vertices
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsNontrivialEuclideanArrangement f) :
    n ≤ (LineArrangement.vertices (pseudolineFamily f)).ncard := by
  have h3 := hf.three_le
  have hcard : 2 ≤ (pseudolineFamily f).ncard := by
    rw [hf.1.ncard_pseudolineFamily]
    omega
  simpa only [hf.1.ncard_pseudolineFamily] using
    LineArrangement.ncard_le_ncard_vertices_of_not_isPencil
      (finite_pseudolineFamily f) hf.1.isLineArrangement hcard hf.2

/-- A Euclidean pseudoline arrangement is simple if and only if no three distinct pseudolines
share a common point. -/
theorem IsEuclideanPseudolineArrangement.isSimple_iff_no_triple
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f) :
    LineArrangement.IsSimple (pseudolineFamily f) ↔
      ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        ∀ p : EuclideanSpace ℝ (Fin 2),
          p ∈ pseudolineGraph (f i) → p ∈ pseudolineGraph (f j) →
          p ∈ pseudolineGraph (f k) → False := by
  let 𝒜 := pseudolineFamily f
  have h𝒜 : 𝒜.Finite := finite_pseudolineFamily f
  rw [LineArrangement.isSimple_iff, and_iff_right hf.isLineArrangement]
  refine ⟨fun hsimple i j k hij hik hjk p hpi hpj hpk ↦ ?_, fun hnotrip p hpV ↦ ?_⟩
  · have hpV : p ∈ LineArrangement.vertices 𝒜 := by
      rw [LineArrangement.mem_vertices_iff]
      exact ⟨pseudolineGraph (f i), pseudolineGraph_mem_pseudolineFamily f i,
        pseudolineGraph (f j), pseudolineGraph_mem_pseudolineFamily f j,
        hf.injective_pseudolineGraph.ne hij, hpi, hpj⟩
    have hmul2 := hsimple p hpV
    have hsub : ({pseudolineGraph (f i), pseudolineGraph (f j), pseudolineGraph (f k)} :
        Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ {L ∈ 𝒜 | p ∈ L} := by
      rintro L (rfl | rfl | rfl)
      · exact ⟨pseudolineGraph_mem_pseudolineFamily f i, hpi⟩
      · exact ⟨pseudolineGraph_mem_pseudolineFamily f j, hpj⟩
      · exact ⟨pseudolineGraph_mem_pseudolineFamily f k, hpk⟩
    have h3 : ({pseudolineGraph (f i), pseudolineGraph (f j), pseudolineGraph (f k)} :
        Set (Set (EuclideanSpace ℝ (Fin 2)))).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨_, _, _,
        hf.injective_pseudolineGraph.ne hij,
        hf.injective_pseudolineGraph.ne hik,
        hf.injective_pseudolineGraph.ne hjk, rfl⟩
    have hle := Set.ncard_le_ncard hsub (h𝒜.subset (Set.sep_subset _ _))
    rw [h3, ← LineArrangement.multiplicity_def, hmul2] at hle
    omega
  · have h2le : 2 ≤ LineArrangement.multiplicity 𝒜 p :=
      (LineArrangement.mem_vertices_iff_two_le_multiplicity h𝒜).mp hpV
    refine le_antisymm ?_ h2le
    by_contra hgt
    rw [LineArrangement.multiplicity_def] at hgt h2le
    have h2lt : 2 < ({L ∈ pseudolineFamily f | p ∈ L}).ncard := by omega
    obtain ⟨L₁, hL₁, L₂, hL₂, L₃, hL₃, h12, h13, h23⟩ :=
      (Set.two_lt_ncard ((finite_pseudolineFamily f).subset (Set.sep_subset _ _))).mp h2lt
    obtain ⟨⟨i, rfl⟩, hpi⟩ := hL₁
    obtain ⟨⟨j, rfl⟩, hpj⟩ := hL₂
    obtain ⟨⟨k, rfl⟩, hpk⟩ := hL₃
    exact hnotrip i j k (fun h ↦ h12 (congrArg (fun idx ↦ pseudolineGraph (f idx)) h))
      (fun h ↦ h13 (congrArg (fun idx ↦ pseudolineGraph (f idx)) h))
      (fun h ↦ h23 (congrArg (fun idx ↦ pseudolineGraph (f idx)) h)) p hpi hpj hpk

/-- In a simple Euclidean pseudoline arrangement of `n` curves, the total number of crossing
vertices is `n.choose 2`. -/
theorem IsEuclideanPseudolineArrangement.ncard_vertices_eq_choose_two_of_isSimple
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    (hsimple : LineArrangement.IsSimple (pseudolineFamily f)) :
    (LineArrangement.vertices (pseudolineFamily f)).ncard = n.choose 2 := by
  simpa only [hf.ncard_pseudolineFamily] using
    (LineArrangement.isSimple_iff_ncard_vertices_eq_choose_two
      (finite_pseudolineFamily f) hf.isLineArrangement).mp hsimple

/-- In a simple Euclidean pseudoline arrangement of `n` curves, every pseudoline contains
precisely `n - 1` crossing vertices. -/
theorem IsEuclideanPseudolineArrangement.ncard_vertices_inter_eq_of_isSimple
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    (hsimple : LineArrangement.IsSimple (pseudolineFamily f)) (i : Fin n) :
    (LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard = n - 1 := by
  let 𝒜 := pseudolineFamily f
  let L₀ := pseudolineGraph (f i)
  have h𝒜 : 𝒜.Finite := finite_pseudolineFamily f
  have harr : LineArrangement.IsLineArrangement 𝒜 := hf.isLineArrangement
  have hL₀ : L₀ ∈ 𝒜 := pseudolineGraph_mem_pseudolineFamily f i
  have hT : (LineArrangement.vertices 𝒜 ∩ L₀).Finite :=
    (LineArrangement.finite_vertices h𝒜 harr).inter_of_left L₀
  have hid := LineArrangement.ncard_sub_one_eq_finsum_multiplicity_sub_one h𝒜 harr hL₀
  rw [hf.ncard_pseudolineFamily, finsum_mem_eq_finite_toFinset_sum _ hT] at hid
  have hsum : ∑ p ∈ hT.toFinset, (LineArrangement.multiplicity 𝒜 p - 1) =
      ∑ _ ∈ hT.toFinset, 1 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hsimple.multiplicity_eq_two (hT.mem_toFinset.mp hp).1]
  rw [hid, hsum, Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hT]

end NontrivialAndSimple

section ConcreteWitnesses

/-- Any finite family of non-parallel straight lines `x ↦ m i * x + b i` (`m` injective) forms a
Euclidean pseudoline arrangement. -/
lemma isEuclideanPseudolineArrangement_affine {n : ℕ} (m b : Fin n → ℝ)
    (hm : Function.Injective m) :
    IsEuclideanPseudolineArrangement (fun i x ↦ m i * x + b i) := by
  refine ⟨fun i ↦ (continuous_const.mul continuous_id).add continuous_const, fun i j hij ↦ ?_⟩
  have hmij : m i - m j ≠ 0 := sub_ne_zero.mpr (hm.ne hij)
  let x₀ : ℝ := -(b i - b j) / (m i - m j)
  have hx₀ : m i * x₀ + b i = m j * x₀ + b j := by
    dsimp only [x₀]
    field_simp [hmij]
    ring
  have hdiff : ∀ x : ℝ, (m i * x + b i) - (m j * x + b j) = (m i - m j) * (x - x₀) := by
    intro x
    have hsub : ((m i * x + b i) - (m j * x + b j)) -
        ((m i * x₀ + b i) - (m j * x₀ + b j)) = (m i - m j) * (x - x₀) := by ring
    linarith [hx₀, hsub]
  refine ⟨x₀, ⟨hx₀, fun x hx ↦ ?_⟩, fun y ⟨hy, _⟩ ↦ ?_⟩
  · have h1 : (m i * (x₀ + 1) + b i) - (m j * (x₀ + 1) + b j) = m i - m j := by
      rw [hdiff]
      ring
    rw [hdiff x, h1]
    have hprod : ((m i - m j) * (x - x₀)) * (x - x₀) * (m i - m j) =
        ((m i - m j) * (x - x₀)) ^ 2 := by ring
    rw [hprod]
    exact sq_pos_of_ne_zero (mul_ne_zero hmij (sub_ne_zero.mpr hx))
  · have h0 : (m i - m j) * (y - x₀) = 0 := by
      rw [← hdiff y]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hmij)

/-- Non-vacuity witness: the three lines `y = 0`, `y = x`, and `y = -x + 1` form a simple
nontrivial Euclidean pseudoline arrangement with `3` vertices. -/
theorem exists_isNontrivialEuclideanArrangement_three :
    ∃ f : Fin 3 → ℝ → ℝ,
      IsNontrivialEuclideanArrangement f ∧
        LineArrangement.IsSimple (pseudolineFamily f) ∧
        (LineArrangement.vertices (pseudolineFamily f)).ncard = 3 := by
  let m : Fin 3 → ℝ := ![0, 1, -1]
  let b : Fin 3 → ℝ := ![0, 0, 1]
  have hm : Function.Injective m := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [m] at hij ⊢ <;> norm_num at hij
  let f : Fin 3 → ℝ → ℝ := fun i x ↦ m i * x + b i
  have hf : IsEuclideanPseudolineArrangement f := isEuclideanPseudolineArrangement_affine m b hm
  have hnotrip : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ∀ p : EuclideanSpace ℝ (Fin 2),
        p ∈ pseudolineGraph (f i) → p ∈ pseudolineGraph (f j) →
        p ∈ pseudolineGraph (f k) → False := by
    intro i j k hij hik hjk p hpi hpj hpk
    simp only [mem_pseudolineGraph_iff, f] at hpi hpj hpk
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals first
      | exact absurd rfl hij
      | exact absurd rfl hik
      | exact absurd rfl hjk
      | (simp only [m, b] at hpi hpj hpk; norm_num at hpi hpj hpk; linarith)
  have hsimple : LineArrangement.IsSimple (pseudolineFamily f) :=
    hf.isSimple_iff_no_triple.mpr hnotrip
  have hvcard : (LineArrangement.vertices (pseudolineFamily f)).ncard = 3 := by
    rw [hf.ncard_vertices_eq_choose_two_of_isSimple hsimple]
    decide
  have hnp : ¬ LineArrangement.IsPencil (pseudolineFamily f) := by
    rw [LineArrangement.isPencil_iff_ncard_vertices_eq_one
      (finite_pseudolineFamily f) hf.isLineArrangement
      (by rw [hf.ncard_pseudolineFamily]; decide), hvcard]
    decide
  exact ⟨f, ⟨hf, hnp⟩, hsimple, hvcard⟩

/-- Separation witness: the three concurrent lines `y = 0`, `y = x`, and `y = -x` through `(0, 0)`
form a Euclidean pseudoline arrangement that is a concurrent pencil. -/
theorem exists_isPencil_euclideanArrangement_three :
    ∃ f : Fin 3 → ℝ → ℝ,
      IsEuclideanPseudolineArrangement f ∧ LineArrangement.IsPencil (pseudolineFamily f) := by
  let m : Fin 3 → ℝ := ![0, 1, -1]
  let b : Fin 3 → ℝ := ![0, 0, 0]
  have hm : Function.Injective m := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [m] at hij ⊢ <;> norm_num at hij
  let f : Fin 3 → ℝ → ℝ := fun i x ↦ m i * x + b i
  have hf : IsEuclideanPseudolineArrangement f := isEuclideanPseudolineArrangement_affine m b hm
  refine ⟨f, hf, ?_⟩
  rw [LineArrangement.isPencil_iff]
  refine ⟨mkPoint 0 0, ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [mkPoint_mem_pseudolineGraph_iff]
  fin_cases i <;> simp [f, m, b]

/-- Negative witness: two parallel horizontal lines `y = 0` and `y = 1` do not form a Euclidean
pseudoline arrangement. -/
theorem exists_not_isEuclideanPseudolineArrangement_two :
    ∃ f : Fin 2 → ℝ → ℝ, ¬ IsEuclideanPseudolineArrangement f := by
  let f : Fin 2 → ℝ → ℝ := ![fun _ ↦ 0, fun _ ↦ 1]
  refine ⟨f, fun hf ↦ ?_⟩
  obtain ⟨x₀, ⟨hx₀, _⟩, _⟩ := hf.existsUnique_crossing (i := 0) (j := 1) (by decide)
  change (0 : ℝ) = 1 at hx₀
  norm_num at hx₀

end ConcreteWitnesses

end Papers.arxiv_2204_06101

end
