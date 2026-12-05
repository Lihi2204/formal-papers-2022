module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, Bharat Kumar, Deepmala, A. K.
   Das, "Solution of Tensor Complementarity Problem Using Homotopy Function", arXiv:2205.02042,
   https://arxiv.org/abs/2205.02042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.TensorSymmetrization
public import PaperLib.Optimization.Complementarity.Copositive
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# State Space, Orthant Domains, and Homotopy Function for Tensor Complementarity Problems

Core definitions and foundational properties for the interior-point homotopy continuation method
applied to the Tensor Complementarity Problem `TCP(A, q)` (`arXiv:2205.02042`, Section 3):

1. **State space and orthant domains**: `StateSpace ι` representing `v = (x, w, z₁, z₂)` in
   `(ι → ℝ)⁴`, the positive and nonnegative orthant pairs `orthantPosPair ι` (`𝓕`) and
   `orthantNonnegPair ι` (`𝓕̄`), and the four-block interior domain `interiorDomain ι` (`𝓕₁`),
   closure domain `closureDomain ι` (`𝓕̄₁`), and boundary `frontierDomain ι` (`∂𝓕₁`), together
   with openness, closedness, closure, frontier, and nonemptiness results.
2. **Homotopy function `H(v, v^{(0)}, μ)`**: component maps `homotopyFun₁`, `homotopyFun₂`,
   `homotopyFun₃`, `homotopyFun₄` and combined map `homotopyFun`, evaluation and unique-root
   characterization at `μ = 1` on `interiorDomain ι`, and `C^∞` joint smoothness.
3. **Zero locus and limit system**: `homotopyZeroSet` (`H_{v^{(0)}}⁻¹(0) ∩ (𝓕₁ × (0, 1])`)
   and `limitSystem` (the `μ = 0` limit system), together with equivalence with
   `homotopyFun m A q v v₀ 0 = 0`.
-/

public section

open Filter Matrix Set
open scoped ContDiff Topology

namespace Papers.arxiv_2205_02042

/-! ### Part 1: State Space and Orthant Domains -/

section Domains

/-- Four-block state space `(ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)` representing
`v = (x, w, z₁, z₂)`, with projections `v.1 = x`, `v.2.1 = w`, `v.2.2.1 = z₁`, and
`v.2.2.2 = z₂`. -/
abbrev StateSpace (ι : Type*) := (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

/-- Positive orthant pair `𝓕 = {(x, w) : x > 0, w > 0}`. -/
def orthantPosPair (ι : Type*) : Set ((ι → ℝ) × (ι → ℝ)) :=
  Complementarity.posOrthant ι ×ˢ Complementarity.posOrthant ι

/-- Definitional expansion of `orthantPosPair`. -/
theorem orthantPosPair_def (ι : Type*) :
    orthantPosPair ι = {p | (∀ i, 0 < p.1 i) ∧ (∀ i, 0 < p.2 i)} := by
  ext p; simp [orthantPosPair]

/-- Membership characterization for `orthantPosPair`. -/
@[simp]
theorem mem_orthantPosPair {ι : Type*} {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ orthantPosPair ι ↔ (∀ i, 0 < p.1 i) ∧ (∀ i, 0 < p.2 i) := by
  simp [orthantPosPair]

/-- Nonnegative orthant pair `𝓕̄ = {(x, w) : x ≥ 0, w ≥ 0}`. -/
def orthantNonnegPair (ι : Type*) : Set ((ι → ℝ) × (ι → ℝ)) :=
  Complementarity.nonnegOrthant ι ×ˢ Complementarity.nonnegOrthant ι

/-- Definitional expansion of `orthantNonnegPair`. -/
theorem orthantNonnegPair_def (ι : Type*) :
    orthantNonnegPair ι = {p | (∀ i, 0 ≤ p.1 i) ∧ (∀ i, 0 ≤ p.2 i)} := by
  ext p; simp [orthantNonnegPair]

/-- Membership characterization for `orthantNonnegPair`. -/
@[simp]
theorem mem_orthantNonnegPair {ι : Type*} {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ orthantNonnegPair ι ↔ (∀ i, 0 ≤ p.1 i) ∧ (∀ i, 0 ≤ p.2 i) := by
  simp [orthantNonnegPair]

/-- Strictly positive four-block interior domain `𝓕₁ = 𝓕 × ℝ₊₊ⁿ × ℝ₊₊ⁿ`. -/
def interiorDomain (ι : Type*) : Set (StateSpace ι) :=
  Complementarity.posOrthant ι ×ˢ Complementarity.posOrthant ι ×ˢ
    Complementarity.posOrthant ι ×ˢ Complementarity.posOrthant ι

/-- Definitional expansion of `interiorDomain`. -/
theorem interiorDomain_def (ι : Type*) :
    interiorDomain ι =
      {v | (∀ i, 0 < v.1 i) ∧ (∀ i, 0 < v.2.1 i) ∧
        (∀ i, 0 < v.2.2.1 i) ∧ (∀ i, 0 < v.2.2.2 i)} := by
  ext v; simp [interiorDomain]

/-- Membership characterization for `interiorDomain`. -/
@[simp]
theorem mem_interiorDomain {ι : Type*} {v : StateSpace ι} :
    v ∈ interiorDomain ι ↔
      (∀ i, 0 < v.1 i) ∧ (∀ i, 0 < v.2.1 i) ∧ (∀ i, 0 < v.2.2.1 i) ∧ (∀ i, 0 < v.2.2.2 i) := by
  simp [interiorDomain]

/-- Nonnegative four-block closure domain `𝓕̄₁ = 𝓕̄ × ℝ₊ⁿ × ℝ₊ⁿ`. -/
def closureDomain (ι : Type*) : Set (StateSpace ι) :=
  Complementarity.nonnegOrthant ι ×ˢ Complementarity.nonnegOrthant ι ×ˢ
    Complementarity.nonnegOrthant ι ×ˢ Complementarity.nonnegOrthant ι

/-- Definitional expansion of `closureDomain`. -/
theorem closureDomain_def (ι : Type*) :
    closureDomain ι =
      {v | (∀ i, 0 ≤ v.1 i) ∧ (∀ i, 0 ≤ v.2.1 i) ∧
        (∀ i, 0 ≤ v.2.2.1 i) ∧ (∀ i, 0 ≤ v.2.2.2 i)} := by
  ext v; simp [closureDomain]

/-- Membership characterization for `closureDomain`. -/
@[simp]
theorem mem_closureDomain {ι : Type*} {v : StateSpace ι} :
    v ∈ closureDomain ι ↔
      (∀ i, 0 ≤ v.1 i) ∧ (∀ i, 0 ≤ v.2.1 i) ∧ (∀ i, 0 ≤ v.2.2.1 i) ∧ (∀ i, 0 ≤ v.2.2.2 i) := by
  simp [closureDomain]

/-- Boundary `∂𝓕₁` of `closureDomain ι`. -/
def frontierDomain (ι : Type*) : Set (StateSpace ι) :=
  frontier (closureDomain ι)

/-- Definitional expansion of `frontierDomain`. -/
theorem frontierDomain_def (ι : Type*) :
    frontierDomain ι = frontier (closureDomain ι) := by
  rfl

/-- The strictly positive domain `interiorDomain ι` is contained in `closureDomain ι`. -/
theorem interiorDomain_subset_closureDomain {ι : Type*} :
    interiorDomain ι ⊆ closureDomain ι := by
  rintro v ⟨h1, h2, h3, h4⟩
  exact ⟨fun i ↦ le_of_lt (h1 i), fun i ↦ le_of_lt (h2 i),
    fun i ↦ le_of_lt (h3 i), fun i ↦ le_of_lt (h4 i)⟩

private lemma isOpen_posOrthant {ι : Type*} [Finite ι] :
    IsOpen (Complementarity.posOrthant ι) := by
  have hpi : Complementarity.posOrthant ι = Set.pi Set.univ fun _ ↦ Set.Ioi (0 : ℝ) := by
    ext u; simp
  rw [hpi]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

/-- When `ι` is finite, `interiorDomain ι` is open in the product topology. -/
theorem isOpen_interiorDomain {ι : Type*} [Finite ι] : IsOpen (interiorDomain ι) :=
  isOpen_posOrthant.prod (isOpen_posOrthant.prod (isOpen_posOrthant.prod isOpen_posOrthant))

/-- `closureDomain ι` is closed in the product topology. -/
theorem isClosed_closureDomain {ι : Type*} : IsClosed (closureDomain ι) :=
  Complementarity.isClosed_nonnegOrthant.prod
    (Complementarity.isClosed_nonnegOrthant.prod
      (Complementarity.isClosed_nonnegOrthant.prod Complementarity.isClosed_nonnegOrthant))

/-- The topological closure of `interiorDomain ι` equals `closureDomain ι`. -/
theorem closure_interiorDomain_eq {ι : Type*} :
    closure (interiorDomain ι) = closureDomain ι := by
  refine Subset.antisymm
    (closure_minimal interiorDomain_subset_closureDomain isClosed_closureDomain) ?_
  rintro v ⟨h1, h2, h3, h4⟩
  let seq : ℕ → StateSpace ι := fun n ↦
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    (fun i ↦ v.1 i + δ, fun i ↦ v.2.1 i + δ, fun i ↦ v.2.2.1 i + δ, fun i ↦ v.2.2.2 i + δ)
  have hmem : ∀ n : ℕ, seq n ∈ interiorDomain ι := fun n ↦ by
    have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨fun i ↦ add_pos_of_nonneg_of_pos (h1 i) hδ,
      fun i ↦ add_pos_of_nonneg_of_pos (h2 i) hδ,
      fun i ↦ add_pos_of_nonneg_of_pos (h3 i) hδ,
      fun i ↦ add_pos_of_nonneg_of_pos (h4 i) hδ⟩
  have hlim_coord : ∀ u : ι → ℝ,
      Tendsto (fun n : ℕ ↦ fun i : ι ↦ u i + 1 / ((n : ℝ) + 1)) atTop (𝓝 u) := fun u ↦ by
    rw [tendsto_pi_nhds]
    intro i
    simpa using (tendsto_const_nhds (x := u i)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto seq atTop (𝓝 v) :=
    (hlim_coord v.1).prodMk_nhds ((hlim_coord v.2.1).prodMk_nhds
      ((hlim_coord v.2.2.1).prodMk_nhds (hlim_coord v.2.2.2)))
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

/-- The topological interior of `closureDomain ι` equals `interiorDomain ι`. -/
theorem interior_closureDomain_eq {ι : Type*} [Finite ι] :
    interior (closureDomain ι) = interiorDomain ι := by
  classical
  refine Subset.antisymm ?_
    (interior_maximal interiorDomain_subset_closureDomain isOpen_interiorDomain)
  intro v hv
  rw [mem_interior_iff_mem_nhds, nhds_prod_eq, Filter.mem_prod_iff] at hv
  rcases hv with ⟨U1, hU1, U234, hU234, hsub1⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU234
  rcases hU234 with ⟨U2, hU2, U34, hU34, hsub2⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU34
  rcases hU34 with ⟨U3, hU3, U4, hU4, hsub3⟩
  have hpos_coord : ∀ (u : ι → ℝ) {U : Set (ι → ℝ)},
      U ∈ 𝓝 u → (∀ w ∈ U, ∀ i, 0 ≤ w i) → ∀ i, 0 < u i := by
    intro u U hU hnonneg i
    rw [nhds_pi, Filter.mem_pi] at hU
    rcases hU with ⟨I, -, t, ht, hsubU⟩
    rcases Metric.mem_nhds_iff.mp (ht i) with ⟨ε, hε, hball⟩
    by_contra hle
    push Not at hle
    let w : ι → ℝ := Function.update u i (u i - ε / 2)
    have hwU : w ∈ U := by
      apply hsubU
      intro j _
      by_cases hji : j = i
      · subst hji
        simp only [w, Function.update_self]
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
        linarith
      · simp only [w, Function.update_of_ne hji]
        exact mem_of_mem_nhds (ht j)
    have hw0 := hnonneg w hwU i
    simp only [w, Function.update_self] at hw0
    linarith
  refine ⟨hpos_coord v.1 hU1 (fun w hw ↦
      (@hsub1 (w, v.2.1, v.2.2.1, v.2.2.2) ⟨hw, hsub2 ⟨mem_of_mem_nhds hU2,
        hsub3 ⟨mem_of_mem_nhds hU3, mem_of_mem_nhds hU4⟩⟩⟩).1),
    hpos_coord v.2.1 hU2 (fun w hw ↦
      (@hsub1 (v.1, w, v.2.2.1, v.2.2.2) ⟨mem_of_mem_nhds hU1, hsub2 ⟨hw,
        hsub3 ⟨mem_of_mem_nhds hU3, mem_of_mem_nhds hU4⟩⟩⟩).2.1),
    hpos_coord v.2.2.1 hU3 (fun w hw ↦
      (@hsub1 (v.1, v.2.1, w, v.2.2.2) ⟨mem_of_mem_nhds hU1, hsub2 ⟨mem_of_mem_nhds hU2,
        hsub3 ⟨hw, mem_of_mem_nhds hU4⟩⟩⟩).2.2.1),
    hpos_coord v.2.2.2 hU4 (fun w hw ↦
      (@hsub1 (v.1, v.2.1, v.2.2.1, w) ⟨mem_of_mem_nhds hU1, hsub2 ⟨mem_of_mem_nhds hU2,
        hsub3 ⟨mem_of_mem_nhds hU3, hw⟩⟩⟩).2.2.2)⟩

/-- The frontier of `interiorDomain ι` equals `closureDomain ι \ interiorDomain ι`. -/
theorem frontier_interiorDomain_eq {ι : Type*} [Finite ι] :
    frontier (interiorDomain ι) = closureDomain ι \ interiorDomain ι := by
  rw [frontier, closure_interiorDomain_eq, isOpen_interiorDomain.interior_eq]

/-- The boundary `frontierDomain ι` of `closureDomain ι` equals
`closureDomain ι \ interiorDomain ι`. -/
theorem frontierDomain_eq {ι : Type*} [Finite ι] :
    frontierDomain ι = closureDomain ι \ interiorDomain ι := by
  rw [frontierDomain_def, frontier, isClosed_closureDomain.closure_eq, interior_closureDomain_eq]

/-- `interiorDomain ι` is nonempty, witnessed by `(1, 1, 1, 1)`. -/
theorem nonempty_interiorDomain {ι : Type*} : (interiorDomain ι).Nonempty :=
  ⟨(fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1),
    ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩⟩

end Domains

/-! ### Part 2: Homotopy Function `H(v, v^{(0)}, μ)` -/

section HomotopyFun

/-- First block component of the homotopy mapping `H(v, v^{(0)}, μ)`:
`(1 - μ)(w - z₁ + (m - 1)(Â x^{m - 2})ᵀ (x - z₂)) + μ(x - x^{(0)})`. -/
noncomputable def homotopyFun₁ (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (v v₀ : StateSpace ι) (μ : ℝ) : ι → ℝ :=
  ((1 - μ) • (v.2.1 - v.2.2.1 +
      ((m : ℝ) - 1) •
        ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v.1)ᵀ *ᵥ
          (v.1 - v.2.2.2)))) +
    μ • (v.1 - v₀.1)

/-- Second block component of the homotopy mapping `H(v, v^{(0)}, μ)`:
`Z₁ x - μ Z₁^{(0)} x^{(0)}`. -/
def homotopyFun₂ {ι : Type*} (v v₀ : StateSpace ι) (μ : ℝ) : ι → ℝ :=
  fun i ↦ v.2.2.1 i * v.1 i - μ * (v₀.2.2.1 i * v₀.1 i)

/-- Third block component of the homotopy mapping `H(v, v^{(0)}, μ)`:
`Z₂ w - μ Z₂^{(0)} w^{(0)} + (1 - μ) X w`. -/
def homotopyFun₃ {ι : Type*} (v v₀ : StateSpace ι) (μ : ℝ) : ι → ℝ :=
  fun i ↦ v.2.2.2 i * v.2.1 i - μ * (v₀.2.2.2 i * v₀.2.1 i) + (1 - μ) * (v.1 i * v.2.1 i)

/-- Fourth block component of the homotopy mapping `H(v, v^{(0)}, μ)`:
`w - (1 - μ)(A x^{m - 1} + q) - μ w^{(0)}`. -/
def homotopyFun₄ (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v v₀ : StateSpace ι) (μ : ℝ) : ι → ℝ :=
  v.2.1 - (1 - μ) • (@Complementarity.tensorMulVec m ι ℝ _ _ A v.1 + q) - μ • v₀.2.1

/-- The four-block interior-point homotopy function `H(v, v^{(0)}, μ)` on `StateSpace ι`. -/
noncomputable def homotopyFun (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v v₀ : StateSpace ι) (μ : ℝ) : StateSpace ι :=
  (homotopyFun₁ m A v v₀ μ, homotopyFun₂ v v₀ μ, homotopyFun₃ v v₀ μ, homotopyFun₄ m A q v v₀ μ)

/-- Definitional expansion of `homotopyFun₁`. -/
theorem homotopyFun₁_def (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (v v₀ : StateSpace ι) (μ : ℝ) :
    homotopyFun₁ m A v v₀ μ =
      ((1 - μ) • (v.2.1 - v.2.2.1 +
          ((m : ℝ) - 1) •
            ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v.1)ᵀ *ᵥ
              (v.1 - v.2.2.2)))) +
        μ • (v.1 - v₀.1) := by
  rfl

/-- Definitional expansion of `homotopyFun₂`. -/
theorem homotopyFun₂_def {ι : Type*} (v v₀ : StateSpace ι) (μ : ℝ) :
    homotopyFun₂ v v₀ μ = fun i ↦ v.2.2.1 i * v.1 i - μ * (v₀.2.2.1 i * v₀.1 i) := by
  rfl

/-- Definitional expansion of `homotopyFun₃`. -/
theorem homotopyFun₃_def {ι : Type*} (v v₀ : StateSpace ι) (μ : ℝ) :
    homotopyFun₃ v v₀ μ =
      fun i ↦ v.2.2.2 i * v.2.1 i - μ * (v₀.2.2.2 i * v₀.2.1 i) + (1 - μ) * (v.1 i * v.2.1 i) := by
  rfl

/-- Definitional expansion of `homotopyFun₄`. -/
theorem homotopyFun₄_def (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v v₀ : StateSpace ι) (μ : ℝ) :
    homotopyFun₄ m A q v v₀ μ =
      v.2.1 - (1 - μ) • (Complementarity.tensorMulVec A v.1 + q) - μ • v₀.2.1 := by
  rfl

/-- Definitional expansion of `homotopyFun`. -/
theorem homotopyFun_def (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v v₀ : StateSpace ι) (μ : ℝ) :
    homotopyFun m A q v v₀ μ =
      (homotopyFun₁ m A v v₀ μ, homotopyFun₂ v v₀ μ,
        homotopyFun₃ v v₀ μ, homotopyFun₄ m A q v v₀ μ) := by
  rfl

/-- Coordinate evaluation of `homotopyFun₁`. -/
@[simp]
theorem homotopyFun₁_apply (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (v v₀ : StateSpace ι) (μ : ℝ) (i : ι) :
    homotopyFun₁ m A v v₀ μ i =
      (1 - μ) * (v.2.1 i - v.2.2.1 i +
          ((m : ℝ) - 1) *
            ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v.1)ᵀ *ᵥ
              (v.1 - v.2.2.2)) i) +
        μ * (v.1 i - v₀.1 i) := by
  rfl

/-- Coordinate evaluation of `homotopyFun₂`. -/
@[simp]
theorem homotopyFun₂_apply {ι : Type*} (v v₀ : StateSpace ι) (μ : ℝ) (i : ι) :
    homotopyFun₂ v v₀ μ i = v.2.2.1 i * v.1 i - μ * (v₀.2.2.1 i * v₀.1 i) := by
  rfl

/-- Coordinate evaluation of `homotopyFun₃`. -/
@[simp]
theorem homotopyFun₃_apply {ι : Type*} (v v₀ : StateSpace ι) (μ : ℝ) (i : ι) :
    homotopyFun₃ v v₀ μ i =
      v.2.2.2 i * v.2.1 i - μ * (v₀.2.2.2 i * v₀.2.1 i) + (1 - μ) * (v.1 i * v.2.1 i) := by
  rfl

/-- Coordinate evaluation of `homotopyFun₄`. -/
@[simp]
theorem homotopyFun₄_apply (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v v₀ : StateSpace ι) (μ : ℝ) (i : ι) :
    homotopyFun₄ m A q v v₀ μ i =
      v.2.1 i - (1 - μ) * (Complementarity.tensorMulVec A v.1 i + q i) - μ * v₀.2.1 i := by
  rfl

/-- First block projection of `homotopyFun`. -/
@[simp]
theorem fst_homotopyFun (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v v₀ : StateSpace ι) (μ : ℝ) :
    (homotopyFun m A q v v₀ μ).1 = homotopyFun₁ m A v v₀ μ := by
  rfl

/-- Second block projection of `homotopyFun`. -/
@[simp]
theorem fst_snd_homotopyFun (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v v₀ : StateSpace ι) (μ : ℝ) :
    (homotopyFun m A q v v₀ μ).2.1 = homotopyFun₂ v v₀ μ := by
  rfl

/-- Third block projection of `homotopyFun`. -/
@[simp]
theorem fst_snd_snd_homotopyFun (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v v₀ : StateSpace ι) (μ : ℝ) :
    (homotopyFun m A q v v₀ μ).2.2.1 = homotopyFun₃ v v₀ μ := by
  rfl

/-- Fourth block projection of `homotopyFun`. -/
@[simp]
theorem snd_snd_snd_homotopyFun (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v v₀ : StateSpace ι) (μ : ℝ) :
    (homotopyFun m A q v v₀ μ).2.2.2 = homotopyFun₄ m A q v v₀ μ := by
  rfl

/-- Equivalence between `homotopyFun m A q v v₀ μ = 0` and vanishing of all four components. -/
theorem homotopyFun_eq_zero_iff (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v v₀ : StateSpace ι) (μ : ℝ) :
    homotopyFun m A q v v₀ μ = 0 ↔
      homotopyFun₁ m A v v₀ μ = 0 ∧
        homotopyFun₂ v v₀ μ = 0 ∧
        homotopyFun₃ v v₀ μ = 0 ∧
        homotopyFun₄ m A q v v₀ μ = 0 := by
  simp [homotopyFun_def, Prod.ext_iff]

/-- Evaluation of `homotopyFun` at `μ = 1`. -/
theorem homotopyFun_one (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v v₀ : StateSpace ι) :
    homotopyFun m A q v v₀ 1 =
      (v.1 - v₀.1,
        fun i ↦ v.2.2.1 i * v.1 i - v₀.2.2.1 i * v₀.1 i,
        fun i ↦ v.2.2.2 i * v.2.1 i - v₀.2.2.2 i * v₀.2.1 i,
        v.2.1 - v₀.2.1) := by
  rw [homotopyFun_def]
  refine Prod.ext (funext fun i ↦ ?_)
    (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))) <;>
    simp

/-- At `μ = 1`, `v = v₀` is a zero of `homotopyFun m A q · v₀ 1`. -/
theorem homotopyFun_self_one (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v₀ : StateSpace ι) :
    homotopyFun m A q v₀ v₀ 1 = 0 := by
  rw [homotopyFun_one]
  refine Prod.ext (funext fun i ↦ ?_)
    (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))) <;>
    simp

/-- For `v₀ ∈ interiorDomain ι`, `v = v₀` is the unique root of `homotopyFun m A q v v₀ 1 = 0`. -/
theorem homotopyFun_one_eq_zero_iff (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) (v : StateSpace ι) :
    homotopyFun m A q v v₀ 1 = 0 ↔ v = v₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ homotopyFun_self_one m A q v₀⟩
  rw [homotopyFun_one, Prod.ext_iff, Prod.ext_iff, Prod.ext_iff] at h
  rcases h with ⟨hx, hz1, hz2, hw⟩
  have hx' : v.1 = v₀.1 := sub_eq_zero.mp hx
  have hw' : v.2.1 = v₀.2.1 := sub_eq_zero.mp hw
  have hz1' : v.2.2.1 = v₀.2.2.1 := funext fun i ↦ by
    have hi : v.2.2.1 i * v.1 i - v₀.2.2.1 i * v₀.1 i = 0 := congrFun hz1 i
    rw [hx', sub_eq_zero] at hi
    exact mul_right_cancel₀ (ne_of_gt (hv₀.1 i)) hi
  have hz2' : v.2.2.2 = v₀.2.2.2 := funext fun i ↦ by
    have hi : v.2.2.2 i * v.2.1 i - v₀.2.2.2 i * v₀.2.1 i = 0 := congrFun hz2 i
    rw [hw', sub_eq_zero] at hi
    exact mul_right_cancel₀ (ne_of_gt (hv₀.2.1 i)) hi
  exact Prod.ext hx' (Prod.ext hw' (Prod.ext hz1' hz2'))

private abbrev HomotopyArgs (ι : Type*) := StateSpace ι × StateSpace ι × ℝ

private def projX (ι : Type*) : HomotopyArgs ι →L[ℝ] (ι → ℝ) :=
  (ContinuousLinearMap.fst ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))).comp
    (ContinuousLinearMap.fst ℝ (StateSpace ι) (StateSpace ι × ℝ))

private def projW (ι : Type*) : HomotopyArgs ι →L[ℝ] (ι → ℝ) :=
  (ContinuousLinearMap.fst ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))).comp
      (ContinuousLinearMap.fst ℝ (StateSpace ι) (StateSpace ι × ℝ)))

private def projZ₁ (ι : Type*) : HomotopyArgs ι →L[ℝ] (ι → ℝ) :=
  (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).comp
      ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))).comp
        (ContinuousLinearMap.fst ℝ (StateSpace ι) (StateSpace ι × ℝ))))

private def projZ₂ (ι : Type*) : HomotopyArgs ι →L[ℝ] (ι → ℝ) :=
  (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).comp
      ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))).comp
        (ContinuousLinearMap.fst ℝ (StateSpace ι) (StateSpace ι × ℝ))))

private def projX₀ (ι : Type*) : HomotopyArgs ι →L[ℝ] (ι → ℝ) :=
  (ContinuousLinearMap.fst ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))).comp
    ((ContinuousLinearMap.fst ℝ (StateSpace ι) ℝ).comp
      (ContinuousLinearMap.snd ℝ (StateSpace ι) (StateSpace ι × ℝ)))

private def projW₀ (ι : Type*) : HomotopyArgs ι →L[ℝ] (ι → ℝ) :=
  (ContinuousLinearMap.fst ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))).comp
      ((ContinuousLinearMap.fst ℝ (StateSpace ι) ℝ).comp
        (ContinuousLinearMap.snd ℝ (StateSpace ι) (StateSpace ι × ℝ))))

private def projZ₁₀ (ι : Type*) : HomotopyArgs ι →L[ℝ] (ι → ℝ) :=
  (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).comp
      ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))).comp
        ((ContinuousLinearMap.fst ℝ (StateSpace ι) ℝ).comp
          (ContinuousLinearMap.snd ℝ (StateSpace ι) (StateSpace ι × ℝ)))))

private def projZ₂₀ (ι : Type*) : HomotopyArgs ι →L[ℝ] (ι → ℝ) :=
  (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).comp
      ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))).comp
        ((ContinuousLinearMap.fst ℝ (StateSpace ι) ℝ).comp
          (ContinuousLinearMap.snd ℝ (StateSpace ι) (StateSpace ι × ℝ)))))

private def projMu (ι : Type*) : HomotopyArgs ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (StateSpace ι) ℝ).comp
    (ContinuousLinearMap.snd ℝ (StateSpace ι) (StateSpace ι × ℝ))

private lemma contDiff_coord {ι : Type*} [Fintype ι]
    (L : HomotopyArgs ι →L[ℝ] (ι → ℝ)) (i : ι) :
    ContDiff ℝ ∞ (fun p : HomotopyArgs ι ↦ L p i) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp L).contDiff

/-- Joint `C^∞` smoothness of `(v, v₀, μ) ↦ homotopyFun m A q v v₀ μ` over `ℝ`. -/
theorem contDiff_homotopyFun (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ) :
    ContDiff ℝ ∞ (fun p : StateSpace ι × StateSpace ι × ℝ ↦ homotopyFun m A q p.1 p.2.1 p.2.2) := by
  have h1 : ContDiff ℝ ∞
      (fun p : HomotopyArgs ι ↦ homotopyFun₁ m A p.1 p.2.1 p.2.2) := by
    rw [contDiff_pi]
    intro i
    simp only [homotopyFun₁_apply, mulVec, dotProduct, Matrix.transpose_apply]
    have hmu : ContDiff ℝ ∞ (fun p : HomotopyArgs ι ↦ projMu ι p) := (projMu ι).contDiff
    have h1mu : ContDiff ℝ ∞ (fun p : HomotopyArgs ι ↦ 1 - projMu ι p) :=
      contDiff_const.sub hmu
    have hmat_sum : ContDiff ℝ ∞ (fun p : HomotopyArgs ι ↦
        ∑ j : ι, Complementarity.tensorMulMat (Complementarity.partialSymmetrize A)
          (projX ι p) j i * (projX ι p j - projZ₂ ι p j)) := by
      refine ContDiff.sum fun j _ ↦ ?_
      have hmat : ContDiff ℝ ∞ (fun p : HomotopyArgs ι ↦
          Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) (projX ι p) j i) :=
        (Complementarity.contDiff_tensorMulMat_apply
          (Complementarity.partialSymmetrize A) j i).comp (projX ι).contDiff
      exact hmat.mul ((contDiff_coord (projX ι) j).sub (contDiff_coord (projZ₂ ι) j))
    exact (h1mu.mul (((contDiff_coord (projW ι) i).sub (contDiff_coord (projZ₁ ι) i)).add
      (contDiff_const.mul hmat_sum))).add
      (hmu.mul ((contDiff_coord (projX ι) i).sub (contDiff_coord (projX₀ ι) i)))
  have h2 : ContDiff ℝ ∞
      (fun p : HomotopyArgs ι ↦ homotopyFun₂ p.1 p.2.1 p.2.2) := by
    rw [contDiff_pi]
    intro i
    simp only [homotopyFun₂_apply]
    exact ((contDiff_coord (projZ₁ ι) i).mul (contDiff_coord (projX ι) i)).sub
      ((projMu ι).contDiff.mul
        ((contDiff_coord (projZ₁₀ ι) i).mul (contDiff_coord (projX₀ ι) i)))
  have h3 : ContDiff ℝ ∞
      (fun p : HomotopyArgs ι ↦ homotopyFun₃ p.1 p.2.1 p.2.2) := by
    rw [contDiff_pi]
    intro i
    simp only [homotopyFun₃_apply]
    exact (((contDiff_coord (projZ₂ ι) i).mul (contDiff_coord (projW ι) i)).sub
      ((projMu ι).contDiff.mul
        ((contDiff_coord (projZ₂₀ ι) i).mul (contDiff_coord (projW₀ ι) i)))).add
      ((contDiff_const.sub (projMu ι).contDiff).mul
        ((contDiff_coord (projX ι) i).mul (contDiff_coord (projW ι) i)))
  have h4 : ContDiff ℝ ∞
      (fun p : HomotopyArgs ι ↦ homotopyFun₄ m A q p.1 p.2.1 p.2.2) := by
    rw [contDiff_pi]
    intro i
    simp only [homotopyFun₄_apply]
    have htvec : ContDiff ℝ ∞ (fun p : HomotopyArgs ι ↦
        Complementarity.tensorMulVec A (projX ι p) i) :=
      (contDiff_pi.mp ((Complementarity.contDiff_tensorMulVec A).comp (projX ι).contDiff)) i
    exact ((contDiff_coord (projW ι) i).sub
      ((contDiff_const.sub (projMu ι).contDiff).mul (htvec.add contDiff_const))).sub
      ((projMu ι).contDiff.mul (contDiff_coord (projW₀ ι) i))
  exact h1.prodMk (h2.prodMk (h3.prodMk h4))

end HomotopyFun

/-! ### Part 3: Zero Locus and Limit System -/

section ZeroLocusAndLimit

/-- The zero point set `H_{v^{(0)}}⁻¹(0) ∩ (𝓕₁ × (0, 1])` of the homotopy mapping. -/
def homotopyZeroSet {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v₀ : StateSpace ι) : Set (StateSpace ι × ℝ) :=
  {p | p.1 ∈ interiorDomain ι ∧ p.2 ∈ Set.Ioc 0 1 ∧ homotopyFun m A q p.1 v₀ p.2 = 0}

/-- Definitional expansion of `homotopyZeroSet`. -/
theorem homotopyZeroSet_def {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v₀ : StateSpace ι) :
    homotopyZeroSet A q v₀ =
      {p | p.1 ∈ interiorDomain ι ∧ p.2 ∈ Set.Ioc 0 1 ∧ homotopyFun m A q p.1 v₀ p.2 = 0} := by
  rfl

/-- Membership characterization for `homotopyZeroSet`. -/
@[simp]
theorem mem_homotopyZeroSet {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v₀ : StateSpace ι) (p : StateSpace ι × ℝ) :
    p ∈ homotopyZeroSet A q v₀ ↔
      p.1 ∈ interiorDomain ι ∧ p.2 ∈ Set.Ioc 0 1 ∧ homotopyFun m A q p.1 v₀ p.2 = 0 := by
  rfl

/-- For `v₀ ∈ interiorDomain ι`, the starting point `(v₀, 1)` belongs to `homotopyZeroSet`. -/
theorem self_one_mem_homotopyZeroSet {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    (v₀, (1 : ℝ)) ∈ homotopyZeroSet A q v₀ := by
  simp [hv₀, homotopyFun_self_one]

/-- The limiting system at `μ = 0`:
`w - z₁ + (m - 1)(Â x^{m - 2})ᵀ (x - z₂) = 0`, `Z₁ x = 0`, `Z₂ w + X w = 0`, and
`w - (A x^{m - 1} + q) = 0`. -/
def limitSystem {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v : StateSpace ι) : Prop :=
  (v.2.1 - v.2.2.1 +
      ((m : ℝ) - 1) •
        ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v.1)ᵀ *ᵥ
          (v.1 - v.2.2.2)) = 0) ∧
    (∀ i, v.2.2.1 i * v.1 i = 0) ∧
    (∀ i, v.2.2.2 i * v.2.1 i + v.1 i * v.2.1 i = 0) ∧
    (v.2.1 - (Complementarity.tensorMulVec A v.1 + q) = 0)

/-- Definitional expansion of `limitSystem`. -/
theorem limitSystem_def {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v : StateSpace ι) :
    limitSystem A q v =
      ((v.2.1 - v.2.2.1 +
          ((m : ℝ) - 1) •
            ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v.1)ᵀ *ᵥ
              (v.1 - v.2.2.2)) = 0) ∧
        (∀ i, v.2.2.1 i * v.1 i = 0) ∧
        (∀ i, v.2.2.2 i * v.2.1 i + v.1 i * v.2.1 i = 0) ∧
        (v.2.1 - (Complementarity.tensorMulVec A v.1 + q) = 0)) := by
  rfl

/-- Equivalent expanded form of `limitSystem`. -/
theorem limitSystem_iff {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v : StateSpace ι) :
    limitSystem A q v ↔
      (v.2.1 - v.2.2.1 +
          ((m : ℝ) - 1) •
            ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v.1)ᵀ *ᵥ
              (v.1 - v.2.2.2)) = 0) ∧
        (∀ i, v.2.2.1 i * v.1 i = 0) ∧
        (∀ i, v.2.2.2 i * v.2.1 i + v.1 i * v.2.1 i = 0) ∧
        (v.2.1 - (Complementarity.tensorMulVec A v.1 + q) = 0) := by
  rfl

/-- Evaluation of `homotopyFun` at `μ = 0`. -/
theorem homotopyFun_zero (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v v₀ : StateSpace ι) :
    homotopyFun m A q v v₀ 0 =
      (v.2.1 - v.2.2.1 +
          ((m : ℝ) - 1) •
            ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v.1)ᵀ *ᵥ
              (v.1 - v.2.2.2)),
        fun i ↦ v.2.2.1 i * v.1 i,
        fun i ↦ v.2.2.2 i * v.2.1 i + v.1 i * v.2.1 i,
        v.2.1 - (Complementarity.tensorMulVec A v.1 + q)) := by
  rw [homotopyFun_def]
  refine Prod.ext (funext fun i ↦ ?_)
    (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))) <;>
    simp

/-- Vanishing of `homotopyFun m A q v v₀ 0` is equivalent to `limitSystem A q v`. -/
theorem homotopyFun_zero_eq_zero_iff (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) (v v₀ : StateSpace ι) :
    homotopyFun m A q v v₀ 0 = 0 ↔ limitSystem A q v := by
  rw [homotopyFun_eq_zero_iff, limitSystem_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · constructor <;> intro h <;> ext i <;> simpa using congrFun h i
  · simp [funext_iff]
  · simp [funext_iff]
  · constructor <;> intro h <;> ext i <;> simpa using congrFun h i

end ZeroLocusAndLimit

end Papers.arxiv_2205_02042
