module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzin Ahmadi, Tinglong Dai, Kimia Ghobadi,
   "You Are What You Eat: A Preference-Aware Inverse Optimization Approach", arXiv:2212.05201,
   https://arxiv.org/abs/2212.05201. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05201.Foundations

/-!
# Solution Approaches: Sequential (`SEQ-MLIO`), Embedded (`EMB-MLIO`), and Numerical Example

Formalization under standard Lean axioms of Sections 4.1, 4.2, and 4.3 (and the corresponding
Appendix proofs) of Ahmadi, Dai, and Ghobadi ("You Are What You Eat: A Preference-Aware Inverse
Optimization Approach", `arXiv:2212.05201`): sequential clustering-then-inverse-learning
(`SEQ-MLIO`), partial optimality for `MLIO`, the embedded alternating algorithm (`EMB-MLIO`),
strict objective descent, at-most-once partition visitation, finite convergence bounds, partial
optimality at termination, and the two-dimensional polyhedral illustration.

## Main declarations

- **Sequential approach (`\label{Prop:SEQ_MLIO_feasible_MLIO}`)**: `IsIndexedSeqMLIOSolution`,
  `IsSeqMLIOSolution`, `exists_isIndexedSeqMLIOSolution_of_partition`,
  `exists_isSeqMLIOSolution_of_partition`, `exists_isSeqMLIOSolution_of_voronoi`,
  `exists_isSeqMLIOSolution`, `IsIndexedSeqMLIOSolution.isIndexedMLIOFeasible_of_slater`,
  `IsSeqMLIOSolution.isMLIOFeasible_of_slater`,
  `IsIndexedSeqMLIOSolution.exists_cost_isIndexedMLIOFeasible`,
  `IsSeqMLIOSolution.exists_cost_isMLIOFeasible`, `exists_seqMLIO_strictly_suboptimal`.
- **Partial optimality (`\label{Def:partial_optimal_solution}`)**:
  `IsIndexedPartialOptimalPair`, `IsPartialOptimalPair`, `IsIndexedPartialOptimalMLIO`,
  `IsPartialOptimalMLIO`, `IsIndexedMLIOOptimal.isIndexedPartialOptimalMLIO`,
  `IsMLIOOptimal.isPartialOptimalMLIO`.
- **Embedded algorithm (`\label{e_algorithm_for_MLIO}`)**: `canonicalIOSolver`,
  `embIOX`, `embIOC`, `embReassign`, `embNextPartition`, `embMLIORun`, `embLiteralRun`,
  `embMLIORunWith_isMLIOFeasible`, `embMLIORun_vs_seqMLIO`, `embTrace_pairwise_ne`,
  `embMLIORun_card_bound`, `isPartialOptimalMLIO_embMLIORun`,
  `exists_embLiteral_not_isPartialOptimalMLIO`, `embActiveSequence_pairwise_ne`.
- **Two-dimensional polyhedral illustration (`\label{example:2DLinearOptimization_example1}`)**:
  `example1Matrix`, `example1Rhs`, `example1Omega`, `example1Omega_eq`, `example1Sample`,
  and joint non-vacuity and convergence instantiations on `(example1Matrix, example1Rhs)`.

## Source correspondence

Correspondence with `main.tex`:
- `\label{Prop:SEQ_MLIO_feasible_MLIO}` (lines 580–582, 957–959): `IsIndexedSeqMLIOSolution`,
  `IsSeqMLIOSolution`, `IsSeqMLIOSolution.isMLIOFeasible_of_slater`,
  `IsSeqMLIOSolution.exists_cost_isMLIOFeasible`, `exists_seqMLIO_strictly_suboptimal`.
- `\label{Def:partial_optimal_solution}` (lines 612–619): `IsIndexedPartialOptimalPair`,
  `IsPartialOptimalPair`, `IsIndexedPartialOptimalMLIO`, `IsPartialOptimalMLIO`,
  `IsMLIOOptimal.isPartialOptimalMLIO`.
- `\label{e_algorithm_for_MLIO}` (lines 647–679): `embIOX`, `embIOC`, `embReassign`,
  `embMLIORunWith`, `embMLIORun`, `embLiteralRunWith`, `embLiteralRun`.
- `\label{Prop:EMB_MLIO_feasible_MLIO}` (lines 628–630, 961–963):
  `embMLIORunWith_isIndexedMLIOFeasible`, `embMLIORunWith_isMLIOFeasible`,
  `embLiteralRunWith_isMLIOFeasible`.
- `\label{Prop:EMB_MLIO_vs_SEQ_MLIO}` (lines 634–637, 965–967):
  `embMLIORunWith_vs_indexedSeqMLIO`, `embMLIORun_vs_seqMLIO`, `embLiteralRun_vs_seqMLIO`.
- `\label{Lemma_EMBMLIO}` (lines 683–685, 969–971): `embTrace_strict_descent`,
  `embTrace_pairwise_ne`, `embActiveSequence_pairwise_ne`.
- `\label{prop:ALg_1_conv_iterations}` (lines 689–691, 974–976): `embMLIORunWith_steps_le`,
  `embMLIORun_card_bound`, `embLiteralRun_card_bound`.
- `\label{EMB_MLIO_convergence}` (lines 695–697, 978–984):
  `isIndexedPartialOptimalMLIO_embMLIORunWith`, `isPartialOptimalMLIO_embMLIORun`,
  `exists_embLiteral_not_isPartialOptimalMLIO`.
- `\label{example:2DLinearOptimization_example1}` (lines 705–707): `example1Matrix`,
  `example1Rhs`, `example1Omega`, `example1Omega_eq`, `example1Sample`,
  `example1Omega_slater`, `example1Sample_seqMLIO_and_embMLIO`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2212_05201

/-! ### Section 1: Sequential Approach (`SEQ-MLIO`) -/

section SequentialMLIO
section SeqDefs
variable {L : ℕ} {m n κ : Type*} [Fintype m] [Fintype n]

/-- Indexed `SEQ-MLIO` solution: `X_part` partitions `S` into `L` clusters, and for each
cluster `l`, `(c l, xStar l)` comes from an optimal solution to `IO(xObs[X_part l], \Omega)`. -/
def IsIndexedSeqMLIOSolution [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (S : Finset κ) (xObs : κ → (n → ℝ)) (X_part : Fin L → Finset κ)
    (xStar c : Fin L → (n → ℝ)) : Prop :=
  ProbabilityTheory.IsClusterPartition S Finset.univ X_part ∧ ∀ l : Fin L,
    ∃ (y : m → ℝ) (E : κ → (n → ℝ)), IsIndexedIOOptimal d A b (X_part l) xObs (c l) y (xStar l) E

lemma isIndexedSeqMLIOSolution_def [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (S : Finset κ) (xObs : κ → (n → ℝ)) (X_part : Fin L → Finset κ)
    (xStar c : Fin L → (n → ℝ)) : IsIndexedSeqMLIOSolution d A b S xObs X_part xStar c =
      (ProbabilityTheory.IsClusterPartition S Finset.univ X_part ∧ ∀ l : Fin L, ∃ (y : m → ℝ)
        (E : κ → (n → ℝ)), IsIndexedIOOptimal d A b (X_part l) xObs (c l) y (xStar l) E) := rfl

@[simp, grind =] lemma isIndexedSeqMLIOSolution_iff [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (A : Matrix m n ℝ) (b : m → ℝ) (S : Finset κ) (xObs : κ → (n → ℝ))
    (X_part : Fin L → Finset κ) (xStar c : Fin L → (n → ℝ)) :
    IsIndexedSeqMLIOSolution d A b S xObs X_part xStar c ↔
      (ProbabilityTheory.IsClusterPartition S Finset.univ X_part ∧ ∀ l : Fin L, ∃ (y : m → ℝ)
        (E : κ → (n → ℝ)), IsIndexedIOOptimal d A b (X_part l) xObs (c l) y (xStar l) E) := Iff.rfl

/-- Finite-set `SEQ-MLIO` solution: `X_part` partitions `X` into `L` clusters, and for each
cluster `l`, `(c l, xStar l)` comes from an optimal solution to `IO(X_part l, \Omega)`. -/
def IsSeqMLIOSolution [DecidableEq (n → ℝ)] (d : (n → ℝ) → (n → ℝ) → ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (X : Finset (n → ℝ)) (X_part : Fin L → Finset (n → ℝ))
    (xStar c : Fin L → (n → ℝ)) : Prop := IsIndexedSeqMLIOSolution d A b X id X_part xStar c

lemma isSeqMLIOSolution_def [DecidableEq (n → ℝ)] (d : (n → ℝ) → (n → ℝ) → ℝ) (A : Matrix m n ℝ)
    (b : m → ℝ) (X : Finset (n → ℝ)) (X_part : Fin L → Finset (n → ℝ))
    (xStar c : Fin L → (n → ℝ)) : IsSeqMLIOSolution d A b X X_part xStar c =
      (ProbabilityTheory.IsClusterPartition X Finset.univ X_part ∧ ∀ l : Fin L, ∃ (y : m → ℝ)
        (E : (n → ℝ) → (n → ℝ)), IsIOOptimal d A b (X_part l) (c l) y (xStar l) E) := rfl

@[simp, grind =] lemma isSeqMLIOSolution_iff [DecidableEq (n → ℝ)] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ)) (X_part : Fin L → Finset (n → ℝ))
    (xStar c : Fin L → (n → ℝ)) : IsSeqMLIOSolution d A b X X_part xStar c ↔
      (ProbabilityTheory.IsClusterPartition X Finset.univ X_part ∧ ∀ l : Fin L, ∃ (y : m → ℝ)
        (E : (n → ℝ) → (n → ℝ)), IsIOOptimal d A b (X_part l) (c l) y (xStar l) E) := Iff.rfl

lemma IsIndexedSeqMLIOSolution.isClusterPartition [DecidableEq κ] {d : (n → ℝ) → (n → ℝ) → ℝ}
    {A : Matrix m n ℝ} {b : m → ℝ} {S : Finset κ} {xObs : κ → (n → ℝ)} {X_part : Fin L → Finset κ}
    {xStar c : Fin L → (n → ℝ)} (h : IsIndexedSeqMLIOSolution d A b S xObs X_part xStar c) :
    ProbabilityTheory.IsClusterPartition S Finset.univ X_part := h.1

lemma IsIndexedSeqMLIOSolution.exists_isIndexedIOOptimal [DecidableEq κ]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {S : Finset κ}
    {xObs : κ → (n → ℝ)} {X_part : Fin L → Finset κ} {xStar c : Fin L → (n → ℝ)}
    (h : IsIndexedSeqMLIOSolution d A b S xObs X_part xStar c) (l : Fin L) : ∃ (y : m → ℝ)
      (E : κ → (n → ℝ)), IsIndexedIOOptimal d A b (X_part l) xObs (c l) y (xStar l) E := h.2 l

lemma IsSeqMLIOSolution.isClusterPartition [DecidableEq (n → ℝ)] {d : (n → ℝ) → (n → ℝ) → ℝ}
    {A : Matrix m n ℝ} {b : m → ℝ} {X : Finset (n → ℝ)} {X_part : Fin L → Finset (n → ℝ)}
    {xStar c : Fin L → (n → ℝ)} (h : IsSeqMLIOSolution d A b X X_part xStar c) :
    ProbabilityTheory.IsClusterPartition X Finset.univ X_part := h.1

lemma IsSeqMLIOSolution.exists_isIOOptimal [DecidableEq (n → ℝ)] {d : (n → ℝ) → (n → ℝ) → ℝ}
    {A : Matrix m n ℝ} {b : m → ℝ} {X : Finset (n → ℝ)} {X_part : Fin L → Finset (n → ℝ)}
    {xStar c : Fin L → (n → ℝ)} (h : IsSeqMLIOSolution d A b X X_part xStar c) (l : Fin L) :
    ∃ (y : m → ℝ) (E : (n → ℝ) → (n → ℝ)), IsIOOptimal d A b (X_part l) (c l) y (xStar l) E :=
  h.2 l
end SeqDefs

section SeqTheorems
variable {L : ℕ} {m n κ : Type*} [Fintype m] [Fintype n]

/-- Existence of an indexed `SEQ-MLIO` solution extending any given `L`-partition `X_part`
whenever `polyhedronOmega A b` is nonempty, `≠ Set.univ`, and `d` is continuous, nonnegative,
and coercive in its first argument. -/
theorem exists_isIndexedSeqMLIOSolution_of_partition [DecidableEq κ] {d : (n → ℝ) → (n → ℝ) → ℝ}
    (hd_cont : ∀ x, Continuous fun z ↦ d z x) (hd_nonneg : ∀ z x, 0 ≤ d z x)
    (hd_coercive : ∀ x, Filter.Tendsto (fun z ↦ d z x) (Filter.cocompact (n → ℝ)) Filter.atTop)
    (A : Matrix m n ℝ) (b : m → ℝ) (S : Finset κ) (xObs : κ → (n → ℝ))
    (hΩ : (polyhedronOmega A b).Nonempty) (hne : polyhedronOmega A b ≠ Set.univ)
    {X_part : Fin L → Finset κ}
    (hpart : ProbabilityTheory.IsClusterPartition S Finset.univ X_part) :
    ∃ xStar c : Fin L → (n → ℝ), IsIndexedSeqMLIOSolution d A b S xObs X_part xStar c := by
  classical
  have hex : ∀ l : Fin L, ∃ c y l_x E, IsIndexedIOOptimal d A b (X_part l) xObs c y l_x E :=
    fun l ↦ exists_isIndexedIOOptimal_of_nonempty_ne_univ hd_cont hd_nonneg hd_coercive
      A b (X_part l) xObs hΩ hne
  choose c y xStar E hopt using hex; exact ⟨xStar, c, hpart, fun l ↦ ⟨y l, E l, hopt l⟩⟩

/-- Existence of a `SEQ-MLIO` solution extending any given `L`-partition `X_part`. -/
theorem exists_isSeqMLIOSolution_of_partition [DecidableEq (n → ℝ)] {d : (n → ℝ) → (n → ℝ) → ℝ}
    (hd_cont : ∀ x, Continuous fun z ↦ d z x) (hd_nonneg : ∀ z x, 0 ≤ d z x)
    (hd_coercive : ∀ x, Filter.Tendsto (fun z ↦ d z x) (Filter.cocompact (n → ℝ)) Filter.atTop)
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ)) (hΩ : (polyhedronOmega A b).Nonempty)
    (hne : polyhedronOmega A b ≠ Set.univ) {X_part : Fin L → Finset (n → ℝ)}
    (hpart : ProbabilityTheory.IsClusterPartition X Finset.univ X_part) :
    ∃ xStar c : Fin L → (n → ℝ), IsSeqMLIOSolution d A b X X_part xStar c :=
  exists_isIndexedSeqMLIOSolution_of_partition hd_cont hd_nonneg hd_coercive A b X id hΩ hne hpart

/-- Any unconstrained Voronoi clustering extends to a `SEQ-MLIO` solution. -/
theorem exists_isSeqMLIOSolution_of_voronoi [DecidableEq (n → ℝ)] [NeZero L]
    {d : (n → ℝ) → (n → ℝ) → ℝ} (hd_cont : ∀ x, Continuous fun z ↦ d z x)
    (hd_nonneg : ∀ z x, 0 ≤ d z x)
    (hd_coercive : ∀ x, Filter.Tendsto (fun z ↦ d z x) (Filter.cocompact (n → ℝ)) Filter.atTop)
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ)) (hΩ : (polyhedronOmega A b).Nonempty)
    (hne : polyhedronOmega A b ≠ Set.univ) (g : Fin L → (n → ℝ)) :
    ∃ xStar c : Fin L → (n → ℝ), IsSeqMLIOSolution d A b X (ProbabilityTheory.voronoiCluster X
      (ProbabilityTheory.genVoronoiAssign (fun u z ↦ d z u) g)) xStar c :=
  exists_isSeqMLIOSolution_of_partition hd_cont hd_nonneg hd_coercive A b X hΩ hne
    (ProbabilityTheory.isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _)

/-- Existence of a `SEQ-MLIO` solution for any `0 < L` whenever `polyhedronOmega A b` is
nonempty and proper (`≠ Set.univ`). -/
theorem exists_isSeqMLIOSolution [DecidableEq (n → ℝ)] {d : (n → ℝ) → (n → ℝ) → ℝ}
    (hd_cont : ∀ x, Continuous fun z ↦ d z x) (hd_nonneg : ∀ z x, 0 ≤ d z x)
    (hd_coercive : ∀ x, Filter.Tendsto (fun z ↦ d z x) (Filter.cocompact (n → ℝ)) Filter.atTop)
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ)) {L : ℕ} (hL : 0 < L)
    (hΩ : (polyhedronOmega A b).Nonempty) (hne : polyhedronOmega A b ≠ Set.univ) :
    ∃ (X_part : Fin L → Finset (n → ℝ)) (xStar c : Fin L → (n → ℝ)),
      IsSeqMLIOSolution d A b X X_part xStar c := by
  have : NeZero L := ⟨hL.ne'⟩; let g₀ : Fin L → (n → ℝ) := fun _ ↦ 0
  obtain ⟨xStar, c, hseq⟩ :=
    exists_isSeqMLIOSolution_of_voronoi hd_cont hd_nonneg hd_coercive A b X hΩ hne g₀
  exact ⟨_, xStar, c, hseq⟩

/-- Under Slater's condition and `polyhedronOmega A b ≠ Set.univ`, every indexed `SEQ-MLIO`
solution `(X_part, xStar, c)` is directly feasible for indexed `MLIO`. -/
theorem IsIndexedSeqMLIOSolution.isIndexedMLIOFeasible_of_slater [DecidableEq κ]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {S : Finset κ}
    {xObs : κ → (n → ℝ)} {X_part : Fin L → Finset κ} {xStar c : Fin L → (n → ℝ)}
    (hseq : IsIndexedSeqMLIOSolution d A b S xObs X_part xStar c)
    (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i) (hne : polyhedronOmega A b ≠ Set.univ) :
    IsIndexedMLIOFeasible S (polyhedronOmega A b) X_part xStar c := by
  classical
  have hio_ex : ∀ l : Fin L, ∃ (y : m → ℝ) (E : κ → (n → ℝ)),
      IsIndexedIOFeasible A b (X_part l) xObs (c l) y (xStar l) E := fun l ↦ by
    obtain ⟨y, E, hopt⟩ := hseq.exists_isIndexedIOOptimal l; exact ⟨y, E, hopt.isIndexedIOFeasible⟩
  choose y E hio using hio_ex
  exact isIndexedMLIOFeasible_of_forall_isIndexedIOFeasible_of_slater
    hslater hne hseq.isClusterPartition hio

/-- Under Slater's condition and `polyhedronOmega A b ≠ Set.univ`, every `SEQ-MLIO` solution
`(X_part, xStar, c)` is directly feasible for `MLIO`. -/
theorem IsSeqMLIOSolution.isMLIOFeasible_of_slater [DecidableEq (n → ℝ)] {d : (n → ℝ) → (n → ℝ) → ℝ}
    {A : Matrix m n ℝ} {b : m → ℝ} {X : Finset (n → ℝ)} {X_part : Fin L → Finset (n → ℝ)}
    {xStar c : Fin L → (n → ℝ)} (hseq : IsSeqMLIOSolution d A b X X_part xStar c)
    (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i) (hne : polyhedronOmega A b ≠ Set.univ) :
    IsMLIOFeasible X (polyhedronOmega A b) X_part xStar c :=
  IsIndexedSeqMLIOSolution.isIndexedMLIOFeasible_of_slater hseq hslater hne

/-- Without Slater's condition, provided every row of `A` is nonzero, every indexed `SEQ-MLIO`
solution `(X_part, xStar)` lies on `omegaOptSet (polyhedronOmega A b)` and admits nonzero cost
vectors `c'` making `(X_part, xStar, c')` feasible for indexed `MLIO`. -/
theorem IsIndexedSeqMLIOSolution.exists_cost_isIndexedMLIOFeasible [DecidableEq κ]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {S : Finset κ}
    {xObs : κ → (n → ℝ)} {X_part : Fin L → Finset κ} {xStar c : Fin L → (n → ℝ)}
    (hseq : IsIndexedSeqMLIOSolution d A b S xObs X_part xStar c)
    (hA : ∀ i : m, A i ≠ 0) (hne : polyhedronOmega A b ≠ Set.univ) :
    (∀ l : Fin L, xStar l ∈ omegaOptSet (polyhedronOmega A b)) ∧
      ∃ c' : Fin L → (n → ℝ), IsIndexedMLIOFeasible S (polyhedronOmega A b) X_part xStar c' := by
  classical
  have hmem : ∀ l : Fin L, xStar l ∈ omegaOptSet (polyhedronOmega A b) := fun l ↦ by
    obtain ⟨y, E, hopt⟩ := hseq.exists_isIndexedIOOptimal l
    exact (z_mem_indexedIOFeasible_iff_mem_omegaOptSet hA (X_part l) xObs (xStar l)).mp
      ⟨c l, y, E, hopt.isIndexedIOFeasible⟩
  have hcost : ∀ l : Fin L, ∃ c' : n → ℝ, c' ≠ 0 ∧
      IsForwardMinOptimal (polyhedronOmega A b) c' (xStar l) :=
    fun l ↦ (mem_omegaOptSet_iff (polyhedronOmega A b) (xStar l)).mp (hmem l) |>.2
  choose c' hc' hopt using hcost
  exact ⟨hmem, c', hopt, hseq.isClusterPartition, fun l ↦ iff_of_false (hc' l) hne⟩

/-- Without Slater's condition, provided every row of `A` is nonzero, every `SEQ-MLIO` solution
`(X_part, xStar)` lies on `omegaOptSet (polyhedronOmega A b)` and admits cost vectors `c'`
making `(X_part, xStar, c')` feasible for `MLIO`. -/
theorem IsSeqMLIOSolution.exists_cost_isMLIOFeasible [DecidableEq (n → ℝ)]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {X : Finset (n → ℝ)}
    {X_part : Fin L → Finset (n → ℝ)} {xStar c : Fin L → (n → ℝ)}
    (hseq : IsSeqMLIOSolution d A b X X_part xStar c) (hA : ∀ i : m, A i ≠ 0)
    (hne : polyhedronOmega A b ≠ Set.univ) :
    (∀ l : Fin L, xStar l ∈ omegaOptSet (polyhedronOmega A b)) ∧
      ∃ c' : Fin L → (n → ℝ), IsMLIOFeasible X (polyhedronOmega A b) X_part xStar c' :=
  IsIndexedSeqMLIOSolution.exists_cost_isIndexedMLIOFeasible hseq hA hne

/-- `SEQ-MLIO` can be strictly suboptimal for `MLIO`: on `\Omega = [0, 10]` with squared Euclidean
distance and `X = {![3], ![6], ![10]}`, the unique unconstrained 2-means optimal partition
`({![3], ![6]}, {![10]})` produces a `SEQ-MLIO` objective of `45`, whereas the `MLIO`-feasible
solution `({![3]}, {![6], ![10]})` with representatives `![0]` and `![10]` achieves `25 < 45`. -/
theorem exists_seqMLIO_strictly_suboptimal :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ) (X : Finset (Fin 1 → ℝ))
      (X_seq : Fin 2 → Finset (Fin 1 → ℝ)) (x_seq c_seq : Fin 2 → (Fin 1 → ℝ))
      (X_opt : Fin 2 → Finset (Fin 1 → ℝ)) (x_opt c_opt : Fin 2 → (Fin 1 → ℝ)),
      let d : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun u v ↦ ∑ j : Fin 1, (u j - v j) ^ 2
      (∃ x₀ : Fin 1 → ℝ, ∀ i, b i < (A *ᵥ x₀) i) ∧
      ProbabilityTheory.IsClusterPartition X Finset.univ X_seq ∧
      (∀ (P' : Fin 2 → Finset (Fin 1 → ℝ)) (g' : Fin 2 → (Fin 1 → ℝ)),
        ProbabilityTheory.IsClusterPartition X Finset.univ P' →
          mlioObj d X_seq ![![4.5], ![10]] ≤ mlioObj d P' g') ∧
      IsSeqMLIOSolution d A b X X_seq x_seq c_seq ∧
      IsMLIOFeasible X (polyhedronOmega A b) X_seq x_seq c_seq ∧
      IsMLIOFeasible X (polyhedronOmega A b) X_opt x_opt c_opt ∧
      mlioObj d X_opt x_opt < mlioObj d X_seq x_seq := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]; let b : Fin 2 → ℝ := ![0, -10]
  let X : Finset (Fin 1 → ℝ) := {![3], ![6], ![10]}
  let X_seq : Fin 2 → Finset (Fin 1 → ℝ) := ![{![3], ![6]}, {![10]}]
  let X_opt : Fin 2 → Finset (Fin 1 → ℝ) := ![{![3]}, {![6], ![10]}]
  let d : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun u v ↦ ∑ j : Fin 1, (u j - v j) ^ 2
  have hslater : ∃ x₀ : Fin 1 → ℝ, ∀ i, b i < (A *ᵥ x₀) i :=
    ⟨![5], fun i ↦ by fin_cases i <;> norm_num [A, b, Matrix.mulVec, dotProduct]⟩
  have hne : polyhedronOmega A b ≠ Set.univ := fun huniv ↦ by
    have h1 := (huniv ▸ Set.mem_univ (![11] : Fin 1 → ℝ)) 1
    norm_num [A, b, Matrix.mulVec, dotProduct] at h1
  have hne36 : (![3] : Fin 1 → ℝ) ≠ ![6] := fun h ↦ by have := congrFun h 0; norm_num at this
  have hne310 : (![3] : Fin 1 → ℝ) ≠ ![10] := fun h ↦ by have := congrFun h 0; norm_num at this
  have hne610 : (![6] : Fin 1 → ℝ) ≠ ![10] := fun h ↦ by have := congrFun h 0; norm_num at this
  have hpart_seq : ProbabilityTheory.IsClusterPartition X Finset.univ X_seq := by
    rw [ProbabilityTheory.isClusterPartition_iff]
    refine ⟨Finset.ext fun u ↦ ?_, fun l₁ _ l₂ _ _ ↦ ?_⟩
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two]
      simp [X, X_seq]; tauto
    · fin_cases l₁ <;> fin_cases l₂ <;> simp_all [X_seq, Finset.disjoint_left]
  have hpart_opt : ProbabilityTheory.IsClusterPartition X Finset.univ X_opt := by
    rw [ProbabilityTheory.isClusterPartition_iff]
    refine ⟨Finset.ext fun u ↦ ?_, fun l₁ _ l₂ _ _ ↦ ?_⟩
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two]; simp [X, X_opt]
    · fin_cases l₁ <;> fin_cases l₂ <;> simp_all [X_opt, Finset.disjoint_left]
  have hkmeans_opt : ∀ (P' : Fin 2 → Finset (Fin 1 → ℝ)) (g' : Fin 2 → (Fin 1 → ℝ)),
      ProbabilityTheory.IsClusterPartition X Finset.univ P' →
        mlioObj d X_seq ![![4.5], ![10]] ≤ mlioObj d P' g' := fun P' g' hP' ↦ by
    have hseq_val : mlioObj d X_seq ![![4.5], ![10]] = 9 / 2 := by
      simp [mlioObj_apply, Fin.sum_univ_two, X_seq, d, Finset.sum_pair hne36]; norm_num
    rw [hseq_val]
    obtain ⟨l3, -, hl3⟩ := hP'.exists_mem_of_mem (by simp [X] : (![3] : Fin 1 → ℝ) ∈ X)
    obtain ⟨l6, -, hl6⟩ := hP'.exists_mem_of_mem (by simp [X] : (![6] : Fin 1 → ℝ) ∈ X)
    obtain ⟨l10, -, hl10⟩ := hP'.exists_mem_of_mem (by simp [X] : (![10] : Fin 1 → ℝ) ∈ X)
    have hpair_ge : ∀ (l : Fin 2) {u v : Fin 1 → ℝ}, u ≠ v → u ∈ P' l → v ∈ P' l →
        (u 0 - v 0) ^ 2 / 2 ≤ mlioObj d P' g' := fun l u v huv hu hv ↦ by
      have hsum_le : d (g' l) u + d (g' l) v ≤ ∑ w ∈ P' l, d (g' l) w := by
        simpa only [Finset.sum_pair huv] using Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun w ↦ d (g' l) w) (Finset.insert_subset_iff.mpr ⟨hu,
          Finset.singleton_subset_iff.mpr hv⟩) fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have halg : (u 0 - v 0) ^ 2 / 2 ≤ d (g' l) u + d (g' l) v := by
        simp only [d, Fin.sum_univ_one]; nlinarith [sq_nonneg (g' l 0 - (u 0 + v 0) / 2)]
      have hle_mlio : ∑ w ∈ P' l, d (g' l) w ≤ mlioObj d P' g' := by
        rw [mlioObj_apply]; simpa only [clusterLoss_apply] using Finset.single_le_sum (fun j _ ↦
          clusterLoss_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)
      exact (halg.trans hsum_le).trans hle_mlio
    have hcoll : l3 = l6 ∨ l3 = l10 ∨ l6 = l10 := by
      fin_cases l3 <;> fin_cases l6 <;> fin_cases l10 <;> simp
    rcases hcoll with h36 | h310 | h610
    · exact (by norm_num : (9 / 2 : ℝ) ≤ ((![3] : Fin 1 → ℝ) 0 - ![6] 0) ^ 2 / 2).trans
        (hpair_ge l3 hne36 hl3 (h36 ▸ hl6))
    · exact (by norm_num : (9 / 2 : ℝ) ≤ ((![3] : Fin 1 → ℝ) 0 - ![10] 0) ^ 2 / 2).trans
        (hpair_ge l3 hne310 hl3 (h310 ▸ hl10))
    · exact (by norm_num : (9 / 2 : ℝ) ≤ ((![6] : Fin 1 → ℝ) 0 - ![10] 0) ^ 2 / 2).trans
        (hpair_ge l6 hne610 hl6 (h610 ▸ hl10))
  have hmem_0 : (![0] : Fin 1 → ℝ) ∈ polyhedronOmega A b := fun i ↦ by
    fin_cases i <;> norm_num [A, b, Matrix.mulVec, dotProduct]
  have hmem_10 : (![10] : Fin 1 → ℝ) ∈ polyhedronOmega A b := fun i ↦ by
    fin_cases i <;> norm_num [A, b, Matrix.mulVec, dotProduct]
  have hio_feas : ∀ (s : Finset (Fin 1 → ℝ)) (c : Fin 1 → ℝ) (y : Fin 2 → ℝ) (z : Fin 1 → ℝ),
      z ∈ polyhedronOmega A b → c ⬝ᵥ z = b ⬝ᵥ y → Aᵀ *ᵥ y = c → ∑ i, y i = 1 → (∀ i, 0 ≤ y i) →
        IsIOFeasible A b s c y z (fun x ↦ x - z) := fun _ _ _ _ hz hd hdu hs hy ↦
    ⟨hz, hd, hdu, fun _ _ ↦ by simp only [id_eq, sub_sub_cancel], hs, hy⟩
  have hbd_z : ∀ {s : Finset (Fin 1 → ℝ)} {c' : Fin 1 → ℝ} {y' : Fin 2 → ℝ} {z' : Fin 1 → ℝ}
      {E' : (Fin 1 → ℝ) → (Fin 1 → ℝ)}, IsIOFeasible A b s c' y' z' E' → z' = ![0] ∨ z' = ![10] :=
    fun {_ _ y' z' _} h' ↦ by
    have hpos : ∃ i₀ : Fin 2, 0 < y' i₀ := by
      by_contra hnone; push Not at hnone
      have hz : ∀ i, y' i = 0 := fun i ↦ le_antisymm (hnone i) (h'.dual_nonneg i)
      have hs := h'.sum_dual_eq_one; simp [hz] at hs
    obtain ⟨i₀, hi₀⟩ := hpos
    have hact : (A *ᵥ z') i₀ = b i₀ := sub_eq_zero.mp ((mul_eq_zero.mp
      ((LinearProgramming.unrestrictedIneq_complementary_slackness_iff
        h'.primalFeasible h'.dualFeasible).mp h'.dotProduct_eq i₀)).resolve_right hi₀.ne')
    fin_cases i₀
    · left; ext j; fin_cases j; simpa [A, b, Matrix.mulVec, dotProduct] using hact
    · right; ext j; fin_cases j; norm_num [A, b, Matrix.mulVec, dotProduct] at hact ⊢; linarith
  have hio_0 : IsIOOptimal d A b (X_seq 0) ![1] ![1, 0] ![0] (fun x ↦ x - ![0]) := by
    refine ⟨hio_feas _ ![1] ![1, 0] ![0] hmem_0 (by norm_num [b, dotProduct]) (by
      ext j; fin_cases j; norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]) (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num), fun _ _ _ _ h' ↦ ?_⟩
    rcases hbd_z h' with rfl | rfl <;>
      [simp [X_seq, d, Finset.sum_pair hne36]; (simp [X_seq, d, Finset.sum_pair hne36]; norm_num)]
  have hio_1 : IsIOOptimal d A b (X_seq 1) ![-1] ![0, 1] ![10] (fun x ↦ x - ![10]) := by
    refine ⟨hio_feas _ ![-1] ![0, 1] ![10] hmem_10 (by norm_num [b, dotProduct]) (by
      ext j; fin_cases j; norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]) (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num), fun _ _ _ _ h' ↦ ?_⟩
    rcases hbd_z h' with rfl | rfl <;> simp [X_seq, d]
  let x_seq : Fin 2 → (Fin 1 → ℝ) := ![![0], ![10]]
  let c_seq : Fin 2 → (Fin 1 → ℝ) := ![![1], ![-1]]
  have hseq : IsSeqMLIOSolution d A b X X_seq x_seq c_seq := ⟨hpart_seq, fun l ↦ by
    fin_cases l; exacts [⟨![1, 0], _, hio_0⟩, ⟨![0, 1], _, hio_1⟩]⟩
  have hfeas_opt : IsMLIOFeasible X (polyhedronOmega A b) X_opt x_seq c_seq := by
    refine ⟨fun l ↦ ?_, hpart_opt, fun l ↦ iff_of_false ?_ hne⟩
    · fin_cases l
      · exact ⟨hmem_0, fun x' hx' ↦ by
          have h0 := hx' 0
          norm_num [A, b, Matrix.mulVec, dotProduct, x_seq, c_seq] at h0 ⊢; exact h0⟩
      · exact ⟨hmem_10, fun x' hx' ↦ by
          have h1 := hx' 1
          norm_num [A, b, Matrix.mulVec, dotProduct, x_seq, c_seq] at h1 ⊢; linarith⟩
    · fin_cases l <;> intro hc <;> have h0 := congrFun hc 0 <;> norm_num [c_seq] at h0
  have hlt : mlioObj d X_opt x_seq < mlioObj d X_seq x_seq := by
    have h1 : mlioObj d X_opt x_seq = 25 := by
      simp [mlioObj_apply, Fin.sum_univ_two, X_opt, x_seq, Finset.sum_pair hne610]; norm_num [d]
    have h2 : mlioObj d X_seq x_seq = 45 := by
      simp [mlioObj_apply, Fin.sum_univ_two, X_seq, x_seq, Finset.sum_pair hne36]; norm_num [d]
    linarith
  exact ⟨A, b, X, X_seq, x_seq, c_seq, X_opt, x_seq, c_seq, hslater, hpart_seq, hkmeans_opt,
    hseq, hseq.isMLIOFeasible_of_slater hslater hne, hfeas_opt, hlt⟩
end SeqTheorems
end SequentialMLIO

/-! ### Section 2: Partial Optimality for `MLIO` -/

section PartialOptimality

variable {L : ℕ} {κ n : Type*} [Fintype n]

/-- Indexed two-block coordinate optimality conditions (i) and (ii) for partial optimality of
`(X_part, x)` on `(S, xObs, \Omega)`. -/
def IsIndexedPartialOptimalPair [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (S : Finset κ) (xObs : κ → (n → ℝ)) (Ω : Set (n → ℝ)) (X_part : Fin L → Finset κ)
    (x : Fin L → (n → ℝ)) : Prop :=
  (∀ X_part' : Fin L → Finset κ, ProbabilityTheory.IsClusterPartition S Finset.univ X_part' →
    indexedMlioObj d xObs X_part x ≤ indexedMlioObj d xObs X_part' x) ∧
  (∀ x' : Fin L → (n → ℝ), (∀ l : Fin L, x' l ∈ omegaOptSet Ω) →
    indexedMlioObj d xObs X_part x ≤ indexedMlioObj d xObs X_part x')
lemma isIndexedPartialOptimalPair_def [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ) (S : Finset κ)
    (xObs : κ → (n → ℝ)) (Ω : Set (n → ℝ)) (X_part : Fin L → Finset κ) (x : Fin L → (n → ℝ)) :
    IsIndexedPartialOptimalPair d S xObs Ω X_part x = ((∀ X_part' : Fin L → Finset κ,
      ProbabilityTheory.IsClusterPartition S Finset.univ X_part' → indexedMlioObj d xObs X_part x ≤
      indexedMlioObj d xObs X_part' x) ∧ (∀ x' : Fin L → (n → ℝ),
      (∀ l : Fin L, x' l ∈ omegaOptSet Ω) →
      indexedMlioObj d xObs X_part x ≤ indexedMlioObj d xObs X_part x')) := rfl
@[simp, grind =] lemma isIndexedPartialOptimalPair_iff [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (S : Finset κ) (xObs : κ → (n → ℝ)) (Ω : Set (n → ℝ)) (X_part : Fin L → Finset κ)
    (x : Fin L → (n → ℝ)) : IsIndexedPartialOptimalPair d S xObs Ω X_part x ↔
      ((∀ X_part' : Fin L → Finset κ, ProbabilityTheory.IsClusterPartition S Finset.univ X_part' →
        indexedMlioObj d xObs X_part x ≤ indexedMlioObj d xObs X_part' x) ∧
      (∀ x' : Fin L → (n → ℝ), (∀ l : Fin L, x' l ∈ omegaOptSet Ω) →
        indexedMlioObj d xObs X_part x ≤ indexedMlioObj d xObs X_part x')) := Iff.rfl

/-- Finite-set two-block coordinate optimality conditions (i) and (ii) for partial optimality of
`(X_part, x)` on `(X, \Omega)`. -/
def IsPartialOptimalPair [DecidableEq (n → ℝ)] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X : Finset (n → ℝ)) (Ω : Set (n → ℝ)) (X_part : Fin L → Finset (n → ℝ))
    (x : Fin L → (n → ℝ)) : Prop := IsIndexedPartialOptimalPair d X id Ω X_part x
lemma isPartialOptimalPair_def [DecidableEq (n → ℝ)] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X : Finset (n → ℝ)) (Ω : Set (n → ℝ)) (X_part : Fin L → Finset (n → ℝ)) (x : Fin L → (n → ℝ)) :
    IsPartialOptimalPair d X Ω X_part x = ((∀ X_part' : Fin L → Finset (n → ℝ),
      ProbabilityTheory.IsClusterPartition X Finset.univ X_part' → mlioObj d X_part x ≤
      mlioObj d X_part' x) ∧ (∀ x' : Fin L → (n → ℝ), (∀ l : Fin L, x' l ∈ omegaOptSet Ω) →
      mlioObj d X_part x ≤ mlioObj d X_part x')) := rfl
@[simp, grind =] lemma isPartialOptimalPair_iff [DecidableEq (n → ℝ)] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X : Finset (n → ℝ)) (Ω : Set (n → ℝ)) (X_part : Fin L → Finset (n → ℝ)) (x : Fin L → (n → ℝ)) :
    IsPartialOptimalPair d X Ω X_part x ↔ ((∀ X_part' : Fin L → Finset (n → ℝ),
      ProbabilityTheory.IsClusterPartition X Finset.univ X_part' → mlioObj d X_part x ≤
      mlioObj d X_part' x) ∧ (∀ x' : Fin L → (n → ℝ), (∀ l : Fin L, x' l ∈ omegaOptSet Ω) →
      mlioObj d X_part x ≤ mlioObj d X_part x')) := Iff.rfl

/-- Partial optimal solution `(X_part, x, c)` for indexed `MLIO`: `IsIndexedMLIOFeasible`
together with coordinatewise optimality (i) over partitions and (ii) over `\Omega^{opt}`. -/
def IsIndexedPartialOptimalMLIO [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ) (S : Finset κ)
    (xObs : κ → (n → ℝ)) (Ω : Set (n → ℝ)) (X_part : Fin L → Finset κ)
    (x c : Fin L → (n → ℝ)) : Prop :=
  IsIndexedMLIOFeasible S Ω X_part x c ∧ IsIndexedPartialOptimalPair d S xObs Ω X_part x
lemma isIndexedPartialOptimalMLIO_def [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ) (S : Finset κ)
    (xObs : κ → (n → ℝ)) (Ω : Set (n → ℝ)) (X_part : Fin L → Finset κ) (x c : Fin L → (n → ℝ)) :
    IsIndexedPartialOptimalMLIO d S xObs Ω X_part x c = (IsIndexedMLIOFeasible S Ω X_part x c ∧
      IsIndexedPartialOptimalPair d S xObs Ω X_part x) := rfl
@[simp, grind =] lemma isIndexedPartialOptimalMLIO_iff [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (S : Finset κ) (xObs : κ → (n → ℝ)) (Ω : Set (n → ℝ)) (X_part : Fin L → Finset κ)
    (x c : Fin L → (n → ℝ)) : IsIndexedPartialOptimalMLIO d S xObs Ω X_part x c ↔
      (IsIndexedMLIOFeasible S Ω X_part x c ∧ IsIndexedPartialOptimalPair d S xObs Ω X_part x) :=
  Iff.rfl

/-- Partial optimal solution `(X_part, x, c)` for `MLIO`: `IsMLIOFeasible` together with
coordinatewise optimality (i) over partitions and (ii) over `\Omega^{opt}`. -/
def IsPartialOptimalMLIO [DecidableEq (n → ℝ)] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X : Finset (n → ℝ)) (Ω : Set (n → ℝ)) (X_part : Fin L → Finset (n → ℝ))
    (x c : Fin L → (n → ℝ)) : Prop := IsIndexedPartialOptimalMLIO d X id Ω X_part x c
lemma isPartialOptimalMLIO_def [DecidableEq (n → ℝ)] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X : Finset (n → ℝ)) (Ω : Set (n → ℝ)) (X_part : Fin L → Finset (n → ℝ))
    (x c : Fin L → (n → ℝ)) : IsPartialOptimalMLIO d X Ω X_part x c =
      (IsMLIOFeasible X Ω X_part x c ∧ IsPartialOptimalPair d X Ω X_part x) := rfl
@[simp, grind =] lemma isPartialOptimalMLIO_iff [DecidableEq (n → ℝ)] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X : Finset (n → ℝ)) (Ω : Set (n → ℝ)) (X_part : Fin L → Finset (n → ℝ))
    (x c : Fin L → (n → ℝ)) : IsPartialOptimalMLIO d X Ω X_part x c ↔
      IsMLIOFeasible X Ω X_part x c ∧ IsPartialOptimalPair d X Ω X_part x := Iff.rfl

lemma IsIndexedPartialOptimalMLIO.isIndexedMLIOFeasible [DecidableEq κ] {d : (n → ℝ) → (n → ℝ) → ℝ}
    {S : Finset κ} {xObs : κ → (n → ℝ)} {Ω : Set (n → ℝ)} {X_part : Fin L → Finset κ}
    {x c : Fin L → (n → ℝ)} (h : IsIndexedPartialOptimalMLIO d S xObs Ω X_part x c) :
    IsIndexedMLIOFeasible S Ω X_part x c := h.1

lemma IsIndexedPartialOptimalMLIO.le_partition [DecidableEq κ] {d : (n → ℝ) → (n → ℝ) → ℝ}
    {S : Finset κ} {xObs : κ → (n → ℝ)} {Ω : Set (n → ℝ)} {X_part : Fin L → Finset κ}
    {x c : Fin L → (n → ℝ)} (h : IsIndexedPartialOptimalMLIO d S xObs Ω X_part x c) {X_part' :
      Fin L → Finset κ} (hpart' : ProbabilityTheory.IsClusterPartition S Finset.univ X_part') :
    indexedMlioObj d xObs X_part x ≤ indexedMlioObj d xObs X_part' x := h.2.1 X_part' hpart'

lemma IsIndexedPartialOptimalMLIO.le_omegaOpt [DecidableEq κ] {d : (n → ℝ) → (n → ℝ) → ℝ}
    {S : Finset κ} {xObs : κ → (n → ℝ)} {Ω : Set (n → ℝ)} {X_part : Fin L → Finset κ}
    {x c : Fin L → (n → ℝ)} (h : IsIndexedPartialOptimalMLIO d S xObs Ω X_part x c)
    {x' : Fin L → (n → ℝ)} (hx' : ∀ l : Fin L, x' l ∈ omegaOptSet Ω) :
    indexedMlioObj d xObs X_part x ≤ indexedMlioObj d xObs X_part x' := h.2.2 x' hx'

lemma IsPartialOptimalMLIO.isMLIOFeasible [DecidableEq (n → ℝ)] {d : (n → ℝ) → (n → ℝ) → ℝ}
    {X : Finset (n → ℝ)} {Ω : Set (n → ℝ)} {X_part : Fin L → Finset (n → ℝ)}
    {x c : Fin L → (n → ℝ)} (h : IsPartialOptimalMLIO d X Ω X_part x c) :
    IsMLIOFeasible X Ω X_part x c := h.1

lemma IsPartialOptimalMLIO.le_partition [DecidableEq (n → ℝ)] {d : (n → ℝ) → (n → ℝ) → ℝ}
    {X : Finset (n → ℝ)} {Ω : Set (n → ℝ)} {X_part : Fin L → Finset (n → ℝ)}
    {x c : Fin L → (n → ℝ)} (h : IsPartialOptimalMLIO d X Ω X_part x c) {X_part' : Fin L →
      Finset (n → ℝ)} (hpart' : ProbabilityTheory.IsClusterPartition X Finset.univ X_part') :
    mlioObj d X_part x ≤ mlioObj d X_part' x := h.2.1 X_part' hpart'

lemma IsPartialOptimalMLIO.le_omegaOpt [DecidableEq (n → ℝ)] {d : (n → ℝ) → (n → ℝ) → ℝ}
    {X : Finset (n → ℝ)} {Ω : Set (n → ℝ)} {X_part : Fin L → Finset (n → ℝ)}
    {x c : Fin L → (n → ℝ)} (h : IsPartialOptimalMLIO d X Ω X_part x c) {x' : Fin L → (n → ℝ)}
    (hx' : ∀ l : Fin L, x' l ∈ omegaOptSet Ω) : mlioObj d X_part x ≤ mlioObj d X_part x' :=
  h.2.2 x' hx'

/-- No point lies in `omegaOptSet Set.univ` since no nonzero cost vector is minimized over all of
`\mathbb{R}^n`. -/
@[simp] theorem omegaOptSet_univ : omegaOptSet (Set.univ : Set (n → ℝ)) = ∅ := by
  ext z; simp only [mem_omegaOptSet_iff, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
  rintro ⟨c, hc, -, hmin⟩; obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc
  have hc_pos : 0 < c ⬝ᵥ c := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (c j))
    ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
  have hle := hmin (z - c) (Set.mem_univ _); rw [dotProduct_sub] at hle; linarith

/-- Every global optimal solution of indexed `MLIO` and `MLIO` is a partial optimal solution. -/
theorem IsIndexedMLIOOptimal.isIndexedPartialOptimalMLIO [DecidableEq κ]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {S : Finset κ} {xObs : κ → (n → ℝ)} {Ω : Set (n → ℝ)}
    {X_part : Fin L → Finset κ} {x c : Fin L → (n → ℝ)}
    (hopt : IsIndexedMLIOOptimal d S xObs Ω X_part x c) :
    IsIndexedPartialOptimalMLIO d S xObs Ω X_part x c := by
  classical
  refine ⟨hopt.1, fun X_part' hpart' ↦ hopt.2 X_part' x c ⟨hopt.1.1, hpart', hopt.1.2.2⟩,
    fun x' hx' ↦ ?_⟩
  by_cases huniv : Ω = Set.univ
  · subst huniv; by_cases hL : Nonempty (Fin L)
    · obtain ⟨l⟩ := hL; have hmem := hx' l; rw [omegaOptSet_univ] at hmem; exact False.elim hmem
    · have : IsEmpty (Fin L) := not_nonempty_iff.mp hL; simp [indexedMlioObj_apply]
  · have hex : ∀ l : Fin L, ∃ c' : n → ℝ, c' ≠ 0 ∧ IsForwardMinOptimal Ω c' (x' l) :=
      fun l ↦ (mem_omegaOptSet_iff Ω (x' l)).mp (hx' l) |>.2
    choose c' hc' hfwd using hex
    exact hopt.2 X_part x' c' ⟨hfwd, hopt.1.2.1, fun l ↦ iff_of_false (hc' l) huniv⟩

/-- Every global optimal solution of finite-set `MLIO` is a partial optimal solution. -/
theorem IsMLIOOptimal.isPartialOptimalMLIO [DecidableEq (n → ℝ)] {d : (n → ℝ) → (n → ℝ) → ℝ}
    {X : Finset (n → ℝ)} {Ω : Set (n → ℝ)} {X_part : Fin L → Finset (n → ℝ)}
    {x c : Fin L → (n → ℝ)} (hopt : IsMLIOOptimal d X Ω X_part x c) :
    IsPartialOptimalMLIO d X Ω X_part x c := IsIndexedMLIOOptimal.isIndexedPartialOptimalMLIO hopt
end PartialOptimality

/-! ### Section 3: Embedded Algorithm (`EMB-MLIO`) -/

section EmbeddedMLIO
section EMBDefs
variable {L : ℕ} {m n κ : Type*}

/-- Canonical deterministic `IO` solver extracting an optimal `(c, y, z, E)` tuple for any
cluster `s : Finset κ` whenever `polyhedronOmega A b` is nonempty, `≠ Set.univ`, and `d` is
continuous, nonnegative, and coercive. -/
noncomputable def canonicalIOSolver [Fintype m] [Fintype n] {d : (n → ℝ) → (n → ℝ) → ℝ}
    (hd_cont : ∀ x, Continuous fun z ↦ d z x) (hd_nonneg : ∀ z x, 0 ≤ d z x)
    (hd_coercive : ∀ x, Filter.Tendsto (fun z ↦ d z x) (Filter.cocompact (n → ℝ)) Filter.atTop)
    (A : Matrix m n ℝ) (b : m → ℝ) (xObs : κ → (n → ℝ)) (hΩ : (polyhedronOmega A b).Nonempty)
    (hne : polyhedronOmega A b ≠ Set.univ) (s : Finset κ) :
    (n → ℝ) × (m → ℝ) × (n → ℝ) × (κ → (n → ℝ)) :=
  let h := exists_isIndexedIOOptimal_of_nonempty_ne_univ
    hd_cont hd_nonneg hd_coercive A b s xObs hΩ hne
  (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose)

/-- `canonicalIOSolver` produces an `IsIndexedIOOptimal` tuple on every cluster `s`. -/
theorem canonicalIOSolver_isIndexedIOOptimal [Fintype m] [Fintype n] {d : (n → ℝ) → (n → ℝ) → ℝ}
    (hd_cont : ∀ x, Continuous fun z ↦ d z x) (hd_nonneg : ∀ z x, 0 ≤ d z x)
    (hd_coercive : ∀ x, Filter.Tendsto (fun z ↦ d z x) (Filter.cocompact (n → ℝ)) Filter.atTop)
    (A : Matrix m n ℝ) (b : m → ℝ) (xObs : κ → (n → ℝ)) (hΩ : (polyhedronOmega A b).Nonempty)
    (hne : polyhedronOmega A b ≠ Set.univ) (s : Finset κ) :
    let sol := canonicalIOSolver hd_cont hd_nonneg hd_coercive A b xObs hΩ hne s
    IsIndexedIOOptimal d A b s xObs sol.1 sol.2.1 sol.2.2.1 sol.2.2.2 :=
  (exists_isIndexedIOOptimal_of_nonempty_ne_univ hd_cont hd_nonneg hd_coercive
    A b s xObs hΩ hne).choose_spec.choose_spec.choose_spec.choose_spec

/-- Cluster representatives `x` and cost vectors `c` from a deterministic `IO` solver. -/
def embIOX (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) × (κ → (n → ℝ)))
    (P : Fin L → Finset κ) : Fin L → (n → ℝ) := fun l ↦ (ioSolve (P l)).2.2.1

lemma embIOX_def (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) × (κ → (n → ℝ)))
    (P : Fin L → Finset κ) : embIOX ioSolve P = fun l ↦ (ioSolve (P l)).2.2.1 := rfl
@[simp, grind =] lemma embIOX_apply (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
    (κ → (n → ℝ))) (P : Fin L → Finset κ) (l : Fin L) :
    embIOX ioSolve P l = (ioSolve (P l)).2.2.1 := rfl

/-- Cluster cost vectors `c` returned by a deterministic `IO` solver. -/
def embIOC (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) × (κ → (n → ℝ)))
    (P : Fin L → Finset κ) : Fin L → (n → ℝ) := fun l ↦ (ioSolve (P l)).1

lemma embIOC_def (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) × (κ → (n → ℝ)))
    (P : Fin L → Finset κ) : embIOC ioSolve P = fun l ↦ (ioSolve (P l)).1 := rfl
@[simp, grind =] lemma embIOC_apply (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
    (κ → (n → ℝ))) (P : Fin L → Finset κ) (l : Fin L) :
    embIOC ioSolve P l = (ioSolve (P l)).1 := rfl

/-- Deterministic Voronoi reassignment step of `EMB-MLIO` assigning each observation `k ∈ S` to
the least index `l : Fin L` minimizing `d (x l) (xObs k)`. -/
noncomputable def embReassign [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (xObs : κ → (n → ℝ)) (S : Finset κ) (x : Fin L → (n → ℝ)) : Fin L → Finset κ :=
  ProbabilityTheory.voronoiCluster S fun k ↦
    ProbabilityTheory.genVoronoiAssign (fun u z ↦ d z u) x (xObs k)

lemma embReassign_def [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ) (xObs : κ → (n → ℝ))
    (S : Finset κ) (x : Fin L → (n → ℝ)) : embReassign d xObs S x = ProbabilityTheory.voronoiCluster
      S fun k ↦ ProbabilityTheory.genVoronoiAssign (fun u z ↦ d z u) x (xObs k) := rfl
@[simp, grind =] lemma embReassign_apply [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (xObs : κ → (n → ℝ)) (S : Finset κ) (x : Fin L → (n → ℝ)) (l : Fin L) :
    embReassign d xObs S x l = ProbabilityTheory.voronoiCluster S
      (fun k ↦ ProbabilityTheory.genVoronoiAssign (fun u z ↦ d z u) x (xObs k)) l := rfl

/-- When `d` is symmetric (`d u v = d v u`), assigning by `d z u` coincides with `d u z`. -/
lemma genVoronoiAssign_swap_of_symm [NeZero L] {d : (n → ℝ) → (n → ℝ) → ℝ}
    (hsymm : ∀ u v, d u v = d v u) (x : Fin L → (n → ℝ)) :
    ProbabilityTheory.genVoronoiAssign (fun u z ↦ d z u) x =
      ProbabilityTheory.genVoronoiAssign d x := by
  have hfn : (fun u z ↦ d z u) = d := by ext u z; exact hsymm z u
  rw [hfn]

/-- `embReassign d xObs S x` is always a valid cluster partition of `S`. -/
theorem embReassign_isClusterPartition [DecidableEq κ] [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (xObs : κ → (n → ℝ)) (S : Finset κ) (x : Fin L → (n → ℝ)) :
    ProbabilityTheory.IsClusterPartition S Finset.univ (embReassign d xObs S x) :=
  ProbabilityTheory.isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _

/-- Voronoi reassignment optimality for `indexedMlioObj`. -/
theorem indexedMlioObj_embReassign_le [DecidableEq κ] [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (xObs : κ → (n → ℝ)) (S : Finset κ) (x : Fin L → (n → ℝ)) {P' : Fin L → Finset κ}
    (hP' : ProbabilityTheory.IsClusterPartition S Finset.univ P') :
    indexedMlioObj d xObs (embReassign d xObs S x) x ≤ indexedMlioObj d xObs P' x := by
  let a : κ → Fin L := fun k ↦ ProbabilityTheory.genVoronoiAssign (fun u z ↦ d z u) x (xObs k)
  have hlhs : indexedMlioObj d xObs (embReassign d xObs S x) x = ∑ k ∈ S, d (x (a k)) (xObs k) := by
    have h1 : indexedMlioObj d xObs (embReassign d xObs S x) x =
        ∑ l : Fin L, ∑ k ∈ ProbabilityTheory.voronoiCluster S a l, d (x (a k)) (xObs k) := by
      simp only [indexedMlioObj_apply, indexedClusterLoss_apply, embReassign_apply]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      rw [((ProbabilityTheory.mem_voronoiCluster_iff S a l k).mp hk).2]
    exact h1.trans ((embReassign_isClusterPartition d xObs S x).sum_biUnion _).symm
  rw [hlhs, hP'.sum_biUnion (fun k ↦ d (x (a k)) (xObs k)), indexedMlioObj_apply]
  refine Finset.sum_le_sum fun l _ ↦ ?_; rw [indexedClusterLoss_apply]
  exact Finset.sum_le_sum fun k _ ↦
    ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign (fun u z ↦ d z u) x (xObs k) l

/-- Finite-set Voronoi reassignment optimality via `ProbabilityTheory.genCVTEnergy_voronoi_le`. -/
theorem mlioObj_embReassign_le [DecidableEq (n → ℝ)] [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X : Finset (n → ℝ)) (x : Fin L → (n → ℝ)) {P' : Fin L → Finset (n → ℝ)}
    (hP' : ProbabilityTheory.IsClusterPartition X Finset.univ P') :
    mlioObj d (embReassign d id X x) x ≤ mlioObj d P' x := by
  rw [mlioObj_eq_genCVTEnergy, mlioObj_eq_genCVTEnergy]
  exact ProbabilityTheory.genCVTEnergy_voronoi_le hP' (fun _ _ ↦ Finset.mem_univ _)
    fun u _ l _ ↦ ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign (fun u z ↦ d z u) x u l

/-- One full partition update in `EMB-MLIO`: solve `IO` on each cluster and reassign `S`. -/
noncomputable def embNextPartition [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (xObs : κ → (n → ℝ)) (S : Finset κ) (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      (κ → (n → ℝ))) (P : Fin L → Finset κ) : Fin L → Finset κ :=
  embReassign d xObs S (embIOX ioSolve P)

lemma embNextPartition_def [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (xObs : κ → (n → ℝ)) (S : Finset κ) (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      (κ → (n → ℝ))) (P : Fin L → Finset κ) :
    embNextPartition d xObs S ioSolve P = embReassign d xObs S (embIOX ioSolve P) := rfl
@[simp, grind =] lemma embNextPartition_apply [NeZero L]
    (d : (n → ℝ) → (n → ℝ) → ℝ) (xObs : κ → (n → ℝ)) (S : Finset κ) (ioSolve : Finset κ →
      (n → ℝ) × (m → ℝ) × (n → ℝ) × (κ → (n → ℝ))) (P : Fin L → Finset κ) :
    embNextPartition d xObs S ioSolve P = embReassign d xObs S (embIOX ioSolve P) := rfl

/-- `IsIndexedIOFeasible` transfers across clusters via `E' k := xObs k - z`. -/
lemma isIndexedIOFeasible_transfer [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {s s' : Finset κ} {xObs : κ → (n → ℝ)} {c : n → ℝ} {y : m → ℝ} {z : n → ℝ} {E : κ → (n → ℝ)}
    (h : IsIndexedIOFeasible A b s xObs c y z E) :
    IsIndexedIOFeasible A b s' xObs c y z (fun k ↦ xObs k - z) :=
  ⟨h.1, h.2.1, h.2.2.1, fun _ _ ↦ by simp only [sub_sub_cancel], h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- `IO` optimality of `ioSolve` on `P'` yields `indexedMlioObj` descent against `embIOX ioSolve P`.
-/
lemma indexedMlioObj_embIOX_le_of_optimal [Fintype m] [Fintype n] {d : (n → ℝ) → (n → ℝ) → ℝ}
    {A : Matrix m n ℝ} {b : m → ℝ} {xObs : κ → (n → ℝ)} {ioSolve : Finset κ → (n → ℝ) × (m → ℝ) ×
      (n → ℝ) × (κ → (n → ℝ))} (hsolver : ∀ s, IsIndexedIOOptimal d A b s xObs (ioSolve s).1
      (ioSolve s).2.1 (ioSolve s).2.2.1 (ioSolve s).2.2.2) (P' P : Fin L → Finset κ) :
    indexedMlioObj d xObs P' (embIOX ioSolve P') ≤ indexedMlioObj d xObs P' (embIOX ioSolve P) :=
  Finset.sum_le_sum fun l _ ↦
    (hsolver (P' l)).le_loss (isIndexedIOFeasible_transfer (hsolver (P l)).isIndexedIOFeasible)

/-- `IO` optimality of `ioSolve` ensures condition (ii) of partial optimality against
`omegaOptSet (polyhedronOmega A b)`. -/
lemma embIOX_le_omegaOpt [Fintype m] [Fintype n] {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ}
    {b : m → ℝ} {xObs : κ → (n → ℝ)} {ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      (κ → (n → ℝ))} (hsolver : ∀ s, IsIndexedIOOptimal d A b s xObs (ioSolve s).1 (ioSolve s).2.1
      (ioSolve s).2.2.1 (ioSolve s).2.2.2) (P : Fin L → Finset κ) {x' : Fin L → (n → ℝ)}
    (hx' : ∀ l : Fin L, x' l ∈ omegaOptSet (polyhedronOmega A b)) :
    indexedMlioObj d xObs P (embIOX ioSolve P) ≤ indexedMlioObj d xObs P x' :=
  Finset.sum_le_sum fun l _ ↦ by
    have hfr : x' l ∈ frontier (polyhedronOmega A b) := by
      rw [← omegaOptSet_polyhedronOmega_eq_frontier]; exact hx' l
    exact (hsolver (P l)).le_loss
      (exists_isIndexedIOFeasible_of_mem_frontier
        A b (P l) xObs hfr).choose_spec.choose_spec.choose_spec.1

/-- Finiteness and `Finset` enumeration of `indexedAllPartitions S L` and `allPartitions X L`. -/
theorem indexedAllPartitions_finite [DecidableEq κ] (S : Finset κ) (L : ℕ) :
    (indexedAllPartitions S L).Finite :=
  (Set.Finite.pi fun _ : Fin L ↦ Finset.finite_toSet S.powerset).subset fun _ hP l _ ↦
    Finset.mem_powerset.mpr (hP.subset (Finset.mem_univ l))

/-- Finset enumeration of all `L`-cluster partitions of an indexed set `S : Finset κ`. -/
noncomputable def indexedAllPartitionsFinset [DecidableEq κ] (S : Finset κ) (L : ℕ) :
    Finset (Fin L → Finset κ) := (indexedAllPartitions_finite S L).toFinset

/-- Finset enumeration of all `L`-cluster partitions of a finite point set `X`. -/
noncomputable def allPartitionsFinset [DecidableEq (n → ℝ)] (X : Finset (n → ℝ)) (L : ℕ) :
    Finset (Fin L → Finset (n → ℝ)) := indexedAllPartitionsFinset X L

@[simp, grind =] lemma mem_indexedAllPartitionsFinset_iff [DecidableEq κ] (S : Finset κ) (L : ℕ)
    (P : Fin L → Finset κ) : P ∈ indexedAllPartitionsFinset S L ↔
      ProbabilityTheory.IsClusterPartition S Finset.univ P := Set.Finite.mem_toFinset _
@[simp, grind =] lemma mem_allPartitionsFinset_iff [DecidableEq (n → ℝ)] (X : Finset (n → ℝ))
    (L : ℕ) (P : Fin L → Finset (n → ℝ)) : P ∈ allPartitionsFinset X L ↔
      ProbabilityTheory.IsClusterPartition X Finset.univ P :=
  mem_indexedAllPartitionsFinset_iff X L P

/-- Cardinality of `indexedAllPartitionsFinset S L` equals `Nat.card (indexedAllPartitions S L)`. -/
theorem card_indexedAllPartitionsFinset [DecidableEq κ] (S : Finset κ) (L : ℕ) :
    (indexedAllPartitionsFinset S L).card = Nat.card (indexedAllPartitions S L) := by
  classical
  let _ : Fintype (indexedAllPartitions S L) := (indexedAllPartitions_finite S L).fintype
  rw [Nat.card_eq_fintype_card, indexedAllPartitionsFinset]; simp

/-- Cardinality of `allPartitionsFinset X L` equals `Nat.card (allPartitions X L)`. -/
theorem card_allPartitionsFinset [DecidableEq (n → ℝ)] (X : Finset (n → ℝ)) (L : ℕ) :
    (allPartitionsFinset X L).card = Nat.card (allPartitions X L) :=
  card_indexedAllPartitionsFinset X L

end EMBDefs

section EMBTraceAndLemma

variable {L : ℕ} {m n κ : Type*}

/-- Stopping condition at partition `P` in `EMB-MLIO`: either `embNextPartition P = P` or the
reassignment step leaves `indexedMlioObj` unchanged. -/
def embStopsAt [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ) (xObs : κ → (n → ℝ))
    (S : Finset κ) (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) × (κ → (n → ℝ)))
    (P : Fin L → Finset κ) : Prop := embNextPartition d xObs S ioSolve P = P ∨
  indexedMlioObj d xObs (embNextPartition d xObs S ioSolve P) (embIOX ioSolve P) =
    indexedMlioObj d xObs P (embIOX ioSolve P)

lemma embStopsAt_def [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ) (xObs : κ → (n → ℝ))
    (S : Finset κ) (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) × (κ → (n → ℝ)))
    (P : Fin L → Finset κ) : embStopsAt d xObs S ioSolve P = (embNextPartition d xObs S ioSolve P =
      P ∨ indexedMlioObj d xObs (embNextPartition d xObs S ioSolve P) (embIOX ioSolve P) =
      indexedMlioObj d xObs P (embIOX ioSolve P)) := rfl
@[simp, grind =] lemma embStopsAt_iff [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (xObs : κ → (n → ℝ)) (S : Finset κ) (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      (κ → (n → ℝ))) (P : Fin L → Finset κ) : embStopsAt d xObs S ioSolve P ↔
      embNextPartition d xObs S ioSolve P = P ∨ indexedMlioObj d xObs
        (embNextPartition d xObs S ioSolve P) (embIOX ioSolve P) =
        indexedMlioObj d xObs P (embIOX ioSolve P) := Iff.rfl

/-- Equivalent objective form of `embStopsAt`: stopping holds iff `indexedMlioObj` does not
strictly decrease under reassignment. -/
lemma embStopsAt_iff_obj_eq [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (xObs : κ → (n → ℝ)) (S : Finset κ) (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      (κ → (n → ℝ))) (P : Fin L → Finset κ) : embStopsAt d xObs S ioSolve P ↔
      indexedMlioObj d xObs (embNextPartition d xObs S ioSolve P) (embIOX ioSolve P) =
        indexedMlioObj d xObs P (embIOX ioSolve P) :=
  ⟨fun h ↦ h.elim (fun heq ↦ by rw [heq]) id, Or.inr⟩

/-- Whenever `embStopsAt` fails at a valid partition `P`, reassignment strictly decreases
`indexedMlioObj`. -/
lemma embNext_obj_lt_of_not_embStopsAt [DecidableEq κ] [NeZero L] {d : (n → ℝ) → (n → ℝ) → ℝ}
    {xObs : κ → (n → ℝ)} {S : Finset κ} {ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      (κ → (n → ℝ))} {P : Fin L → Finset κ}
    (hP : ProbabilityTheory.IsClusterPartition S Finset.univ P)
    (hns : ¬ embStopsAt d xObs S ioSolve P) : indexedMlioObj d xObs
      (embNextPartition d xObs S ioSolve P) (embIOX ioSolve P) <
      indexedMlioObj d xObs P (embIOX ioSolve P) := by
  have hle := indexedMlioObj_embReassign_le d xObs S (embIOX ioSolve P) hP
  rw [← embNextPartition_apply] at hle; exact lt_of_le_of_ne hle fun heq ↦ hns (Or.inr heq)

/-- Unbounded partition trace of `EMB-MLIO` starting from `P₀` using deterministic `ioSolve`. -/
noncomputable def embTrace [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (xObs : κ → (n → ℝ)) (S : Finset κ) (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      (κ → (n → ℝ))) (P₀ : Fin L → Finset κ) (t : ℕ) : Fin L → Finset κ :=
  (embNextPartition d xObs S ioSolve)^[t] P₀

@[simp] lemma embTrace_zero [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (xObs : κ → (n → ℝ)) (S : Finset κ) (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      (κ → (n → ℝ))) (P₀ : Fin L → Finset κ) : embTrace d xObs S ioSolve P₀ 0 = P₀ := rfl
lemma embTrace_succ [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ) (xObs : κ → (n → ℝ))
    (S : Finset κ) (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) × (κ → (n → ℝ)))
    (P₀ : Fin L → Finset κ) (t : ℕ) : embTrace d xObs S ioSolve P₀ (t + 1) =
      embNextPartition d xObs S ioSolve (embTrace d xObs S ioSolve P₀ t) :=
  Function.iterate_succ_apply' _ t P₀
lemma embTrace_isClusterPartition [DecidableEq κ] [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (xObs : κ → (n → ℝ)) (S : Finset κ) (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      (κ → (n → ℝ))) {P₀ : Fin L → Finset κ}
    (hP₀ : ProbabilityTheory.IsClusterPartition S Finset.univ P₀) (t : ℕ) :
    ProbabilityTheory.IsClusterPartition S Finset.univ (embTrace d xObs S ioSolve P₀ t) := by
  induction t with | zero => exact hP₀ | succ t _ =>
    rw [embTrace_succ, embNextPartition_apply]; exact embReassign_isClusterPartition d xObs S _

/-- Strict objective descent across active iterations of `embTrace`. -/
theorem embTrace_strict_descent [Fintype m] [Fintype n] [DecidableEq κ] [NeZero L]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {xObs : κ → (n → ℝ)} {S : Finset κ}
    {ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) × (κ → (n → ℝ))}
    (hsolver : ∀ s, IsIndexedIOOptimal d A b s xObs (ioSolve s).1 (ioSolve s).2.1
      (ioSolve s).2.2.1 (ioSolve s).2.2.2) {P₀ : Fin L → Finset κ}
    (hP₀ : ProbabilityTheory.IsClusterPartition S Finset.univ P₀)
    {t : ℕ} (hactive : ∀ s < t, ¬ embStopsAt d xObs S ioSolve (embTrace d xObs S ioSolve P₀ s))
    {i j : ℕ} (hij : i < j) (hj : j ≤ t) :
    indexedMlioObj d xObs (embTrace d xObs S ioSolve P₀ j)
      (embIOX ioSolve (embTrace d xObs S ioSolve P₀ j)) < indexedMlioObj d xObs
      (embTrace d xObs S ioSolve P₀ i) (embIOX ioSolve (embTrace d xObs S ioSolve P₀ i)) := by
  have hstep : ∀ s < t, indexedMlioObj d xObs (embTrace d xObs S ioSolve P₀ (s + 1))
        (embIOX ioSolve (embTrace d xObs S ioSolve P₀ (s + 1))) < indexedMlioObj d xObs
        (embTrace d xObs S ioSolve P₀ s) (embIOX ioSolve (embTrace d xObs S ioSolve P₀ s)) := by
    intro s hs; have h1 := indexedMlioObj_embIOX_le_of_optimal hsolver
      (embTrace d xObs S ioSolve P₀ (s + 1)) (embTrace d xObs S ioSolve P₀ s)
    rw [embTrace_succ] at h1 ⊢
    exact h1.trans_lt (embNext_obj_lt_of_not_embStopsAt
      (embTrace_isClusterPartition d xObs S ioSolve hP₀ s) (hactive s hs))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij; induction k with
  | zero => exact hstep i (by omega)
  | succ k ih => exact (hstep (i + k + 1) (by omega)).trans (ih (by omega) (by omega))

/-- Any partition of `S` is visited at most once along an active `EMB-MLIO` trace. -/
theorem embTrace_pairwise_ne [Fintype m] [Fintype n] [DecidableEq κ] [NeZero L]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {xObs : κ → (n → ℝ)} {S : Finset κ}
    {ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) × (κ → (n → ℝ))}
    (hsolver : ∀ s, IsIndexedIOOptimal d A b s xObs (ioSolve s).1 (ioSolve s).2.1
      (ioSolve s).2.2.1 (ioSolve s).2.2.2) {P₀ : Fin L → Finset κ}
    (hP₀ : ProbabilityTheory.IsClusterPartition S Finset.univ P₀)
    {t : ℕ} (hactive : ∀ s < t, ¬ embStopsAt d xObs S ioSolve (embTrace d xObs S ioSolve P₀ s))
    {i j : ℕ} (hij : i < j) (hj : j ≤ t) :
    embTrace d xObs S ioSolve P₀ i ≠ embTrace d xObs S ioSolve P₀ j := fun heq ↦ by
  have hlt := embTrace_strict_descent hsolver hP₀ hactive hij hj
  rw [heq] at hlt; exact lt_irrefl _ hlt

/-- Even without deterministic `IO` tie-breaking, any active sequence `(P_t, x_t)` where each `x_t`
is `IO`-optimal for `P_t` and reassignment strictly decreases `indexedMlioObj` has strictly
decreasing objectives and visits every partition at most once. -/
theorem embActiveSequence_pairwise_ne [Fintype m] [Fintype n] {d : (n → ℝ) → (n → ℝ) → ℝ}
    {A : Matrix m n ℝ} {b : m → ℝ} {xObs : κ → (n → ℝ)} {P : ℕ → Fin L → Finset κ}
    {c x : ℕ → Fin L → (n → ℝ)} {y : ℕ → Fin L → (m → ℝ)} {E : ℕ → Fin L → (κ → (n → ℝ))}
    (hio : ∀ t l, IsIndexedIOOptimal d A b (P t l) xObs (c t l) (y t l) (x t l) (E t l))
    {T : ℕ} (hdec : ∀ t < T, indexedMlioObj d xObs (P (t + 1)) (x t) <
      indexedMlioObj d xObs (P t) (x t)) {i j : ℕ} (hij : i < j) (hj : j ≤ T) : P i ≠ P j := by
  have hval_step : ∀ t < T, indexedMlioObj d xObs (P (t + 1)) (x (t + 1)) <
      indexedMlioObj d xObs (P t) (x t) := fun t ht ↦ ((Finset.sum_le_sum fun l _ ↦
    (hio (t + 1) l).le_loss (isIndexedIOFeasible_transfer (hio t l).isIndexedIOFeasible))).trans_lt
      (hdec t ht)
  have hval_lt : ∀ {a b : ℕ}, a < b → b ≤ T →
      indexedMlioObj d xObs (P b) (x b) < indexedMlioObj d xObs (P a) (x a) := by
    intro a b hab hb; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab; induction k with
    | zero => exact hval_step a (by omega)
    | succ k ih => exact (hval_step (a + k + 1) (by omega)).trans (ih (by omega) (by omega))
  intro heq; have hlt := hval_lt hij hj
  have hle : indexedMlioObj d xObs (P i) (x i) ≤ indexedMlioObj d xObs (P j) (x j) :=
    Finset.sum_le_sum fun l _ ↦ by
      have hf := isIndexedIOFeasible_transfer (hio j l).isIndexedIOFeasible (s' := P i l)
      simpa only [heq] using (hio i l).le_loss hf
  linarith

end EMBTraceAndLemma

section EMBRunAndConvergence
variable {L : ℕ} {m n κ : Type*}

/-- Fuel-bounded auxiliary loop shared by repaired (`overwriteStop = false`) and literal
(`overwriteStop = true`) `EMB-MLIO` runs. -/
noncomputable def embRunAux [DecidableEq κ] [NeZero L] (overwriteStop : Bool)
    (d : (n → ℝ) → (n → ℝ) → ℝ) (xObs : κ → (n → ℝ)) (S : Finset κ) (ioSolve : Finset κ →
      (n → ℝ) × (m → ℝ) × (n → ℝ) × (κ → (n → ℝ))) (fuel : ℕ) (P : Fin L → Finset κ) :
    ℕ × (Fin L → Finset κ) × (Fin L → (n → ℝ)) × (Fin L → (n → ℝ)) :=
  let x := embIOX ioSolve P; let c := embIOC ioSolve P; let P_new := embReassign d xObs S x
  if P_new = P ∨ indexedMlioObj d xObs P_new x = indexedMlioObj d xObs P x then
    (1, cond overwriteStop P_new P, x, c)
  else match fuel with
    | 0 => (1, P, x, c)
    | fuel' + 1 => ((embRunAux overwriteStop d xObs S ioSolve fuel' P_new).1 + 1,
        (embRunAux overwriteStop d xObs S ioSolve fuel' P_new).2)

/-- Repaired `EMB-MLIO` run parameterized by a deterministic `IO` solver `ioSolve`. -/
noncomputable def embMLIORunWith [DecidableEq κ] [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (xObs : κ → (n → ℝ)) (S : Finset κ) (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      (κ → (n → ℝ))) (P₀ : Fin L → Finset κ) :
    ℕ × (Fin L → Finset κ) × (Fin L → (n → ℝ)) × (Fin L → (n → ℝ)) :=
  embRunAux false d xObs S ioSolve (indexedAllPartitionsFinset S L).card P₀

/-- Repaired `EMB-MLIO` run on a finite set `X` instantiated with `canonicalIOSolver`. -/
noncomputable def embMLIORun [Fintype m] [Fintype n] [DecidableEq (n → ℝ)] [NeZero L]
    {d : (n → ℝ) → (n → ℝ) → ℝ} (hd_cont : ∀ x, Continuous fun z ↦ d z x)
    (hd_nonneg : ∀ z x, 0 ≤ d z x)
    (hd_coercive : ∀ x, Filter.Tendsto (fun z ↦ d z x) (Filter.cocompact (n → ℝ)) Filter.atTop)
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ)) (hΩ : (polyhedronOmega A b).Nonempty)
    (hne : polyhedronOmega A b ≠ Set.univ) (P₀ : Fin L → Finset (n → ℝ)) :
    ℕ × (Fin L → Finset (n → ℝ)) × (Fin L → (n → ℝ)) × (Fin L → (n → ℝ)) :=
  embMLIORunWith d id X (canonicalIOSolver hd_cont hd_nonneg hd_coercive A b id hΩ hne) P₀

/-- Alternating `EMB-MLIO` run with zero-improvement partition overwrite enabled. -/
noncomputable def embLiteralRunWith [DecidableEq κ] [NeZero L] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (xObs : κ → (n → ℝ)) (S : Finset κ) (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      (κ → (n → ℝ))) (P₀ : Fin L → Finset κ) :
    ℕ × (Fin L → Finset κ) × (Fin L → (n → ℝ)) × (Fin L → (n → ℝ)) :=
  embRunAux true d xObs S ioSolve (indexedAllPartitionsFinset S L).card P₀

/-- Alternating `EMB-MLIO` run on `X` via `canonicalIOSolver` with partition overwrite. -/
noncomputable def embLiteralRun [Fintype m] [Fintype n] [DecidableEq (n → ℝ)] [NeZero L]
    {d : (n → ℝ) → (n → ℝ) → ℝ} (hd_cont : ∀ x, Continuous fun z ↦ d z x)
    (hd_nonneg : ∀ z x, 0 ≤ d z x)
    (hd_coercive : ∀ x, Filter.Tendsto (fun z ↦ d z x) (Filter.cocompact (n → ℝ)) Filter.atTop)
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ)) (hΩ : (polyhedronOmega A b).Nonempty)
    (hne : polyhedronOmega A b ≠ Set.univ) (P₀ : Fin L → Finset (n → ℝ)) :
    ℕ × (Fin L → Finset (n → ℝ)) × (Fin L → (n → ℝ)) × (Fin L → (n → ℝ)) :=
  embLiteralRunWith d id X (canonicalIOSolver hd_cont hd_nonneg hd_coercive A b id hΩ hne) P₀

private noncomputable def embBelowFinset [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (xObs : κ → (n → ℝ)) (S : Finset κ) (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      (κ → (n → ℝ))) (P : Fin L → Finset κ) : Finset (Fin L → Finset κ) := by
  classical exact (indexedAllPartitionsFinset S L).filter fun Q ↦
    indexedMlioObj d xObs Q (embIOX ioSolve Q) < indexedMlioObj d xObs P (embIOX ioSolve P)

private lemma mem_embBelowFinset_iff [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (xObs : κ → (n → ℝ)) (S : Finset κ) (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      (κ → (n → ℝ))) (P Q : Fin L → Finset κ) :
    Q ∈ embBelowFinset d xObs S ioSolve P ↔ ProbabilityTheory.IsClusterPartition S Finset.univ Q ∧
      indexedMlioObj d xObs Q (embIOX ioSolve Q) < indexedMlioObj d xObs P (embIOX ioSolve P) := by
  classical rw [embBelowFinset, Finset.mem_filter, mem_indexedAllPartitionsFinset_iff]

private lemma card_embBelowFinset_add_one_le [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (xObs : κ → (n → ℝ)) (S : Finset κ) (ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      (κ → (n → ℝ))) {P : Fin L → Finset κ}
    (hP : ProbabilityTheory.IsClusterPartition S Finset.univ P) :
    (embBelowFinset d xObs S ioSolve P).card + 1 ≤ (indexedAllPartitionsFinset S L).card := by
  have hP_not : P ∉ embBelowFinset d xObs S ioSolve P := by
    rw [mem_embBelowFinset_iff]; exact fun ⟨_, h⟩ ↦ lt_irrefl _ h
  have hsub : insert P (embBelowFinset d xObs S ioSolve P) ⊆ indexedAllPartitionsFinset S L := by
    intro Q hQ; rw [mem_indexedAllPartitionsFinset_iff]
    exact (Finset.mem_insert.mp hQ).elim (fun h ↦ h ▸ hP)
      fun h ↦ ((mem_embBelowFinset_iff d xObs S ioSolve P Q).mp h).1
  simpa [Finset.card_insert_of_notMem hP_not] using Finset.card_le_card hsub

private lemma embBelowFinset_step_lt [Fintype m] [Fintype n] [DecidableEq κ] [NeZero L]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {xObs : κ → (n → ℝ)} {S : Finset κ}
    {ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) × (κ → (n → ℝ))}
    (hsolver : ∀ s, IsIndexedIOOptimal d A b s xObs (ioSolve s).1 (ioSolve s).2.1
      (ioSolve s).2.2.1 (ioSolve s).2.2.2) {P : Fin L → Finset κ}
    (hP : ProbabilityTheory.IsClusterPartition S Finset.univ P)
    (hns : ¬ embStopsAt d xObs S ioSolve P) :
    (embBelowFinset d xObs S ioSolve (embNextPartition d xObs S ioSolve P)).card + 1 ≤
      (embBelowFinset d xObs S ioSolve P).card := by
  let P_new := embNextPartition d xObs S ioSolve P
  have hval_lt : indexedMlioObj d xObs P_new (embIOX ioSolve P_new) <
      indexedMlioObj d xObs P (embIOX ioSolve P) :=
    (indexedMlioObj_embIOX_le_of_optimal hsolver P_new P).trans_lt
      (embNext_obj_lt_of_not_embStopsAt hP hns)
  have hnot : P_new ∉ embBelowFinset d xObs S ioSolve P_new := by
    rw [mem_embBelowFinset_iff]; exact fun ⟨_, h⟩ ↦ lt_irrefl _ h
  have hsub : insert P_new (embBelowFinset d xObs S ioSolve P_new) ⊆
      embBelowFinset d xObs S ioSolve P := fun Q hQ ↦ by
    rcases Finset.mem_insert.mp hQ with rfl | hQB
    · exact (mem_embBelowFinset_iff d xObs S ioSolve P P_new).mpr
        ⟨embReassign_isClusterPartition d xObs S _, hval_lt⟩
    · obtain ⟨hQp, hQl⟩ := (mem_embBelowFinset_iff d xObs S ioSolve P_new Q).mp hQB
      exact (mem_embBelowFinset_iff d xObs S ioSolve P Q).mpr ⟨hQp, hQl.trans hval_lt⟩
  have hc := Finset.card_le_card hsub; rwa [Finset.card_insert_of_notMem hnot] at hc

private def embAuxProp [DecidableEq κ] [NeZero L] (overwriteStop : Bool)
    (d : (n → ℝ) → (n → ℝ) → ℝ) (xObs : κ → (n → ℝ)) (S : Finset κ) (ioSolve : Finset κ →
      (n → ℝ) × (m → ℝ) × (n → ℝ) × (κ → (n → ℝ))) (P : Fin L → Finset κ)
    (res : ℕ × (Fin L → Finset κ) × (Fin L → (n → ℝ)) × (Fin L → (n → ℝ))) : Prop :=
  1 ≤ res.1 ∧ res.1 ≤ (embBelowFinset d xObs S ioSolve P).card + 1 ∧
    ProbabilityTheory.IsClusterPartition S Finset.univ res.2.1 ∧
    (∃ P_pre : Fin L → Finset κ, ProbabilityTheory.IsClusterPartition S Finset.univ P_pre ∧
      res.2.2.1 = embIOX ioSolve P_pre ∧ res.2.2.2 = embIOC ioSolve P_pre ∧
      embStopsAt d xObs S ioSolve P_pre ∧ (overwriteStop = false → res.2.1 = P_pre)) ∧
    indexedMlioObj d xObs res.2.1 res.2.2.1 ≤ indexedMlioObj d xObs P (embIOX ioSolve P)

private lemma embRunAux_spec [Fintype m] [Fintype n] [DecidableEq κ] [NeZero L]
    (overwriteStop : Bool) {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    {xObs : κ → (n → ℝ)} {S : Finset κ} {ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      (κ → (n → ℝ))} (hsolver : ∀ s, IsIndexedIOOptimal d A b s xObs (ioSolve s).1 (ioSolve s).2.1
      (ioSolve s).2.2.1 (ioSolve s).2.2.2) : ∀ (fuel : ℕ) (P : Fin L → Finset κ),
      ProbabilityTheory.IsClusterPartition S Finset.univ P →
      (embBelowFinset d xObs S ioSolve P).card ≤ fuel → embAuxProp overwriteStop d xObs S ioSolve P
        (embRunAux overwriteStop d xObs S ioSolve fuel P) := by
  have hstop_ok : ∀ {P : Fin L → Finset κ}, ProbabilityTheory.IsClusterPartition S Finset.univ P →
      embStopsAt d xObs S ioSolve P → embAuxProp overwriteStop d xObs S ioSolve P
        (1, cond overwriteStop (embReassign d xObs S (embIOX ioSolve P)) P,
          embIOX ioSolve P, embIOC ioSolve P) := by
    intro P hP hstop; have heq := (embStopsAt_iff_obj_eq d xObs S ioSolve P).mp hstop
    cases overwriteStop <;> dsimp only [embAuxProp]
    · exact ⟨le_rfl, Nat.le_add_left 1 _, hP, ⟨P, hP, rfl, rfl, hstop, fun _ ↦ rfl⟩, le_rfl⟩
    · exact ⟨le_rfl, Nat.le_add_left 1 _, embReassign_isClusterPartition d xObs S _,
        ⟨P, hP, rfl, rfl, hstop, by simp⟩, heq.le⟩
  intro fuel; induction fuel with
  | zero =>
    intro P hP _
    have hstop : embStopsAt d xObs S ioSolve P := by
      by_contra hcon; have := embBelowFinset_step_lt hsolver hP hcon; omega
    rw [embRunAux.eq_def]; dsimp only; split_ifs with hcond
    · exact hstop_ok hP hstop
    · exact absurd hstop hcond
  | succ fuel' ih =>
    intro P hP _
    rw [embRunAux.eq_def]; dsimp only; split_ifs with hcond
    · exact hstop_ok hP hcond
    · have hstop : ¬ embStopsAt d xObs S ioSolve P := hcond
      have hstep := embBelowFinset_step_lt hsolver hP hstop
      rcases ih (embNextPartition d xObs S ioSolve P) (embReassign_isClusterPartition d xObs S _)
          (by omega) with ⟨h1, h2, h3, ⟨P_pre, hPre1, hPre2, hPre3, hPre4, hPre5⟩, h4⟩
      have hval_le := (indexedMlioObj_embIOX_le_of_optimal hsolver
        (embNextPartition d xObs S ioSolve P) P).trans
        (embNext_obj_lt_of_not_embStopsAt hP hstop).le
      dsimp only [embAuxProp]; rw [← embNextPartition_apply]
      exact ⟨by omega, by omega, h3, ⟨P_pre, hPre1, hPre2, hPre3, hPre4, hPre5⟩, h4.trans hval_le⟩

private lemma embLiteralRunWith_eq_of_embStopsAt [DecidableEq κ] [NeZero L]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {xObs : κ → (n → ℝ)} {S : Finset κ} {ioSolve : Finset κ →
      (n → ℝ) × (m → ℝ) × (n → ℝ) × (κ → (n → ℝ))} {P : Fin L → Finset κ}
    (hstop : embStopsAt d xObs S ioSolve P) : embLiteralRunWith d xObs S ioSolve P =
      (1, embReassign d xObs S (embIOX ioSolve P), embIOX ioSolve P, embIOC ioSolve P) := by
  dsimp only [embLiteralRunWith]; rw [embRunAux.eq_def]; dsimp only; split_ifs with hcond
  · rfl
  · exact absurd hstop hcond

private lemma embRunAux_card_spec [Fintype m] [Fintype n] [DecidableEq κ] [NeZero L]
    (ow : Bool) {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    {xObs : κ → (n → ℝ)} {S : Finset κ} {ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      (κ → (n → ℝ))} (hsolver : ∀ s, IsIndexedIOOptimal d A b s xObs (ioSolve s).1 (ioSolve s).2.1
      (ioSolve s).2.2.1 (ioSolve s).2.2.2) {P₀ : Fin L → Finset κ}
    (hP₀ : ProbabilityTheory.IsClusterPartition S Finset.univ P₀) :
    let res := embRunAux ow d xObs S ioSolve (indexedAllPartitionsFinset S L).card P₀
    1 ≤ res.1 ∧ res.1 ≤ (indexedAllPartitionsFinset S L).card ∧
      ProbabilityTheory.IsClusterPartition S Finset.univ res.2.1 ∧
      (∃ P_pre : Fin L → Finset κ, ProbabilityTheory.IsClusterPartition S Finset.univ P_pre ∧
        res.2.2.1 = embIOX ioSolve P_pre ∧ res.2.2.2 = embIOC ioSolve P_pre ∧
        embStopsAt d xObs S ioSolve P_pre ∧ (ow = false → res.2.1 = P_pre)) ∧
      indexedMlioObj d xObs res.2.1 res.2.2.1 ≤ indexedMlioObj d xObs P₀ (embIOX ioSolve P₀) := by
  have hbelow := card_embBelowFinset_add_one_le d xObs S ioSolve hP₀
  rcases embRunAux_spec ow hsolver (indexedAllPartitionsFinset S L).card P₀ hP₀ (by omega) with
    ⟨h1, h2, h3, hpre, h5⟩
  exact ⟨h1, h2.trans hbelow, h3, hpre, h5⟩

section EMBRunSolverTheorems
variable [Fintype m] [Fintype n] [DecidableEq κ] [NeZero L] {d : (n → ℝ) → (n → ℝ) → ℝ}
  {A : Matrix m n ℝ} {b : m → ℝ} {xObs : κ → (n → ℝ)} {S : Finset κ}
  {ioSolve : Finset κ → (n → ℝ) × (m → ℝ) × (n → ℝ) × (κ → (n → ℝ))}
  (hsolver : ∀ s, IsIndexedIOOptimal d A b s xObs (ioSolve s).1 (ioSolve s).2.1
    (ioSolve s).2.2.1 (ioSolve s).2.2.2)
include hsolver

/-- Every iterate along `embTrace` is `IsIndexedMLIOFeasible` under Slater's condition and
`polyhedronOmega A b ≠ Set.univ`. -/
theorem embTrace_isIndexedMLIOFeasible (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i)
    (hne : polyhedronOmega A b ≠ Set.univ) {P₀ : Fin L → Finset κ}
    (hP₀ : ProbabilityTheory.IsClusterPartition S Finset.univ P₀) (t : ℕ) :
    let Pt := embTrace d xObs S ioSolve P₀ t
    IsIndexedMLIOFeasible S (polyhedronOmega A b) Pt (embIOX ioSolve Pt) (embIOC ioSolve Pt) :=
  isIndexedMLIOFeasible_of_forall_isIndexedIOFeasible_of_slater hslater hne
    (embTrace_isClusterPartition d xObs S ioSolve hP₀ t) fun _ ↦ (hsolver _).isIndexedIOFeasible

/-- Under Slater and `polyhedronOmega A b ≠ Set.univ`, `embMLIORunWith` returns feasible `MLIO`. -/
theorem embMLIORunWith_isIndexedMLIOFeasible (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i)
    (hne : polyhedronOmega A b ≠ Set.univ) {P₀ : Fin L → Finset κ}
    (hP₀ : ProbabilityTheory.IsClusterPartition S Finset.univ P₀) :
    let res := embMLIORunWith d xObs S ioSolve P₀
    IsIndexedMLIOFeasible S (polyhedronOmega A b) res.2.1 res.2.2.1 res.2.2.2 := by
  dsimp only [embMLIORunWith]
  rcases embRunAux_card_spec false hsolver hP₀ with ⟨_, _, hpart, ⟨P_pre, _, hx, hc, _, hpre⟩, _⟩
  rw [hx, hc, hpre rfl]
  exact isIndexedMLIOFeasible_of_forall_isIndexedIOFeasible_of_slater hslater hne
    (hpre rfl ▸ hpart) fun _ ↦ (hsolver _).isIndexedIOFeasible

/-- Monotone improvement of `embMLIORunWith` over any indexed `SEQ-MLIO` starting solution. -/
theorem embMLIORunWith_vs_indexedSeqMLIO (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i)
    (hne : polyhedronOmega A b ≠ Set.univ) {X_seq : Fin L → Finset κ}
    {x_seq c_seq : Fin L → (n → ℝ)}
    (hseq : IsIndexedSeqMLIOSolution d A b S xObs X_seq x_seq c_seq) :
    let res := embMLIORunWith d xObs S ioSolve X_seq
    IsIndexedMLIOFeasible S (polyhedronOmega A b) res.2.1 res.2.2.1 res.2.2.2 ∧
      indexedMlioObj d xObs res.2.1 res.2.2.1 ≤ indexedMlioObj d xObs X_seq x_seq := by
  refine ⟨embMLIORunWith_isIndexedMLIOFeasible hsolver hslater hne hseq.isClusterPartition, ?_⟩
  have hspec := embRunAux_card_spec false hsolver hseq.isClusterPartition
  have hle_seq : indexedMlioObj d xObs X_seq (embIOX ioSolve X_seq) ≤
      indexedMlioObj d xObs X_seq x_seq := Finset.sum_le_sum fun l _ ↦ by
    obtain ⟨y, E, hopt⟩ := hseq.exists_isIndexedIOOptimal l
    exact (hsolver (X_seq l)).le_loss hopt.isIndexedIOFeasible
  exact hspec.2.2.2.2.trans hle_seq

/-- Finite iteration bound: `embMLIORunWith` terminates in `1 ≤ res.1 ≤`
`Nat.card (indexedAllPartitions S L)` iterations. -/
theorem embMLIORunWith_steps_le {P₀ : Fin L → Finset κ}
    (hP₀ : ProbabilityTheory.IsClusterPartition S Finset.univ P₀) :
    let res := embMLIORunWith d xObs S ioSolve P₀
    1 ≤ res.1 ∧ res.1 ≤ Nat.card (indexedAllPartitions S L) := by
  have hspec := embRunAux_card_spec false hsolver hP₀
  rw [← card_indexedAllPartitionsFinset S L]; exact ⟨hspec.1, hspec.2.1⟩

/-- Under Slater's condition and `polyhedronOmega A b ≠ Set.univ`, `embMLIORunWith` returns a
partial optimal solution for indexed `MLIO`. -/
theorem isIndexedPartialOptimalMLIO_embMLIORunWith
    (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i) (hne : polyhedronOmega A b ≠ Set.univ)
    {P₀ : Fin L → Finset κ} (hP₀ : ProbabilityTheory.IsClusterPartition S Finset.univ P₀) :
    let res := embMLIORunWith d xObs S ioSolve P₀
    IsIndexedPartialOptimalMLIO d S xObs (polyhedronOmega A b) res.2.1 res.2.2.1 res.2.2.2 := by
  rcases embRunAux_card_spec false hsolver hP₀ with ⟨_, _, _, ⟨P_pre, _, hx, _, hstop, hpre⟩, _⟩
  refine ⟨embMLIORunWith_isIndexedMLIOFeasible hsolver hslater hne hP₀, ?_, ?_⟩
  · intro X_part' hpart'; have heq := (embStopsAt_iff_obj_eq d xObs S ioSolve P_pre).mp hstop
    rw [embMLIORunWith, hx, hpre rfl, ← heq, embNextPartition_apply]
    exact indexedMlioObj_embReassign_le d xObs S _ hpart'
  · intro x' hx'; rw [embMLIORunWith, hx, hpre rfl]; exact embIOX_le_omegaOpt hsolver _ hx'
end EMBRunSolverTheorems

/-- Under Slater (`polyhedronOmega A b ≠ Set.univ`), `embMLIORunWith` outputs `IsMLIOFeasible`. -/
theorem embMLIORunWith_isMLIOFeasible [Fintype m] [Fintype n] [DecidableEq (n → ℝ)] [NeZero L]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {X : Finset (n → ℝ)}
    {ioSolve : Finset (n → ℝ) → (n → ℝ) × (m → ℝ) × (n → ℝ) × ((n → ℝ) → (n → ℝ))}
    (hsolver : ∀ s, IsIOOptimal d A b s (ioSolve s).1 (ioSolve s).2.1
      (ioSolve s).2.2.1 (ioSolve s).2.2.2) (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i)
    (hne : polyhedronOmega A b ≠ Set.univ) {P₀ : Fin L → Finset (n → ℝ)}
    (hP₀ : ProbabilityTheory.IsClusterPartition X Finset.univ P₀) :
    let res := embMLIORunWith d id X ioSolve P₀
    IsMLIOFeasible X (polyhedronOmega A b) res.2.1 res.2.2.1 res.2.2.2 :=
  embMLIORunWith_isIndexedMLIOFeasible hsolver hslater hne hP₀

/-- Output of `embLiteralRunWith` is `IsMLIOFeasible` under Slater and proper `polyhedronOmega`. -/
theorem embLiteralRunWith_isMLIOFeasible [Fintype m] [Fintype n] [DecidableEq (n → ℝ)] [NeZero L]
    {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {X : Finset (n → ℝ)}
    {ioSolve : Finset (n → ℝ) → (n → ℝ) × (m → ℝ) × (n → ℝ) × ((n → ℝ) → (n → ℝ))}
    (hsolver : ∀ s, IsIOOptimal d A b s (ioSolve s).1 (ioSolve s).2.1
      (ioSolve s).2.2.1 (ioSolve s).2.2.2) (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i)
    (hne : polyhedronOmega A b ≠ Set.univ) {P₀ : Fin L → Finset (n → ℝ)}
    (hP₀ : ProbabilityTheory.IsClusterPartition X Finset.univ P₀) :
    let res := embLiteralRunWith d id X ioSolve P₀
    IsMLIOFeasible X (polyhedronOmega A b) res.2.1 res.2.2.1 res.2.2.2 := by
  dsimp only [embLiteralRunWith]
  rcases embRunAux_card_spec true hsolver hP₀ with ⟨_, _, hpart, ⟨P_pre, _, hx, hc, _⟩, _⟩
  rw [hx, hc]
  exact isIndexedMLIOFeasible_of_forall_isIndexedIOFeasible_of_slater hslater hne hpart
    fun _ ↦ isIndexedIOFeasible_transfer (hsolver (P_pre _)).isIndexedIOFeasible

/-- Without Slater's condition, under `∀ i, A i ≠ 0` and `polyhedronOmega A b ≠ Set.univ`, the
partition and representatives returned by `embMLIORunWith` satisfy `IsPartialOptimalPair` and
admit cost vectors `c'` making `(res.2.1, res.2.2.1, c')` partial optimal for `MLIO`. -/
theorem embMLIORunWith_exists_cost_isPartialOptimalMLIO [Fintype m] [Fintype n]
    [DecidableEq (n → ℝ)] [NeZero L] {d : (n → ℝ) → (n → ℝ) → ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    {X : Finset (n → ℝ)} {ioSolve : Finset (n → ℝ) → (n → ℝ) × (m → ℝ) × (n → ℝ) ×
      ((n → ℝ) → (n → ℝ))} (hsolver : ∀ s, IsIOOptimal d A b s (ioSolve s).1 (ioSolve s).2.1
      (ioSolve s).2.2.1 (ioSolve s).2.2.2) (hA : ∀ i : m, A i ≠ 0)
    (hne : polyhedronOmega A b ≠ Set.univ) {P₀ : Fin L → Finset (n → ℝ)}
    (hP₀ : ProbabilityTheory.IsClusterPartition X Finset.univ P₀) :
    let res := embMLIORunWith d id X ioSolve P₀
    IsPartialOptimalPair d X (polyhedronOmega A b) res.2.1 res.2.2.1 ∧ ∃ c' : Fin L → (n → ℝ),
      IsPartialOptimalMLIO d X (polyhedronOmega A b) res.2.1 res.2.2.1 c' := by
  classical
  rcases embRunAux_card_spec false hsolver hP₀ with ⟨_, _, hpart, ⟨P_pre, _, hx, _, hstop, hpre⟩, _⟩
  have hpair : IsPartialOptimalPair d X (polyhedronOmega A b)
      (embMLIORunWith d id X ioSolve P₀).2.1 (embMLIORunWith d id X ioSolve P₀).2.2.1 := by
    refine ⟨fun X_part' hpart' ↦ ?_, fun x' hx' ↦ ?_⟩
    · have heq := (embStopsAt_iff_obj_eq d id X ioSolve P_pre).mp hstop
      rw [embMLIORunWith, hx, hpre rfl, ← heq, embNextPartition_apply]
      exact indexedMlioObj_embReassign_le d id X _ hpart'
    · rw [embMLIORunWith, hx, hpre rfl]; exact embIOX_le_omegaOpt hsolver _ hx'
  have hcost : ∀ l : Fin L, ∃ c' : n → ℝ, c' ≠ 0 ∧ IsForwardMinOptimal (polyhedronOmega A b) c'
      ((embMLIORunWith d id X ioSolve P₀).2.2.1 l) := fun l ↦ (mem_omegaOptSet_iff _ _).mp (by
    rw [embMLIORunWith, hx, embIOX_apply]
    exact (z_mem_ioFeasible_iff_mem_omegaOptSet hA _ _).mp
      ⟨_, _, _, (hsolver _).isIndexedIOFeasible⟩) |>.2
  choose c' hc' hfwd using hcost
  exact ⟨hpair, c', ⟨hfwd, hpre rfl ▸ hpart, fun l ↦ iff_of_false (hc' l) hne⟩, hpair⟩

section EMBRunCanonicalTheorems
variable [Fintype m] [Fintype n] [DecidableEq (n → ℝ)] [NeZero L]
  {d : (n → ℝ) → (n → ℝ) → ℝ} (hd_cont : ∀ x, Continuous fun z ↦ d z x)
  (hd_nonneg : ∀ z x, 0 ≤ d z x)
  (hd_coercive : ∀ x, Filter.Tendsto (fun z ↦ d z x) (Filter.cocompact (n → ℝ)) Filter.atTop)
  {A : Matrix m n ℝ} {b : m → ℝ} {X : Finset (n → ℝ)} (hΩ : (polyhedronOmega A b).Nonempty)
  (hne : polyhedronOmega A b ≠ Set.univ)

/-- Monotone improvement of canonical `embMLIORun` over any `SEQ-MLIO` starting solution. -/
theorem embMLIORun_vs_seqMLIO (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i)
    {X_seq : Fin L → Finset (n → ℝ)} {x_seq c_seq : Fin L → (n → ℝ)}
    (hseq : IsSeqMLIOSolution d A b X X_seq x_seq c_seq) :
    let res := embMLIORun hd_cont hd_nonneg hd_coercive A b X hΩ hne X_seq
    IsMLIOFeasible X (polyhedronOmega A b) res.2.1 res.2.2.1 res.2.2.2 ∧
      mlioObj d res.2.1 res.2.2.1 ≤ mlioObj d X_seq x_seq :=
  embMLIORunWith_vs_indexedSeqMLIO (canonicalIOSolver_isIndexedIOOptimal hd_cont hd_nonneg
    hd_coercive A b id hΩ hne) hslater hne hseq

/-- Monotone improvement of `embLiteralRun` over any `SEQ-MLIO` starting solution. -/
theorem embLiteralRun_vs_seqMLIO (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i)
    {X_seq : Fin L → Finset (n → ℝ)} {x_seq c_seq : Fin L → (n → ℝ)}
    (hseq : IsSeqMLIOSolution d A b X X_seq x_seq c_seq) :
    let res := embLiteralRun hd_cont hd_nonneg hd_coercive A b X hΩ hne X_seq
    IsMLIOFeasible X (polyhedronOmega A b) res.2.1 res.2.2.1 res.2.2.2 ∧
      mlioObj d res.2.1 res.2.2.1 ≤ mlioObj d X_seq x_seq := by
  have hsol := canonicalIOSolver_isIndexedIOOptimal hd_cont hd_nonneg hd_coercive A b id hΩ hne
  refine ⟨embLiteralRunWith_isMLIOFeasible hsol hslater hne hseq.isClusterPartition, ?_⟩
  have hspec := embRunAux_card_spec true hsol hseq.isClusterPartition
  have hle_seq : mlioObj d X_seq
      (embIOX (canonicalIOSolver hd_cont hd_nonneg hd_coercive A b id hΩ hne) X_seq) ≤
      mlioObj d X_seq x_seq := Finset.sum_le_sum fun l _ ↦ by
    obtain ⟨y, E, hopt⟩ := hseq.exists_isIOOptimal l
    exact (hsol (X_seq l)).le_loss hopt.isIndexedIOFeasible
  exact hspec.2.2.2.2.trans hle_seq

/-- Finite iteration bound (`1 ≤ res.1 ≤ Nat.card (allPartitions X L)`) for `embMLIORun`. -/
theorem embMLIORun_card_bound {P₀ : Fin L → Finset (n → ℝ)}
    (hP₀ : ProbabilityTheory.IsClusterPartition X Finset.univ P₀) :
    let res := embMLIORun hd_cont hd_nonneg hd_coercive A b X hΩ hne P₀
    1 ≤ res.1 ∧ res.1 ≤ Nat.card (allPartitions X L) :=
  embMLIORunWith_steps_le (canonicalIOSolver_isIndexedIOOptimal hd_cont hd_nonneg
    hd_coercive A b id hΩ hne) hP₀

/-- Finite iteration bound (`1 ≤ res.1 ≤ Nat.card (allPartitions X L)`) for `embLiteralRun`. -/
theorem embLiteralRun_card_bound {P₀ : Fin L → Finset (n → ℝ)}
    (hP₀ : ProbabilityTheory.IsClusterPartition X Finset.univ P₀) :
    let res := embLiteralRun hd_cont hd_nonneg hd_coercive A b X hΩ hne P₀
    1 ≤ res.1 ∧ res.1 ≤ Nat.card (allPartitions X L) := by
  have hspec := embRunAux_card_spec true
    (canonicalIOSolver_isIndexedIOOptimal hd_cont hd_nonneg hd_coercive A b id hΩ hne) hP₀
  rw [← card_allPartitionsFinset X L]; exact ⟨hspec.1, hspec.2.1⟩

/-- Under Slater's condition, `embMLIORun` terminates at a partial optimal `MLIO` solution. -/
theorem isPartialOptimalMLIO_embMLIORun (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i)
    {P₀ : Fin L → Finset (n → ℝ)} (hP₀ : ProbabilityTheory.IsClusterPartition X Finset.univ P₀) :
    let res := embMLIORun hd_cont hd_nonneg hd_coercive A b X hΩ hne P₀
    IsPartialOptimalMLIO d X (polyhedronOmega A b) res.2.1 res.2.2.1 res.2.2.2 :=
  isIndexedPartialOptimalMLIO_embMLIORunWith (canonicalIOSolver_isIndexedIOOptimal hd_cont
    hd_nonneg hd_coercive A b id hΩ hne) hslater hne hP₀
end EMBRunCanonicalTheorems

private lemma sqEuclid_continuous {n : Type*} [Fintype n] (x : n → ℝ) :
    Continuous fun z : n → ℝ ↦ ∑ j : n, (z j - x j) ^ 2 := by fun_prop

private lemma sqEuclid_nonneg {n : Type*} [Fintype n] (z x : n → ℝ) :
    0 ≤ ∑ j : n, (z j - x j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma sqEuclid_coercive {n : Type*} [Fintype n] (x : n → ℝ) :
    Filter.Tendsto (fun z : n → ℝ ↦ ∑ j : n, (z j - x j) ^ 2)
      (Filter.cocompact (n → ℝ)) Filter.atTop := by
  have hle : ∀ z : n → ℝ, ‖z - x‖ ^ 2 ≤ ∑ j : n, (z j - x j) ^ 2 := fun z ↦ by
    have hnorm : ‖z - x‖ ≤ Real.sqrt (∑ j : n, (z j - x j) ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦ by
        rw [Pi.sub_apply, Real.norm_eq_abs]
        exact Real.abs_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg (z i - x i))
          (Finset.mem_univ j))
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact Filter.tendsto_atTop_mono hle ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (Filter.tendsto_atTop_mono (fun z ↦ by linarith [norm_sub_norm_le z x])
      (Filter.tendsto_atTop_add_const_right (Filter.cocompact (n → ℝ)) (-‖x‖)
        (tendsto_norm_cocompact_atTop (E := n → ℝ)))))

private lemma sq_pair_eq_of_le (z : Fin 2 → ℝ) (h : z 0 ^ 2 + z 1 ^ 2 ≤ 0) : z 0 = 0 ∧ z 1 = 0 :=
  ⟨by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)], by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]⟩

private lemma sq_two_pair_eq_of_le (z : Fin 2 → ℝ)
    (h : (z 0 - 2) ^ 2 + (z 1 - 2) ^ 2 + ((z 0 - 6) ^ 2 + (z 1 + 2) ^ 2) ≤ 16) :
    z 0 = 4 ∧ z 1 = 0 :=
  ⟨by nlinarith [sq_nonneg (z 0 - 4), sq_nonneg (z 1)],
   by nlinarith [sq_nonneg (z 0 - 4), sq_nonneg (z 1)]⟩

/-- Counterexample to zero-improvement partition overwrite on `\Omega = [0, 4]^2` with squared
Euclidean loss and `X = {![0, 0], ![2, 2], ![6, -2]}`: `embLiteralRun` returns a feasible tuple
whose updated partition fails condition (ii) of `IsPartialOptimalMLIO`. -/
theorem exists_embLiteral_not_isPartialOptimalMLIO :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (b : Fin 4 → ℝ) (X : Finset (Fin 2 → ℝ))
      (P₀ : Fin 2 → Finset (Fin 2 → ℝ)) (hΩ : (polyhedronOmega A b).Nonempty)
      (hne : polyhedronOmega A b ≠ Set.univ), (∃ x₀ : Fin 2 → ℝ, ∀ i, b i < (A *ᵥ x₀) i) ∧
      ProbabilityTheory.IsClusterPartition X Finset.univ P₀ ∧
      let d : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun z u ↦ ∑ j : Fin 2, (z j - u j) ^ 2
      let res := embLiteralRun (fun _ ↦ by fun_prop)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) sqEuclid_coercive A b X hΩ hne P₀
      IsMLIOFeasible X (polyhedronOmega A b) res.2.1 res.2.2.1 res.2.2.2 ∧
      ¬ IsPartialOptimalMLIO d X (polyhedronOmega A b) res.2.1 res.2.2.1 res.2.2.2 := by
  let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
  let b : Fin 4 → ℝ := ![0, -4, 0, -4]; let X : Finset (Fin 2 → ℝ) := {![0, 0], ![2, 2], ![6, -2]}
  let P₀ : Fin 2 → Finset (Fin 2 → ℝ) := ![{![0, 0]}, {![2, 2], ![6, -2]}]
  let d : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun z u ↦ ∑ j : Fin 2, (z j - u j) ^ 2
  have hbox : ∀ z : Fin 2 → ℝ, 0 ≤ z 0 → z 0 ≤ 4 → 0 ≤ z 1 → z 1 ≤ 4 →
      z ∈ polyhedronOmega A b := fun z h0 h1 h2 h3 i ↦ by
    fin_cases i <;> norm_num [A, b, Matrix.mulVec, dotProduct] <;> linarith
  have hslater : ∃ x₀ : Fin 2 → ℝ, ∀ i, b i < (A *ᵥ x₀) i :=
    ⟨![2, 2], fun i ↦ by fin_cases i <;> norm_num [A, b, Matrix.mulVec, dotProduct]⟩
  have hΩ : (polyhedronOmega A b).Nonempty := ⟨![2, 2], hbox _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)⟩
  have hne : polyhedronOmega A b ≠ Set.univ := fun huniv ↦ by
    have h1 := (huniv ▸ Set.mem_univ (![5, 0] : Fin 2 → ℝ)) 1
    norm_num [A, b, Matrix.mulVec, dotProduct] at h1
  have hne01 : (![0, 0] : Fin 2 → ℝ) ≠ ![2, 2] := fun h ↦ by have := congrFun h 0; norm_num at this
  have hne02 : (![0, 0] : Fin 2 → ℝ) ≠ ![6, -2] := fun h ↦ by have := congrFun h 0; norm_num at this
  have hne12 : (![2, 2] : Fin 2 → ℝ) ≠ ![6, -2] := fun h ↦ by have := congrFun h 0; norm_num at this
  have hP₀ : ProbabilityTheory.IsClusterPartition X Finset.univ P₀ := by
    rw [ProbabilityTheory.isClusterPartition_iff]
    refine ⟨Finset.ext fun u ↦ ?_, fun l₁ _ l₂ _ _ ↦ ?_⟩
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two]; simp [X, P₀]
    · fin_cases l₁ <;> fin_cases l₂ <;> simp_all [P₀, Finset.disjoint_left]
  let hc := sqEuclid_continuous (n := Fin 2)
  let sol := canonicalIOSolver hc sqEuclid_nonneg sqEuclid_coercive A b id hΩ hne
  have hsol :=
    canonicalIOSolver_isIndexedIOOptimal hc sqEuclid_nonneg sqEuclid_coercive A b id hΩ hne
  have hmem_bd : ∀ {z c₀ : Fin 2 → ℝ}, 0 ≤ z 0 → z 0 ≤ 4 → 0 ≤ z 1 → z 1 ≤ 4 → c₀ ≠ 0 →
      (∀ x' ∈ polyhedronOmega A b, c₀ ⬝ᵥ z ≤ c₀ ⬝ᵥ x') → z ∈ omegaOptSet (polyhedronOmega A b) :=
    fun {z c₀} h0 h1 h2 h3 hc' hmin ↦ (mem_omegaOptSet_iff _ _).mpr
      ⟨hbox z h0 h1 h2 h3, c₀, hc', hbox z h0 h1 h2 h3, hmin⟩
  have hc10 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  have hcm10 : (![-1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  have hmin0 : ∀ x' ∈ polyhedronOmega A b, (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![0, 0] ≤ ![1, 0] ⬝ᵥ x' :=
    fun x' hx' ↦ by have h0 := hx' 0; norm_num [A, b, Matrix.mulVec, dotProduct] at h0 ⊢; exact h0
  have hmem_00 : (![0, 0] : Fin 2 → ℝ) ∈ frontier (polyhedronOmega A b) :=
    omegaOptSet_polyhedronOmega_eq_frontier A b ▸
      hmem_bd (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc10 hmin0
  have hmem_40 : (![4, 0] : Fin 2 → ℝ) ∈ frontier (polyhedronOmega A b) :=
    omegaOptSet_polyhedronOmega_eq_frontier A b ▸
      hmem_bd (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcm10 fun x' hx' ↦ by
        have h1 := hx' 1; norm_num [A, b, Matrix.mulVec, dotProduct] at h1 ⊢; linarith
  have hmem_01 : (![0, 1] : Fin 2 → ℝ) ∈ omegaOptSet (polyhedronOmega A b) :=
    hmem_bd (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc10 fun x' hx' ↦ by
      have h0 := hx' 0; norm_num [A, b, Matrix.mulVec, dotProduct] at h0 ⊢; exact h0
  have hx0 : embIOX sol P₀ 0 = ![0, 0] := by
    obtain ⟨_, _, _, hf', _⟩ := exists_isIndexedIOFeasible_of_mem_frontier A b (P₀ 0) id hmem_00
    have hle := (hsol (P₀ 0)).le_loss hf'
    simp only [P₀, indexedClusterLoss_apply, id_eq, Matrix.cons_val_zero, Finset.sum_singleton,
      Fin.sum_univ_two] at hle; norm_num at hle
    obtain ⟨hz0, hz1⟩ := sq_pair_eq_of_le _ hle
    ext j; fin_cases j <;> simp [embIOX_apply, sol, P₀, hz0, hz1]
  have hx1 : embIOX sol P₀ 1 = ![4, 0] := by
    obtain ⟨_, _, _, hf', _⟩ := exists_isIndexedIOFeasible_of_mem_frontier A b (P₀ 1) id hmem_40
    have hle := (hsol (P₀ 1)).le_loss hf'
    simp only [P₀, indexedClusterLoss_apply, id_eq, Matrix.cons_val_one, Matrix.cons_val_zero,
      Finset.sum_pair hne12, Fin.sum_univ_two] at hle; norm_num at hle
    obtain ⟨hz0, hz1⟩ := sq_two_pair_eq_of_le _ hle
    ext j; fin_cases j <;> simp [embIOX_apply, sol, P₀, hz0, hz1]
  have hx_eq : embIOX sol P₀ = ![![0, 0], ![4, 0]] := by
    ext l j; fin_cases l <;> [exact congrFun hx0 j; exact congrFun hx1 j]
  let P_new : Fin 2 → Finset (Fin 2 → ℝ) := ![{![0, 0], ![2, 2]}, {![6, -2]}]
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  have hreassign : embReassign d id X (embIOX sol P₀) = P_new := by
    rw [hx_eq]
    have hassign : ∀ (u : Fin 2 → ℝ) (i : Fin 2),
        (∀ l : Fin 2, d (![![0, 0], ![4, 0]] i) u ≤ d (![![0, 0], ![4, 0]] l) u) →
        (∀ j < i, d (![![0, 0], ![4, 0]] i) u < d (![![0, 0], ![4, 0]] j) u) →
        ProbabilityTheory.genVoronoiAssign (fun u z ↦ d z u) ![![0, 0], ![4, 0]] u = i :=
      fun u i hle hlt ↦ (ProbabilityTheory.genVoronoiAssign_eq_iff _ _ _ _).mpr ⟨hle, hlt⟩
    have ha0 := hassign ![0, 0] 0 (fun l ↦ by fin_cases l <;> norm_num [d])
      fun j hj ↦ by rcases hfin2 j with rfl | rfl <;> exact absurd hj (by decide)
    have ha1 := hassign ![2, 2] 0 (fun l ↦ by fin_cases l <;> norm_num [d])
      fun j hj ↦ by rcases hfin2 j with rfl | rfl <;> exact absurd hj (by decide)
    have ha2 := hassign ![6, -2] 1 (fun l ↦ by fin_cases l <;> norm_num [d])
      fun j hj ↦ by rcases hfin2 j with rfl | rfl; { norm_num [d] }; exact absurd hj (by decide)
    ext l u; simp only [embReassign_apply, ProbabilityTheory.mem_voronoiCluster_iff, id_eq, X,
      Finset.mem_insert, Finset.mem_singleton]
    rcases hfin2 l with rfl | rfl
    · simp only [P_new, Matrix.cons_val_zero, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hu, h⟩ ↦ hu.elim Or.inl fun e ↦ e.elim Or.inr
          fun e ↦ by exfalso; rw [e, ha2] at h; exact absurd h (by decide),
        fun h ↦ h.elim (fun e ↦ ⟨Or.inl e, e ▸ ha0⟩) fun e ↦ ⟨Or.inr (Or.inl e), e ▸ ha1⟩⟩
    · simp only [P_new, Matrix.cons_val_one, Matrix.cons_val_zero, Finset.mem_singleton]
      exact ⟨fun ⟨hu, h⟩ ↦ hu.elim
          (fun e ↦ by exfalso; rw [e, ha0] at h; exact absurd h (by decide))
          fun e ↦ e.elim (fun e ↦ by exfalso; rw [e, ha1] at h; exact absurd h (by decide)) id,
        fun e ↦ ⟨Or.inr (Or.inr e), e ▸ ha2⟩⟩
  have hobj_eq : indexedMlioObj d id (embReassign d id X (embIOX sol P₀)) (embIOX sol P₀) =
      indexedMlioObj d id P₀ (embIOX sol P₀) := by
    rw [hreassign, hx_eq]; simp [indexedMlioObj_apply, Fin.sum_univ_two, P_new, P₀, d,
      Finset.sum_pair hne01, Finset.sum_pair hne12]; norm_num
  refine ⟨A, b, X, P₀, hΩ, hne, hslater, hP₀,
    embLiteralRunWith_isMLIOFeasible hsol hslater hne hP₀, fun hpo ↦ ?_⟩
  have hrun : embLiteralRun (fun _ ↦ by fun_prop)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) sqEuclid_coercive A b X hΩ hne P₀ =
      (1, P_new, ![![0, 0], ![4, 0]], embIOC sol P₀) := by
    rw [embLiteralRun, embLiteralRunWith_eq_of_embStopsAt (Or.inr hobj_eq), hreassign, hx_eq]
  have hle_opt := hpo.le_omegaOpt (x' := ![![0, 1], ![4, 0]]) fun l ↦ by
    rcases hfin2 l with rfl | rfl
    · exact hmem_01
    · exact omegaOptSet_polyhedronOmega_eq_frontier A b ▸ hmem_40
  rw [hrun] at hle_opt; dsimp only at hle_opt
  have hval1 : mlioObj d P_new ![![0, 0], ![4, 0]] = 16 := by
    simp [mlioObj_apply, Fin.sum_univ_two, P_new, d, Finset.sum_pair hne01]; norm_num
  have hval2 : mlioObj d P_new ![![0, 1], ![4, 0]] = 14 := by
    simp [mlioObj_apply, Fin.sum_univ_two, P_new, d, Finset.sum_pair hne01]; norm_num
  linarith
end EMBRunAndConvergence
end EmbeddedMLIO

/-! ### Section 4: Two-Dimensional Numerical Example -/

section NumericalExample

/-- Constraint matrix (`1 ≤ x₁ ≤ 5`, `1 ≤ x₂ ≤ 10`, `x₁ + x₂ ≤ 15`) for `example1Omega`. -/
def example1Matrix : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![-1, -1]]
/-- Right-hand side bound vector for `example1Omega`. -/
def example1Rhs : Fin 5 → ℝ := ![1, -5, 1, -10, -15]

/-- Two-dimensional polyhedron `{ (x₁, x₂) | 1 ≤ x₁ ≤ 5, 1 ≤ x₂ ≤ 10, x₁ + x₂ ≤ 15 }`. -/
def example1Omega : Set (Fin 2 → ℝ) := polyhedronOmega example1Matrix example1Rhs

/-- Coordinate characterization of membership in `example1Omega`. -/
lemma example1Omega_eq (x : Fin 2 → ℝ) :
    x ∈ example1Omega ↔ 1 ≤ x 0 ∧ x 0 ≤ 5 ∧ 1 ≤ x 1 ∧ x 1 ≤ 10 ∧ x 0 + x 1 ≤ 15 := by
  constructor
  · intro h; have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    norm_num [example1Matrix, example1Rhs, Matrix.mulVec, dotProduct] at h0 h1 h2 h3 h4
    exact ⟨h0, by linarith, h2, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩ i
    fin_cases i <;> norm_num [example1Matrix, example1Rhs, Matrix.mulVec, dotProduct] <;> linarith

/-- Strict interior Slater point `![3, 5]` and nonemptiness / properness for `example1Omega`. -/
theorem example1Omega_slater : ∃ x₀ : Fin 2 → ℝ, ∀ i, example1Rhs i < (example1Matrix *ᵥ x₀) i :=
  ⟨![3, 5], fun i ↦ by fin_cases i <;> norm_num [example1Matrix, example1Rhs, Matrix.mulVec,
    dotProduct]⟩

/-- `example1Omega` is nonempty (witnessed by `![3, 5]`). -/
theorem example1Omega_nonempty : example1Omega.Nonempty :=
  ⟨![3, 5], (example1Omega_eq ![3, 5]).mpr (by norm_num)⟩

/-- `example1Omega` is a proper subset of `Fin 2 → ℝ`. -/
theorem example1Omega_ne_univ : example1Omega ≠ Set.univ := fun huniv ↦ by
  have h := (example1Omega_eq ![0, 0]).mp (huniv ▸ Set.mem_univ _); norm_num at h

/-- Every row of `example1Matrix` is nonzero. -/
theorem example1Matrix_row_ne_zero : ∀ i : Fin 5, example1Matrix i ≠ 0 := fun i h ↦ by
  fin_cases i <;> [have := congrFun h 0; have := congrFun h 0; have := congrFun h 1;
    have := congrFun h 1; have := congrFun h 0] <;> norm_num [example1Matrix] at this

/-- Benchmark sample set containing feasible (`![3, 5]`) and infeasible (`![0, 5]`, `![7, 2]`)
observations relative to `example1Omega`. -/
noncomputable def example1Sample : Finset (Fin 2 → ℝ) := {![0, 5], ![3, 5], ![7, 2]}

/-- `example1Sample` mixes feasible (`![3, 5]`) and infeasible (`![0, 5]`, `![7, 2]`) points. -/
theorem example1Sample_mixed_feasibility :
    (![0, 5] : Fin 2 → ℝ) ∈ example1Sample ∧ ![0, 5] ∉ example1Omega ∧
      (![3, 5] : Fin 2 → ℝ) ∈ example1Sample ∧ ![3, 5] ∈ example1Omega ∧
      (![7, 2] : Fin 2 → ℝ) ∈ example1Sample ∧ ![7, 2] ∉ example1Omega := by
  refine ⟨by simp [example1Sample], ?_, by simp [example1Sample], ?_,
    by simp [example1Sample], ?_⟩ <;> rw [example1Omega_eq] <;> norm_num

/-- Joint non-vacuity and convergence instantiation of `MLIO`, `SEQ-MLIO`, and `EMB-MLIO` on
`example1Omega` and `example1Sample` with `L = 3` clusters and squared Euclidean distance. -/
theorem example1Sample_seqMLIO_and_embMLIO :
    let d : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun z u ↦ ∑ j : Fin 2, (z j - u j) ^ 2
    (∃ (X_opt : Fin 3 → Finset (Fin 2 → ℝ)) (x_opt c_opt : Fin 3 → (Fin 2 → ℝ)),
      IsMLIOOptimal d example1Sample example1Omega X_opt x_opt c_opt ∧
      IsPartialOptimalMLIO d example1Sample example1Omega X_opt x_opt c_opt) ∧
    (∃ (X_seq : Fin 3 → Finset (Fin 2 → ℝ)) (x_seq c_seq : Fin 3 → (Fin 2 → ℝ)),
      IsSeqMLIOSolution d example1Matrix example1Rhs example1Sample X_seq x_seq c_seq ∧
      IsMLIOFeasible example1Sample example1Omega X_seq x_seq c_seq ∧
      let res := embMLIORun (fun _ ↦ by fun_prop)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) sqEuclid_coercive example1Matrix
        example1Rhs example1Sample example1Omega_nonempty example1Omega_ne_univ X_seq
      IsPartialOptimalMLIO d example1Sample example1Omega res.2.1 res.2.2.1 res.2.2.2 ∧
      mlioObj d res.2.1 res.2.2.1 ≤ mlioObj d X_seq x_seq ∧
      1 ≤ res.1 ∧ res.1 ≤ Nat.card (allPartitions example1Sample 3)) := by
  let hc := sqEuclid_continuous (n := Fin 2)
  obtain ⟨X_opt, x_opt, c_opt, hopt⟩ := exists_isMLIOOptimal_of_nonempty hc sqEuclid_nonneg
    sqEuclid_coercive example1Matrix example1Rhs example1Sample (L := 3) (by decide)
    example1Omega_nonempty
  obtain ⟨X_seq, x_seq, c_seq, hseq⟩ := exists_isSeqMLIOSolution hc sqEuclid_nonneg
    sqEuclid_coercive example1Matrix example1Rhs example1Sample (L := 3) (by decide)
    example1Omega_nonempty example1Omega_ne_univ
  refine ⟨⟨X_opt, x_opt, c_opt, hopt, hopt.isPartialOptimalMLIO⟩,
    ⟨X_seq, x_seq, c_seq, hseq, hseq.isMLIOFeasible_of_slater example1Omega_slater
      example1Omega_ne_univ, isPartialOptimalMLIO_embMLIORun hc sqEuclid_nonneg sqEuclid_coercive
      example1Omega_nonempty example1Omega_ne_univ example1Omega_slater hseq.isClusterPartition,
      (embMLIORun_vs_seqMLIO hc sqEuclid_nonneg sqEuclid_coercive example1Omega_nonempty
        example1Omega_ne_univ example1Omega_slater hseq).2, embMLIORun_card_bound hc
      sqEuclid_nonneg sqEuclid_coercive example1Omega_nonempty example1Omega_ne_univ
      hseq.isClusterPartition⟩⟩
end NumericalExample
end Papers.arxiv_2212_05201
