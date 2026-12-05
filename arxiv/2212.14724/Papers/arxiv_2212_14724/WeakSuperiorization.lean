module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Censor, "Superiorization: The
   asymmetric roles of feasibility-seeking and objective function reduction", arXiv:2212.14724,
   https://arxiv.org/abs/2212.14724. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StrictFejer
public import PaperLib.Optimization.FirstOrder.StringAveraging

/-!
# Constraints-Oriented Modeling, Weak Superiorization, and Strict Fejér Monotonicity

Formalization of Sections 2 and 4 (through Subsection 4.1) of Yair Censor, *Superiorization: The
asymmetric roles of feasibility-seeking and objective function reduction* (`arXiv:2212.14724`):

1. **Constraints-oriented modeling (`Section 2`)**: level-set constraint sets
   `C_i = {x ∈ ℝⁿ | q_i(x) ≤ γ_i}`, intersection feasibility problems `C = ⋂_{i=1}^m C_i`,
   consistency, closedness, and convexity.
2. **Superiorization framework & function reduction (`Section 4`)**: convex feasibility problems
   (`Case 1`), constrained minimization solution sets (`Case 2`), and the function reduction
   problem (`Problem 1`).
3. **Weak superiorization, DSAP, and strict Fejér monotonicity (`Subsection 4.1`)**: bounded
   perturbation resilience (`Definition 1`), general `Algorithm 1`, dynamic string-averaging
   projection operators (`Algorithm 2`), cyclic Kaczmarz and simultaneous Cimmino specializations,
   norm convergence and BPR of DSAP, Censor–Zaslavski's strict Fejér monotonicity dichotomy
   (`Theorem 1`), and a concrete 2D Euclidean witness realizing both dichotomy alternatives and
   solving the function reduction problem.

## Main declarations

- **Constraints-oriented modeling**: `levelConstraintSet`, `levelConstraintFamily`,
  `feasibleSet`, `levelFeasibleSet`, `IsConsistentFeasibilityProblem`,
  `isClosed_levelConstraintSet`, `convex_levelConstraintSet`, `isClosed_feasibleSet`,
  `convex_feasibleSet`.
- **Problem formulations**: `IsConvexFeasibilityProblem`, `constrainedMinSolutionSet`,
  `SolvesFunctionReductionProblem`.
- **Weak superiorization & DSAP**: `IsBoundedPerturbationResilient`, `IsAlgorithm1Sequence`,
  `isAlgorithm1Sequence_iff_isSubgradSuperDSAPSeq`, `kaczmarzIndexSet`, `kaczmarzWeight`,
  `dsapOp_kaczmarz_spec`, `cimminoIndexSet`, `cimminoWeight`, `dsapOp_cimmino_spec`,
  `dsap_convergence_and_bpr`, `theorem1_strict_fejer_monotonicity`,
  `theorem1_strict_fejer_euclidean`, `weak_superiorization_fin2_witness`.

## Source correspondence

Compiled source `guarantee-sm-review-301222.tex`
(`arXiv:2212.14724`):
- Section 2 (`\label{sect:con-orient-mod}`, Eq. (1), `\label{eq:CFP}`): `levelConstraintSet`
  through `convex_feasibleSet`.
- Section 4 (`\label{sec:sup-framework}`, `\label{case:cfp}`, `\label{case:2}`,
  `\label{prob:sm}`): `IsConvexFeasibilityProblem`, `constrainedMinSolutionSet`,
  `SolvesFunctionReductionProblem`.
- Subsection 4.1 (`\label{sect:weakSM}`, `\label{def:resilient}`, `\label{alg:super-process}`,
  `\label{alg:DSAP}`, `\label{thm:fejer}`): `IsBoundedPerturbationResilient` through
  `weak_superiorization_fin2_witness`.

## Formalization notes

None for Sections 2 and 4.1 (see `README.md#formalization-notes` for Subsection 4.2).
-/

@[expose] public section

namespace Papers.arxiv_2212_14724

open Optimization Filter Finset Set
open scoped BigOperators InnerProductSpace Topology

/-! ### Section 2: Constraints-Oriented Modeling -/

section ConstraintsModeling

variable {X : Type*}

/-- Level-set constraint `C_i := {x ∈ X | q x ≤ γ}` induced by a constraint function `q : X → ℝ`
and threshold `γ : ℝ` (Section 2, Eq. (1)). -/
def levelConstraintSet (q : X → ℝ) (γ : ℝ) : Set X :=
  {x : X | q x ≤ γ}

/-- Definitional unfolding of `levelConstraintSet`. -/
theorem levelConstraintSet_def (q : X → ℝ) (γ : ℝ) :
    levelConstraintSet q γ = {x : X | q x ≤ γ} :=
  rfl

@[simp]
theorem mem_levelConstraintSet_iff {q : X → ℝ} {γ : ℝ} {x : X} :
    x ∈ levelConstraintSet q γ ↔ q x ≤ γ :=
  Iff.rfl

/-- Finite family of level-set constraints `C i := {x ∈ X | q i x ≤ γ i}` for `i : Fin m`. -/
def levelConstraintFamily {m : ℕ} (q : Fin m → X → ℝ) (γ : Fin m → ℝ) (i : Fin m) : Set X :=
  levelConstraintSet (q i) (γ i)

/-- Intersection feasible set `C := ⋂ i, C i` of a finite constraint family (Section 2, Eq. (2)). -/
def feasibleSet {m : ℕ} (C : Fin m → Set X) : Set X :=
  ⋂ i, C i

/-- Intersection feasible set `⋂ i, {x ∈ X | q i x ≤ γ i}` of a family of functional
inequalities. -/
def levelFeasibleSet {m : ℕ} (q : Fin m → X → ℝ) (γ : Fin m → ℝ) : Set X :=
  feasibleSet (levelConstraintFamily q γ)

/-- Consistency of the feasibility-seeking problem `find x ∈ C := ⋂ i, C i`: `C.Nonempty`. -/
def IsConsistentFeasibilityProblem {m : ℕ} (C : Fin m → Set X) : Prop :=
  (feasibleSet C).Nonempty

/-- Definitional unfolding of `IsConsistentFeasibilityProblem`. -/
theorem isConsistentFeasibilityProblem_def {m : ℕ} (C : Fin m → Set X) :
    IsConsistentFeasibilityProblem C = (⋂ i, C i).Nonempty :=
  rfl

/-- Every sublevel set `levelConstraintSet q γ` of a continuous function `q` is closed. -/
theorem isClosed_levelConstraintSet [TopologicalSpace X] {q : X → ℝ}
    (hq : Continuous q) (γ : ℝ) :
    IsClosed (levelConstraintSet q γ) :=
  isClosed_le hq continuous_const

/-- Every sublevel set `levelConstraintSet q γ` of a globally convex function `q` is convex. -/
theorem convex_levelConstraintSet [AddCommMonoid X] [Module ℝ X] {q : X → ℝ}
    (hq : ConvexOn ℝ Set.univ q) (γ : ℝ) :
    Convex ℝ (levelConstraintSet q γ) := by
  simpa [levelConstraintSet] using hq.convex_le γ

/-- The intersection `feasibleSet C` of closed constraint sets is closed. -/
theorem isClosed_feasibleSet [TopologicalSpace X] {m : ℕ} {C : Fin m → Set X}
    (hclosed : ∀ i, IsClosed (C i)) :
    IsClosed (feasibleSet C) :=
  isClosed_iInter hclosed

/-- The intersection `feasibleSet C` of convex constraint sets is convex. -/
theorem convex_feasibleSet [AddCommMonoid X] [Module ℝ X] {m : ℕ} {C : Fin m → Set X}
    (hconv : ∀ i, Convex ℝ (C i)) :
    Convex ℝ (feasibleSet C) :=
  convex_iInter hconv

end ConstraintsModeling

/-! ### Section 4: The Superiorization Methodology & Function Reduction Problem -/

section SuperiorizationFramework

/-- A finite constraint family `C : Fin m → Set H` defines a consistent convex feasibility problem
(`Case 1`) if every `C i` is nonempty, closed, and convex and `⋂ i, C i` is nonempty. -/
def IsConvexFeasibilityProblem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (C : Fin m → Set H) : Prop :=
  (∀ i, (C i).Nonempty) ∧ (∀ i, IsClosed (C i)) ∧ (∀ i, Convex ℝ (C i)) ∧
    IsConsistentFeasibilityProblem C

/-- Constrained minimization solution set `Ψ_T = {x^* ∈ Φ | ∀ x ∈ Φ, f x^* ≤ f x}` (`Case 2`). -/
def constrainedMinSolutionSet {X : Type*} (Φ : Set X) (f : X → ℝ) : Set X :=
  {x ∈ Φ | ∀ y ∈ Φ, f x ≤ f y}

/-- Definitional unfolding of `constrainedMinSolutionSet`. -/
theorem constrainedMinSolutionSet_def {X : Type*} (Φ : Set X) (f : X → ℝ) :
    constrainedMinSolutionSet Φ f = {x ∈ Φ | ∀ y ∈ Φ, f x ≤ f y} :=
  rfl

@[simp]
theorem mem_constrainedMinSolutionSet_iff {X : Type*} {Φ : Set X} {f : X → ℝ} {x : X} :
    x ∈ constrainedMinSolutionSet Φ f ↔ x ∈ Φ ∧ ∀ y ∈ Φ, f x ≤ f y :=
  Iff.rfl

/-- Closedness of `constrainedMinSolutionSet Φ f` when `Φ` is closed and `f` is continuous. -/
theorem isClosed_constrainedMinSolutionSet_paper {X : Type*} [TopologicalSpace X]
    {Φ : Set X} {f : X → ℝ} (hΦ : IsClosed Φ) (hf : Continuous f) :
    IsClosed (constrainedMinSolutionSet Φ f) :=
  Optimization.isClosed_constrainedMinSet hΦ hf

/-- Convexity of `constrainedMinSolutionSet Φ f` when `Φ` is convex and `f` is convex on `Φ`. -/
theorem convex_constrainedMinSolutionSet_paper {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {Φ : Set X} {f : X → ℝ} (hΦ : Convex ℝ Φ) (hf : ConvexOn ℝ Φ f) :
    Convex ℝ (constrainedMinSolutionSet Φ f) :=
  Optimization.convex_constrainedMinSet hΦ hf

/-- Solution criterion for the Function Reduction Problem (`Problem 1`): from initialization `x₀`,
the unperturbed basic algorithm `A` converges to `xStar ∈ Ψ_T`, the superiorized trajectory `y`
converges to `yStar ∈ Ψ_T`, and `φ yStar < φ xStar`. -/
def SolvesFunctionReductionProblem {H : Type*} [TopologicalSpace H]
    (Ψ_T : Set H) (φ : H → ℝ) (A : H → H) (x₀ : H) (y : ℕ → H) : Prop :=
  ∃ xStar ∈ Ψ_T, ∃ yStar ∈ Ψ_T,
    Tendsto (fun k ↦ A^[k] x₀) atTop (𝓝 xStar) ∧
      Tendsto y atTop (𝓝 yStar) ∧ φ yStar < φ xStar

end SuperiorizationFramework

/-! ### Subsection 4.1: Weak Superiorization, DSAP, and Strict Fejér Monotonicity -/

section WeakSuperiorization

/-- Bounded perturbation resilience (`Definition 1`) of an operator `A : X → X` with respect to
`Γ : Set X`, coinciding with `Optimization.IsBoundedPerturbationResilient`. -/
abbrev IsBoundedPerturbationResilient {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (Γ : Set X) (A : X → X) : Prop :=
  Optimization.IsBoundedPerturbationResilient Γ A

/-- Relational specification of `Algorithm 1` (superiorized version of a basic algorithmic
operator sequence `A : ℕ → H → H` with convex objective `φ : H → ℝ` and inner-loop bound `N`). -/
def IsAlgorithm1Sequence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : ℕ → H → H) (φ : H → ℝ) (N : ℕ) (NSeq : ℕ → ℕ) (β : ℕ → ℕ → ℝ)
    (yInner s v : ℕ → ℕ → H) (y : ℕ → H) : Prop :=
  (∀ k, 1 ≤ NSeq k ∧ NSeq k ≤ N) ∧
    (∀ k n, n < NSeq k → 0 < β k n ∧ β k n ≤ 1) ∧
    Summable (fun k ↦ ∑ n ∈ Finset.range (NSeq k), β k n) ∧
    (∀ k, yInner k 0 = y k) ∧
    (∀ k n, n < NSeq k →
      s k n ∈ hilbertSubdiff φ (yInner k n) ∧
      v k n = subgradSuperDir φ (yInner k n) (s k n) ∧
      yInner k (n + 1) = yInner k n + β k n • v k n) ∧
    (∀ k, y (k + 1) = A k (yInner k (NSeq k)))

/-- `Algorithm 1` applied to string-averaging projection operators `stringAvgProj C (Ω k) (w k)`
coincides with `Optimization.IsSubgradSuperDSAPSeq`. -/
theorem isAlgorithm1Sequence_iff_isSubgradSuperDSAPSeq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} {C : Fin m → Set H} {φ : H → ℝ}
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    {N : ℕ} {NSeq : ℕ → ℕ} {β : ℕ → ℕ → ℝ}
    {yInner s v : ℕ → ℕ → H} {y : ℕ → H} :
    IsAlgorithm1Sequence (fun k ↦ stringAvgProj C (Ω k) (w k)) φ N NSeq β yInner s v y ↔
      IsSubgradSuperDSAPSeq C φ Ω w N NSeq β yInner s v y :=
  Iff.rfl

/-- Single-string Kaczmarz index set `Ω = {[0, 1, ..., m - 1]}` for `m` constraints. -/
def kaczmarzIndexSet (m : ℕ) : Finset (List (Fin m)) :=
  {List.finRange m}

/-- Unit weight `w ≡ 1` for the cyclic Kaczmarz string set. -/
def kaczmarzWeight (m : ℕ) : List (Fin m) → ℝ :=
  fun _ ↦ 1

/-- DSAP with the single full-cycle string `[0, ..., m - 1]` and weight `1` recovers the sequential
cyclic Kaczmarz projection operator `stringProj C (List.finRange m)` (Subsection 4.1). -/
theorem dsapOp_kaczmarz_spec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (C : Fin m → Set H) (x : H) :
    stringAvgProj C (kaczmarzIndexSet m) (kaczmarzWeight m) x =
      stringProj C (List.finRange m) x := by
  simp [kaczmarzIndexSet, kaczmarzWeight]

/-- Simultaneous Cimmino index set `Ω = {[i] | i : Fin m}` of singleton strings. -/
def cimminoIndexSet (m : ℕ) : Finset (List (Fin m)) :=
  Finset.univ.image fun i : Fin m ↦ [i]

/-- Uniform weight `w(t) = 1 / m` for the simultaneous Cimmino string set. -/
noncomputable def cimminoWeight (m : ℕ) : List (Fin m) → ℝ :=
  fun _ ↦ (m : ℝ)⁻¹

/-- DSAP with `m` singleton strings `[i]` and uniform weights `1 / m` recovers the simultaneous
Cimmino projection operator `(m : ℝ)⁻¹ • ∑ i, Metric.nearestPointProj (C i) x`
(Subsection 4.1). -/
theorem dsapOp_cimmino_spec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (C : Fin m → Set H) (x : H) :
    stringAvgProj C (cimminoIndexSet m) (cimminoWeight m) x =
      (m : ℝ)⁻¹ • ∑ i : Fin m, Metric.nearestPointProj (C i) x := by
  have hset : cimminoIndexSet m = parallelStringSet (Fin m) := by
    ext t
    simp [cimminoIndexSet, mem_parallelStringSet_iff]
  have hw : cimminoWeight m = uniformStringWeight (parallelStringSet (Fin m)) := by
    ext t
    simp [cimminoWeight, uniformStringWeight_apply]
  rw [hset, hw, stringAvgProj_parallelStringSet, Fintype.card_fin]

/-- Norm convergence and bounded perturbation resilience of DSAP (`Algorithm 2`) in `ℝⁿ`
(`EuclideanSpace ℝ (Fin n)`) for any consistent family of nonempty closed convex sets. -/
theorem dsap_convergence_and_bpr {n m : ℕ} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hne : ∀ i, (C i).Nonempty) (hclosed : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (hcons : IsConsistentFeasibilityProblem C)
    {Δ : ℝ} (hΔ : 0 < Δ) {qBar : ℕ}
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hw : ∀ k, IsBoundedStringWeights Δ qBar (Ω k) (w k)) :
    (∀ (y₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin n)),
      IsBoundedPerturbation β v →
      ∃ yStar ∈ feasibleSet C,
        Tendsto (perturbedIter (fun x ↦ stringAvgProj C (Ω 0) (w 0) x) β v y₀) atTop
          (𝓝 yStar)) ∧
    IsBoundedPerturbationResilient (feasibleSet C) (stringAvgProj C (Ω 0) (w 0)) := by
  have : Nonempty (Fin m) := (hw 0).isAdmissibleStringWeights.nonempty_index
  have hreg := isBoundedlyRegularFamily_finiteDimensional hclosed hcons
  have hunpert := tendsto_iterate_stringAvgProj hne hclosed hconv hcons hreg hΔ (hw 0)
  have hbpr := isBoundedPerturbationResilient_stringAvgProj hne hclosed hconv hcons hreg hΔ (hw 0)
  exact ⟨fun y₀ β v hpert ↦ hbpr hunpert hpert y₀, hbpr⟩

/-- **Theorem 1** (`\label{thm:fejer}`, citing Censor–Zaslavski [cz14-feje, Theorem 4.1]):
Every sequence `{y^k}` generated by the superiorized DSAP algorithm (`Algorithm 1` + `Algorithm 2`)
converges in norm to a point `y^* ∈ C := ⋂ i, C i`, and **exactly one** of the following holds:
- `(a)` `y^* ∈ C_min`, or
- `(b)` `y^* ∉ C_min` and there exist `k₀ : ℕ` and `c₀ ∈ (0, 1)` such that for each `x ∈ C_*` and
  each `k ≥ k₀`,
  `‖y (k + 1) - x‖ ^ 2 ≤ ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.Ico 1 (NSeq k), β k n`
  (and in fact the full inner-step contraction with `Finset.range (NSeq k)` and strict inequality
  `‖y (k + 1) - x‖ ^ 2 < ‖y k - x‖ ^ 2` also holds). -/
theorem theorem1_strict_fejer_monotonicity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {m : ℕ} {C : Fin m → Set H}
    (hne : ∀ i, (C i).Nonempty) (hclosed : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (hreg : IsBoundedlyRegularFamily C)
    {φ : H → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    {CStar : Set H}
    (hCStar_sub : CStar ⊆ constrainedMinSolutionSet (feasibleSet C) φ)
    (hCStar_ne : CStar.Nonempty)
    {r₀ LBar : ℝ} (hr₀ : r₀ ∈ Set.Ioc (0 : ℝ) 1) (hLBar : 1 ≤ LBar)
    (hlip : ∀ x ∈ CStar, ∀ y : H, ‖x - y‖ ≤ r₀ → |φ x - φ y| ≤ LBar * ‖x - y‖)
    {Δ : ℝ} (hΔ : 0 < Δ) {qBar : ℕ}
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hw : ∀ k, IsBoundedStringWeights Δ qBar (Ω k) (w k))
    {N : ℕ} {NSeq : ℕ → ℕ} {β : ℕ → ℕ → ℝ}
    {yInner s v : ℕ → ℕ → H} {y : ℕ → H}
    (halg : IsAlgorithm1Sequence (fun k ↦ stringAvgProj C (Ω k) (w k)) φ N NSeq β yInner s v y) :
    ∃ yStar ∈ feasibleSet C, Tendsto y atTop (𝓝 yStar) ∧
      Xor (yStar ∈ constrainedMinSolutionSet (feasibleSet C) φ)
        (yStar ∉ constrainedMinSolutionSet (feasibleSet C) φ ∧
          ∃ k₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧
            ∀ x ∈ CStar, ∀ k ≥ k₀,
              ‖y (k + 1) - x‖ ^ 2 ≤
                ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.Ico 1 (NSeq k), β k n ∧
              ‖y (k + 1) - x‖ ^ 2 ≤
                ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.range (NSeq k), β k n ∧
              ‖y (k + 1) - x‖ ^ 2 < ‖y k - x‖ ^ 2) := by
  obtain ⟨yStar, hyStar_mem, hy_lim, hxor⟩ :=
    strict_fejer_monotone_superiorized_dsap_ico_and_strict hne hclosed hconv hreg hφ_conv hφ_cont
      hCStar_sub hCStar_ne hr₀ hLBar hlip hΔ hw halg
  refine ⟨yStar, hyStar_mem, hy_lim, ?_⟩
  rcases hxor with ⟨hmin, _⟩ | ⟨⟨hnot_min, k₀, c₀, hc₀_pos, hc₀_lt, hdec⟩, _⟩
  · exact Or.inl ⟨hmin, fun h ↦ h.1 hmin⟩
  · exact Or.inr ⟨⟨hnot_min, k₀, c₀, hc₀_pos, hc₀_lt, fun x hx k hk ↦
      ⟨(hdec x hx k hk).2.1, (hdec x hx k hk).1, (hdec x hx k hk).2.2⟩⟩, hnot_min⟩

/-- Finite-dimensional specialization of **Theorem 1** (`\label{thm:fejer}`) on
`EuclideanSpace ℝ (Fin n)` with compact `C_* ⊆ C_min`, where bounded regularity of `C`, continuity
of `φ`, and local Lipschitz bounds around `C_*` hold automatically. -/
theorem theorem1_strict_fejer_euclidean
    {n m : ℕ} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hne : ∀ i, (C i).Nonempty) (hclosed : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ)
    {CStar : Set (EuclideanSpace ℝ (Fin n))}
    (hCStar_sub : CStar ⊆ constrainedMinSolutionSet (feasibleSet C) φ)
    (hCStar_ne : CStar.Nonempty) (hCStar_comp : IsCompact CStar)
    {Δ : ℝ} (hΔ : 0 < Δ) {qBar : ℕ}
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hw : ∀ k, IsBoundedStringWeights Δ qBar (Ω k) (w k))
    {N : ℕ} {NSeq : ℕ → ℕ} {β : ℕ → ℕ → ℝ}
    {yInner s v : ℕ → ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin n)}
    (halg : IsAlgorithm1Sequence (fun k ↦ stringAvgProj C (Ω k) (w k)) φ N NSeq β yInner s v y) :
    ∃ yStar ∈ feasibleSet C, Tendsto y atTop (𝓝 yStar) ∧
      Xor (yStar ∈ constrainedMinSolutionSet (feasibleSet C) φ)
        (yStar ∉ constrainedMinSolutionSet (feasibleSet C) φ ∧
          ∃ k₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧
            ∀ x ∈ CStar, ∀ k ≥ k₀,
              ‖y (k + 1) - x‖ ^ 2 ≤
                ‖y k - x‖ ^ 2 - c₀ * ∑ n ∈ Finset.range (NSeq k), β k n ∧
              ‖y (k + 1) - x‖ ^ 2 < ‖y k - x‖ ^ 2) :=
  strict_fejer_monotone_superiorized_dsap_of_compact_finiteDimensional
    hne hclosed hconv hφ_conv hCStar_sub hCStar_ne hCStar_comp hΔ hw halg

/-- Concrete 2D Euclidean witness (`EuclideanSpace ℝ (Fin 2)`) demonstrating joint satisfiability of
all weak superiorization hypotheses (`IsConvexFeasibilityProblem`, `IsBoundedStringWeights`,
`IsAlgorithm1Sequence`), realizing both alternatives `(a)` and `(b)` of **Theorem 1** and
solving the Function Reduction Problem (`Problem 1`) strictly from `y₀ = (2, 0)`. -/
theorem weak_superiorization_fin2_witness :
    let C := strictFejerConstraintFin2
    let φ := strictFejerObjFin2
    let A := stringAvgProj C (kaczmarzIndexSet 2) (kaczmarzWeight 2)
    let Ω : ℕ → Finset (List (Fin 2)) := fun _ ↦ kaczmarzIndexSet 2
    let w : ℕ → List (Fin 2) → ℝ := fun _ ↦ kaczmarzWeight 2
    let NSeq : ℕ → ℕ := fun _ ↦ 1
    let β : ℕ → ℕ → ℝ := fun k _ ↦ (2⁻¹ : ℝ) ^ (k + 1)
    constrainedMinSolutionSet (feasibleSet C) φ = {0} ∧
      (∃ yA yInnerA sA vA,
        yA 0 = WithLp.toLp 2 ![(1 / 2 : ℝ), 0] ∧
        IsAlgorithm1Sequence (fun k ↦ stringAvgProj C (Ω k) (w k)) φ 1 NSeq β yInnerA sA vA yA ∧
        Tendsto yA atTop (𝓝 0) ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ constrainedMinSolutionSet (feasibleSet C) φ) ∧
      (∃ yB yInnerB sB vB,
        yB 0 = WithLp.toLp 2 ![(2 : ℝ), 0] ∧
        IsAlgorithm1Sequence (fun k ↦ stringAvgProj C (Ω k) (w k)) φ 1 NSeq β yInnerB sB vB yB ∧
        SolvesFunctionReductionProblem (feasibleSet C) φ A
          (WithLp.toLp 2 ![(2 : ℝ), 0]) yB) := by
  intro C φ A Ω w NSeq β
  obtain ⟨hCMin, ⟨yA, yInnerA, sA, vA, hyA0, halgA, htendA, hmemA⟩,
    ⟨yB, yInnerB, sB, vB, hyB0, halgB, htendB, he₀_inter, _, hφ_lt, _⟩⟩ :=
    strict_fejer_superiorized_dsap_fin2_witness
  refine ⟨hCMin, ⟨yA, yInnerA, sA, vA, hyA0, halgA, htendA, hmemA⟩,
    ⟨yB, yInnerB, sB, vB, hyB0, halgB, ?_⟩⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 0]
  have hx₀_mem : x₀ ∈ feasibleSet C :=
    mem_iInter.mpr fun i ↦ by
      fin_cases i
      · change (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 0; norm_num
      · change (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 0; norm_num
  have hA_fix : A x₀ = x₀ :=
    stringAvgProj_eq_self_of_mem_iInter (by simp [kaczmarzIndexSet, kaczmarzWeight]) hx₀_mem
  have hA_iter : ∀ k : ℕ, A^[k] x₀ = x₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hA_fix]
  exact ⟨x₀, hx₀_mem, WithLp.toLp 2 ![(1 : ℝ), 0], he₀_inter,
    tendsto_const_nhds.congr fun k ↦ (hA_iter k).symm, htendB, hφ_lt⟩

end WeakSuperiorization

end Papers.arxiv_2212_14724
