module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Gallo, Caio Pena, "Critical
   Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime", arXiv:2206.13695,
   https://arxiv.org/abs/2206.13695, DOI: https://doi.org/10.1007/s10955-022-03049-4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Independence.InfinitePi

/-!
# The Frog Model and Oriented Frog Model on Homogeneous Trees

This module defines the frog model with geometric lifetime (parameter $1 - p$) and its oriented
variant on the $(d + 1)$-regular homogeneous tree $\mathbb{T}_d$
(`SimpleGraph.regularTreeBranchGraph d`), following Sections 1 and 3.1 of Sandro Gallo and
Caio Pena, *Critical Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime*
(`arXiv:2206.13695`):

1. **Tree geometry and neighbor indexing**: ancestor order `IsTreeAncestor` and strict descendant
   order `StrictTreeAncestor` on `SimpleGraph.RegularTreeBranch d`, together with the canonical
   neighbor-indexing bijection `stepNeighbor d u : Fin (d + 1) → SimpleGraph.RegularTreeBranch d`.
2. **Product probability space**: the sample space `FrogSample d` of independent per-vertex,
   per-step survival indicators and jump directions, equipped with the product probability measure
   `frogMeasure d p` for every $d \in \mathbb{N}$ and $p \in [0, 1]$.
3. **Activation chains, survival events, and critical parameters**: killed random walks
   `frogWalkPos`, direct visits `DirectVisits`, general and oriented activation chains
   `ActivatedBy` and `OrientedActivatedBy`, survival events `FrogSurvives d` and
   `OrientedFrogSurvives d`, critical parameters `pCrit d` and `pCritOriented d`, monotonicity
   in $p \in [0, 1]$, boundary behavior at $p = 0$ and $p = 1$, and $p_c(d) \le \hat{p}_c(d)$.

## Main declarations

- `Papers.arxiv_2206_13695.treeDist`, `Papers.arxiv_2206_13695.IsTreeAncestor`,
  `Papers.arxiv_2206_13695.StrictTreeAncestor`, `Papers.arxiv_2206_13695.stepNeighbor`:
  tree metric, ancestor partial order, and explicit $(d + 1)$-neighbor bijection on $\mathbb{T}_d$.
- `Papers.arxiv_2206_13695.StepOutcome`, `Papers.arxiv_2206_13695.FrogSample`,
  `Papers.arxiv_2206_13695.frogMeasure`: canonical product probability space of the frog model.
- `Papers.arxiv_2206_13695.frogWalkPos`, `Papers.arxiv_2206_13695.frogAliveBefore`,
  `Papers.arxiv_2206_13695.DirectVisits`, `Papers.arxiv_2206_13695.ActivatedBy`,
  `Papers.arxiv_2206_13695.activatedCluster`, `Papers.arxiv_2206_13695.FrogSurvives`:
  killed random walks, activation chains, and survival of the frog model.
- `Papers.arxiv_2206_13695.OrientedDirectVisits`,
  `Papers.arxiv_2206_13695.OrientedActivatedBy`,
  `Papers.arxiv_2206_13695.orientedActivatedCluster`,
  `Papers.arxiv_2206_13695.OrientedFrogSurvives`: oriented frog model and its survival event.
- `Papers.arxiv_2206_13695.pCrit`, `Papers.arxiv_2206_13695.pCritOriented`,
  `Papers.arxiv_2206_13695.pCrit_mem_Icc`, `Papers.arxiv_2206_13695.pCritOriented_mem_Icc`,
  `Papers.arxiv_2206_13695.pCrit_le_pCritOriented`,
  `Papers.arxiv_2206_13695.monotoneOn_measureReal_frogSurvives`,
  `Papers.arxiv_2206_13695.monotoneOn_measureReal_orientedFrogSurvives`: critical parameters,
  monotonicity in $p$, and comparison $p_c(d) \le \hat{p}_c(d)$.

## Source correspondence

`arxiv.tex`:
- Section 1 (Introduction): `Papers.arxiv_2206_13695.frogMeasure`,
  `Papers.arxiv_2206_13695.FrogSurvives`, `Papers.arxiv_2206_13695.pCrit`,
  `Papers.arxiv_2206_13695.measureReal_frogSurvives_zero`,
  `Papers.arxiv_2206_13695.measureReal_frogSurvives_one_pos`,
  `Papers.arxiv_2206_13695.monotoneOn_measureReal_frogSurvives`.
- Subsection 3.1 (Step one: oriented version of the frog model):
  `Papers.arxiv_2206_13695.IsTreeAncestor`, `Papers.arxiv_2206_13695.StrictTreeAncestor`,
  `Papers.arxiv_2206_13695.OrientedDirectVisits`,
  `Papers.arxiv_2206_13695.OrientedActivatedBy`,
  `Papers.arxiv_2206_13695.OrientedFrogSurvives`, `Papers.arxiv_2206_13695.pCritOriented`,
  `Papers.arxiv_2206_13695.pCrit_le_pCritOriented`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_13695

/-! ### 1. Tree distance, ancestor order, and neighbor bijection on $\mathbb{T}_d$ -/

section TreeGeometry

/-- Graph distance $d(u, v)$ in the $(d + 1)$-regular homogeneous tree
`SimpleGraph.regularTreeBranchGraph d`. -/
def treeDist (d : ℕ) (u v : RegularTreeBranch d) : ℕ :=
  (regularTreeBranchGraph d).dist u v

/-- Definitional unfolding of `treeDist`. -/
theorem treeDist_def (d : ℕ) (u v : RegularTreeBranch d) :
    treeDist d u v = (regularTreeBranchGraph d).dist u v := rfl

/-- Ancestor relation $u \le v$ in the rooted $(d + 1)$-regular tree `RegularTreeBranch d`,
meaning $u$ lies on the unique geodesic path between the root `RegularTreeBranch.base` and $v$. -/
def IsTreeAncestor {d : ℕ} : RegularTreeBranch d → RegularTreeBranch d → Prop
  | .base, _ => True
  | .branch _ _, .base => False
  | .branch j₁ l₁, .branch j₂ l₂ => j₁ = j₂ ∧ l₁ <:+ l₂

/-- Strict ancestor relation $u < v$ in `RegularTreeBranch d`: $u \le v$ and $u \ne v$. -/
def StrictTreeAncestor {d : ℕ} (u v : RegularTreeBranch d) : Prop :=
  IsTreeAncestor u v ∧ u ≠ v

/-- Definitional unfolding of `StrictTreeAncestor`. -/
theorem strictTreeAncestor_iff {d : ℕ} {u v : RegularTreeBranch d} :
    StrictTreeAncestor u v ↔ IsTreeAncestor u v ∧ u ≠ v :=
  Iff.rfl

/-- The root `RegularTreeBranch.base` is an ancestor of every vertex. -/
@[simp]
theorem isTreeAncestor_base_left {d : ℕ} (v : RegularTreeBranch d) :
    IsTreeAncestor .base v := by
  cases v <;> trivial

/-- No non-root vertex is an ancestor of `RegularTreeBranch.base`. -/
@[simp]
theorem not_isTreeAncestor_branch_base {d : ℕ} (j : Fin (d + 1)) (l : List (Fin d)) :
    ¬ IsTreeAncestor (.branch j l) .base :=
  not_false

/-- Only `RegularTreeBranch.base` is an ancestor of `RegularTreeBranch.base`. -/
theorem isTreeAncestor_base_right_iff {d : ℕ} {u : RegularTreeBranch d} :
    IsTreeAncestor u .base ↔ u = .base := by
  cases u <;> simp

/-- Ancestor relation between two non-root vertices in `RegularTreeBranch d`. -/
@[simp, grind =]
theorem isTreeAncestor_branch_iff {d : ℕ} (j₁ j₂ : Fin (d + 1)) (l₁ l₂ : List (Fin d)) :
    IsTreeAncestor (.branch j₁ l₁) (.branch j₂ l₂) ↔ j₁ = j₂ ∧ l₁ <:+ l₂ :=
  Iff.rfl

/-- Reflexivity of `IsTreeAncestor`. -/
@[simp]
theorem isTreeAncestor_refl {d : ℕ} (u : RegularTreeBranch d) : IsTreeAncestor u u := by
  cases u with
  | base => trivial
  | branch j l => exact ⟨rfl, List.suffix_refl l⟩

/-- Antisymmetry of `IsTreeAncestor`. -/
theorem isTreeAncestor_antisymm {d : ℕ} {u v : RegularTreeBranch d}
    (huv : IsTreeAncestor u v) (hvu : IsTreeAncestor v u) : u = v := by
  cases u with
  | base =>
    cases v with
    | base => rfl
    | branch _ _ => exact False.elim hvu
  | branch j₁ l₁ =>
    cases v with
    | base => exact False.elim huv
    | branch j₂ l₂ =>
      rcases huv with ⟨hj, hsuf1⟩
      rcases hvu with ⟨_, hsuf2⟩
      subst hj
      rw [hsuf1.eq_of_length (Nat.le_antisymm hsuf1.length_le hsuf2.length_le)]

/-- Transitivity of `IsTreeAncestor`. -/
theorem isTreeAncestor_trans {d : ℕ} {u v w : RegularTreeBranch d}
    (huv : IsTreeAncestor u v) (hvw : IsTreeAncestor v w) : IsTreeAncestor u w := by
  cases u with
  | base => trivial
  | branch j₁ l₁ =>
    cases v with
    | base => exact False.elim huv
    | branch j₂ l₂ =>
      cases w with
      | base => exact False.elim hvw
      | branch j₃ l₃ =>
        rcases huv with ⟨hj12, hsuf12⟩
        rcases hvw with ⟨hj23, hsuf23⟩
        exact ⟨hj12.trans hj23, hsuf12.trans hsuf23⟩

/-- If $u \le v$, then `u.depth ≤ v.depth`. -/
theorem depth_le_of_isTreeAncestor {d : ℕ} {u v : RegularTreeBranch d}
    (h : IsTreeAncestor u v) : u.depth ≤ v.depth := by
  cases u with
  | base => simp
  | branch j₁ l₁ =>
    cases v with
    | base => exact False.elim h
    | branch j₂ l₂ =>
      simp only [RegularTreeBranch.depth_branch]
      have := h.2.length_le
      omega

/-- If $u < v$, then `u.depth < v.depth`. -/
theorem depth_lt_of_strictTreeAncestor {d : ℕ} {u v : RegularTreeBranch d}
    (h : StrictTreeAncestor u v) : u.depth < v.depth := by
  rcases h with ⟨hanc, hne⟩
  cases u with
  | base =>
    cases v with
    | base => exact (hne rfl).elim
    | branch _ _ => simp
  | branch j₁ l₁ =>
    cases v with
    | base => exact False.elim hanc
    | branch j₂ l₂ =>
      rcases hanc with ⟨rfl, hsuf⟩
      simp only [RegularTreeBranch.depth_branch]
      have hlen := hsuf.length_le
      have hne_l : l₁ ≠ l₂ := fun h ↦ hne (by rw [h])
      have hlt : l₁.length < l₂.length := by
        rcases eq_or_lt_of_le hlen with heq | hlt
        · exact (hne_l (hsuf.eq_of_length heq)).elim
        · exact hlt
      omega

/-- Transitivity of `StrictTreeAncestor`. -/
theorem strictTreeAncestor_trans {d : ℕ} {u v w : RegularTreeBranch d}
    (huv : StrictTreeAncestor u v) (hvw : StrictTreeAncestor v w) : StrictTreeAncestor u w := by
  refine ⟨isTreeAncestor_trans huv.1 hvw.1, fun h ↦ ?_⟩
  subst h
  have h1 := depth_lt_of_strictTreeAncestor huv
  have h2 := depth_lt_of_strictTreeAncestor hvw
  omega

/-- Canonical bijection from `Fin (d + 1)` to the $d + 1$ neighbors of `u` in
`SimpleGraph.regularTreeBranchGraph d`. -/
def stepNeighbor (d : ℕ) (u : RegularTreeBranch d) (i : Fin (d + 1)) : RegularTreeBranch d :=
  match u with
  | .base => .branch i []
  | .branch j [] => Fin.cases .base (fun c ↦ .branch j [c]) i
  | .branch j (c₀ :: l) => Fin.cases (.branch j l) (fun c ↦ .branch j (c :: c₀ :: l)) i

@[simp, grind =]
theorem stepNeighbor_base (d : ℕ) (i : Fin (d + 1)) :
    stepNeighbor d .base i = .branch i [] := rfl

@[simp, grind =]
theorem stepNeighbor_branch_nil_zero (d : ℕ) (j : Fin (d + 1)) :
    stepNeighbor d (.branch j []) 0 = .base := rfl

@[simp, grind =]
theorem stepNeighbor_branch_nil_succ (d : ℕ) (j : Fin (d + 1)) (c : Fin d) :
    stepNeighbor d (.branch j []) c.succ = .branch j [c] := rfl

@[simp, grind =]
theorem stepNeighbor_branch_cons_zero (d : ℕ) (j : Fin (d + 1)) (c₀ : Fin d) (l : List (Fin d)) :
    stepNeighbor d (.branch j (c₀ :: l)) 0 = .branch j l := rfl

@[simp, grind =]
theorem stepNeighbor_branch_cons_succ (d : ℕ) (j : Fin (d + 1)) (c₀ c : Fin d) (l : List (Fin d)) :
    stepNeighbor d (.branch j (c₀ :: l)) c.succ = .branch j (c :: c₀ :: l) := rfl

/-- Injectivity of `stepNeighbor d u` on `Fin (d + 1)`. -/
theorem stepNeighbor_injective (d : ℕ) (u : RegularTreeBranch d) :
    Function.Injective (stepNeighbor d u) := by
  intro i₁ i₂ h
  cases u with
  | base =>
    simp only [stepNeighbor_base, RegularTreeBranch.branch.injEq, and_true] at h
    exact h
  | branch j l =>
    cases l with
    | nil =>
      revert h
      refine Fin.cases ?_ ?_ i₁ <;> refine Fin.cases ?_ ?_ i₂
      · intro _; rfl
      · intro c h'; simp at h'
      · intro c h'; simp at h'
      · intro c₁ c₂ h'
        simp only [stepNeighbor_branch_nil_succ, RegularTreeBranch.branch.injEq,
          List.cons.injEq, true_and, and_true] at h'
        rw [h']
    | cons c₀ l =>
      revert h
      refine Fin.cases ?_ ?_ i₁ <;> refine Fin.cases ?_ ?_ i₂
      · intro _; rfl
      · intro c h'
        simp only [stepNeighbor_branch_cons_zero, stepNeighbor_branch_cons_succ,
          RegularTreeBranch.branch.injEq, true_and] at h'
        have hlen := congrArg List.length h'
        simp at hlen
        omega
      · intro c h'
        simp only [stepNeighbor_branch_cons_zero, stepNeighbor_branch_cons_succ,
          RegularTreeBranch.branch.injEq, true_and] at h'
        have hlen := congrArg List.length h'
        simp at hlen
        omega
      · intro c₁ c₂ h'
        simp only [stepNeighbor_branch_cons_succ, RegularTreeBranch.branch.injEq,
          List.cons.injEq, true_and, and_true] at h'
        rw [h']

/-- Every `stepNeighbor d u i` belongs to `SimpleGraph.regularTreeBranchNeighbors u`. -/
theorem stepNeighbor_mem_neighbors (d : ℕ) (u : RegularTreeBranch d) (i : Fin (d + 1)) :
    stepNeighbor d u i ∈ regularTreeBranchNeighbors u := by
  rw [regularTreeBranchNeighbors_def]
  cases u with
  | base =>
    simp
  | branch j l =>
    cases l with
    | nil =>
      refine Fin.cases ?_ ?_ i
      · simp
      · intro c
        simp
    | cons c₀ l =>
      refine Fin.cases ?_ ?_ i
      · simp
      · intro c
        simp

/-- Every `stepNeighbor d u i` is adjacent to `u` in `SimpleGraph.regularTreeBranchGraph d`. -/
theorem stepNeighbor_adj (d : ℕ) (u : RegularTreeBranch d) (i : Fin (d + 1)) :
    (regularTreeBranchGraph d).Adj u (stepNeighbor d u i) :=
  mem_regularTreeBranchNeighbors.mp (stepNeighbor_mem_neighbors d u i)

/-- Every neighbor `v` of `u` in `SimpleGraph.regularTreeBranchGraph d` is realized by a unique
direction `i : Fin (d + 1)` via `stepNeighbor d u i = v`. -/
theorem existsUnique_stepNeighbor_of_adj {d : ℕ} {u v : RegularTreeBranch d}
    (hadj : (regularTreeBranchGraph d).Adj u v) :
    ∃! i : Fin (d + 1), stepNeighbor d u i = v := by
  have hmem : v ∈ regularTreeBranchNeighbors u := mem_regularTreeBranchNeighbors.mpr hadj
  rw [regularTreeBranchNeighbors_def] at hmem
  cases u with
  | base =>
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem
    obtain ⟨j, rfl⟩ := hmem
    exact ⟨j, rfl, fun i hi ↦ stepNeighbor_injective d .base hi⟩
  | branch j l =>
    cases l with
    | nil =>
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with rfl | ⟨c, rfl⟩
      · exact ⟨0, rfl, fun i hi ↦ stepNeighbor_injective d (.branch j []) hi⟩
      · exact ⟨c.succ, rfl, fun i hi ↦ stepNeighbor_injective d (.branch j []) hi⟩
    | cons c₀ l =>
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with rfl | ⟨c, rfl⟩
      · exact ⟨0, rfl, fun i hi ↦ stepNeighbor_injective d (.branch j (c₀ :: l)) hi⟩
      · exact ⟨c.succ, rfl, fun i hi ↦ stepNeighbor_injective d (.branch j (c₀ :: l)) hi⟩

/-- Moving away from the root via `stepNeighbor d u i.succ` (for non-root `u`) or
`stepNeighbor d .base i` advances strictly along the tree ancestor order. -/
theorem strictTreeAncestor_stepNeighbor_base (d : ℕ) (i : Fin (d + 1)) :
    StrictTreeAncestor .base (stepNeighbor d .base i) :=
  ⟨trivial, fun h ↦ by cases h⟩

theorem strictTreeAncestor_stepNeighbor_branch_nil (d : ℕ) (j : Fin (d + 1)) (c : Fin d) :
    StrictTreeAncestor (.branch j []) (stepNeighbor d (.branch j []) c.succ) :=
  ⟨⟨rfl, List.suffix_cons c []⟩, fun h ↦ by cases h⟩

theorem strictTreeAncestor_stepNeighbor_branch_cons (d : ℕ) (j : Fin (d + 1))
    (c₀ c : Fin d) (l : List (Fin d)) :
    StrictTreeAncestor (.branch j (c₀ :: l))
      (stepNeighbor d (.branch j (c₀ :: l)) c.succ) :=
  ⟨⟨rfl, List.suffix_cons c (c₀ :: l)⟩, fun h ↦ by
    have hlen := congrArg List.length (RegularTreeBranch.branch.inj h).2
    simp at hlen⟩

end TreeGeometry

/-! ### 2. Canonical product probability space for the frog model -/

section ProbabilitySpace

/-- Single-step outcome `(survive, direction)` for an active frog on $\mathbb{T}_d$:
`survive = true` with probability $p$ (and `false` with probability $1 - p$), while `direction`
is chosen uniformly from `Fin (d + 1)`. -/
abbrev StepOutcome (d : ℕ) := Bool × Fin (d + 1)

/-- Sample space of the frog model on $\mathbb{T}_d$: each vertex $v \in \mathbb{T}_d$ carries an
infinite sequence of independent step outcomes `(survive, direction)`. -/
abbrev FrogSample (d : ℕ) := RegularTreeBranch d → ℕ → StepOutcome d

/-- Clamping a real parameter $p$ into $[0, 1]$ so `stepMeasure` and `frogMeasure` remain genuine
probability measures for all $p \in \mathbb{R}$. -/
def clampUnit (p : ℝ) : ℝ := max 0 (min 1 p)

/-- `clampUnit p` always lies in $[0, 1]$. -/
theorem clampUnit_mem_Icc (p : ℝ) : clampUnit p ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 p)⟩

/-- On $[0, 1]$, `clampUnit p = p`. -/
theorem clampUnit_eq_self {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : clampUnit p = p := by
  simp [clampUnit, min_eq_right hp.2, max_eq_right hp.1]

/-- Single-step probability measure on `Bool × Fin (d + 1)` with survival probability
$p \in [0, 1]$ and uniform neighbor direction on `Fin (d + 1)`. -/
def stepMeasure (d : ℕ) (p : ℝ) : Measure (StepOutcome d) :=
  (bernoulliMeasure true false ⟨clampUnit p, clampUnit_mem_Icc p⟩).prod
    (uniformOn (Set.univ : Set (Fin (d + 1))))

/-- Definitional unfolding of `stepMeasure`. -/
theorem stepMeasure_def (d : ℕ) (p : ℝ) :
    stepMeasure d p = (bernoulliMeasure true false ⟨clampUnit p, clampUnit_mem_Icc p⟩).prod
      (uniformOn (Set.univ : Set (Fin (d + 1)))) :=
  rfl

/-- `stepMeasure d p` is a probability measure for every $d \in \mathbb{N}$ and
$p \in \mathbb{R}$. -/
instance instIsProbabilityMeasureStepMeasure (d : ℕ) (p : ℝ) :
    IsProbabilityMeasure (stepMeasure d p) := by
  unfold stepMeasure
  have h2 : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (d + 1)))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Product probability law $\mathbb{P}_p$ of the frog model with geometric lifetime parameter
$1 - p$ on the $(d + 1)$-regular tree $\mathbb{T}_d$. -/
def frogMeasure (d : ℕ) (p : ℝ) : Measure (FrogSample d) :=
  Measure.infinitePi (fun _ : RegularTreeBranch d ↦
    Measure.infinitePi (fun _ : ℕ ↦ stepMeasure d p))

/-- `frogMeasure d p` is a probability measure for every $d \in \mathbb{N}$ and
$p \in \mathbb{R}$. -/
instance instIsProbabilityMeasureFrogMeasure (d : ℕ) (p : ℝ) :
    IsProbabilityMeasure (frogMeasure d p) := by
  unfold frogMeasure
  infer_instance

private lemma measurable_frogCoord (d : ℕ) (v : RegularTreeBranch d) (k : ℕ) :
    Measurable (fun ω : FrogSample d ↦ ω v k) :=
  (measurable_pi_apply k).comp (measurable_pi_apply v)

/-- Marginal law of a single coordinate `ω v k` under `frogMeasure d p` is `stepMeasure d p`. -/
theorem map_coord_frogMeasure (d : ℕ) (p : ℝ) (v : RegularTreeBranch d) (k : ℕ) :
    (frogMeasure d p).map (fun ω : FrogSample d ↦ ω v k) = stepMeasure d p := by
  have hm1 : Measurable (fun ω : FrogSample d ↦ ω v) := measurable_pi_apply v
  have hm2 : Measurable (fun s : ℕ → StepOutcome d ↦ s k) := measurable_pi_apply k
  have hcomp : (fun ω : FrogSample d ↦ ω v k) =
      (fun s : ℕ → StepOutcome d ↦ s k) ∘ (fun ω : FrogSample d ↦ ω v) := rfl
  rw [hcomp, ← Measure.map_map hm2 hm1]
  have hpi1 : (frogMeasure d p).map (fun ω : FrogSample d ↦ ω v) =
      Measure.infinitePi (fun _ : ℕ ↦ stepMeasure d p) := by
    unfold frogMeasure
    exact (measurePreserving_eval_infinitePi
      (fun _ : RegularTreeBranch d ↦ Measure.infinitePi (fun _ : ℕ ↦ stepMeasure d p)) v).map_eq
  rw [hpi1]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stepMeasure d p) k).map_eq

/-- Under `frogMeasure d p` ($p \in [0, 1]$), each step survives (`(ω v k).1 = true`) with
probability $p$. -/
theorem measureReal_survive_eq {d : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (v : RegularTreeBranch d) (k : ℕ) :
    (frogMeasure d p).real {ω : FrogSample d | (ω v k).1 = true} = p := by
  have hset : {ω : FrogSample d | (ω v k).1 = true} =
      (fun ω : FrogSample d ↦ ω v k) ⁻¹' ({true} ×ˢ (Set.univ : Set (Fin (d + 1)))) := by
    ext ω; simp
  rw [hset, measureReal_def, ← Measure.map_apply (measurable_frogCoord d v k)
    (MeasurableSet.prod (measurableSet_singleton true) MeasurableSet.univ),
    map_coord_frogMeasure, stepMeasure, Measure.prod_prod]
  simp [clampUnit_eq_self hp]

/-- Under `frogMeasure d p` ($p \in [0, 1]$), each step dies (`(ω v k).1 = false`) with
probability $1 - p$. -/
theorem measureReal_die_eq {d : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (v : RegularTreeBranch d) (k : ℕ) :
    (frogMeasure d p).real {ω : FrogSample d | (ω v k).1 = false} = 1 - p := by
  have hset : {ω : FrogSample d | (ω v k).1 = false} =
      (fun ω : FrogSample d ↦ ω v k) ⁻¹' ({false} ×ˢ (Set.univ : Set (Fin (d + 1)))) := by
    ext ω; simp
  rw [hset, measureReal_def, ← Measure.map_apply (measurable_frogCoord d v k)
    (MeasurableSet.prod (measurableSet_singleton false) MeasurableSet.univ),
    map_coord_frogMeasure, stepMeasure, Measure.prod_prod]
  simp [clampUnit_eq_self hp]

/-- Under `frogMeasure d p`, each step chooses direction `j : Fin (d + 1)` with probability
$1 / (d + 1)$. -/
theorem measureReal_dir_eq (d : ℕ) (p : ℝ) (v : RegularTreeBranch d) (k : ℕ)
    (j : Fin (d + 1)) :
    (frogMeasure d p).real {ω : FrogSample d | (ω v k).2 = j} = 1 / ((d : ℝ) + 1) := by
  have hset : {ω : FrogSample d | (ω v k).2 = j} =
      (fun ω : FrogSample d ↦ ω v k) ⁻¹' ((Set.univ : Set Bool) ×ˢ {j}) := by
    ext ω; simp
  rw [hset, measureReal_def, ← Measure.map_apply (measurable_frogCoord d v k)
    (MeasurableSet.prod MeasurableSet.univ (measurableSet_singleton j)),
    map_coord_frogMeasure, stepMeasure, Measure.prod_prod, measure_univ, one_mul,
    ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top d) ENNReal.one_ne_top]

end ProbabilitySpace

/-! ### 3. Random walks, activation chains, survival, and critical parameters -/

section SurvivalAndCritical

/-- Unkilled simple symmetric random walk trajectory `(S_v(k))_{k ≥ 0}` of the frog initially at
vertex $v \in \mathbb{T}_d$. -/
def frogWalkPos (d : ℕ) (ω : FrogSample d) (v : RegularTreeBranch d) : ℕ → RegularTreeBranch d
  | 0 => v
  | k + 1 => stepNeighbor d (frogWalkPos d ω v k) (ω v k).2

@[simp, grind =]
theorem frogWalkPos_zero (d : ℕ) (ω : FrogSample d) (v : RegularTreeBranch d) :
    frogWalkPos d ω v 0 = v := rfl

@[simp, grind =]
theorem frogWalkPos_succ (d : ℕ) (ω : FrogSample d) (v : RegularTreeBranch d) (k : ℕ) :
    frogWalkPos d ω v (k + 1) = stepNeighbor d (frogWalkPos d ω v k) (ω v k).2 := rfl

/-- Predicate stating that the frog initially at $v$ survives at least $k$ steps. -/
def frogAliveBefore (d : ℕ) (ω : FrogSample d) (v : RegularTreeBranch d) (k : ℕ) : Prop :=
  ∀ m < k, (ω v m).1 = true

/-- Definitional unfolding of `frogAliveBefore`. -/
theorem frogAliveBefore_iff (d : ℕ) (ω : FrogSample d) (v : RegularTreeBranch d) (k : ℕ) :
    frogAliveBefore d ω v k ↔ ∀ m < k, (ω v m).1 = true :=
  Iff.rfl

/-- Event $\{v \to v'\}$ that the frog initially at $v$, once activated, visits $v'$ before
dying. -/
def DirectVisits (d : ℕ) (ω : FrogSample d) (v v' : RegularTreeBranch d) : Prop :=
  ∃ k : ℕ, frogAliveBefore d ω v k ∧ frogWalkPos d ω v k = v'

/-- Definitional unfolding of `DirectVisits`. -/
theorem directVisits_iff (d : ℕ) (ω : FrogSample d) (v v' : RegularTreeBranch d) :
    DirectVisits d ω v v' ↔ ∃ k : ℕ, frogAliveBefore d ω v k ∧ frogWalkPos d ω v k = v' :=
  Iff.rfl

/-- Reflexivity of `DirectVisits`: at $k = 0$, the frog at $v$ is at $v$. -/
@[simp]
theorem directVisits_refl (d : ℕ) (ω : FrogSample d) (v : RegularTreeBranch d) :
    DirectVisits d ω v v :=
  ⟨0, fun _ hm ↦ (Nat.not_lt_zero _ hm).elim, rfl⟩

/-- Event $\{v \stackrel{c}{\to} v'\}$ that $v$ initiates a finite chain of frog activations
reaching $v'$. -/
def ActivatedBy (d : ℕ) (ω : FrogSample d) :
    RegularTreeBranch d → RegularTreeBranch d → Prop :=
  Relation.ReflTransGen (DirectVisits d ω)

/-- Definitional unfolding of `ActivatedBy`. -/
theorem activatedBy_def (d : ℕ) (ω : FrogSample d) :
    ActivatedBy d ω = Relation.ReflTransGen (DirectVisits d ω) :=
  rfl

/-- Set of vertices in $\mathbb{T}_d$ eventually activated starting from the root `base`. -/
def activatedCluster (d : ℕ) (ω : FrogSample d) : Set (RegularTreeBranch d) :=
  {v | ActivatedBy d ω .base v}

/-- Survival event of the frog model on $\mathbb{T}_d$: infinitely many frogs are activated. -/
def FrogSurvives (d : ℕ) : Set (FrogSample d) :=
  {ω | (activatedCluster d ω).Infinite}

/-- Oriented direct visit relation: $v$ visits $v'$ before dying and $v' > v$ in the tree ancestor
order (Subsection 3.1). -/
def OrientedDirectVisits (d : ℕ) (ω : FrogSample d) (v v' : RegularTreeBranch d) : Prop :=
  StrictTreeAncestor v v' ∧ DirectVisits d ω v v'

/-- Definitional unfolding of `OrientedDirectVisits`. -/
theorem orientedDirectVisits_iff (d : ℕ) (ω : FrogSample d) (v v' : RegularTreeBranch d) :
    OrientedDirectVisits d ω v v' ↔ StrictTreeAncestor v v' ∧ DirectVisits d ω v v' :=
  Iff.rfl

/-- Oriented activation chain relation: $v$ initiates an oriented chain of activations reaching
$v'$. -/
def OrientedActivatedBy (d : ℕ) (ω : FrogSample d) :
    RegularTreeBranch d → RegularTreeBranch d → Prop :=
  Relation.ReflTransGen (OrientedDirectVisits d ω)

/-- Definitional unfolding of `OrientedActivatedBy`. -/
theorem orientedActivatedBy_def (d : ℕ) (ω : FrogSample d) :
    OrientedActivatedBy d ω = Relation.ReflTransGen (OrientedDirectVisits d ω) :=
  rfl

/-- Set of vertices eventually activated in the oriented frog model starting from `base`. -/
def orientedActivatedCluster (d : ℕ) (ω : FrogSample d) : Set (RegularTreeBranch d) :=
  {v | OrientedActivatedBy d ω .base v}

/-- Survival event of the oriented frog model on $\mathbb{T}_d$ (Subsection 3.1). -/
def OrientedFrogSurvives (d : ℕ) : Set (FrogSample d) :=
  {ω | (orientedActivatedCluster d ω).Infinite}

private instance instMeasurableSpaceRegularTreeBranch (d : ℕ) :
    MeasurableSpace (RegularTreeBranch d) := ⊤

private instance instDiscreteMeasurableSpaceRegularTreeBranch (d : ℕ) :
    DiscreteMeasurableSpace (RegularTreeBranch d) := ⟨fun _ ↦ trivial⟩

private lemma measurable_frogWalkPos (d : ℕ) (v : RegularTreeBranch d) (k : ℕ) :
    Measurable (fun ω : FrogSample d ↦ frogWalkPos d ω v k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hdir : Measurable (fun ω : FrogSample d ↦ (ω v k).2) :=
      measurable_snd.comp (measurable_frogCoord d v k)
    have hstep : Measurable (fun p : RegularTreeBranch d × Fin (d + 1) ↦ stepNeighbor d p.1 p.2) :=
      measurable_of_countable _
    exact hstep.comp (ih.prodMk hdir)

private lemma measurableSet_directVisits (d : ℕ) (v v' : RegularTreeBranch d) :
    MeasurableSet {ω : FrogSample d | DirectVisits d ω v v'} := by
  have heq : {ω : FrogSample d | DirectVisits d ω v v'} =
      ⋃ k : ℕ, (⋂ m ∈ Finset.range k, {ω : FrogSample d | (ω v m).1 = true}) ∩
        {ω : FrogSample d | frogWalkPos d ω v k = v'} := by
    ext ω
    simp [DirectVisits, frogAliveBefore, Finset.mem_range]
  rw [heq]
  refine MeasurableSet.iUnion fun k ↦ MeasurableSet.inter ?_ ?_
  · refine Finset.measurableSet_biInter _ fun m _ ↦ ?_
    exact (measurableSet_singleton true).preimage (measurable_fst.comp (measurable_frogCoord d v m))
  · have hsing : MeasurableSet ({v'} : Set (RegularTreeBranch d)) := measurableSet_singleton v'
    exact hsing.preimage (measurable_frogWalkPos d v k)

private lemma measurableSet_activatedBy (d : ℕ) (u v : RegularTreeBranch d) :
    MeasurableSet {ω : FrogSample d | ActivatedBy d ω u v} := by
  let chainPred : (n : ℕ) → (Fin (n + 1) → RegularTreeBranch d) → Set (FrogSample d) :=
    fun n path ↦ ⋂ i : Fin n, {ω | DirectVisits d ω (path i.castSucc) (path i.succ)}
  have heq : {ω : FrogSample d | ActivatedBy d ω u v} =
      ⋃ n : ℕ, ⋃ path ∈ {p : Fin (n + 1) → RegularTreeBranch d | p 0 = u ∧ p (Fin.last n) = v},
        chainPred n path := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact ⟨0, fun _ ↦ v, ⟨rfl, rfl⟩,
          Set.mem_iInter.mpr fun i ↦ Fin.elim0 i⟩
      | @head a b hab _ ih =>
        rcases ih with ⟨n, path, ⟨hp0, hplast⟩, hsteps⟩
        refine ⟨n + 1, Fin.cons a path, ⟨rfl, by simpa using hplast⟩, ?_⟩
        refine Set.mem_iInter.mpr fun i ↦ ?_
        refine Fin.cases ?_ ?_ i
        · simpa [hp0] using hab
        · intro j
          exact Set.mem_iInter.mp hsteps j
    · rintro ⟨n, path, ⟨hp0, hplast⟩, hsteps⟩
      have hreach : ∀ k : ℕ, (hk : k ≤ n) →
          ActivatedBy d ω (path 0) (path ⟨k, Nat.lt_succ_of_le hk⟩) := by
        intro k
        induction k with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ k ih =>
          intro hk
          have hstep := Set.mem_iInter.mp hsteps ⟨k, Nat.lt_of_succ_le hk⟩
          exact (ih (Nat.le_of_succ_le hk)).tail hstep
      rw [← hp0, ← hplast]
      exact hreach n le_rfl
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have : Countable (Fin (n + 1) → RegularTreeBranch d) := inferInstance
  refine MeasurableSet.biUnion (Set.to_countable _) fun path _ ↦ ?_
  exact MeasurableSet.iInter fun i ↦ measurableSet_directVisits d _ _

private lemma measurableSet_orientedActivatedBy (d : ℕ) (u v : RegularTreeBranch d) :
    MeasurableSet {ω : FrogSample d | OrientedActivatedBy d ω u v} := by
  let chainPred : (n : ℕ) → (Fin (n + 1) → RegularTreeBranch d) → Set (FrogSample d) :=
    fun n path ↦ ⋂ i : Fin n, {ω | OrientedDirectVisits d ω (path i.castSucc) (path i.succ)}
  have heq : {ω : FrogSample d | OrientedActivatedBy d ω u v} =
      ⋃ n : ℕ, ⋃ path ∈ {p : Fin (n + 1) → RegularTreeBranch d | p 0 = u ∧ p (Fin.last n) = v},
        chainPred n path := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact ⟨0, fun _ ↦ v, ⟨rfl, rfl⟩, Set.mem_iInter.mpr fun i ↦ Fin.elim0 i⟩
      | @head a b hab _ ih =>
        rcases ih with ⟨n, path, ⟨hp0, hplast⟩, hsteps⟩
        refine ⟨n + 1, Fin.cons a path, ⟨rfl, by simpa using hplast⟩, ?_⟩
        refine Set.mem_iInter.mpr fun i ↦ ?_
        refine Fin.cases ?_ ?_ i
        · simpa [hp0] using hab
        · intro j
          exact Set.mem_iInter.mp hsteps j
    · rintro ⟨n, path, ⟨hp0, hplast⟩, hsteps⟩
      have hreach : ∀ k : ℕ, (hk : k ≤ n) →
          OrientedActivatedBy d ω (path 0) (path ⟨k, Nat.lt_succ_of_le hk⟩) := by
        intro k
        induction k with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ k ih =>
          intro hk
          have hstep := Set.mem_iInter.mp hsteps ⟨k, Nat.lt_of_succ_le hk⟩
          exact (ih (Nat.le_of_succ_le hk)).tail hstep
      rw [← hp0, ← hplast]
      exact hreach n le_rfl
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have : Countable (Fin (n + 1) → RegularTreeBranch d) := inferInstance
  refine MeasurableSet.biUnion (Set.to_countable _) fun path _ ↦ ?_
  refine MeasurableSet.iInter fun i ↦ ?_
  by_cases hanc : StrictTreeAncestor (path i.castSucc) (path i.succ)
  · have hsub : {ω : FrogSample d | OrientedDirectVisits d ω (path i.castSucc) (path i.succ)} =
        {ω : FrogSample d | DirectVisits d ω (path i.castSucc) (path i.succ)} := by
      ext ω; simp [OrientedDirectVisits, hanc]
    rw [hsub]
    exact measurableSet_directVisits d _ _
  · have hsub :
        {ω : FrogSample d | OrientedDirectVisits d ω (path i.castSucc) (path i.succ)} = ∅ := by
      ext ω; simp [OrientedDirectVisits, hanc]
    rw [hsub]
    exact MeasurableSet.empty

/-- Measurability of `FrogSurvives d`. -/
theorem measurableSet_frogSurvives (d : ℕ) : MeasurableSet (FrogSurvives d) := by
  have heq : FrogSurvives d =
      ⋂ s : Finset (RegularTreeBranch d), ⋃ v ∈ (s : Set (RegularTreeBranch d))ᶜ,
        {ω : FrogSample d | ActivatedBy d ω .base v} := by
    ext ω
    simp only [FrogSurvives, activatedCluster, Set.Infinite, mem_ofPred_eq, mem_iInter,
      mem_iUnion, mem_compl_iff, Finset.mem_coe]
    constructor
    · intro hinf s
      by_contra hall
      push Not at hall
      exact hinf (s.finite_toSet.subset fun v hv ↦ by
        by_contra hns; exact hall v hns hv)
    · intro hfin hfinset
      obtain ⟨v, hv_not, hv_mem⟩ := hfin hfinset.toFinset
      exact hv_not (hfinset.mem_toFinset.mpr hv_mem)
  rw [heq]
  refine MeasurableSet.iInter fun s ↦ ?_
  refine MeasurableSet.biUnion (Set.to_countable _) fun v _ ↦ ?_
  exact measurableSet_activatedBy d .base v

/-- Measurability of `OrientedFrogSurvives d`. -/
theorem measurableSet_orientedFrogSurvives (d : ℕ) : MeasurableSet (OrientedFrogSurvives d) := by
  have heq : OrientedFrogSurvives d =
      ⋂ s : Finset (RegularTreeBranch d), ⋃ v ∈ (s : Set (RegularTreeBranch d))ᶜ,
        {ω : FrogSample d | OrientedActivatedBy d ω .base v} := by
    ext ω
    simp only [OrientedFrogSurvives, orientedActivatedCluster, Set.Infinite, mem_ofPred_eq,
      mem_iInter, mem_iUnion, mem_compl_iff, Finset.mem_coe]
    constructor
    · intro hinf s
      by_contra hall
      push Not at hall
      exact hinf (s.finite_toSet.subset fun v hv ↦ by
        by_contra hns; exact hall v hns hv)
    · intro hfin hfinset
      obtain ⟨v, hv_not, hv_mem⟩ := hfin hfinset.toFinset
      exact hv_not (hfinset.mem_toFinset.mpr hv_mem)
  rw [heq]
  refine MeasurableSet.iInter fun s ↦ ?_
  refine MeasurableSet.biUnion (Set.to_countable _) fun v _ ↦ ?_
  exact measurableSet_orientedActivatedBy d .base v

/-- Every vertex activated in the oriented frog model is also activated in the unoriented frog
model (Subsection 3.1). -/
theorem orientedActivatedCluster_subset_activatedCluster (d : ℕ) (ω : FrogSample d) :
    orientedActivatedCluster d ω ⊆ activatedCluster d ω := by
  intro v hv
  change Relation.ReflTransGen (OrientedDirectVisits d ω) .base v at hv
  exact @Relation.ReflTransGen.mono (RegularTreeBranch d)
    (OrientedDirectVisits d ω) (DirectVisits d ω) (fun _ _ h ↦ h.2) .base v hv

/-- Pathwise inclusion `OrientedFrogSurvives d ⊆ FrogSurvives d` (Subsection 3.1). -/
theorem orientedFrogSurvives_subset_frogSurvives (d : ℕ) :
    OrientedFrogSurvives d ⊆ FrogSurvives d :=
  fun ω hω ↦ hω.mono (orientedActivatedCluster_subset_activatedCluster d ω)

/-- Survival probability of the oriented frog model is bounded above by that of the unoriented frog
model (Subsection 3.1). -/
theorem measureReal_orientedFrogSurvives_le (d : ℕ) (p : ℝ) :
    (frogMeasure d p).real (OrientedFrogSurvives d) ≤ (frogMeasure d p).real (FrogSurvives d) :=
  measureReal_mono (orientedFrogSurvives_subset_frogSurvives d)

/-- At $p = 0$, the frog at the root dies immediately so `FrogSurvives d` has probability $0$
(Section 1). -/
theorem measureReal_frogSurvives_zero (d : ℕ) :
    (frogMeasure d 0).real (FrogSurvives d) = 0 := by
  have hsub : FrogSurvives d ⊆ {ω : FrogSample d | (ω .base 0).1 = true} := by
    intro ω hω
    by_contra hfalse
    have h0 : (ω .base 0).1 = false := Bool.eq_false_iff.mpr hfalse
    have hsub_base : activatedCluster d ω ⊆ {.base} := by
      intro v hv
      change Relation.ReflTransGen (DirectVisits d ω) .base v at hv
      have himpl : ∀ {x y : RegularTreeBranch d},
          Relation.ReflTransGen (DirectVisits d ω) x y → x ∈ ({.base} : Set _) →
            y ∈ ({.base} : Set _) := by
        intro x y hxy
        induction hxy using Relation.ReflTransGen.trans_induction_on with
        | refl => exact id
        | single hab =>
          rintro rfl
          rcases hab with ⟨k, halive, hpos⟩
          cases k with
          | zero =>
            simp only [frogWalkPos_zero] at hpos
            exact Set.mem_singleton_iff.mpr hpos.symm
          | succ k =>
            have := halive 0 (Nat.zero_lt_succ k)
            rw [h0] at this
            cases this
        | trans _ _ ih1 ih2 => exact fun hx ↦ ih2 (ih1 hx)
      exact himpl hv (Set.mem_singleton _)
    exact hω ((Set.finite_singleton .base).subset hsub_base)
  have hle := measureReal_mono (μ := frogMeasure d 0) hsub
  rw [measureReal_survive_eq ⟨le_rfl, zero_le_one⟩ .base 0] at hle
  exact le_antisymm hle measureReal_nonneg

/-- At $p = 0$, `OrientedFrogSurvives d` has probability $0$. -/
theorem measureReal_orientedFrogSurvives_zero (d : ℕ) :
    (frogMeasure d 0).real (OrientedFrogSurvives d) = 0 :=
  le_antisymm
    ((measureReal_orientedFrogSurvives_le d 0).trans (measureReal_frogSurvives_zero d).le)
    measureReal_nonneg

private lemma stepNeighbor_last_depth {d : ℕ} (hd : 1 ≤ d) (u : RegularTreeBranch d) :
    (stepNeighbor d u (Fin.last d)).depth = u.depth + 1 := by
  cases u with
  | base => simp [stepNeighbor]
  | branch j l =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
    cases l with
    | nil =>
      rw [stepNeighbor, hlast, Fin.cases_succ]
      simp
    | cons c₀ l =>
      rw [stepNeighbor, hlast, Fin.cases_succ]
      simp

private lemma ae_infinite_range_frogWalkPos {d : ℕ} (hd : 1 ≤ d) (p : ℝ)
    (v : RegularTreeBranch d) :
    ∀ᵐ ω ∂frogMeasure d p, (Set.range (frogWalkPos d ω v)).Infinite := by
  have hae_escape : ∀ s : Finset (RegularTreeBranch d),
      ∀ᵐ ω ∂frogMeasure d p, ∃ k : ℕ, frogWalkPos d ω v k ∉ s := by
    intro s
    set D : ℕ := s.sup RegularTreeBranch.depth
    set L : ℕ := D + 1
    let goodPred : ℕ → Set (FrogSample d) := fun m ↦
      {ω | ∀ j < L, (ω v (m * L + j)).2 = Fin.last d}
    let badBlock : ℕ → Set (FrogSample d) := fun m ↦ (goodPred m)ᶜ
    have hgood_meas (m : ℕ) : MeasurableSet (goodPred m) := by
      have heq : goodPred m =
          ⋂ j ∈ Finset.range L, {ω : FrogSample d | (ω v (m * L + j)).2 = Fin.last d} := by
        ext ω; simp [goodPred, Finset.mem_range]
      rw [heq]
      exact Finset.measurableSet_biInter _ fun j _ ↦
        (measurableSet_singleton _).preimage (measurable_snd.comp (measurable_frogCoord d v _))
    have hgood_prob (m : ℕ) :
        (frogMeasure d p) (goodPred m) = ENNReal.ofReal ((1 / ((d : ℝ) + 1)) ^ L) := by
      let fBlock : FrogSample d → (Fin L → StepOutcome d) :=
        fun ω j ↦ ω v (m * L + j.val)
      have hf_meas : Measurable fBlock :=
        Measurable.of_eval fun j ↦ measurable_frogCoord d v (m * L + j.val)
      have hmap_f : (frogMeasure d p).map fBlock =
          Measure.infinitePi (fun _ : Fin L ↦ stepMeasure d p) := by
        have h1 : (frogMeasure d p).map (fun ω : FrogSample d ↦ ω v) =
            Measure.infinitePi (fun _ : ℕ ↦ stepMeasure d p) :=
          (measurePreserving_eval_infinitePi
            (fun _ : RegularTreeBranch d ↦
              Measure.infinitePi (fun _ : ℕ ↦ stepMeasure d p)) v).map_eq
        have hinj : Function.Injective (fun j : Fin L ↦ m * L + j.val) := by
          intro j₁ j₂ h
          exact Fin.ext (by simp at h; omega)
        have h2 := Measure.map_infinitePi_infinitePi_of_inj
          (P := fun _ : ℕ ↦ stepMeasure d p) hinj
        have hm_eval : Measurable (fun ω : FrogSample d ↦ ω v) := measurable_pi_apply v
        have hm_proj : Measurable (fun (s : ℕ → StepOutcome d) (j : Fin L) ↦ s (m * L + j.val)) :=
          Measurable.of_eval fun j ↦ measurable_pi_apply (m * L + j.val)
        have hcomp : fBlock =
            (fun (s : ℕ → StepOutcome d) (j : Fin L) ↦ s (m * L + j.val)) ∘
              (fun ω : FrogSample d ↦ ω v) := rfl
        rw [hcomp, ← Measure.map_map hm_proj hm_eval, h1, h2]
      let boxL : Set (Fin L → StepOutcome d) :=
        (↑(Finset.univ : Finset (Fin L)) : Set (Fin L)).pi
          (fun _ : Fin L ↦ (Set.univ : Set Bool) ×ˢ {Fin.last d})
      have hbox_meas : MeasurableSet boxL :=
        MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦
          MeasurableSet.prod MeasurableSet.univ (measurableSet_singleton _)
      have hpre : goodPred m = fBlock ⁻¹' boxL := by
        ext ω
        simp only [goodPred, fBlock, boxL, mem_ofPred_eq, mem_preimage, Set.mem_pi,
          Finset.mem_coe, Finset.mem_univ, mem_prod, mem_univ, mem_singleton_iff,
          true_and, forall_true_left, Fin.forall_iff]
      rw [hpre, ← Measure.map_apply hf_meas hbox_meas, hmap_f,
        Measure.infinitePi_pi _ fun _ _ ↦
          MeasurableSet.prod MeasurableSet.univ (measurableSet_singleton _)]
      have hcoord : stepMeasure d p ((Set.univ : Set Bool) ×ˢ {Fin.last d}) =
          ENNReal.ofReal (1 / ((d : ℝ) + 1)) := by
        rw [stepMeasure, Measure.prod_prod, measure_univ, one_mul,
          ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
        simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin,
          Nat.cast_add, Nat.cast_one, one_div]
        rw [ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < d + 1),
          ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one,
          ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      have h1d_nn : 0 ≤ 1 / ((d : ℝ) + 1) := div_nonneg zero_le_one (by positivity)
      simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow h1d_nn]
    have hinter_bad (M : ℕ) :
        (frogMeasure d p) (⋂ m ∈ Finset.range M, badBlock m) =
          ENNReal.ofReal ((1 - (1 / ((d : ℝ) + 1)) ^ L) ^ M) := by
      let idxMap : Fin M × Fin L → ℕ := fun q ↦ q.1.val * L + q.2.val
      have hidx_inj : Function.Injective idxMap := by
        rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ h
        have hj1 : j₁.val < L := j₁.isLt
        have hj2 : j₂.val < L := j₂.isLt
        dsimp only [idxMap] at h
        have hm : m₁.val = m₂.val := by nlinarith
        have hj : j₁.val = j₂.val := by nlinarith
        exact Prod.ext (Fin.ext hm) (Fin.ext hj)
      let evalBlocks : FrogSample d → (Fin M × Fin L → StepOutcome d) :=
        fun ω q ↦ ω v (idxMap q)
      have heval_meas : Measurable evalBlocks :=
        Measurable.of_eval fun q ↦ measurable_frogCoord d v (idxMap q)
      let μProd : Measure (Fin M × Fin L → StepOutcome d) :=
        Measure.infinitePi (fun _ : Fin M × Fin L ↦ stepMeasure d p)
      have hmap_blocks : (frogMeasure d p).map evalBlocks = μProd := by
        have h1 : (frogMeasure d p).map (fun ω : FrogSample d ↦ ω v) =
            Measure.infinitePi (fun _ : ℕ ↦ stepMeasure d p) :=
          (measurePreserving_eval_infinitePi
            (fun _ : RegularTreeBranch d ↦
              Measure.infinitePi (fun _ : ℕ ↦ stepMeasure d p)) v).map_eq
        have hm_eval : Measurable (fun ω : FrogSample d ↦ ω v) := measurable_pi_apply v
        have hm_proj :
            Measurable (fun (s : ℕ → StepOutcome d) (q : Fin M × Fin L) ↦ s (idxMap q)) :=
          Measurable.of_eval fun q ↦ measurable_pi_apply (idxMap q)
        have hcomp : evalBlocks =
            (fun (s : ℕ → StepOutcome d) (q : Fin M × Fin L) ↦ s (idxMap q)) ∘
              (fun ω : FrogSample d ↦ ω v) := rfl
        rw [hcomp, ← Measure.map_map hm_proj hm_eval, h1,
          Measure.map_infinitePi_infinitePi_of_inj hidx_inj]
      let prodBlocks : Measure (Fin M → Fin L → StepOutcome d) :=
        Measure.infinitePi (fun _ : Fin M ↦ Measure.infinitePi (fun _ : Fin L ↦ stepMeasure d p))
      let uncurryFn : (Fin M → Fin L → StepOutcome d) → (Fin M × Fin L → StepOutcome d) :=
        fun g q ↦ g q.1 q.2
      have huncurry_meas : Measurable uncurryFn :=
        Measurable.of_eval fun q ↦ (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
      have hmap_uncurry : prodBlocks.map uncurryFn = μProd := by
        have hind := iIndepFun_uncurry_infinitePi'
          (fun (_ : Fin M) (_ : Fin L) ↦ stepMeasure d p) (fun _ _ ↦ measurable_id)
        have hmap_id := hind.map_fun_eq_infinitePi_map (by fun_prop)
        simp only [id_eq] at hmap_id
        rw [hmap_id]
        congrm Measure.infinitePi fun q ↦ ?_
        have hcomp_q : (fun g : Fin M → Fin L → StepOutcome d ↦ g q.1 q.2) =
            (fun f : Fin L → StepOutcome d ↦ f q.2) ∘
              (fun g : Fin M → Fin L → StepOutcome d ↦ g q.1) := rfl
        rw [hcomp_q, ← Measure.map_map (measurable_pi_apply q.2) (measurable_pi_apply q.1),
          (measurePreserving_eval_infinitePi
            (fun _ : Fin M ↦ Measure.infinitePi (fun _ : Fin L ↦ stepMeasure d p)) q.1).map_eq,
          (measurePreserving_eval_infinitePi (fun _ : Fin L ↦ stepMeasure d p) q.2).map_eq]
      let goodSet : Set (Fin L → StepOutcome d) := {f | ∀ j : Fin L, (f j).2 = Fin.last d}
      have hgood_meas : MeasurableSet goodSet := by
        have heq : goodSet =
            ⋂ j : Fin L, (fun f : Fin L → StepOutcome d ↦ f j) ⁻¹'
              ((Set.univ : Set Bool) ×ˢ {Fin.last d}) := by
          ext f; simp [goodSet]
        rw [heq]
        exact MeasurableSet.iInter fun j ↦
          (MeasurableSet.prod MeasurableSet.univ (measurableSet_singleton _)).preimage
            (measurable_pi_apply j)
      let badProdSet : Set (Fin M × Fin L → StepOutcome d) :=
        ⋂ m : Fin M,
          (fun g : Fin M × Fin L → StepOutcome d ↦ fun j : Fin L ↦ g (m, j)) ⁻¹' goodSetᶜ
      have hbadProd_meas : MeasurableSet badProdSet :=
        MeasurableSet.iInter fun m ↦ hgood_meas.compl.preimage
          (Measurable.of_eval fun j ↦ measurable_pi_apply (m, j))
      have hpre1 : ⋂ m ∈ Finset.range M, badBlock m = evalBlocks ⁻¹' badProdSet := by
        ext ω
        simp only [badBlock, goodPred, badProdSet, evalBlocks, goodSet, idxMap, mem_iInter,
          Finset.mem_range, mem_ofPred_eq, mem_preimage, mem_compl_iff, Fin.forall_iff]
      have hpre2 : uncurryFn ⁻¹' badProdSet =
          (↑(Finset.univ : Finset (Fin M)) : Set (Fin M)).pi (fun _ : Fin M ↦ goodSetᶜ) := by
        ext g
        simp [uncurryFn, badProdSet]
      rw [hpre1, ← Measure.map_apply heval_meas hbadProd_meas, hmap_blocks, ← hmap_uncurry,
        Measure.map_apply huncurry_meas hbadProd_meas, hpre2,
        Measure.infinitePi_pi _ fun _ _ ↦ hgood_meas.compl]
      have h1d_nn : 0 ≤ 1 / ((d : ℝ) + 1) := div_nonneg zero_le_one (by positivity)
      have hsingle_block :
          (Measure.infinitePi (fun _ : Fin L ↦ stepMeasure d p)) goodSetᶜ =
            ENNReal.ofReal (1 - (1 / ((d : ℝ) + 1)) ^ L) := by
        have hgood_box : goodSet =
            (↑(Finset.univ : Finset (Fin L)) : Set (Fin L)).pi
              (fun _ : Fin L ↦ (Set.univ : Set Bool) ×ˢ {Fin.last d}) := by
          ext f; simp [goodSet]
        have hgood_val :
            (Measure.infinitePi (fun _ : Fin L ↦ stepMeasure d p)) goodSet =
              ENNReal.ofReal ((1 / ((d : ℝ) + 1)) ^ L) := by
          rw [hgood_box, Measure.infinitePi_pi _ fun _ _ ↦
            MeasurableSet.prod MeasurableSet.univ (measurableSet_singleton _)]
          have hcoord : stepMeasure d p ((Set.univ : Set Bool) ×ˢ {Fin.last d}) =
              ENNReal.ofReal (1 / ((d : ℝ) + 1)) := by
            rw [stepMeasure, Measure.prod_prod, measure_univ, one_mul,
              ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
            simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin,
              Nat.cast_add, Nat.cast_one, one_div]
            rw [ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < d + 1),
              ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one,
              ENNReal.ofReal_natCast, ENNReal.ofReal_one]
          simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow h1d_nn]
        rw [prob_compl_eq_one_sub hgood_meas, hgood_val, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ (pow_nonneg h1d_nn L)]
      have hq0 : 0 ≤ 1 - (1 / ((d : ℝ) + 1)) ^ L := by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have : (1 / ((d : ℝ) + 1)) ^ L ≤ 1 :=
          pow_le_one₀ h1d_nn (div_le_one_of_le₀ (by linarith) (by positivity))
        linarith
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hsingle_block, ← ENNReal.ofReal_pow hq0]
    have hzero : (frogMeasure d p) (⋂ m : ℕ, badBlock m) = 0 := by
      refine le_antisymm ?_ bot_le
      refine ge_of_tendsto' (x := atTop)
        (f := fun M : ℕ ↦ ENNReal.ofReal ((1 - (1 / ((d : ℝ) + 1)) ^ L) ^ M)) ?_ fun M ↦ ?_
      · have hq0 : 0 ≤ 1 - (1 / ((d : ℝ) + 1)) ^ L := by
          have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
          have : (1 / ((d : ℝ) + 1)) ^ L ≤ 1 :=
            pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
          linarith
        have hq1 : 1 - (1 / ((d : ℝ) + 1)) ^ L < 1 := by
          have : 0 < (1 / ((d : ℝ) + 1)) ^ L := by positivity
          linarith
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
      · rw [← hinter_bad M]
        refine measure_mono fun ω hω ↦ ?_
        simp only [mem_iInter] at hω ⊢
        intro m _
        exact hω m
    filter_upwards [compl_mem_ae_iff.mpr hzero] with ω hω
    simp only [mem_compl_iff, mem_iInter, not_forall] at hω
    obtain ⟨m, hm⟩ := hω
    simp only [badBlock, goodPred, mem_compl_iff, mem_ofPred_eq, not_not] at hm
    have hdepth_step : ∀ j ≤ L,
        (frogWalkPos d ω v (m * L + j)).depth = (frogWalkPos d ω v (m * L)).depth + j := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        rw [← add_assoc, frogWalkPos_succ, hm j (Nat.lt_of_succ_le hj),
          stepNeighbor_last_depth hd, ih (Nat.le_of_succ_le hj)]
        omega
    refine ⟨(m + 1) * L, fun hmem ↦ ?_⟩
    have hle_D : (frogWalkPos d ω v ((m + 1) * L)).depth ≤ D :=
      Finset.le_sup (f := RegularTreeBranch.depth) hmem
    have hge_L : L ≤ (frogWalkPos d ω v ((m + 1) * L)).depth := by
      rw [show (m + 1) * L = m * L + L by ring, hdepth_step L le_rfl]
      omega
    omega
  have : Countable (Finset (RegularTreeBranch d)) := inferInstance
  rw [← ae_all_iff] at hae_escape
  filter_upwards [hae_escape] with ω hω hfin
  obtain ⟨k, hk⟩ := hω hfin.toFinset
  exact hk (hfin.mem_toFinset.mpr (Set.mem_range_self k))

/-- At $p = 1$ and $d \ge 1$, frogs never die and the root alone activates infinitely many
descendants, so `OrientedFrogSurvives d` has probability $1 > 0$ (Section 1). -/
theorem measureReal_orientedFrogSurvives_one_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < (frogMeasure d 1).real (OrientedFrogSurvives d) := by
  have hae_surv : ∀ᵐ ω ∂frogMeasure d 1, ∀ k : ℕ, (ω .base k).1 = true := by
    rw [ae_all_iff]
    intro k
    have h0 : (frogMeasure d 1).real {ω : FrogSample d | (ω .base k).1 = false} = 0 := by
      simpa using measureReal_die_eq ⟨zero_le_one, le_rfl⟩ .base k
    have hmeas : MeasurableSet {ω : FrogSample d | (ω .base k).1 = false} :=
      (measurableSet_singleton false).preimage
        (measurable_fst.comp (measurable_frogCoord d .base k))
    filter_upwards [compl_mem_ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h0)]
      with ω hω
    simpa using hω
  have hae_one : ∀ᵐ ω ∂frogMeasure d 1, ω ∈ OrientedFrogSurvives d := by
    filter_upwards [hae_surv, ae_infinite_range_frogWalkPos hd 1 .base] with ω hsurv hinf
    have hsub : Set.range (frogWalkPos d ω .base) \ {.base} ⊆ orientedActivatedCluster d ω := by
      rintro w ⟨⟨k, rfl⟩, hne⟩
      exact Relation.ReflTransGen.single
        ⟨⟨trivial, Ne.symm hne⟩, ⟨k, fun m _ ↦ hsurv m, rfl⟩⟩
    exact (hinf.sdiff (Set.finite_singleton .base)).mono hsub
  have hcompl0 : (frogMeasure d 1) (OrientedFrogSurvives d)ᶜ = 0 :=
    ae_iff.mp hae_one
  have hprob1 : (frogMeasure d 1) (OrientedFrogSurvives d) = 1 := by
    rw [← prob_compl_eq_zero_iff (measurableSet_orientedFrogSurvives d)]
    exact hcompl0
  rw [measureReal_def, hprob1]
  norm_num

/-- At $p = 1$ and $d \ge 1$, `FrogSurvives d` has probability $1 > 0$ (Section 1). -/
theorem measureReal_frogSurvives_one_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < (frogMeasure d 1).real (FrogSurvives d) :=
  (measureReal_orientedFrogSurvives_one_pos hd).trans_le (measureReal_orientedFrogSurvives_le d 1)

/-- Critical lifetime parameter $p_c(d) = \inf\{p \in [0, 1] : \mathbb{P}_p(\text{survival}) > 0\}$
of the frog model on $\mathbb{T}_d$ (Section 1). -/
def pCrit (d : ℕ) : ℝ :=
  sInf {p : ℝ | p ∈ Icc (0 : ℝ) 1 ∧ 0 < (frogMeasure d p).real (FrogSurvives d)}

/-- Definitional unfolding of `pCrit`. -/
theorem pCrit_def (d : ℕ) :
    pCrit d = sInf {p : ℝ | p ∈ Icc (0 : ℝ) 1 ∧ 0 < (frogMeasure d p).real (FrogSurvives d)} :=
  rfl

/-- Critical lifetime parameter
$\hat{p}_c(d) = \inf\{p \in [0, 1] : \mathbb{P}_p(\text{oriented survival}) > 0\}$
of the oriented frog model on $\mathbb{T}_d$ (Subsection 3.1). -/
def pCritOriented (d : ℕ) : ℝ :=
  sInf {p : ℝ | p ∈ Icc (0 : ℝ) 1 ∧ 0 < (frogMeasure d p).real (OrientedFrogSurvives d)}

/-- Definitional unfolding of `pCritOriented`. -/
theorem pCritOriented_def (d : ℕ) :
    pCritOriented d =
      sInf {p : ℝ | p ∈ Icc (0 : ℝ) 1 ∧ 0 < (frogMeasure d p).real (OrientedFrogSurvives d)} :=
  rfl

/-- For $d \ge 1$, `pCritOriented d ∈ [0, 1]`. -/
theorem pCritOriented_mem_Icc {d : ℕ} (hd : 1 ≤ d) :
    pCritOriented d ∈ Icc (0 : ℝ) 1 := by
  let S := {p : ℝ | p ∈ Icc (0 : ℝ) 1 ∧ 0 < (frogMeasure d p).real (OrientedFrogSurvives d)}
  have hne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, measureReal_orientedFrogSurvives_one_pos hd⟩
  have hbdd : BddBelow S := ⟨0, fun _ hp ↦ hp.1.1⟩
  refine ⟨le_csInf hne fun _ hp ↦ hp.1.1, csInf_le hbdd ⟨⟨zero_le_one, le_rfl⟩,
    measureReal_orientedFrogSurvives_one_pos hd⟩⟩

/-- For $d \ge 1$, `pCrit d ∈ [0, 1]`. -/
theorem pCrit_mem_Icc {d : ℕ} (hd : 1 ≤ d) :
    pCrit d ∈ Icc (0 : ℝ) 1 := by
  let S := {p : ℝ | p ∈ Icc (0 : ℝ) 1 ∧ 0 < (frogMeasure d p).real (FrogSurvives d)}
  have hne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, measureReal_frogSurvives_one_pos hd⟩
  have hbdd : BddBelow S := ⟨0, fun _ hp ↦ hp.1.1⟩
  refine ⟨le_csInf hne fun _ hp ↦ hp.1.1, csInf_le hbdd ⟨⟨zero_le_one, le_rfl⟩,
    measureReal_frogSurvives_one_pos hd⟩⟩

/-- Fundamental comparison $p_c(d) \le \hat{p}_c(d)$ between the unoriented and oriented frog
models on $\mathbb{T}_d$ for $d \ge 1$ (Subsection 3.1). -/
theorem pCrit_le_pCritOriented {d : ℕ} (hd : 1 ≤ d) :
    pCrit d ≤ pCritOriented d := by
  let S₁ := {p : ℝ | p ∈ Icc (0 : ℝ) 1 ∧ 0 < (frogMeasure d p).real (FrogSurvives d)}
  let S₂ := {p : ℝ | p ∈ Icc (0 : ℝ) 1 ∧ 0 < (frogMeasure d p).real (OrientedFrogSurvives d)}
  have hne : S₂.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, measureReal_orientedFrogSurvives_one_pos hd⟩
  have hbdd : BddBelow S₁ := ⟨0, fun _ hp ↦ hp.1.1⟩
  refine csInf_le_csInf hbdd hne fun p hp ↦ ?_
  exact ⟨hp.1, hp.2.trans_le (measureReal_orientedFrogSurvives_le d p)⟩

-- Monotone coupling in `p ∈ [0, 1]` using i.i.d. uniform `[0, 1]` coin thresholds
private abbrev UniformStep (d : ℕ) := ℝ × Fin (d + 1)
private abbrev UniformSample (d : ℕ) := RegularTreeBranch d → ℕ → UniformStep d

private def uniformStepMeasure (d : ℕ) : Measure (UniformStep d) :=
  (volume.restrict (Icc (0 : ℝ) 1)).prod (uniformOn (Set.univ : Set (Fin (d + 1))))

private instance instIsProbabilityMeasureUniformStep (d : ℕ) :
    IsProbabilityMeasure (uniformStepMeasure d) := by
  unfold uniformStepMeasure
  have h1 : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  have h2 : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (d + 1)))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  exact Measure.prod.instIsProbabilityMeasure _ _

private def uniformSampleMeasure (d : ℕ) : Measure (UniformSample d) :=
  Measure.infinitePi (fun _ : RegularTreeBranch d ↦
    Measure.infinitePi (fun _ : ℕ ↦ uniformStepMeasure d))

private instance instIsProbabilityMeasureUniformSample (d : ℕ) :
    IsProbabilityMeasure (uniformSampleMeasure d) := by
  unfold uniformSampleMeasure
  infer_instance

private lemma measurable_decide_lt (p : ℝ) : Measurable (fun x : ℝ ↦ decide (x < p)) := by
  classical
  intro s _
  have hpre : (fun x : ℝ ↦ decide (x < p)) ⁻¹' s =
      (if true ∈ s then {x : ℝ | x < p} else ∅) ∪
        (if false ∈ s then {x : ℝ | x < p}ᶜ else ∅) := by
    ext x
    by_cases hxp : x < p <;> simp [hxp]
  rw [hpre]
  have hlt_meas : MeasurableSet {x : ℝ | x < p} := measurableSet_lt measurable_id measurable_const
  by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s
  · simp only [h1, h2, ↓reduceIte]
    exact hlt_meas.union hlt_meas.compl
  · simp only [h1, h2, ↓reduceIte, union_empty]
    exact hlt_meas
  · simp only [h1, h2, ↓reduceIte, empty_union]
    exact hlt_meas.compl
  · simp only [h1, h2, ↓reduceIte, union_empty]
    exact MeasurableSet.empty

private def thresholdSample (d : ℕ) (p : ℝ) (u : UniformSample d) : FrogSample d :=
  fun v k ↦ (decide ((u v k).1 < p), (u v k).2)

private lemma measurable_thresholdSample (d : ℕ) (p : ℝ) :
    Measurable (thresholdSample d p) := by
  refine Measurable.of_eval fun v ↦ Measurable.of_eval fun k ↦ ?_
  have h1 : Measurable (fun u : UniformSample d ↦ (u v k).1) :=
    measurable_fst.comp ((measurable_pi_apply k).comp (measurable_pi_apply v))
  have h2 : Measurable (fun u : UniformSample d ↦ (u v k).2) :=
    measurable_snd.comp ((measurable_pi_apply k).comp (measurable_pi_apply v))
  exact ((measurable_decide_lt p).comp h1).prodMk h2

private lemma map_thresholdStep_eq {d : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (uniformStepMeasure d).map (fun x : UniformStep d ↦ (decide (x.1 < p), x.2)) =
      stepMeasure d p := by
  have hm : Measurable (fun x : ℝ ↦ decide (x < p)) := measurable_decide_lt p
  have hmap1 : (volume.restrict (Icc (0 : ℝ) 1)).map (fun x : ℝ ↦ decide (x < p)) =
      bernoulliMeasure true false ⟨p, hp⟩ := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [Measure.map_apply hm (measurableSet_singleton b)]
    cases b with
    | true =>
      have hset : (fun x : ℝ ↦ decide (x < p)) ⁻¹' {true} ∩ Icc (0 : ℝ) 1 = Ico (0 : ℝ) p := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_Icc,
          mem_Ico]
        exact ⟨fun ⟨hxp, h0, _⟩ ↦ ⟨h0, hxp⟩, fun ⟨h0, hxp⟩ ↦ ⟨hxp, h0, hxp.le.trans hp.2⟩⟩
      rw [Measure.restrict_apply (hm (measurableSet_singleton true)), hset, Real.volume_Ico]
      simp only [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl
        Bool.false_ne_true, ENNReal.ofReal, Real.toNNReal_of_nonneg hp.1, sub_zero,
        ENNReal.coe_inj]
      exact Subtype.ext (by simp)
    | false =>
      have hset : (fun x : ℝ ↦ decide (x < p)) ⁻¹' {false} ∩ Icc (0 : ℝ) 1 = Icc p 1 := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, decide_eq_false_iff_not,
          not_lt, mem_Icc]
        exact ⟨fun ⟨hpx, _, h1⟩ ↦ ⟨hpx, h1⟩, fun ⟨hpx, h1⟩ ↦ ⟨hpx, hp.1.trans hpx, h1⟩⟩
      rw [Measure.restrict_apply (hm (measurableSet_singleton false)), hset, Real.volume_Icc]
      simp only [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
        (by decide : true ≠ false) rfl, ENNReal.ofReal,
        Real.toNNReal_of_nonneg (sub_nonneg.mpr hp.2), ENNReal.coe_inj]
      exact Subtype.ext (by simp)
  have hprod : (fun x : UniformStep d ↦ (decide (x.1 < p), x.2)) =
      Prod.map (fun x : ℝ ↦ decide (x < p)) id := rfl
  rw [uniformStepMeasure, hprod, ← Measure.map_prod_map _ _ hm measurable_id, hmap1,
    Measure.map_id, stepMeasure]
  have hp_eq : (⟨clampUnit p, clampUnit_mem_Icc p⟩ : unitInterval) = ⟨p, hp⟩ :=
    Subtype.ext (clampUnit_eq_self hp)
  rw [hp_eq]

private lemma map_thresholdSample_eq {d : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (uniformSampleMeasure d).map (thresholdSample d p) = frogMeasure d p := by
  let stepMap : UniformStep d → StepOutcome d := fun x ↦ (decide (x.1 < p), x.2)
  have hm_step : Measurable stepMap :=
    ((measurable_decide_lt p).comp measurable_fst).prodMk measurable_snd
  let seqMap : (ℕ → UniformStep d) → (ℕ → StepOutcome d) := fun s k ↦ stepMap (s k)
  have hm_seq : Measurable seqMap :=
    Measurable.of_eval fun k ↦ hm_step.comp (measurable_pi_apply k)
  have hmap_seq : (Measure.infinitePi (fun _ : ℕ ↦ uniformStepMeasure d)).map seqMap =
      Measure.infinitePi (fun _ : ℕ ↦ stepMeasure d p) := by
    have hind1 := iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ uniformStepMeasure d) (X := fun _ ↦ stepMap) (fun _ ↦ hm_step)
    rw [hind1.map_fun_eq_infinitePi_map (by fun_prop)]
    congrm Measure.infinitePi fun k ↦ ?_
    have hcomp1 : (fun s : ℕ → UniformStep d ↦ stepMap (s k)) =
        stepMap ∘ (fun s : ℕ → UniformStep d ↦ s k) := rfl
    rw [hcomp1, ← Measure.map_map hm_step (measurable_pi_apply k),
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformStepMeasure d) k).map_eq,
      map_thresholdStep_eq hp]
  have hind2 := iIndepFun_infinitePi
    (P := fun _ : RegularTreeBranch d ↦ Measure.infinitePi (fun _ : ℕ ↦ uniformStepMeasure d))
    (X := fun _ ↦ seqMap) (fun _ ↦ hm_seq)
  rw [uniformSampleMeasure, frogMeasure]
  change (Measure.infinitePi fun _ : RegularTreeBranch d ↦
      Measure.infinitePi fun _ : ℕ ↦ uniformStepMeasure d).map (fun u v ↦ seqMap (u v)) = _
  rw [hind2.map_fun_eq_infinitePi_map (by fun_prop)]
  congrm Measure.infinitePi fun v ↦ ?_
  have hcomp2 : (fun u : UniformSample d ↦ seqMap (u v)) =
      seqMap ∘ (fun u : UniformSample d ↦ u v) := rfl
  rw [hcomp2, ← Measure.map_map hm_seq (measurable_pi_apply v),
    (measurePreserving_eval_infinitePi
      (fun _ : RegularTreeBranch d ↦ Measure.infinitePi (fun _ : ℕ ↦ uniformStepMeasure d))
      v).map_eq,
    hmap_seq]

private lemma frogWalkPos_thresholdSample (d : ℕ) (p : ℝ) (u : UniformSample d)
    (v : RegularTreeBranch d) (k : ℕ) :
    frogWalkPos d (thresholdSample d p u) v k =
      frogWalkPos d (fun w m ↦ (true, (u w m).2)) v k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [frogWalkPos, thresholdSample, ih]

/-- Monotonicity of `p ↦ (frogMeasure d p).real (FrogSurvives d)` on $[0, 1]$ (Section 1). -/
theorem monotoneOn_measureReal_frogSurvives (d : ℕ) :
    MonotoneOn (fun p ↦ (frogMeasure d p).real (FrogSurvives d)) (Icc (0 : ℝ) 1) := by
  intro p₁ hp₁ p₂ hp₂ hle
  dsimp only
  rw [← map_thresholdSample_eq hp₁, ← map_thresholdSample_eq hp₂,
    measureReal_def, measureReal_def,
    Measure.map_apply (measurable_thresholdSample d p₁) (measurableSet_frogSurvives d),
    Measure.map_apply (measurable_thresholdSample d p₂) (measurableSet_frogSurvives d)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro u hu
  have hsub : activatedCluster d (thresholdSample d p₁ u) ⊆
      activatedCluster d (thresholdSample d p₂ u) := by
    intro v hv
    change Relation.ReflTransGen (DirectVisits d (thresholdSample d p₁ u)) .base v at hv
    refine @Relation.ReflTransGen.mono (RegularTreeBranch d)
      (DirectVisits d (thresholdSample d p₁ u))
      (DirectVisits d (thresholdSample d p₂ u)) (fun a b hab ↦ ?_) .base v hv
    rcases hab with ⟨k, halive, hpos⟩
    refine ⟨k, fun m hm ↦ ?_, ?_⟩
    · have h1 := halive m hm
      simp only [thresholdSample, decide_eq_true_eq] at h1 ⊢
      exact h1.trans_le hle
    · rw [frogWalkPos_thresholdSample, ← frogWalkPos_thresholdSample d p₁]
      exact hpos
  exact hu.mono hsub

/-- Monotonicity of `p ↦ (frogMeasure d p).real (OrientedFrogSurvives d)` on $[0, 1]$
(Subsection 3.1). -/
theorem monotoneOn_measureReal_orientedFrogSurvives (d : ℕ) :
    MonotoneOn (fun p ↦ (frogMeasure d p).real (OrientedFrogSurvives d)) (Icc (0 : ℝ) 1) := by
  intro p₁ hp₁ p₂ hp₂ hle
  dsimp only
  rw [← map_thresholdSample_eq hp₁, ← map_thresholdSample_eq hp₂,
    measureReal_def, measureReal_def,
    Measure.map_apply (measurable_thresholdSample d p₁) (measurableSet_orientedFrogSurvives d),
    Measure.map_apply (measurable_thresholdSample d p₂) (measurableSet_orientedFrogSurvives d)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro u hu
  have hsub : orientedActivatedCluster d (thresholdSample d p₁ u) ⊆
      orientedActivatedCluster d (thresholdSample d p₂ u) := by
    intro v hv
    change Relation.ReflTransGen (OrientedDirectVisits d (thresholdSample d p₁ u)) .base v at hv
    refine @Relation.ReflTransGen.mono (RegularTreeBranch d)
      (OrientedDirectVisits d (thresholdSample d p₁ u))
      (OrientedDirectVisits d (thresholdSample d p₂ u)) (fun a b hab ↦ ?_) .base v hv
    rcases hab with ⟨hanc, k, halive, hpos⟩
    refine ⟨hanc, k, fun m hm ↦ ?_, ?_⟩
    · have h1 := halive m hm
      simp only [thresholdSample, decide_eq_true_eq] at h1 ⊢
      exact h1.trans_le hle
    · rw [frogWalkPos_thresholdSample, ← frogWalkPos_thresholdSample d p₁]
      exact hpos
  exact hu.mono hsub

/-- Below `pCrit d`, `FrogSurvives d` has probability $0$. -/
theorem measureReal_frogSurvives_eq_zero_of_lt_pCrit {d : ℕ} {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hlt : p < pCrit d) :
    (frogMeasure d p).real (FrogSurvives d) = 0 := by
  by_contra hne
  have hpos : 0 < (frogMeasure d p).real (FrogSurvives d) :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  have hle : pCrit d ≤ p :=
    csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨hp, hpos⟩
  linarith

/-- Below `pCritOriented d`, `OrientedFrogSurvives d` has probability $0$. -/
theorem measureReal_orientedFrogSurvives_eq_zero_of_lt_pCritOriented {d : ℕ} {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hlt : p < pCritOriented d) :
    (frogMeasure d p).real (OrientedFrogSurvives d) = 0 := by
  by_contra hne
  have hpos : 0 < (frogMeasure d p).real (OrientedFrogSurvives d) :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  have hle : pCritOriented d ≤ p :=
    csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨hp, hpos⟩
  linarith

/-- Above `pCritOriented d` (inside $[0, 1]$), `OrientedFrogSurvives d` has positive probability for
$d \ge 1$. -/
theorem measureReal_orientedFrogSurvives_pos_of_gt_pCritOriented {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hgt : pCritOriented d < p) :
    0 < (frogMeasure d p).real (OrientedFrogSurvives d) := by
  by_contra hle
  push Not at hle
  have h0 : (frogMeasure d p).real (OrientedFrogSurvives d) = 0 :=
    le_antisymm hle measureReal_nonneg
  have hup : p ≤ pCritOriented d := by
    refine le_csInf ⟨1, ⟨zero_le_one, le_rfl⟩, measureReal_orientedFrogSurvives_one_pos hd⟩
      fun q hq ↦ ?_
    by_contra hqp
    have hq_lt_p : q ≤ p := (lt_of_not_ge hqp).le
    have hmono := monotoneOn_measureReal_orientedFrogSurvives d hq.1 hp hq_lt_p
    linarith [hq.2]
  linarith

end SurvivalAndCritical

end Papers.arxiv_2206_13695
