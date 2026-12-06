module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benshun Yin, Zhiyong Chen, Meixia Tao,
   "Predictive GAN-powered Multi-Objective Optimization for Hybrid Federated Split Learning",
   arXiv:2209.02428 (v1), https://arxiv.org/abs/2209.02428. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Hypervolume
public import PaperLib.Optimization.Multiobjective.NonDominatedSorting
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2209_02428.SystemModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Predictive GAN-Powered Multi-Objective Optimization and Hypervolume

Formalizes Section 4 and the Hypervolume evaluation metric of Section 5.2
(`fed_split.tex:603–607`, eq. `(34)`) of *Predictive GAN-powered Multi-Objective Optimization for
Hybrid Federated Split Learning* (`arXiv:2209.02428v1`):

- **Pareto dominance and NSGA-III selection (Section 4.1.2, Definition 1)**: `paretoDominates`,
  `paretoIncomparable`, `IsParetoOptimal`, `hfslParetoFront`, bridged directly to
  `Multiobjective.{IsEfficient, paretoFront, nonDominatedLayers, frontZero}`, together with the
  exact cutoff layer construction (`nsgaLayerUnion`, `nsgaCutoffCount`) and elitism theorem.
- **Algorithm 2 (Dominance-pair search & reference-line projection, Section 4.3, Fig. 4)**:
  `refPoint` ($\bm{\psi}$), `objDist` via `EuclideanSpace ℝ (Fin 2)`, `refLineProj` and
  `distToRefLine` bridged to `Submodule.starProjection` and `Metric.infDist`,
  `dominancePairCandidates`, `selectDomTargets`, `searchDominancePairs`, and `searchDomNextPool`,
  proving the $\gamma$-ball radius filter, $\kappa$-nearest optimality, and $Y_{j+1}$ pool
  consistency.
- **GAN minimax objective, empirical mean/covariance, and training losses (Sections 4.1.1, 4.2,
  4.3)**: `ganValue`, `popMean`, `popCov` (`popCov_isSymm`, `popCov_posSemidef`),
  `discriminatorLoss`, and `generatorLoss` with nonnegativity and exact zero-loss characterizations.
- **Hypervolume indicator (Section 5.2, eq. `(34)`)**: `hfslHypervolume` via
  `Multiobjective.hypervolume`, Pareto-front invariance, dominance monotonicity, and strict
  hypervolume improvement over non-splitting FL policies.

## Main declarations

- `Papers.arxiv_2209_02428.paretoDominates`,
  `Papers.arxiv_2209_02428.paretoIncomparable`,
  `Papers.arxiv_2209_02428.IsParetoOptimal`,
  `Papers.arxiv_2209_02428.hfslParetoFront`,
  `Papers.arxiv_2209_02428.nsgaLayerUnion`,
  `Papers.arxiv_2209_02428.nsgaCutoffCount`,
  `Papers.arxiv_2209_02428.nsga3_cutoff_selection_properties`.
- `Papers.arxiv_2209_02428.refPoint`, `Papers.arxiv_2209_02428.toEuclidean2`,
  `Papers.arxiv_2209_02428.objDist`, `Papers.arxiv_2209_02428.refLine`,
  `Papers.arxiv_2209_02428.refLineProj`, `Papers.arxiv_2209_02428.distToRefLine`,
  `Papers.arxiv_2209_02428.distToRefLine_eq_dist_refLineProj`,
  `Papers.arxiv_2209_02428.searchDominancePairs`,
  `Papers.arxiv_2209_02428.searchDomNextPool`.
- `Papers.arxiv_2209_02428.ganValue`, `Papers.arxiv_2209_02428.discriminatorLoss`,
  `Papers.arxiv_2209_02428.generatorLoss`, `Papers.arxiv_2209_02428.popMean`,
  `Papers.arxiv_2209_02428.popCov`, `Papers.arxiv_2209_02428.popCov_posSemidef`.
- `Papers.arxiv_2209_02428.hfslHypervolume`,
  `Papers.arxiv_2209_02428.hfslHypervolume_le_of_dominates`,
  `Papers.arxiv_2209_02428.hfslHypervolume_lt_singleton_of_dominates`.

## Source correspondence

Formalized from `fed_split.tex` (`arXiv:2209.02428v1`),
Definition 1, the mathematical sub-procedures of Algorithm 1 (excluding its outer heuristic
FCNN/genetic training loop), Algorithm 2,
Fig. 4, and equations `(30)`–`(34)`.

## Formalization Notes

None; `distToRefLine` explicitly handles the degenerate single-anchor limit `V(φ) = ψ` via
`objDist ψ y`, matching affine projection onto the spanned affine subspace.
-/

public section

namespace Papers.arxiv_2209_02428

open Finset MeasureTheory Real
open scoped Matrix RealInnerProductSpace

/-! ### Pareto dominance, Pareto front, and NSGA-III selection (Definition 1) -/

section ParetoAndNsga

variable {U : Type*}

/-- Strict Pareto dominance `φ ≺ φ'` for bi-objective `V : U → Fin 2 → ℝ` (Definition 1):
both objectives of `φ` are `≤` those of `φ'`, and at least one is strictly `<`. -/
@[expose, nolint defsWithUnderscore]
def paretoDominates (V : U → Fin 2 → ℝ) (φ φ' : U) : Prop :=
  (V φ 0 ≤ V φ' 0 ∧ V φ 1 ≤ V φ' 1) ∧ (V φ 0 < V φ' 0 ∨ V φ 1 < V φ' 1)

/-- Definitional equality for `paretoDominates`. -/
theorem paretoDominates_def (V : U → Fin 2 → ℝ) (φ φ' : U) :
    paretoDominates V φ φ' =
      ((V φ 0 ≤ V φ' 0 ∧ V φ 1 ≤ V φ' 1) ∧ (V φ 0 < V φ' 0 ∨ V φ 1 < V φ' 1)) := rfl

/-- Equivalence between `paretoDominates V φ φ'` and strict product order `V φ < V φ'`. -/
@[simp]
theorem paretoDominates_iff_lt (V : U → Fin 2 → ℝ) (φ φ' : U) :
    paretoDominates V φ φ' ↔ V φ < V φ' := by
  simp only [paretoDominates_def, Pi.lt_def, Pi.le_def, Fin.forall_fin_two, Fin.exists_fin_two]

/-- Strict Pareto dominance is irreflexive. -/
theorem paretoDominates_irrefl (V : U → Fin 2 → ℝ) (φ : U) : ¬ paretoDominates V φ φ := by
  rw [paretoDominates_iff_lt]; exact lt_irrefl _

/-- Strict Pareto dominance is asymmetric. -/
theorem paretoDominates_asymm (V : U → Fin 2 → ℝ) {φ φ' : U} (h : paretoDominates V φ φ') :
    ¬ paretoDominates V φ' φ := by
  rw [paretoDominates_iff_lt] at h ⊢; exact lt_asymm h

/-- Strict Pareto dominance is transitive. -/
theorem paretoDominates_trans (V : U → Fin 2 → ℝ) {φ₁ φ₂ φ₃ : U}
    (h12 : paretoDominates V φ₁ φ₂) (h23 : paretoDominates V φ₂ φ₃) :
    paretoDominates V φ₁ φ₃ := by
  rw [paretoDominates_iff_lt] at h12 h23 ⊢; exact h12.trans h23

/-- Strong dominance implies strict Pareto dominance. -/
theorem stronglyDominates_imp_paretoDominates {V : U → Fin 2 → ℝ} {φ φ' : U}
    (h : Multiobjective.StronglyDominates (V φ) (V φ')) : paretoDominates V φ φ' :=
  (paretoDominates_iff_lt V φ φ').mpr h.lt

/-- Pareto incomparability (Definition 1): one objective of `φ` is strictly larger than `φ'`
while the other is strictly smaller. -/
@[expose, nolint defsWithUnderscore]
def paretoIncomparable (V : U → Fin 2 → ℝ) (φ φ' : U) : Prop :=
  (V φ' 0 < V φ 0 ∧ V φ 1 < V φ' 1) ∨ (V φ 0 < V φ' 0 ∧ V φ' 1 < V φ 1)

/-- Definitional equality for `paretoIncomparable`. -/
theorem paretoIncomparable_def (V : U → Fin 2 → ℝ) (φ φ' : U) :
    paretoIncomparable V φ φ' =
      ((V φ' 0 < V φ 0 ∧ V φ 1 < V φ' 1) ∨ (V φ 0 < V φ' 0 ∧ V φ' 1 < V φ 1)) := rfl

/-- Pareto incomparability is symmetric. -/
theorem paretoIncomparable_symm {V : U → Fin 2 → ℝ} {φ φ' : U}
    (h : paretoIncomparable V φ φ') : paretoIncomparable V φ' φ := by
  rw [paretoIncomparable_def] at h ⊢
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact Or.inl ⟨h0, h1⟩

/-- Pareto incomparability is irreflexive. -/
theorem paretoIncomparable_irrefl (V : U → Fin 2 → ℝ) (φ : U) :
    ¬ paretoIncomparable V φ φ := by
  rw [paretoIncomparable_def]
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact lt_irrefl _ h

/-- Bi-objective incomparability holds iff neither solution dominates the other and their
objective vectors are distinct. -/
theorem paretoIncomparable_iff (V : U → Fin 2 → ℝ) (φ φ' : U) :
    paretoIncomparable V φ φ' ↔
      ¬ paretoDominates V φ φ' ∧ ¬ paretoDominates V φ' φ ∧ V φ ≠ V φ' := by
  rw [paretoIncomparable_def, paretoDominates_def, paretoDominates_def]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · refine ⟨fun h ↦ by linarith, fun h ↦ by linarith, fun heq ↦ ?_⟩
      have he0 := congrFun heq 0; linarith
    · refine ⟨fun h ↦ by linarith, fun h ↦ by linarith, fun heq ↦ ?_⟩
      have he0 := congrFun heq 0; linarith
  · rintro ⟨h12, h21, hne⟩
    rcases lt_trichotomy (V φ 0) (V φ' 0) with h0 | h0 | h0 <;>
      rcases lt_trichotomy (V φ 1) (V φ' 1) with h1 | h1 | h1
    · exfalso; exact h12 ⟨⟨h0.le, h1.le⟩, Or.inl h0⟩
    · exfalso; exact h12 ⟨⟨h0.le, h1.le⟩, Or.inl h0⟩
    · exact Or.inr ⟨h0, h1⟩
    · exfalso; exact h12 ⟨⟨h0.le, h1.le⟩, Or.inr h1⟩
    · exfalso; apply hne; ext i; fin_cases i <;> assumption
    · exfalso; exact h21 ⟨⟨h0.ge, h1.le⟩, Or.inr h1⟩
    · exact Or.inl ⟨h0, h1⟩
    · exfalso; exact h21 ⟨⟨h0.le, h1.ge⟩, Or.inl h0⟩
    · exfalso; exact h21 ⟨⟨h0.le, h1.le⟩, Or.inl h0⟩

/-- Trichotomy on `Fin 2 → ℝ`: either one strictly Pareto-dominates the other, they are
incomparable, or their objective vectors coincide. -/
theorem pareto_trichotomy (V : U → Fin 2 → ℝ) (φ φ' : U) :
    paretoDominates V φ φ' ∨ paretoDominates V φ' φ ∨ paretoIncomparable V φ φ' ∨
      V φ = V φ' := by
  by_cases h12 : paretoDominates V φ φ'
  · exact Or.inl h12
  · by_cases h21 : paretoDominates V φ' φ
    · exact Or.inr (Or.inl h21)
    · by_cases heq : V φ = V φ'
      · exact Or.inr (Or.inr (Or.inr heq))
      · exact Or.inr (Or.inr (Or.inl ((paretoIncomparable_iff V φ φ').mpr ⟨h12, h21, heq⟩)))

/-- Pareto optimality over a feasible set `S` (Definition 1). -/
@[expose, nolint defsWithUnderscore]
def IsParetoOptimal (S : Set U) (V : U → Fin 2 → ℝ) (φ : U) : Prop :=
  φ ∈ S ∧ ∀ φ' ∈ S, ¬ paretoDominates V φ' φ

/-- Definitional equality for `IsParetoOptimal`. -/
theorem isParetoOptimal_def (S : Set U) (V : U → Fin 2 → ℝ) (φ : U) :
    IsParetoOptimal S V φ = (φ ∈ S ∧ ∀ φ' ∈ S, ¬ paretoDominates V φ' φ) := rfl

/-- Equivalence between `IsParetoOptimal` and `Multiobjective.IsEfficient`. -/
@[simp]
theorem isParetoOptimal_iff_isEfficient {S : Set U} {V : U → Fin 2 → ℝ} {φ : U} :
    IsParetoOptimal S V φ ↔ Multiobjective.IsEfficient S V φ := by
  simp only [isParetoOptimal_def, Multiobjective.isEfficient_iff, paretoDominates_iff_lt]

/-- Pareto front of `S` under `V` (Definition 1). -/
@[expose, nolint defsWithUnderscore]
def hfslParetoFront (S : Set U) (V : U → Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {y | ∃ φ, IsParetoOptimal S V φ ∧ V φ = y}

/-- Definitional equality for `hfslParetoFront`. -/
theorem hfslParetoFront_def (S : Set U) (V : U → Fin 2 → ℝ) :
    hfslParetoFront S V = {y | ∃ φ, IsParetoOptimal S V φ ∧ V φ = y} := rfl

/-- `hfslParetoFront` coincides identically with `Multiobjective.paretoFront`. -/
theorem hfslParetoFront_eq_paretoFront (S : Set U) (V : U → Fin 2 → ℝ) :
    hfslParetoFront S V = Multiobjective.paretoFront S V := by
  ext y
  simp only [hfslParetoFront_def, Set.mem_ofPred_eq, Multiobjective.mem_paretoFront_iff,
    isParetoOptimal_iff_isEfficient]

/-- Union of the first `r` non-dominated layers in `layers`. -/
@[expose, nolint defsWithUnderscore]
def nsgaLayerUnion [DecidableEq U] (layers : List (Finset U)) (r : ℕ) : Finset U :=
  (Finset.range r).biUnion fun s ↦ layers[s]?.getD ∅

/-- Cumulative cardinality of the first `r` layers in `layers`. -/
@[expose, nolint defsWithUnderscore]
def nsgaCumulativeCard (layers : List (Finset U)) (r : ℕ) : ℕ :=
  ∑ s ∈ Finset.range r, (layers[s]?.getD ∅).card

/-- Definitional equality for `nsgaLayerUnion`. -/
theorem nsgaLayerUnion_def [DecidableEq U] (layers : List (Finset U)) (r : ℕ) :
    nsgaLayerUnion layers r = (Finset.range r).biUnion fun s ↦ layers[s]?.getD ∅ := rfl

/-- Definitional equality for `nsgaCumulativeCard`. -/
theorem nsgaCumulativeCard_def (layers : List (Finset U)) (r : ℕ) :
    nsgaCumulativeCard layers r = ∑ s ∈ Finset.range r, (layers[s]?.getD ∅).card := rfl

/-- Empty union of zero layers. -/
@[simp]
theorem nsgaLayerUnion_zero [DecidableEq U] (layers : List (Finset U)) :
    nsgaLayerUnion layers 0 = ∅ := by
  rw [nsgaLayerUnion_def, Finset.range_zero, Finset.biUnion_empty]

/-- Zero cumulative cardinality for `r = 0`. -/
@[simp]
theorem nsgaCumulativeCard_zero (layers : List (Finset U)) :
    nsgaCumulativeCard layers 0 = 0 := by
  rw [nsgaCumulativeCard_def, Finset.range_zero, Finset.sum_empty]

/-- Successor recurrence for cumulative layer cardinality. -/
theorem nsgaCumulativeCard_succ (layers : List (Finset U)) (r : ℕ) :
    nsgaCumulativeCard layers (r + 1) =
      nsgaCumulativeCard layers r + (layers[r]?.getD ∅).card := by
  rw [nsgaCumulativeCard_def, Finset.sum_range_succ, ← nsgaCumulativeCard_def]

/-- Monotonicity of `nsgaCumulativeCard` in the layer prefix count `r`. -/
theorem nsgaCumulativeCard_mono (layers : List (Finset U)) :
    Monotone (nsgaCumulativeCard layers) := by
  intro a b hab
  rw [nsgaCumulativeCard_def, nsgaCumulativeCard_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

/-- When `layers` is pairwise disjoint (such as `Multiobjective.nonDominatedLayers C V`), the
cardinality of `nsgaLayerUnion layers r` equals `nsgaCumulativeCard layers r`. -/
theorem nsgaLayerUnion_card_of_pairwise [DecidableEq U] {layers : List (Finset U)}
    (hpw : layers.Pairwise Disjoint) (r : ℕ) :
    (nsgaLayerUnion layers r).card = nsgaCumulativeCard layers r := by
  rw [nsgaLayerUnion_def, nsgaCumulativeCard_def, Finset.card_biUnion]
  intro i _ j _ hij
  dsimp only [Function.onFun]
  by_cases hi : i < layers.length <;> by_cases hj : j < layers.length
  · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
      Option.getD_some]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hpw) i j hi hj hlt
    · exact ((List.pairwise_iff_getElem.mp hpw) j i hj hi hgt).symm
  · rw [List.getElem?_eq_none (not_lt.mp hj), Option.getD_none]
    exact Finset.disjoint_empty_right _
  · rw [List.getElem?_eq_none (not_lt.mp hi), Option.getD_none]
    exact Finset.disjoint_empty_left _
  · rw [List.getElem?_eq_none (not_lt.mp hi), Option.getD_none]
    exact Finset.disjoint_empty_left _

/-- First cutoff layer count `r` where `R ≤ nsgaCumulativeCard layers r` (Section 4.1.2). -/
@[expose, nolint defsWithUnderscore]
def nsgaCutoffCount (layers : List (Finset U)) (R : ℕ) : ℕ :=
  let S := (Finset.range (layers.length + 1)).filter fun r ↦ R ≤ nsgaCumulativeCard layers r
  if h : S.Nonempty then S.min' h else layers.length

/-- Definitional equality for `nsgaCutoffCount`. -/
theorem nsgaCutoffCount_def (layers : List (Finset U)) (R : ℕ) :
    nsgaCutoffCount layers R =
      let S := (Finset.range (layers.length + 1)).filter fun r ↦ R ≤ nsgaCumulativeCard layers r
      if h : S.Nonempty then S.min' h else layers.length := rfl

/-- Upper bound `nsgaCutoffCount layers R ≤ layers.length`. -/
theorem nsgaCutoffCount_le_length (layers : List (Finset U)) (R : ℕ) :
    nsgaCutoffCount layers R ≤ layers.length := by
  rw [nsgaCutoffCount_def]
  dsimp only
  split_ifs with h
  · have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
  · exact le_rfl

/-- At `r = nsgaCutoffCount layers R`, the cumulative cardinality reaches at least `R`. -/
theorem le_nsgaCumulativeCard_nsgaCutoffCount {layers : List (Finset U)} {R : ℕ}
    (hR : R ≤ nsgaCumulativeCard layers layers.length) :
    R ≤ nsgaCumulativeCard layers (nsgaCutoffCount layers R) := by
  rw [nsgaCutoffCount_def]
  dsimp only
  have hlen : layers.length ∈
      (Finset.range (layers.length + 1)).filter (fun r ↦ R ≤ nsgaCumulativeCard layers r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hR⟩
  have hne : ((Finset.range (layers.length + 1)).filter
      (fun r ↦ R ≤ nsgaCumulativeCard layers r)).Nonempty := ⟨layers.length, hlen⟩
  split_ifs
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- Minimality of `nsgaCutoffCount layers R`: for `0 < R ≤ total`, `1 ≤ r` and the preceding
cumulative cardinality is strictly below `R`. -/
theorem nsgaCumulativeCard_pred_lt_nsgaCutoffCount {layers : List (Finset U)} {R : ℕ}
    (hRpos : 0 < R) (hR : R ≤ nsgaCumulativeCard layers layers.length) :
    nsgaCumulativeCard layers (nsgaCutoffCount layers R - 1) < R ∧
      1 ≤ nsgaCutoffCount layers R := by
  rw [nsgaCutoffCount_def]
  dsimp only
  have hlen : layers.length ∈
      (Finset.range (layers.length + 1)).filter (fun r ↦ R ≤ nsgaCumulativeCard layers r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hR⟩
  have hne : ((Finset.range (layers.length + 1)).filter
      (fun r ↦ R ≤ nsgaCumulativeCard layers r)).Nonempty := ⟨layers.length, hlen⟩
  split_ifs
  set S := (Finset.range (layers.length + 1)).filter fun r ↦ R ≤ nsgaCumulativeCard layers r
  set r := S.min' hne
  have hr_mem : r ∈ S := Finset.min'_mem S hne
  have hr_le : r ≤ layers.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp
    (Finset.mem_filter.mp hr_mem).1)
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    have hR0 := (Finset.mem_filter.mp hr_mem).2
    rw [hr_eq, nsgaCumulativeCard_zero] at hR0
    omega
  refine ⟨?_, hr_pos⟩
  by_contra hnot
  push Not at hnot
  have hpred_mem : r - 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hnot⟩
  have hle_pred : r ≤ r - 1 := Finset.min'_le S (r - 1) hpred_mem
  omega

/-- Complete NSGA-III cutoff and elitism specification on `C = P_j ∪ Q_j` (Section 4.1.2):
for `0 < R ≤ C.card`, letting `r := nsgaCutoffCount (nonDominatedLayers C V) R`, any choice `sel`
of `R - |⋃_{s < r-1} X_s|` points from the boundary layer `X_{r-1}` gives a next parent set
`Pnext = nsgaLayerUnion layers (r - 1) ∪ sel` of exact size `R`, preserving the entire first
Pareto front `frontZero C V` whenever `(frontZero C V).card ≤ R`, and preferring lower-rank layers
over rejected individuals. -/
theorem nsga3_cutoff_selection_properties [DecidableEq U] (C : Finset U) (V : U → Fin 2 → ℝ)
    {R : ℕ} (hRpos : 0 < R) (hRC : R ≤ C.card) :
    let layers := Multiobjective.nonDominatedLayers C V
    let r := nsgaCutoffCount layers R
    1 ≤ r ∧ r ≤ layers.length ∧
      nsgaCumulativeCard layers (r - 1) < R ∧
      R ≤ nsgaCumulativeCard layers r ∧
      R - nsgaCumulativeCard layers (r - 1) ≤ (layers[r - 1]?.getD ∅).card ∧
      ∀ (sel : Finset U), sel ⊆ layers[r - 1]?.getD ∅ →
        sel.card = R - nsgaCumulativeCard layers (r - 1) →
        let Pnext := nsgaLayerUnion layers (r - 1) ∪ sel
        Pnext ⊆ C ∧ Pnext.card = R ∧
          ((Multiobjective.frontZero C V).card ≤ R → Multiobjective.frontZero C V ⊆ Pnext) ∧
          (∀ u ∈ Pnext, Multiobjective.nonDominatedRank C V u ≤ r - 1) ∧
          (∀ v ∈ C, v ∉ Pnext → r - 1 ≤ Multiobjective.nonDominatedRank C V v) := by
  intro layers r
  have hpart : nsgaLayerUnion layers layers.length = C := by
    ext u
    rw [nsgaLayerUnion_def, Finset.mem_biUnion,
      Multiobjective.mem_iff_exists_mem_nonDominatedLayers (P := C) (J := V)]
    constructor
    · rintro ⟨s, hs, hu⟩
      rw [Finset.mem_range] at hs
      refine ⟨layers[s], List.getElem_mem hs, ?_⟩
      simpa [List.getElem?_eq_getElem hs] using hu
    · rintro ⟨F, hF, huF⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hF
      refine ⟨s, Finset.mem_range.mpr hs, ?_⟩
      rw [List.getElem?_eq_getElem hs, Option.getD_some]
      exact huF
  have hpw := Multiobjective.nonDominatedLayers_pairwise_disjoint C V
  have htot : nsgaCumulativeCard layers layers.length = C.card := by
    rw [← nsgaLayerUnion_card_of_pairwise hpw, hpart]
  have hRlen : R ≤ nsgaCumulativeCard layers layers.length := htot ▸ hRC
  have hr_le : r ≤ layers.length := nsgaCutoffCount_le_length layers R
  obtain ⟨hpred_lt, hr_pos⟩ := nsgaCumulativeCard_pred_lt_nsgaCutoffCount hRpos hRlen
  have hr_ge : R ≤ nsgaCumulativeCard layers r := le_nsgaCumulativeCard_nsgaCutoffCount hRlen
  change nsgaCumulativeCard layers (r - 1) < R at hpred_lt
  change 1 ≤ r at hr_pos
  change R ≤ nsgaCumulativeCard layers r at hr_ge
  have hr_succ : nsgaCumulativeCard layers r =
      nsgaCumulativeCard layers (r - 1) + (layers[r - 1]?.getD ∅).card := by
    have hEq : r - 1 + 1 = r := Nat.sub_add_cancel hr_pos
    simpa [hEq] using nsgaCumulativeCard_succ layers (r - 1)
  have hrem_le : R - nsgaCumulativeCard layers (r - 1) ≤ (layers[r - 1]?.getD ∅).card := by
    omega
  refine ⟨hr_pos, hr_le, hpred_lt, hr_ge, hrem_le, fun sel hsel_sub hsel_card ↦ ?_⟩
  intro Pnext
  have hlayer_sub : ∀ (s : ℕ) (hs : s < layers.length), layers[s] ⊆ C := fun s hs u hu ↦
    (Multiobjective.mem_iff_exists_mem_nonDominatedLayers (P := C) (J := V)).mpr
      ⟨layers[s], List.getElem_mem hs, hu⟩
  have hunion_sub : nsgaLayerUnion layers (r - 1) ⊆ C := by
    intro u hu
    rw [nsgaLayerUnion_def, Finset.mem_biUnion] at hu
    obtain ⟨s, hs, hu'⟩ := hu
    rw [Finset.mem_range] at hs
    have hs_len : s < layers.length := by omega
    rw [List.getElem?_eq_getElem hs_len, Option.getD_some] at hu'
    exact hlayer_sub s hs_len hu'
  have hlast_sub : layers[r - 1]?.getD ∅ ⊆ C := by
    have hr1 : r - 1 < layers.length := by omega
    rw [List.getElem?_eq_getElem hr1, Option.getD_some]
    exact hlayer_sub (r - 1) hr1
  have hdisj : Disjoint (nsgaLayerUnion layers (r - 1)) sel := by
    refine Finset.disjoint_left.mpr fun u hu_union hu_sel ↦ ?_
    rw [nsgaLayerUnion_def, Finset.mem_biUnion] at hu_union
    obtain ⟨s, hs, hu_s⟩ := hu_union
    rw [Finset.mem_range] at hs
    have hs_len : s < layers.length := by omega
    have hr1_len : r - 1 < layers.length := by omega
    rw [List.getElem?_eq_getElem hs_len, Option.getD_some] at hu_s
    have hu_last : u ∈ layers[r - 1] := by
      have hmem := hsel_sub hu_sel
      rwa [List.getElem?_eq_getElem hr1_len, Option.getD_some] at hmem
    have hdisj_sr := (List.pairwise_iff_getElem.mp hpw) s (r - 1) hs_len hr1_len hs
    exact Finset.disjoint_left.mp hdisj_sr hu_s hu_last
  have hPsub : Pnext ⊆ C := Finset.union_subset hunion_sub (hsel_sub.trans hlast_sub)
  have hPcard : Pnext.card = R := by
    dsimp only [Pnext]
    rw [Finset.card_union_of_disjoint hdisj, nsgaLayerUnion_card_of_pairwise hpw, hsel_card]
    change nsgaCumulativeCard layers (r - 1) + (R - nsgaCumulativeCard layers (r - 1)) = R
    omega
  refine ⟨hPsub, hPcard, fun hfront ↦ ?_, fun u hu ↦ ?_, fun v hvC hvnot ↦ ?_⟩
  · by_cases hCne : C.Nonempty
    · have h0_len : 0 < layers.length := by omega
      have hhead : layers[0] = Multiobjective.frontZero C V := by
        have hq := Multiobjective.nonDominatedLayers_head? hCne V
        have hq' : (layers[0]? : Option (Finset U)) = some (Multiobjective.frontZero C V) := by
          simpa [layers, List.head?_eq_getElem?] using hq
        rw [List.getElem?_eq_getElem h0_len, Option.some.injEq] at hq'
        exact hq'
      rcases eq_or_lt_of_le hr_pos with hreq1 | hrgt1
      · have hreq : r = 1 := hreq1.symm
        have hcum1 : nsgaCumulativeCard layers 1 = (Multiobjective.frontZero C V).card := by
          simp [nsgaCumulativeCard_def, List.getElem?_eq_getElem h0_len, hhead]
        have hR_eq : R = (Multiobjective.frontZero C V).card := by
          have hge1 : R ≤ nsgaCumulativeCard layers 1 := by simpa [hreq] using hr_ge
          rw [hcum1] at hge1
          exact le_antisymm hge1 hfront
        have hsel_eq : sel = layers[0] := by
          have hsub0 : sel ⊆ layers[0] := by
            simpa [hreq, List.getElem?_eq_getElem h0_len] using hsel_sub
          refine Finset.eq_of_subset_of_card_le hsub0 ?_
          rw [hsel_card, hreq, Nat.sub_self, nsgaCumulativeCard_zero, Nat.sub_zero, hR_eq, hhead]
        rw [← hhead, ← hsel_eq]
        exact Finset.subset_union_right
      · refine Finset.Subset.trans ?_ Finset.subset_union_left
        intro u hu
        rw [nsgaLayerUnion_def, Finset.mem_biUnion]
        refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        rw [List.getElem?_eq_getElem h0_len, Option.getD_some, hhead]
        exact hu
    · rw [Finset.not_nonempty_iff_eq_empty.mp hCne, Multiobjective.frontZero_empty]
      exact Finset.empty_subset _
  · dsimp only [Pnext] at hu
    rw [Finset.mem_union] at hu
    rcases hu with hu | hu
    · rw [nsgaLayerUnion_def, Finset.mem_biUnion] at hu
      obtain ⟨s, hs, hu_s⟩ := hu
      rw [Finset.mem_range] at hs
      have hs_len : s < layers.length := by omega
      rw [List.getElem?_eq_getElem hs_len, Option.getD_some] at hu_s
      rw [Multiobjective.nonDominatedRank_eq_of_mem_getElem hs_len hu_s]
      omega
    · have hr1_len : r - 1 < layers.length := by omega
      have hu_last : u ∈ layers[r - 1] := by
        have hmem := hsel_sub hu
        rwa [List.getElem?_eq_getElem hr1_len, Option.getD_some] at hmem
      rw [Multiobjective.nonDominatedRank_eq_of_mem_getElem hr1_len hu_last]
  · by_contra hlt
    push Not at hlt
    have hv_rank := Multiobjective.getElem_nonDominatedLayers_nonDominatedRank (P := C) (J := V) hvC
    apply hvnot
    refine Finset.mem_union_left sel ?_
    rw [nsgaLayerUnion_def, Finset.mem_biUnion]
    refine ⟨Multiobjective.nonDominatedRank C V v, Finset.mem_range.mpr hlt, ?_⟩
    have hv_len : Multiobjective.nonDominatedRank C V v < layers.length :=
      Multiobjective.nonDominatedRank_lt_length hvC
    rw [List.getElem?_eq_getElem hv_len, Option.getD_some]
    exact hv_rank

end ParetoAndNsga

/-! ### Reference point, reference line projection, and Algorithm 2 (Section 4.3, Fig. 4) -/

section ReferenceLineAndAlg2

/-- Ideal reference point `ψ = (min_{φ ∈ P} V₁(φ), min_{φ ∈ P} V₂(φ))` (Algorithm 2, line 3). -/
@[expose, nolint defsWithUnderscore]
def refPoint {U : Type*} (P : Finset U) (hP : P.Nonempty) (V : U → Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![P.inf' hP fun φ ↦ V φ 0, P.inf' hP fun φ ↦ V φ 1]

/-- Definitional equality for `refPoint`. -/
theorem refPoint_def {U : Type*} (P : Finset U) (hP : P.Nonempty) (V : U → Fin 2 → ℝ) :
    refPoint P hP V = ![P.inf' hP fun φ ↦ V φ 0, P.inf' hP fun φ ↦ V φ 1] := rfl

/-- First coordinate `ψ₀` of `refPoint P hP V`. -/
@[simp]
theorem refPoint_zero {U : Type*} (P : Finset U) (hP : P.Nonempty) (V : U → Fin 2 → ℝ) :
    refPoint P hP V 0 = P.inf' hP fun φ ↦ V φ 0 := rfl

/-- Second coordinate `ψ₁` of `refPoint P hP V`. -/
@[simp]
theorem refPoint_one {U : Type*} (P : Finset U) (hP : P.Nonempty) (V : U → Fin 2 → ℝ) :
    refPoint P hP V 1 = P.inf' hP fun φ ↦ V φ 1 := rfl

/-- `refPoint P hP V` is coordinatewise `≤ V φ` for every `φ ∈ P`. -/
theorem refPoint_le {U : Type*} {P : Finset U} (hP : P.Nonempty) (V : U → Fin 2 → ℝ)
    {φ : U} (hφ : φ ∈ P) : refPoint P hP V ≤ V φ := by
  intro i
  fin_cases i
  · exact Finset.inf'_le (fun ψ ↦ V ψ 0) hφ
  · exact Finset.inf'_le (fun ψ ↦ V ψ 1) hφ

/-- Compatibility of `refPoint` with `Multiobjective.minMaxMin`. -/
theorem refPoint_eq_minMaxMin {U : Type*} (P : Finset U) (hP : P.Nonempty) (V : U → Fin 2 → ℝ)
    (i : Fin 2) :
    refPoint P hP V i = Multiobjective.minMaxMin (Multiobjective.objImageFinset P V)
      (Multiobjective.objImageFinset_nonempty_iff.mpr hP) i := by
  have him : (Multiobjective.objImageFinset P V).Nonempty :=
    Multiobjective.objImageFinset_nonempty_iff.mpr hP
  refine le_antisymm ?_ ?_
  · rw [Multiobjective.minMaxMin_def]
    refine Finset.le_inf' him _ fun y hy ↦ ?_
    obtain ⟨φ, hφ, rfl⟩ := Multiobjective.mem_objImageFinset_iff.mp hy
    exact refPoint_le hP V hφ i
  · fin_cases i
    · rw [Fin.zero_eta, refPoint_zero]
      refine Finset.le_inf' hP _ fun φ hφ ↦ ?_
      exact Multiobjective.minMaxMin_le him (Multiobjective.mem_objImageFinset_iff.mpr ⟨φ, hφ, rfl⟩)
        0
    · rw [Fin.mk_one, refPoint_one]
      refine Finset.le_inf' hP _ fun φ hφ ↦ ?_
      exact Multiobjective.minMaxMin_le him (Multiobjective.mem_objImageFinset_iff.mpr ⟨φ, hφ, rfl⟩)
        1

/-- Canonical embedding of `Fin 2 → ℝ` into `EuclideanSpace ℝ (Fin 2)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def toEuclidean2 (y : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm y

/-- Definitional equality for `toEuclidean2`. -/
theorem toEuclidean2_def (y : Fin 2 → ℝ) :
    toEuclidean2 y = (EuclideanSpace.equiv (Fin 2) ℝ).symm y := rfl

/-- Coordinate evaluation of `toEuclidean2 y`. -/
@[simp]
theorem toEuclidean2_apply (y : Fin 2 → ℝ) (i : Fin 2) : toEuclidean2 y i = y i := rfl

/-- Injectivity of `toEuclidean2`. -/
theorem toEuclidean2_injective : Function.Injective toEuclidean2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.injective

/-- Subtraction compatibility of `toEuclidean2`. -/
theorem toEuclidean2_sub (y z : Fin 2 → ℝ) :
    toEuclidean2 y - toEuclidean2 z = toEuclidean2 (y - z) :=
  (map_sub (EuclideanSpace.equiv (Fin 2) ℝ).symm y z).symm

/-- Euclidean `L²` objective-space distance `‖y - z‖₂` on `Fin 2 → ℝ` via
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def objDist (y z : Fin 2 → ℝ) : ℝ :=
  dist (toEuclidean2 y) (toEuclidean2 z)

/-- Definitional equality for `objDist`. -/
theorem objDist_def (y z : Fin 2 → ℝ) :
    objDist y z = dist (toEuclidean2 y) (toEuclidean2 z) := rfl

/-- Nonnegativity of `objDist`. -/
theorem objDist_nonneg (y z : Fin 2 → ℝ) : 0 ≤ objDist y z := dist_nonneg

/-- Symmetry of `objDist`. -/
theorem objDist_comm (y z : Fin 2 → ℝ) : objDist y z = objDist z y := dist_comm _ _

/-- Zero self-distance for `objDist`. -/
@[simp]
theorem objDist_self (y : Fin 2 → ℝ) : objDist y y = 0 := dist_self _

/-- Closed-form Euclidean distance `√((y₀ - z₀)² + (y₁ - z₁)²)`. -/
theorem objDist_eq_sqrt (y z : Fin 2 → ℝ) :
    objDist y z = Real.sqrt ((y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2) := by
  rw [objDist_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [toEuclidean2_apply, Real.dist_eq, sq_abs]

/-- Squared Euclidean objective-space distance formula. -/
theorem objDist_sq_eq (y z : Fin 2 → ℝ) :
    objDist y z ^ 2 = (y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2 := by
  rw [objDist_eq_sqrt, Real.sq_sqrt (by positivity)]

/-- Equivalence between `objDist y z ≤ γ` and the squared distance inequality for `0 ≤ γ`. -/
theorem objDist_le_iff_sq {y z : Fin 2 → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    objDist y z ≤ γ ↔ (y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2 ≤ γ ^ 2 := by
  rw [objDist_eq_sqrt, Real.sqrt_le_left hγ]

/-- Reference line `Ψ(ψ, v)` in `EuclideanSpace ℝ (Fin 2)` spanned by the reference point `ψ`
and anchor point `v` (`Fig. 4`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def refLine (ψ v : Fin 2 → ℝ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  affineSpan ℝ ({toEuclidean2 ψ, toEuclidean2 v} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional equality for `refLine`. -/
theorem refLine_def (ψ v : Fin 2 → ℝ) :
    refLine ψ v =
      affineSpan ℝ ({toEuclidean2 ψ, toEuclidean2 v} : Set (EuclideanSpace ℝ (Fin 2))) := rfl

/-- Nonempty instance for the reference line `refLine ψ v` (containing `toEuclidean2 ψ`). -/
noncomputable scoped instance instNonemptyRefLine (ψ v : Fin 2 → ℝ) : Nonempty (refLine ψ v) :=
  ⟨⟨toEuclidean2 ψ, mem_affineSpan ℝ (by simp)⟩⟩

/-- Perpendicular distance from an objective point `y` to the reference line `Ψ(ψ, v)`
(handling the degenerate case `v = ψ` via `objDist ψ y`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def distToRefLine (ψ v y : Fin 2 → ℝ) : ℝ :=
  if v = ψ then objDist ψ y
  else |(v 0 - ψ 0) * (y 1 - ψ 1) - (v 1 - ψ 1) * (y 0 - ψ 0)| / objDist ψ v

/-- Definitional equality for `distToRefLine`. -/
theorem distToRefLine_def (ψ v y : Fin 2 → ℝ) :
    distToRefLine ψ v y =
      if v = ψ then objDist ψ y
      else |(v 0 - ψ 0) * (y 1 - ψ 1) - (v 1 - ψ 1) * (y 0 - ψ 0)| / objDist ψ v := rfl

/-- Nonnegativity of `distToRefLine`. -/
theorem distToRefLine_nonneg (ψ v y : Fin 2 → ℝ) : 0 ≤ distToRefLine ψ v y := by
  rw [distToRefLine_def]
  split_ifs
  · exact objDist_nonneg _ _
  · exact div_nonneg (abs_nonneg _) (objDist_nonneg _ _)

/-- Zero distance at the reference anchor `ψ`. -/
@[simp]
theorem distToRefLine_self_left (ψ v : Fin 2 → ℝ) : distToRefLine ψ v ψ = 0 := by
  rw [distToRefLine_def]
  split_ifs <;> simp

/-- Zero distance at the anchor objective `v`. -/
@[simp]
theorem distToRefLine_self_right (ψ v : Fin 2 → ℝ) : distToRefLine ψ v v = 0 := by
  rw [distToRefLine_def]
  split_ifs with h
  · simp [h]
  · simp [sub_self, mul_comm]

/-- Affine projection of objective point `y` onto the reference line `Ψ(ψ, v)` via
`Submodule.starProjection` onto `(refLine ψ v).direction`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def refLineProj (ψ v y : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toEuclidean2 ψ +
    (refLine ψ v).direction.starProjection (toEuclidean2 y - toEuclidean2 ψ)

/-- Definitional equality for `refLineProj`. -/
theorem refLineProj_def (ψ v y : Fin 2 → ℝ) :
    refLineProj ψ v y = toEuclidean2 ψ +
      (refLine ψ v).direction.starProjection (toEuclidean2 y - toEuclidean2 ψ) := rfl

/-- `refLineProj ψ v y` lies on the reference line `refLine ψ v`. -/
theorem refLineProj_mem (ψ v y : Fin 2 → ℝ) : refLineProj ψ v y ∈ refLine ψ v := by
  have hp : toEuclidean2 ψ ∈ refLine ψ v := mem_affineSpan ℝ (by simp)
  rw [refLineProj_def, add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.starProjection_apply_mem (refLine ψ v).direction _) hp

/-- Residual `toEuclidean2 y - refLineProj ψ v y` is orthogonal to `(refLine ψ v).direction`. -/
theorem sub_refLineProj_mem_orthogonal (ψ v y : Fin 2 → ℝ) :
    toEuclidean2 y - refLineProj ψ v y ∈ (refLine ψ v).directionᗮ := by
  have hsub : toEuclidean2 y - refLineProj ψ v y =
      (toEuclidean2 y - toEuclidean2 ψ) -
        (refLine ψ v).direction.starProjection (toEuclidean2 y - toEuclidean2 ψ) := by
    rw [refLineProj_def]
    abel
  rw [hsub]
  exact Submodule.sub_starProjection_mem_orthogonal _

/-- Geometric equivalence: `distToRefLine ψ v y` equals the exact Euclidean distance from `y` to
its affine projection `refLineProj ψ v y` onto `refLine ψ v`. -/
theorem distToRefLine_eq_dist_refLineProj (ψ v y : Fin 2 → ℝ) :
    distToRefLine ψ v y = dist (toEuclidean2 y) (refLineProj ψ v y) := by
  rcases eq_or_ne ψ v with rfl | h
  · have hmem : refLineProj ψ ψ y ∈ refLine ψ ψ := refLineProj_mem ψ ψ y
    rw [refLine_def, Set.pair_eq_singleton] at hmem
    have hproj : refLineProj ψ ψ y = toEuclidean2 ψ :=
      (AffineSubspace.mem_affineSpan_singleton _ _).mp hmem
    rw [distToRefLine_def, ite_eq_left rfl, hproj, dist_comm, objDist_def]
  · have hline_nonneg : 0 < objDist ψ v := by
      rw [objDist_def, dist_pos]
      exact fun heq ↦ h (toEuclidean2_injective heq)
    let p : EuclideanSpace ℝ (Fin 2) := toEuclidean2 ψ
    let q : EuclideanSpace ℝ (Fin 2) := toEuclidean2 v
    let z : EuclideanSpace ℝ (Fin 2) := toEuclidean2 y
    let d : EuclideanSpace ℝ (Fin 2) := q - p
    let u : EuclideanSpace ℝ (Fin 2) := z - p
    have hd_norm : ‖d‖ = objDist ψ v := by
      rw [objDist_def, dist_comm, dist_eq_norm]
    have hd_pos : 0 < ‖d‖ := hd_norm.symm ▸ hline_nonneg
    have hd_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hd_pos
    let t : ℝ := ⟪u, d⟫ / ‖d‖ ^ 2
    let w : EuclideanSpace ℝ (Fin 2) := t • d
    have hp_mem : p ∈ refLine ψ v := mem_affineSpan ℝ (by simp [p])
    have hq_mem : q ∈ refLine ψ v := mem_affineSpan ℝ (by simp [q])
    have hd_dir : d ∈ (refLine ψ v).direction := by
      simpa [d, vsub_eq_sub] using AffineSubspace.vsub_mem_direction hq_mem hp_mem
    have hw_dir : w ∈ (refLine ψ v).direction :=
      (refLine ψ v).direction.smul_mem t hd_dir
    have horth : u - w ∈ (refLine ψ v).directionᗮ := by
      rw [Submodule.mem_orthogonal]
      intro dirvec hdir
      have hdir' : dirvec ∈ vectorSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) := by
        simpa [refLine_def, direction_affineSpan] using hdir
      rw [vectorSpan_pair ℝ p q, Submodule.mem_span_singleton] at hdir'
      obtain ⟨r, hr⟩ := hdir'
      have hdr_d : dirvec = (-r) • d := by
        rw [← hr, vsub_eq_sub, neg_smul]
        dsimp [d]
        rw [← smul_neg, neg_sub]
      rw [hdr_d, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, show t * ‖d‖ ^ 2 = ⟪u, d⟫ by
          dsimp only [t]; exact div_mul_cancel₀ _ hd_sq_pos.ne',
        real_inner_comm d u, sub_self, mul_zero]
    have hstar : (refLine ψ v).direction.starProjection u = w :=
      Submodule.eq_starProjection_of_mem_orthogonal hw_dir horth
    have hproj : refLineProj ψ v y = p + t • d := by
      rw [refLineProj_def]
      exact congrArg (p + ·) hstar
    rw [hproj, dist_eq_norm, show z - (p + t • d) = u - t • d by
      simp only [u]; abel]
    have hnorm_sq : ‖u - t • d‖ ^ 2 =
        (‖u‖ ^ 2 * ‖d‖ ^ 2 - ⟪u, d⟫ ^ 2) / ‖d‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp only [t]
      field_simp [hd_sq_pos.ne']
      ring
    have hlag : ‖u‖ ^ 2 * ‖d‖ ^ 2 - ⟪u, d⟫ ^ 2 =
        ((v 0 - ψ 0) * (y 1 - ψ 1) - (v 1 - ψ 1) * (y 0 - ψ 0)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [u, d, p, q, z, PiLp.sub_apply, toEuclidean2_apply,
        RCLike.inner_apply, conj_trivial]
      ring
    have hnorm_eq : ‖u - t • d‖ =
        Real.sqrt ((((v 0 - ψ 0) * (y 1 - ψ 1) - (v 1 - ψ 1) * (y 0 - ψ 0)) ^ 2) /
          ‖d‖ ^ 2) := by
      have h1 : ‖u - t • d‖ = Real.sqrt (‖u - t • d‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      rw [h1, hnorm_sq, hlag]
    rw [hnorm_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs,
      Real.sqrt_sq (norm_nonneg _), hd_norm, distToRefLine_def, ite_eq_right h.symm]

/-- Bridge between `distToRefLine ψ v y` and `Metric.infDist (toEuclidean2 y) (refLine ψ v)`. -/
theorem distToRefLine_eq_infDist (ψ v y : Fin 2 → ℝ) :
    distToRefLine ψ v y =
      Metric.infDist (toEuclidean2 y) (refLine ψ v : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [distToRefLine_eq_dist_refLineProj]
  let z := toEuclidean2 y
  let proj := refLineProj ψ v y
  have hproj_mem : proj ∈ (refLine ψ v : Set (EuclideanSpace ℝ (Fin 2))) := refLineProj_mem ψ v y
  have horth : z - proj ∈ (refLine ψ v).directionᗮ := sub_refLineProj_mem_orthogonal ψ v y
  have hne_sub : Nonempty (refLine ψ v : Set (EuclideanSpace ℝ (Fin 2))) :=
    inferInstanceAs (Nonempty (refLine ψ v))
  refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem hproj_mem)
  rw [Metric.infDist_eq_iInf]
  refine le_ciInf fun x ↦ le_of_sq_le_sq ?_ dist_nonneg
  have hdir : proj - (x : EuclideanSpace ℝ (Fin 2)) ∈ (refLine ψ v).direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hproj_mem x.property
  have hinner : ⟪z - proj, proj - (x : EuclideanSpace ℝ (Fin 2))⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hdir horth
  have hsq : dist z (x : EuclideanSpace ℝ (Fin 2)) ^ 2 =
      dist z proj ^ 2 + dist proj (x : EuclideanSpace ℝ (Fin 2)) ^ 2 := by
    simp only [dist_eq_norm]
    rw [show z - (x : EuclideanSpace ℝ (Fin 2)) =
      (z - proj) + (proj - (x : EuclideanSpace ℝ (Fin 2))) by abel]
    rw [norm_add_sq_real, hinner]
    ring
  nlinarith [sq_nonneg (dist proj (x : EuclideanSpace ℝ (Fin 2)))]

/-- Candidate dominated solutions for anchor `φ ∈ P_{j+1}` in Algorithm 2 (lines 6–10):
`φ' ∈ cand` with `φ ≺ φ'` and Euclidean objective distance `‖V(φ) - V(φ')‖₂ ≤ γ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dominancePairCandidates {U : Type*} (V : U → Fin 2 → ℝ)
    (cand : Finset U) (γ : ℝ) (φ : U) : Finset U := by
  classical exact cand.filter fun φ' ↦ paretoDominates V φ φ' ∧ objDist (V φ) (V φ') ≤ γ

/-- Definitional equality for `dominancePairCandidates`. -/
theorem dominancePairCandidates_def {U : Type*} (V : U → Fin 2 → ℝ) (cand : Finset U)
    (γ : ℝ) (φ : U) :
    dominancePairCandidates V cand γ φ = (by
      classical exact cand.filter fun φ' ↦ paretoDominates V φ φ' ∧ objDist (V φ) (V φ') ≤ γ) :=
  rfl

/-- Membership characterization for `dominancePairCandidates`. -/
@[simp]
theorem mem_dominancePairCandidates_iff {U : Type*} {V : U → Fin 2 → ℝ} {cand : Finset U}
    {γ : ℝ} {φ φ' : U} :
    φ' ∈ dominancePairCandidates V cand γ φ ↔
      φ' ∈ cand ∧ paretoDominates V φ φ' ∧ objDist (V φ) (V φ') ≤ γ := by
  classical simp [dominancePairCandidates_def]

/-- Retained dominated targets for `φ` in Algorithm 2 (lines 11–14): at most `κ` candidates from
`dominancePairCandidates V cand γ φ` with smallest distance to the reference line `Ψ(ψ, V(φ))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def selectDomTargets {U : Type*} [LinearOrder U] (V : U → Fin 2 → ℝ)
    (ψ : Fin 2 → ℝ) (cand : Finset U) (γ : ℝ) (κ : ℕ) (φ : U) : Finset U :=
  let Zφ := dominancePairCandidates V cand γ φ
  ((Multiobjective.coordSorted Zφ fun φ' ↦ distToRefLine ψ (V φ) (V φ')).take κ).toFinset

/-- Dominance pairs retained for anchor `φ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def selectDomPairsFor {U : Type*} [LinearOrder U] (V : U → Fin 2 → ℝ)
    (ψ : Fin 2 → ℝ) (cand : Finset U) (γ : ℝ) (κ : ℕ) (φ : U) : Finset (U × U) :=
  (selectDomTargets V ψ cand γ κ φ).image (φ, ·)

/-- Complete dominance-pair training dataset `Z` returned by Algorithm 2. -/
@[expose, nolint defsWithUnderscore]
noncomputable def searchDominancePairs {U : Type*} [LinearOrder U] (P : Finset U)
    (hP : P.Nonempty) (cand : Finset U) (V : U → Fin 2 → ℝ) (γ : ℝ) (κ : ℕ) :
    Finset (U × U) :=
  let ψ := refPoint P hP V
  P.biUnion fun φ ↦ selectDomPairsFor V ψ cand γ κ φ

/-- Next-generation comparison set `Y_{j+1}` returned by Algorithm 2 (line 15). -/
@[expose, nolint defsWithUnderscore]
noncomputable def searchDomNextPool {U : Type*} [LinearOrder U] (P : Finset U) (hP : P.Nonempty)
    (cand : Finset U) (V : U → Fin 2 → ℝ) (γ : ℝ) (κ : ℕ) : Finset U :=
  let ψ := refPoint P hP V
  P.biUnion fun φ ↦ selectDomTargets V ψ cand γ κ φ

/-- Definitional equality for `selectDomTargets`. -/
theorem selectDomTargets_def {U : Type*} [LinearOrder U] (V : U → Fin 2 → ℝ)
    (ψ : Fin 2 → ℝ) (cand : Finset U) (γ : ℝ) (κ : ℕ) (φ : U) :
    selectDomTargets V ψ cand γ κ φ =
      ((Multiobjective.coordSorted (dominancePairCandidates V cand γ φ)
        fun φ' ↦ distToRefLine ψ (V φ) (V φ')).take κ).toFinset := rfl

/-- Definitional equality for `selectDomPairsFor`. -/
theorem selectDomPairsFor_def {U : Type*} [LinearOrder U] (V : U → Fin 2 → ℝ)
    (ψ : Fin 2 → ℝ) (cand : Finset U) (γ : ℝ) (κ : ℕ) (φ : U) :
    selectDomPairsFor V ψ cand γ κ φ =
      (selectDomTargets V ψ cand γ κ φ).image (φ, ·) := rfl

/-- Definitional equality for `searchDominancePairs`. -/
theorem searchDominancePairs_def {U : Type*} [LinearOrder U] (P : Finset U)
    (hP : P.Nonempty) (cand : Finset U) (V : U → Fin 2 → ℝ) (γ : ℝ) (κ : ℕ) :
    searchDominancePairs P hP cand V γ κ =
      P.biUnion fun φ ↦ selectDomPairsFor V (refPoint P hP V) cand γ κ φ := rfl

/-- Definitional equality for `searchDomNextPool`. -/
theorem searchDomNextPool_def {U : Type*} [LinearOrder U] (P : Finset U) (hP : P.Nonempty)
    (cand : Finset U) (V : U → Fin 2 → ℝ) (γ : ℝ) (κ : ℕ) :
    searchDomNextPool P hP cand V γ κ =
      P.biUnion fun φ ↦ selectDomTargets V (refPoint P hP V) cand γ κ φ := rfl

/-- Subset inclusion of retained targets inside `dominancePairCandidates`. -/
theorem selectDomTargets_subset {U : Type*} [LinearOrder U] (V : U → Fin 2 → ℝ)
    (ψ : Fin 2 → ℝ) (cand : Finset U) (γ : ℝ) (κ : ℕ) (φ : U) :
    selectDomTargets V ψ cand γ κ φ ⊆ dominancePairCandidates V cand γ φ := by
  intro φ' hφ'
  rw [selectDomTargets, List.mem_toFinset] at hφ'
  exact (Multiobjective.mem_coordSorted).mp (List.mem_of_mem_take hφ')

/-- Exact cardinality `min κ (dominancePairCandidates V cand γ φ).card` of `selectDomTargets`. -/
theorem card_selectDomTargets {U : Type*} [LinearOrder U] (V : U → Fin 2 → ℝ)
    (ψ : Fin 2 → ℝ) (cand : Finset U) (γ : ℝ) (κ : ℕ) (φ : U) :
    (selectDomTargets V ψ cand γ κ φ).card =
      min κ (dominancePairCandidates V cand γ φ).card := by
  rw [selectDomTargets, List.toFinset_card_of_nodup (Multiobjective.nodup_coordSorted _ _).take,
    List.length_take, Multiobjective.length_coordSorted]

/-- When at most `κ` dominated candidates lie in the `γ`-ball, all of them are retained. -/
theorem selectDomTargets_eq_candidates_of_le {U : Type*} [LinearOrder U] (V : U → Fin 2 → ℝ)
    (ψ : Fin 2 → ℝ) (cand : Finset U) (γ : ℝ) {κ : ℕ} (φ : U)
    (hle : (dominancePairCandidates V cand γ φ).card ≤ κ) :
    selectDomTargets V ψ cand γ κ φ = dominancePairCandidates V cand γ φ := by
  refine Finset.eq_of_subset_of_card_le (selectDomTargets_subset V ψ cand γ κ φ) ?_
  rw [card_selectDomTargets, min_eq_right hle]

/-- Algorithm 2 reference-line optimality: any retained dominated target `φ'` lies at least as
close to the reference line `Ψ(ψ, V(φ))` as any dropped candidate `φ''`. -/
theorem selectDomTargets_dist_le_of_notMem {U : Type*} [LinearOrder U] (V : U → Fin 2 → ℝ)
    (ψ : Fin 2 → ℝ) (cand : Finset U) (γ : ℝ) (κ : ℕ) (φ φ' φ'' : U)
    (hkept : φ' ∈ selectDomTargets V ψ cand γ κ φ)
    (hcand : φ'' ∈ dominancePairCandidates V cand γ φ)
    (hdrop : φ'' ∉ selectDomTargets V ψ cand γ κ φ) :
    distToRefLine ψ (V φ) (V φ') ≤ distToRefLine ψ (V φ) (V φ'') := by
  set L := Multiobjective.coordSorted (dominancePairCandidates V cand γ φ)
    fun x ↦ distToRefLine ψ (V φ) (V x)
  rw [selectDomTargets, List.mem_toFinset] at hkept hdrop
  have hkeptL : φ' ∈ L := List.mem_of_mem_take hkept
  have hcandL : φ'' ∈ L := (Multiobjective.mem_coordSorted).mpr hcand
  have hi := (List.mem_take_iff_idxOf_lt hkeptL).mp hkept
  have hj_ge : κ ≤ L.idxOf φ'' := by
    by_contra hj
    push Not at hj
    exact hdrop ((List.mem_take_iff_idxOf_lt hcandL).mpr hj)
  have hi_len := List.idxOf_lt_length_of_mem hkeptL
  have hj_len := List.idxOf_lt_length_of_mem hcandL
  have hij : L.idxOf φ' < L.idxOf φ'' := by omega
  have hpw := (List.pairwise_iff_getElem.mp (Multiobjective.pairwise_coordSorted _ _))
    (L.idxOf φ') (L.idxOf φ'') hi_len hj_len hij
  rw [List.getElem_idxOf hi_len, List.getElem_idxOf hj_len] at hpw
  rcases hpw with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Every pair `(φ, φ')` produced by Algorithm 2 belongs to `P × cand`, satisfies `φ ≺ φ'`, and
respects the Euclidean radius threshold `‖V(φ) - V(φ')‖₂ ≤ γ`. -/
theorem mem_searchDominancePairs_imp {U : Type*} [LinearOrder U] {P : Finset U}
    (hP : P.Nonempty) {cand : Finset U} {V : U → Fin 2 → ℝ} {γ : ℝ} {κ : ℕ} {φ φ' : U}
    (hmem : (φ, φ') ∈ searchDominancePairs P hP cand V γ κ) :
    φ ∈ P ∧ φ' ∈ cand ∧ paretoDominates V φ φ' ∧ objDist (V φ) (V φ') ≤ γ := by
  rw [searchDominancePairs, Finset.mem_biUnion] at hmem
  obtain ⟨α, hα, hpair⟩ := hmem
  rw [selectDomPairsFor, Finset.mem_image] at hpair
  obtain ⟨β, hβ, hEq⟩ := hpair
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  have hcand := (mem_dominancePairCandidates_iff).mp (selectDomTargets_subset _ _ _ _ _ _ hβ)
  exact ⟨hα, hcand.1, hcand.2.1, hcand.2.2⟩

/-- Total number of dominance pairs returned by Algorithm 2 is at most `P.card * κ`. -/
theorem card_searchDominancePairs_le {U : Type*} [LinearOrder U] (P : Finset U)
    (hP : P.Nonempty) (cand : Finset U) (V : U → Fin 2 → ℝ) (γ : ℝ) (κ : ℕ) :
    (searchDominancePairs P hP cand V γ κ).card ≤ P.card * κ := by
  rw [searchDominancePairs]
  calc (P.biUnion fun φ ↦ selectDomPairsFor V (refPoint P hP V) cand γ κ φ).card
      ≤ ∑ φ ∈ P, (selectDomPairsFor V (refPoint P hP V) cand γ κ φ).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _φ ∈ P, κ := Finset.sum_le_sum fun φ _ ↦ by
        rw [selectDomPairsFor]
        exact (Finset.card_image_le).trans
          ((card_selectDomTargets _ _ _ _ _ _).trans_le (min_le_left _ _))
    _ = P.card * κ := by simp [Finset.sum_const, smul_eq_mul]

/-- `Y_{j+1}` equals the projection of the dominance-pair dataset `Z` onto dominated solutions. -/
theorem searchDomNextPool_eq_image_snd {U : Type*} [LinearOrder U] (P : Finset U)
    (hP : P.Nonempty) (cand : Finset U) (V : U → Fin 2 → ℝ) (γ : ℝ) (κ : ℕ) :
    searchDomNextPool P hP cand V γ κ =
      (searchDominancePairs P hP cand V γ κ).image Prod.snd := by
  ext φ'
  simp only [searchDomNextPool, searchDominancePairs, selectDomPairsFor, Finset.mem_biUnion,
    Finset.mem_image]
  constructor
  · rintro ⟨φ, hφ, hmem⟩
    exact ⟨(φ, φ'), ⟨φ, hφ, φ', hmem, rfl⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨φ, hφ, φ', hmem, hEq⟩, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨φ, hφ, hmem⟩

end ReferenceLineAndAlg2

/-! ### GAN minimax objective, empirical covariance, and training losses (Section 4) -/

section GanAndCovariance

/-- Standard GAN minimax objective (eq. `(30)`):
`𝔼_{x ~ P_data}[log D(x)] + 𝔼_{z ~ P_z}[log (1 - D(G(z)))]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ganValue {Ω₁ Ω₂ X Z : Type*} [MeasureSpace Ω₁] [MeasureSpace Ω₂]
    (Pdata : Measure Ω₁) (Pz : Measure Ω₂) (D : X → ℝ) (G : Z → X)
    (xData : Ω₁ → X) (zNoise : Ω₂ → Z) : ℝ :=
  (∫ ω, Real.log (D (xData ω)) ∂Pdata) + (∫ ζ, Real.log (1 - D (G (zNoise ζ))) ∂Pz)

/-- Definitional equality for `ganValue`. -/
theorem ganValue_def {Ω₁ Ω₂ X Z : Type*} [MeasureSpace Ω₁] [MeasureSpace Ω₂]
    (Pdata : Measure Ω₁) (Pz : Measure Ω₂) (D : X → ℝ) (G : Z → X)
    (xData : Ω₁ → X) (zNoise : Ω₂ → Z) :
    ganValue Pdata Pz D G xData zNoise =
      (∫ ω, Real.log (D (xData ω)) ∂Pdata) + (∫ ζ, Real.log (1 - D (G (zNoise ζ))) ∂Pz) := rfl

/-- Whenever the discriminator `D` maps into `(0, 1]` on real data and `[0, 1)` on generated
samples, the GAN value function is nonpositive. -/
theorem ganValue_nonpos {Ω₁ Ω₂ X Z : Type*} [MeasureSpace Ω₁] [MeasureSpace Ω₂]
    (Pdata : Measure Ω₁) (Pz : Measure Ω₂) (D : X → ℝ) (G : Z → X)
    (xData : Ω₁ → X) (zNoise : Ω₂ → Z)
    (hDreal : ∀ ω, D (xData ω) ∈ Set.Ioc (0 : ℝ) 1)
    (hDgen : ∀ ζ, D (G (zNoise ζ)) ∈ Set.Ico (0 : ℝ) 1) :
    ganValue Pdata Pz D G xData zNoise ≤ 0 := by
  have h1 : ∫ ω, Real.log (D (xData ω)) ∂Pdata ≤ 0 :=
    integral_nonpos fun ω ↦ Real.log_nonpos (hDreal ω).1.le (hDreal ω).2
  have h2 : ∫ ζ, Real.log (1 - D (G (zNoise ζ))) ∂Pz ≤ 0 :=
    integral_nonpos fun ζ ↦ Real.log_nonpos (sub_pos.mpr (hDgen ζ).2).le
      (sub_le_self 1 (hDgen ζ).1)
  rw [ganValue_def]
  exact add_nonpos h1 h2

/-- Binary cross-entropy loss of the pairwise dominance discriminator (eq. `(31)`):
`F_D = -(1 / |Z|) * ∑ (φ, φ') ∈ Z, (log D(φ ‖ φ') + log (1 - D(φ' ‖ φ)))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discriminatorLoss {U : Type*} (D : U → U → ℝ) (Z : Finset (U × U)) : ℝ :=
  -(Z.card : ℝ)⁻¹ * ∑ p ∈ Z, (Real.log (D p.1 p.2) + Real.log (1 - D p.2 p.1))

/-- Definitional equality for `discriminatorLoss`. -/
theorem discriminatorLoss_def {U : Type*} (D : U → U → ℝ) (Z : Finset (U × U)) :
    discriminatorLoss D Z =
      -(Z.card : ℝ)⁻¹ * ∑ p ∈ Z, (Real.log (D p.1 p.2) + Real.log (1 - D p.2 p.1)) := rfl

private theorem neg_log_nonneg_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ -Real.log x :=
  neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)

private theorem log_eq_zero_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    Real.log x = 0 ↔ x = 1 := by
  constructor
  · intro h
    rcases Real.log_eq_zero.mp h with rfl | rfl | rfl
    · exact absurd hx.1 (lt_irrefl _)
    · rfl
    · exact absurd hx.1 (by norm_num)
  · rintro rfl; simp

/-- Nonnegativity of `discriminatorLoss` when discriminator probabilities lie in `(0, 1]` on
correctly ordered pairs and `[0, 1)` on reversed pairs. -/
theorem discriminatorLoss_nonneg {U : Type*} (D : U → U → ℝ) (Z : Finset (U × U))
    (hD : ∀ p ∈ Z, D p.1 p.2 ∈ Set.Ioc (0 : ℝ) 1 ∧ D p.2 p.1 ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ discriminatorLoss D Z := by
  rw [discriminatorLoss_def, neg_mul, neg_nonneg]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  refine Finset.sum_nonpos fun p hp ↦ ?_
  have hp1 := (hD p hp).1
  have hp2 := (hD p hp).2
  exact add_nonpos (Real.log_nonpos hp1.1.le hp1.2)
    (Real.log_nonpos (sub_pos.mpr hp2.2).le (sub_le_self 1 hp2.1))

/-- `discriminatorLoss` attains `0` on a nonempty pair set `Z` iff `D φ φ' = 1` and `D φ' φ = 0`
for all `(φ, φ') ∈ Z`. -/
theorem discriminatorLoss_eq_zero_iff {U : Type*} (D : U → U → ℝ) {Z : Finset (U × U)}
    (hZ : Z.Nonempty)
    (hD : ∀ p ∈ Z, D p.1 p.2 ∈ Set.Ioc (0 : ℝ) 1 ∧ D p.2 p.1 ∈ Set.Ico (0 : ℝ) 1) :
    discriminatorLoss D Z = 0 ↔ ∀ p ∈ Z, D p.1 p.2 = 1 ∧ D p.2 p.1 = 0 := by
  have hcard : (Z.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hZ.card_pos.ne')
  rw [discriminatorLoss_def, neg_mul, neg_eq_zero, mul_eq_zero, or_iff_right hcard,
    ← neg_eq_zero, ← Finset.sum_neg_distrib, Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [neg_add]
    refine forall₂_congr fun p hp ↦ ?_
    have hp1 := (hD p hp).1
    have hp2 : 1 - D p.2 p.1 ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨sub_pos.mpr (hD p hp).2.2, sub_le_self 1 (hD p hp).2.1⟩
    have hnn1 := neg_log_nonneg_of_mem_Ioc hp1
    have hnn2 := neg_log_nonneg_of_mem_Ioc hp2
    constructor
    · intro h
      have h1 : -Real.log (D p.1 p.2) = 0 := by linarith
      have h2 : -Real.log (1 - D p.2 p.1) = 0 := by linarith
      rw [neg_eq_zero] at h1 h2
      exact ⟨(log_eq_zero_of_mem_Ioc hp1).mp h1,
        by linarith [(log_eq_zero_of_mem_Ioc hp2).mp h2]⟩
    · rintro ⟨h1, h2⟩
      simp [h1, h2]
  · intro p hp
    have hp1 := (hD p hp).1
    have hp2 : 1 - D p.2 p.1 ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨sub_pos.mpr (hD p hp).2.2, sub_le_self 1 (hD p hp).2.1⟩
    linarith [neg_log_nonneg_of_mem_Ioc hp1, neg_log_nonneg_of_mem_Ioc hp2]

/-- Generator training loss (eq. `(33)`):
`F_G = -(1 / |P|) * ∑ φ ∈ P, log D(G(z) ‖ φ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def generatorLoss {U : Type*} (D : U → U → ℝ) (P : Finset U) (genZ : U) : ℝ :=
  -(P.card : ℝ)⁻¹ * ∑ φ ∈ P, Real.log (D genZ φ)

/-- Definitional equality for `generatorLoss`. -/
theorem generatorLoss_def {U : Type*} (D : U → U → ℝ) (P : Finset U) (genZ : U) :
    generatorLoss D P genZ = -(P.card : ℝ)⁻¹ * ∑ φ ∈ P, Real.log (D genZ φ) := rfl

/-- Nonnegativity of `generatorLoss` when discriminator scores lie in `(0, 1]`. -/
theorem generatorLoss_nonneg {U : Type*} (D : U → U → ℝ) (P : Finset U) (genZ : U)
    (hD : ∀ φ ∈ P, D genZ φ ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ generatorLoss D P genZ := by
  rw [generatorLoss_def, neg_mul, neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonpos fun φ hφ ↦ Real.log_nonpos (hD φ hφ).1.le (hD φ hφ).2)

/-- `generatorLoss` vanishes on a nonempty front `P` iff the discriminator classifies `genZ` as
dominating every `φ ∈ P` with probability `1`. -/
theorem generatorLoss_eq_zero_iff {U : Type*} (D : U → U → ℝ) {P : Finset U} (hP : P.Nonempty)
    (genZ : U) (hD : ∀ φ ∈ P, D genZ φ ∈ Set.Ioc (0 : ℝ) 1) :
    generatorLoss D P genZ = 0 ↔ ∀ φ ∈ P, D genZ φ = 1 := by
  have hcard : (P.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hP.card_pos.ne')
  rw [generatorLoss_def, neg_mul, neg_eq_zero, mul_eq_zero, or_iff_right hcard,
    ← neg_eq_zero, ← Finset.sum_neg_distrib, Finset.sum_eq_zero_iff_of_nonneg]
  · refine forall₂_congr fun φ hφ ↦ ?_
    rw [neg_eq_zero, log_eq_zero_of_mem_Ioc (hD φ hφ)]
  · intro φ hφ
    exact neg_log_nonneg_of_mem_Ioc (hD φ hφ)

/-- Empirical mean vector `μ_j = (1 / |P|) ∑_{φ ∈ P} embed φ` (eq. `(32)`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def popMean {U d : Type*} (P : Finset U) (embed : U → d → ℝ) : d → ℝ :=
  (P.card : ℝ)⁻¹ • ∑ φ ∈ P, embed φ

/-- Definitional equality for `popMean`. -/
theorem popMean_def {U d : Type*} (P : Finset U) (embed : U → d → ℝ) :
    popMean P embed = (P.card : ℝ)⁻¹ • ∑ φ ∈ P, embed φ := rfl

/-- Coordinatewise formula for `popMean`. -/
@[simp]
theorem popMean_apply {U d : Type*} (P : Finset U) (embed : U → d → ℝ) (i : d) :
    popMean P embed i = (P.card : ℝ)⁻¹ * ∑ φ ∈ P, embed φ i := by
  simp [popMean_def]

/-- Empirical covariance matrix `σ_j = (1 / |P|) ∑_{φ ∈ P} (φ - μ_j)(φ - μ_j)^T` (eq. `(32)`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def popCov {U d : Type*} (P : Finset U) (embed : U → d → ℝ) : Matrix d d ℝ :=
  let μ := popMean P embed
  (P.card : ℝ)⁻¹ • ∑ φ ∈ P, Matrix.vecMulVec (embed φ - μ) (embed φ - μ)

/-- Definitional equality for `popCov`. -/
theorem popCov_def {U d : Type*} (P : Finset U) (embed : U → d → ℝ) :
    popCov P embed =
      let μ := popMean P embed
      (P.card : ℝ)⁻¹ • ∑ φ ∈ P, Matrix.vecMulVec (embed φ - μ) (embed φ - μ) := rfl

/-- The empirical population covariance matrix `popCov P embed` is positive semidefinite. -/
theorem popCov_posSemidef {U d : Type*} (P : Finset U) (embed : U → d → ℝ) :
    (popCov P embed).PosSemidef := by
  rw [popCov_def]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine Matrix.posSemidef_sum P fun φ _ ↦ ?_
  simpa using Matrix.posSemidef_vecMulVec_self_star (embed φ - popMean P embed)

/-- The empirical population covariance matrix `popCov P embed` is symmetric. -/
theorem popCov_isSymm {U d : Type*} (P : Finset U) (embed : U → d → ℝ) :
    (popCov P embed).IsSymm :=
  (popCov_posSemidef P embed).isHermitian

/-- Explicit sum-of-squares formula for the quadratic form of `popCov P embed`. -/
theorem popCov_quadratic_eq {U d : Type*} [Fintype d] (P : Finset U) (embed : U → d → ℝ)
    (x : d → ℝ) :
    x ⬝ᵥ (popCov P embed *ᵥ x) =
      (P.card : ℝ)⁻¹ * ∑ φ ∈ P, (∑ i : d, x i * (embed φ i - popMean P embed i)) ^ 2 := by
  rw [popCov_def]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.sub_apply]
  have hr : ∀ i : d, x i * ∑ j : d, (embed φ i - popMean P embed i) *
      (embed φ j - popMean P embed j) * x j =
      (x i * (embed φ i - popMean P embed i)) *
        ∑ j : d, x j * (embed φ j - popMean P embed j) := fun i ↦ by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hr, ← Finset.sum_mul, ← sq]

end GanAndCovariance

/-! ### Hypervolume evaluation of HFSL Pareto fronts (Section 5.2, eq. (34)) -/

section HfslHypervolume

/-- Hypervolume indicator `HV(Ω, ω*)` (eq. `(34)`) evaluated on the Pareto front of a finite
policy population `P : Finset (SplitPolicy ι)` relative to reference point `ref : Fin 2 → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hfslHypervolume {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Finset (SplitPolicy ι)) (layers : LayerCost) (w : ι → WorkerCapabilities)
    (ch : NetworkChannel ι) (τ : ℕ) (ref : Fin 2 → ℝ) : ℝ :=
  Multiobjective.hypervolume
    (Multiobjective.paretoFrontFinset P (hfslObjectives layers w ch τ)) ref

/-- Definitional equality for `hfslHypervolume`. -/
theorem hfslHypervolume_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Finset (SplitPolicy ι)) (layers : LayerCost) (w : ι → WorkerCapabilities)
    (ch : NetworkChannel ι) (τ : ℕ) (ref : Fin 2 → ℝ) :
    hfslHypervolume P layers w ch τ ref =
      Multiobjective.hypervolume
        (Multiobjective.paretoFrontFinset P (hfslObjectives layers w ch τ)) ref := rfl

/-- Nonnegativity of the HFSL hypervolume indicator. -/
theorem hfslHypervolume_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Finset (SplitPolicy ι)) (layers : LayerCost) (w : ι → WorkerCapabilities)
    (ch : NetworkChannel ι) (τ : ℕ) (ref : Fin 2 → ℝ) :
    0 ≤ hfslHypervolume P layers w ch τ ref := by
  rw [hfslHypervolume_def P layers w ch τ ref]
  exact Multiobjective.hypervolume_nonneg _ ref

/-- Hypervolume evaluated on `paretoFrontFinset` equals hypervolume evaluated on the full
objective image `objImageFinset`. -/
theorem hfslHypervolume_eq_objImage {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Finset (SplitPolicy ι)) (layers : LayerCost) (w : ι → WorkerCapabilities)
    (ch : NetworkChannel ι) (τ : ℕ) (ref : Fin 2 → ℝ) :
    hfslHypervolume P layers w ch τ ref =
      Multiobjective.hypervolume
        (Multiobjective.objImageFinset P (hfslObjectives layers w ch τ)) ref := by
  rw [hfslHypervolume_def P layers w ch τ ref, Multiobjective.hypervolume_paretoFrontFinset]

/-- Positivity characterization of `hfslHypervolume`. -/
theorem hfslHypervolume_pos_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Finset (SplitPolicy ι)) (layers : LayerCost) (w : ι → WorkerCapabilities)
    (ch : NetworkChannel ι) (τ : ℕ) (ref : Fin 2 → ℝ) :
    0 < hfslHypervolume P layers w ch τ ref ↔
      ∃ φ ∈ P, Multiobjective.StronglyDominates (hfslObjectives layers w ch τ φ) ref := by
  rw [hfslHypervolume_eq_objImage, Multiobjective.hypervolume_pos_iff]
  simp only [Multiobjective.mem_objImageFinset_iff]
  exact ⟨fun ⟨_, ⟨φ, hφ, rfl⟩, hdom⟩ ↦ ⟨φ, hφ, hdom⟩,
    fun ⟨φ, hφ, hdom⟩ ↦ ⟨_, ⟨φ, hφ, rfl⟩, hdom⟩⟩

/-- Dominance monotonicity of HFSL hypervolume: if every policy `φ₁ ∈ P₁` is dominated
coordinatewise by some `φ₂ ∈ P₂`, then `hfslHypervolume P₁ ... ref ≤ hfslHypervolume P₂ ... ref`. -/
theorem hfslHypervolume_le_of_dominates {ι : Type*} [Fintype ι] [Nonempty ι]
    (P₁ P₂ : Finset (SplitPolicy ι)) (layers : LayerCost) (w : ι → WorkerCapabilities)
    (ch : NetworkChannel ι) (τ : ℕ) (ref : Fin 2 → ℝ)
    (hdom : ∀ φ₁ ∈ P₁, ∃ φ₂ ∈ P₂,
      hfslObjectives layers w ch τ φ₂ ≤ hfslObjectives layers w ch τ φ₁) :
    hfslHypervolume P₁ layers w ch τ ref ≤ hfslHypervolume P₂ layers w ch τ ref := by
  rw [hfslHypervolume_eq_objImage, hfslHypervolume_eq_objImage]
  refine Multiobjective.hypervolume_le_of_forall_exists_le ?_ ref
  intro y₁ hy₁
  obtain ⟨φ₁, hφ₁, rfl⟩ := Multiobjective.mem_objImageFinset_iff.mp hy₁
  obtain ⟨φ₂, hφ₂, hle⟩ := hdom φ₁ hφ₁
  exact ⟨_, Multiobjective.mem_objImageFinset_iff.mpr ⟨φ₂, hφ₂, rfl⟩, hle⟩

/-- Strict hypervolume improvement over a single non-splitting (FL) policy `φFL` when an HFSL
population `P` contains a policy `φ` strictly dominating `φFL` strictly below `ref`. -/
theorem hfslHypervolume_lt_singleton_of_dominates {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Finset (SplitPolicy ι)} {φ φFL : SplitPolicy ι}
    (layers : LayerCost) (w : ι → WorkerCapabilities) (ch : NetworkChannel ι) (τ : ℕ)
    {ref : Fin 2 → ℝ} (hφ : φ ∈ P)
    (hdom : paretoDominates (hfslObjectives layers w ch τ) φ φFL)
    (href_lt : ∀ i : Fin 2, hfslObjectives layers w ch τ φ i < ref i)
    (href_le : hfslObjectives layers w ch τ φFL ≤ ref) :
    hfslHypervolume {φFL} layers w ch τ ref < hfslHypervolume P layers w ch τ ref := by
  rw [hfslHypervolume_eq_objImage, hfslHypervolume_eq_objImage,
    Multiobjective.objImageFinset_singleton, Multiobjective.hypervolume_singleton_of_le href_le]
  have hmem : hfslObjectives layers w ch τ φ ∈
      Multiobjective.objImageFinset P (hfslObjectives layers w ch τ) :=
    Multiobjective.mem_objImageFinset_iff.mpr ⟨φ, hφ, rfl⟩
  have hsub := Multiobjective.hypervolume_mono_subset (Finset.singleton_subset_iff.mpr hmem) ref
  rw [Multiobjective.hypervolume_singleton_of_le (fun i ↦ (href_lt i).le)] at hsub
  rw [paretoDominates_def] at hdom
  obtain ⟨⟨hle0, hle1⟩, hlt⟩ := hdom
  have hpos0 : 0 < ref 0 - hfslObjectives layers w ch τ φ 0 := sub_pos.mpr (href_lt 0)
  have hpos1 : 0 < ref 1 - hfslObjectives layers w ch τ φ 1 := sub_pos.mpr (href_lt 1)
  have hnn0 : 0 ≤ ref 0 - hfslObjectives layers w ch τ φFL 0 := sub_nonneg.mpr (href_le 0)
  have hnn1 : 0 ≤ ref 1 - hfslObjectives layers w ch τ φFL 1 := sub_nonneg.mpr (href_le 1)
  simp only [Fin.prod_univ_two] at hsub ⊢
  refine lt_of_lt_of_le ?_ hsub
  rcases hlt with h0 | h1
  · have hm0 : ref 0 - hfslObjectives layers w ch τ φFL 0 <
        ref 0 - hfslObjectives layers w ch τ φ 0 := by linarith
    have hm1 : ref 1 - hfslObjectives layers w ch τ φFL 1 ≤
        ref 1 - hfslObjectives layers w ch τ φ 1 := by linarith
    calc (ref 0 - hfslObjectives layers w ch τ φFL 0) *
          (ref 1 - hfslObjectives layers w ch τ φFL 1)
        ≤ (ref 0 - hfslObjectives layers w ch τ φFL 0) *
          (ref 1 - hfslObjectives layers w ch τ φ 1) := mul_le_mul_of_nonneg_left hm1 hnn0
      _ < (ref 0 - hfslObjectives layers w ch τ φ 0) *
          (ref 1 - hfslObjectives layers w ch τ φ 1) := mul_lt_mul_of_pos_right hm0 hpos1
  · have hm0 : ref 0 - hfslObjectives layers w ch τ φFL 0 ≤
        ref 0 - hfslObjectives layers w ch τ φ 0 := by linarith
    have hm1 : ref 1 - hfslObjectives layers w ch τ φFL 1 <
        ref 1 - hfslObjectives layers w ch τ φ 1 := by linarith
    calc (ref 0 - hfslObjectives layers w ch τ φFL 0) *
          (ref 1 - hfslObjectives layers w ch τ φFL 1)
        ≤ (ref 0 - hfslObjectives layers w ch τ φ 0) *
          (ref 1 - hfslObjectives layers w ch τ φFL 1) := mul_le_mul_of_nonneg_right hm0 hnn1
      _ < (ref 0 - hfslObjectives layers w ch τ φ 0) *
          (ref 1 - hfslObjectives layers w ch τ φ 1) := mul_lt_mul_of_pos_left hm1 hpos0

end HfslHypervolume

end Papers.arxiv_2209_02428
